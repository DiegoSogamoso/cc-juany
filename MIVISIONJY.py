# -*- coding: utf-8 -*-
# MIVISIONJY · Tablero del trader  ·  DISEÑADO POR JUAN ANDRÉS YÁNEZ
#
#   Arriba   : INTERBANCARIO  (Orion, SECTOR = IB)      ventas a la izquierda · compras a la derecha
#   En medio : SECTOR REAL    (formulario + Corex + registro editable)
#   Abajo    : DERIVADOS      (TRM, forwards, opciones)
#
# Un "motor" en segundo plano consulta Orion cada pocos segundos (solo lectura) y guarda los TXT cuando algo cambia,
# aunque no haya ninguna pestaña abierta. El navegador solo muestra lo que el motor ya calculó.
#
# NADA de claves en el código: Orion y Corex piden usuario/clave en pantalla. La de Corex se guarda cifrada (Windows) en tu carpeta local.
# Los TXT conservan exactamente el formato de siempre (Interbancario, Sector_real, Derivados, Resumen, Informacion).

import os
import sys
import io
import re
import time
import uuid
import atexit
import base64
import math
import hashlib
import json
import threading
import traceback
import webbrowser
from datetime import datetime, date, timedelta
from threading import Timer

import numpy as np
import pandas as pd
import dash
from dash import html, dcc, dash_table, callback_context, no_update
from dash.dependencies import Input, Output, State
from dash.dash_table.Format import Format, Scheme
from dash.exceptions import PreventUpdate

try:
    import cx_Oracle
except ImportError:                                   # solo para poder abrir el tablero sin Oracle (pruebas)
    cx_Oracle = None

forex_jy = None                                      # se asigna al final del archivo

# ════════════════════════════ CONFIGURACIÓN ════════════════════════════
TRADER = os.environ.get("TRADER_JY", "JAY").strip().upper()   # el Cerebro arranca una copia por trader con su sigla
PUERTO = int(os.environ.get("PUERTO_JY", "8052"))      # antes 2025; el Cerebro lo entrega por variable de entorno
IP_PC = os.environ.get("JY_IP", "10.233.40.101")          # IP de este PC (en este equipo 127.0.0.1 no conecta)
INTERVALO_ORION = 5            # segundos entre consultas a Orion (solo lectura, filtradas por fecha y trader)
RAIZ_TXT = os.environ.get("DIVISAS_TXT", r"N:\DIVISAS\PORTAFOLIOS")
RAIZ_EXCEL = os.environ.get("DIVISAS_EXCEL", r"N:\DIVISAS\Portafolios individuales")
RUTA_CURVAS = r"N:\DIVISAS\JUANY\Consolidado\Curva\Curvas.xlsx"
RUTA_CRED_ORION = r"N:\DIVISAS\JUANY\DIVISAS_MK_2\Credenciales_Orion.txt"    # opcional: USUARIO,CONTRASEÑA
DSN_ORION = ("bogorascan22-23.correval.com", 1521, "orion")
URL_COREX = "https://portal.live.fxinside.net/portal/v2/mulogin/"

#            sigla: (carpeta de los TXT, carpeta en "Portafolios individuales")
TRADERS = {"AS2": ("Andres Sanchez", "Andres Sanchez"),
           "AG1": ("Alejandro Guerrero", "Alejandro"),
           "JCG": ("Juan Camilo Gomez", "juan Camilo Gomez"),
           "JRT": ("Julio Cesar Reyes", "JULIO"),
           "EAR": ("Edwin Alarcon", "Edwin Alarcon"),
           "DSS": ("Diego Sogamoso", "Diego Sogamoso"),
           "JAY": ("Juan Andrés Yánez", "Juan Yanez")}
if TRADER not in TRADERS:
    raise SystemExit(f"TRADER_JY={TRADER} no está en TRADERS")
PREF = TRADER                      # prefijo de archivos propios (snapshots, bitácora) para que las copias no se pisen
SUFIJO_XL = {"JRT": "J"}           # solo el archivo de Julio termina en J (ddmmaaaaJ.xlsm); los demás son ddmmaaaa.xlsm
MESES = ["", "ENERO", "FEBRERO", "MARZO", "ABRIL", "MAYO", "JUNIO", "JULIO", "AGOSTO", "SEPTIEMBRE", "OCTUBRE",
         "NOVIEMBRE", "DICIEMBRE"]
MESES_XL = [m.capitalize() for m in MESES]

COL_IB = ["Hora", "Punta", "Cantidad", "Tasa", "Concepto"]
COL_SR = ["Hora", "Punta", "Siglas", "Cantidad", "Tasa", "Comisión", "Cliente", "Concepto"]
COL_DER = ["Hora", "Punta", "Contrato", "Siglas", "Cantidad", "Spot", "Puntos FWD", "Strike", "Comisión", "Cliente",
           "Concepto"]
COL_MG = ["Hora", "Siglas", "Cliente", "Cantidad", "Tasa 1", "Tasa 2", "Pct", "Margen"]
COL_INFO = ["Posición", "Utilidad pantalla", "Utilidad comisión", "Inv. Final", "Tasa Inv."]
ESPECIALES = ["SWAP", "PORTAFOLIO", "Inv. Final", "Inv. Inicial"]

AQUI = os.path.dirname(os.path.abspath(__file__))
_log_lock = threading.Lock()


def log(msg):
    """Bitácora junto al programa (jay_log.txt): si algo falla, ahí queda el detalle."""
    try:
        with _log_lock:
            with open(os.path.join(AQUI, f"{TRADER.lower()}_log.txt"), "a", encoding="utf-8") as fh:
                fh.write(f"{datetime.now():%Y-%m-%d %H:%M:%S}  {msg}\n")
    except Exception:
        pass


def log_exc(donde):
    log(f"[{donde}] " + traceback.format_exc().strip().replace("\n", " | ")[-900:])


# ════════════════════════════ ESTADO COMPARTIDO ════════════════════════════
E = {
    "lock": threading.RLock(),
    "dia": None, "carpeta": None,
    "sr": [], "der": [], "ib": [], "sr_orion": [], "orion_df": None, "orion_firma": None,
    "inv": None, "ultimo_id": None, "cx_sel": None, "cx_ok": {},
    "fix_txt": None, "swap_on": True, "man_c": 0.0, "man_v": 0.0, "proy": [],
    "ib_ok": False, "ib_archivo": False, "cargado": False,
    "orion_ts": None, "orion_err": "", "txt_ts": None, "txt_err": "", "xl_ts": None, "xl_err": "",
    "sin_orion": False, "mostrar_login": False,
    "rev": {k: 0 for k in ("ib", "ops", "calc", "corex", "ui", "cat", "cfg", "proy")},
}
MODO_CEREBRO = os.environ.get("CEREBRO_JY") == "1"      # lo arranca CerebroJY: la clave de Orion se ingresa allá, no aquí
_cred = {"user": os.environ.get("ORION_USER"), "pwd": os.environ.get("ORION_PASS"), "ver": 0, "invalida": False}   # el Centro de control las entrega por variable de entorno
_ERR_LOGIN = ("ORA-01017", "ORA-28000", "ORA-28001", "ORA-28002")
CAT = {"ver": None, "t": 0.0, "corredores": [], "clientes": [], "df_corr": pd.DataFrame()}
COREX = {"activo": False, "estado": "Sin conectar", "filas": [], "ts": None, "driver": None, "refrescar": False,
         "gen": 0, "quiere": False, "sup": False, "reinicios": 0, "t_vivo": 0.0}
NEMOS = ["FORWARD"]


PROY_MAX = 12                                       # parciales de proyección que caben (chips fijos en pantalla)


def bump(*claves):
    with E["lock"]:
        for k in claves:
            E["rev"][k] += 1


# ════════════════════════════ UTILIDADES ════════════════════════════
def fnum(x, d=0):
    try:
        return f"{float(x):,.{d}f}"
    except Exception:
        return "—"


def num(x, por_defecto=0.0):
    try:
        v = float(str(x).replace(",", "")) if isinstance(x, str) else float(x)
        return por_defecto if np.isnan(v) else v
    except Exception:
        return por_defecto


def num_in(v, miles=False):
    """Número escrito a mano (acepta 3190,5 · 3.190,50 · 3,190.50 · 250.000 · 250,000). None si no se entiende."""
    if v is None:
        return None
    if isinstance(v, (int, float)):
        return float(v)
    t = str(v).strip().replace(" ", "").replace("$", "")
    if not t:
        return None
    neg = t.startswith("-")
    t = t.lstrip("-+")
    try:
        if "," in t and "." in t:
            dec = "," if t.rfind(",") > t.rfind(".") else "."
            t = t.replace("." if dec == "," else ",", "").replace(dec, ".")
        elif "," in t:
            t = t.replace(",", "") if re.fullmatch(r"\d{1,3}(,\d{3})+", t) else t.replace(",", ".")
        elif "." in t and miles and re.fullmatch(r"\d{1,3}(\.\d{3})+", t):
            t = t.replace(".", "")
        x = float(t)
    except ValueError:
        return None
    return -x if neg else x


def hora_txt(x):
    """Cualquier hora (time, datetime, '9:05', '09:05:00.123') -> 'HH:MM:SS'."""
    if x is None:
        return ""
    if hasattr(x, "strftime"):
        return x.strftime("%H:%M:%S")
    t = str(x).strip()
    for f in ("%H:%M:%S", "%H:%M", "%H:%M:%S.%f"):
        try:
            return datetime.strptime(t, f).strftime("%H:%M:%S")
        except ValueError:
            pass
    try:
        return pd.to_datetime(t).strftime("%H:%M:%S")
    except Exception:
        return t


def leer_bytes(ruta, intentos=3):
    """Copia el archivo a memoria y lo cierra: nunca se queda con él."""
    ult = None
    for _ in range(intentos):
        try:
            with open(ruta, "rb") as fh:
                return fh.read()
        except OSError as e:
            ult = e
            time.sleep(0.2)
    raise ult


def leer_tsv(ruta):
    try:
        if not os.path.isfile(ruta):
            return pd.DataFrame()
        b = leer_bytes(ruta)
        if not b.strip():
            return pd.DataFrame()
        txt = b.decode("utf-8-sig", "replace")
        return pd.read_csv(io.StringIO(txt), sep="\t")
    except Exception:
        log_exc("leer_tsv " + str(ruta))
        return pd.DataFrame()


_txt_ultimo = {}
_guardar_lock = threading.Lock()


def escribir_txt(ruta, df):
    """Escribe solo si cambió y de forma atómica (archivo temporal + reemplazo). Devuelve True si escribió."""
    texto = df.to_csv(sep="\t", index=False, header=True)
    if _txt_ultimo.get(ruta) == texto and os.path.isfile(ruta):
        return False
    tmp = ruta + ".tmp"
    with open(tmp, "w", encoding="utf-8", newline="") as fh:
        fh.write(texto)
    for _ in range(8):
        try:
            os.replace(tmp, ruta)
            break
        except PermissionError:                       # alguien lo está leyendo justo ahora: se reintenta
            time.sleep(0.05)
    else:
        with open(ruta, "w", encoding="utf-8", newline="") as fh:
            fh.write(texto)
        try:
            os.remove(tmp)
        except OSError:
            pass
    _txt_ultimo[ruta] = texto
    return True


def _festivo(d):
    try:
        from holidays_co import get_colombia_holidays_by_year
        return d.strftime("%Y-%m-%d") in {h[0].strftime("%Y-%m-%d") for h in get_colombia_holidays_by_year(d.year)}
    except Exception:
        return False


def siguiente_habil(d):
    n = d + timedelta(days=1)
    while n.weekday() >= 5 or _festivo(n):
        n += timedelta(days=1)
    return n


def carpeta_de(d, crear=True):
    c = os.path.join(RAIZ_TXT, TRADERS[TRADER][0], str(d.year), MESES[d.month], d.strftime("%d-%m-%Y"))
    if crear:
        try:
            os.makedirs(c, exist_ok=True)
        except OSError:
            log_exc("makedirs")
    return c


def rutas():
    c = E["carpeta"]
    return {k: os.path.join(c, f"{n}.txt") for k, n in
            (("ib", "Interbancario"), ("sr", "Sector_real"), ("der", "Derivados"), ("res", "Resumen"),
             ("info", "Informacion"), ("mg", "Margen_comerciales"))}


# ════════════════════════════ ORION (solo lectura) ════════════════════════════
_local = threading.local()


def orion_listo():
    return bool(_cred["user"] and _cred["pwd"]) and not _cred["invalida"] and cx_Oracle is not None


def _marcar_error(e):
    if any(c in str(e) for c in _ERR_LOGIN):
        _cred["invalida"] = True                      # no se reintenta: evita bloquear el usuario
        bump("ui")


def orion_conexion():
    cx = getattr(_local, "cx", None)
    if cx is not None and getattr(_local, "ver", None) != _cred["ver"]:
        try:
            cx.close()
        except Exception:
            pass
        cx = _local.cx = None
    if cx is not None:
        try:
            cx.ping()
            return cx
        except Exception:
            _local.cx = None
    dsn = cx_Oracle.makedsn(DSN_ORION[0], DSN_ORION[1], service_name=DSN_ORION[2])
    try:
        _local.cx = cx_Oracle.connect(user=_cred["user"], password=_cred["pwd"], dsn=dsn)
    except Exception as e:
        _marcar_error(e)
        raise
    _local.ver = _cred["ver"]
    return _local.cx


def orion_consultar(sql, **binds):
    if not sql.lstrip().upper().startswith("SELECT"):
        raise RuntimeError("Solo SELECT")
    cx = orion_conexion()
    cur = cx.cursor()
    try:
        cur.execute(sql, **binds)
        cols = [i[0] for i in cur.description]
        return pd.DataFrame(cur.fetchall(), columns=cols)
    finally:
        cur.close()
        try:
            cx.rollback()
        except Exception:
            pass


def orion_login(usuario, clave):
    usuario, clave = str(usuario or "").strip(), str(clave or "")
    if cx_Oracle is None:
        return False, "cx_Oracle no está instalado"
    if not usuario or not clave:
        return False, "Escribe usuario y clave"
    try:
        dsn = cx_Oracle.makedsn(DSN_ORION[0], DSN_ORION[1], service_name=DSN_ORION[2])
        cx = cx_Oracle.connect(user=usuario, password=clave, dsn=dsn)
        cx.close()
    except Exception as e:
        if any(c in str(e) for c in _ERR_LOGIN):
            return False, "Usuario o clave incorrectos, vencidos o bloqueados en Orion"
        return False, f"No se pudo conectar a Orion ({type(e).__name__}: {str(e)[:100]})"
    _cred.update(user=usuario, pwd=clave, ver=_cred["ver"] + 1, invalida=False)
    return True, ""


def cargar_catalogos():
    """Clientes y comerciales de Orion; se renuevan cada hora."""
    if CAT["ver"] == _cred["ver"] and time.time() - CAT["t"] < 3600:
        return
    c = orion_consultar("SELECT NOMBRE, ESTADO FROM TODOS.CLIENTES")
    c = c[c["ESTADO"] == "A"]["NOMBRE"].astype(str).tolist()
    k = orion_consultar("""SELECT C.CODIGO, C.NOMBRE, C.ACTIVO,
                           C.CODIGO || ' - ' || C.NOMBRE AS REFERENCIA_COMERCIAL FROM TODOS.CORREDORES C""")
    k = k[k["ACTIVO"] == "S"]
    CAT.update(clientes=sorted(set(c)), corredores=[(r.REFERENCIA_COMERCIAL, r.CODIGO) for r in k.itertuples()],
               ver=_cred["ver"], t=time.time())
    bump("cat")


# ════════════════════════════ CÁLCULOS ════════════════════════════
def fix_auto(ib_rows):
    """Tasa interbancaria más reciente distinta de cero (las filas vienen de la más nueva a la más vieja)."""
    filas = sorted(ib_rows, key=lambda x: x.get("Hora", ""), reverse=True)
    for solo_contado in (True, False):               # primero las IB normales; si no hay, cualquier tasa distinta de cero
        for r in filas:
            c = str(r.get("Concepto", ""))
            if num(r.get("Tasa")) > 0 and not c.startswith("FIX") and (c in ("IB", "IB FIX") or not solo_contado):
                return float(r["Tasa"])
    return 0.0


def fix_efectivo(ib_rows=None):
    """Tasa de valoración: la escrita a mano o, si no hay, la tasa interbancaria más reciente."""
    if E["fix_txt"]:
        return float(E["fix_txt"])
    return fix_auto(ib_rows if ib_rows is not None else E["ib"])


def _depurar_fix(d, dia):
    """Operaciones FIX (ESOPERACIONFIX = 'S'):
       · pertenecen a la hoja de su día de CUMPLIMIENTO (hechas hoy con cumplimiento mañana van en la de mañana);
       · mientras no tienen tasa llegan con el nombre del banco y PRECIO 0; ~1:13 pm Orion las anula y crea la IB contra la CÁMARA con tasa:
         si ya está la de la CÁMARA (mismo IDENTIFICADOR_2; o misma punta y monto entre 1 y 2 pm), la del banco sale para no duplicar."""
    if "ESOPERACIONFIX" not in d.columns:
        return d
    d = d.reset_index(drop=True)
    es_fix = d["ESOPERACIONFIX"].astype(str).str.upper().eq("S")
    d = d[~(es_fix & (d["CUMPLIMIENTO"].dt.date != dia))].reset_index(drop=True)
    if d.empty:
        return d
    es_fix = d["ESOPERACIONFIX"].astype(str).str.upper().eq("S")
    precio = d["PRECIO"].apply(num)
    cam = d["CLIENTE"].astype(str).str.upper().str.startswith("CAMARA")
    pend = es_fix & (precio == 0) & ~cam
    if not pend.any():
        return d
    con_tasa = d[(precio > 0) & cam]
    tiene_id = "IDENTIFICADOR_2" in d.columns
    horas = pd.to_datetime(con_tasa["HORA"], errors="coerce").dt.hour if "HORA" in con_tasa.columns and len(con_tasa) else None
    usados, quitar = set(), []
    for i in d.index[pend]:
        r = d.loc[i]
        j = None
        ident = str(r["IDENTIFICADOR_2"]).strip() if tiene_id else ""
        if ident and ident.lower() not in ("nan", "none", "nat"):
            m = con_tasa[(con_tasa["IDENTIFICADOR_2"].astype(str).str.strip() == ident) & ~con_tasa.index.isin(usados)]
            if len(m):
                j = m.index[0]
        if j is None and horas is not None:                           # sin identificador: misma punta y monto, impresa entre 1 y 2 pm
            m = con_tasa[(con_tasa["CV"] == r["CV"]) & ((con_tasa["CANTIDAD"].apply(num) - num(r["CANTIDAD"])).abs() < 0.005) & (horas == 13) & ~con_tasa.index.isin(usados)]
            if len(m):
                j = m.index[0]
        if j is not None:
            usados.add(j)
            quitar.append(i)
    return d.drop(index=quitar).reset_index(drop=True) if quitar else d


def calcular_ib(df, swap_on, fix_manual, dia=None):
    """Orion ORDENES_DIV (SECTOR = IB) -> filas Hora/Punta/Cantidad/Tasa/Concepto. La punta se invierte
    (en Orion la operación se ve desde el otro lado), igual que en tu código de siempre."""
    if df is None or df.empty or "SECTOR" not in df.columns:
        return []
    dia = dia or E["dia"]
    d = df[(df["SECTOR"] == "IB") & (df["CORREDOR"] == TRADER)].reset_index(drop=True)
    if d.empty:
        return []
    d["CUMPLIMIENTO"] = pd.to_datetime(d["CUMPLIMIENTO"])
    ids_fix = set()                                   # códigos de las FIX que Orion anuló (la fila del banco): su reemplazo con CÁMARA también es FIX
    if "ANULADA" in d.columns:
        anul = d["ANULADA"].astype(str).str.upper() == "S"
        if "IDENTIFICADOR_2" in d.columns and "ESOPERACIONFIX" in d.columns:
            ids_fix = {str(x).strip() for x in d.loc[anul & d["ESOPERACIONFIX"].astype(str).str.upper().eq("S"), "IDENTIFICADOR_2"]
                       if str(x).strip().lower() not in ("", "nan", "none", "nat")}
        d = d[~anul].reset_index(drop=True)
    d = _depurar_fix(d, dia)
    if d.empty:
        return []
    ahora = datetime.now()
    swaps = d[d["COMPENSA"].isin(["R", "C"])]
    filas = []
    for _, r in d.iterrows():
        precio = num(r["PRECIO"])
        futuro = r["CUMPLIMIENTO"] > ahora and r["CUMPLIMIENTO"].date() != dia
        conc = "IB"
        if precio == 0:
            conc = f"FIX-{r['CLIENTE']}"
        elif futuro:
            if r["COMPENSA"] == "R":
                conc = "SWAP"
                if swap_on:                            # el swap se valora con la tasa de la otra punta
                    otra = swaps[(swaps["HORA_SETFX"] == r["HORA_SETFX"]) & (swaps["CV"] == ("V" if r["CV"] == "C" else "C"))]
                    if len(otra):
                        precio = num(otra.iloc[0]["PRECIO"])
            else:
                conc = "NEXT DAY"
        if futuro and precio == 0:
            continue
        if conc == "IB" and (str(r.get("ESOPERACIONFIX", "")).strip().upper() == "S" or str(r.get("IDENTIFICADOR_2", "")).strip() in ids_fix):
            conc = "IB FIX"                           # operación FIX ya con tasa (la de CÁMARA a la 1:13 pm): sigue marcada en amarillo
        filas.append({"Hora": hora_txt(r["HORA"]), "Punta": "V" if r["CV"] == "C" else "C",
                      "Cantidad": num(r["CANTIDAD"]), "Tasa": precio, "Concepto": conc})
    filas.sort(key=lambda x: x["Hora"], reverse=True)
    f = float(fix_manual) if fix_manual else next((x["Tasa"] for x in filas if x["Tasa"] > 0 and not x["Concepto"].startswith("FIX")), 0.0)
    for x in filas:
        if x["Concepto"].startswith("FIX"):
            x["Tasa"] = f
    return filas


def calcular_sr_orion(df):
    if df is None or df.empty or "SECTOR" not in df.columns:
        return []
    d = df[(df["SECTOR"] == "SR") & (df["CORR_MESA_DIV"] == TRADER)]
    if "ANULADA" in d.columns:
        d = d[d["ANULADA"].astype(str).str.upper() != "S"]
    out = []
    for _, r in d.iterrows():
        out.append({"Hora": hora_txt(r["HORA"]), "Comercial": str(r["CORREDOR"]),
                    "Punta": "V" if r["CV"] == "C" else "C", "Cantidad": num(r["CANTIDAD"]),
                    "Precio": num(r["PRECIO"]), "Pool": num(r["PRECIO_POOL"]),
                    "Cumple": pd.to_datetime(r["CUMPLIMIENTO"]).strftime("%d/%m")})
    out.sort(key=lambda x: x["Hora"], reverse=True)
    return out


def aplicar_fix_a_filas():
    """Las filas FIX del sector real se valoran con la tasa de valoración. Devuelve True si algo cambió."""
    f = fix_efectivo()
    cambio = False
    for r in E["sr"]:
        if r.get("Concepto") == "FIX" and abs(num(r.get("Tasa")) - f) > 1e-9:
            r["Tasa"] = f
            cambio = True
    for r in E["der"]:                                   # derivado con FIX: el spot sigue la tasa de valoración y el strike = spot + puntos
        if r.get("Concepto") == "DERIVADO FIX" and f > 0:
            fuera = abs(num(r.get("Spot")) - f) > 1e-9
            nuevo_strike = round(f + num(r.get("Puntos FWD")), 6)
            if fuera or abs(num(r.get("Strike")) - nuevo_strike) > 1e-9:
                r["Spot"], r["Strike"] = f, nuevo_strike
                cambio = True
    return cambio


def _signed(rows, col_c="Cantidad"):
    c = sum(num(r[col_c]) for r in rows if r.get("Punta") == "C")
    v = sum(num(r[col_c]) for r in rows if r.get("Punta") == "V")
    return c, v


def calcular():
    with E["lock"]:
        ib, sr, der = list(E["ib"]), list(E["sr"]), list(E["der"])
        inv = dict(E["inv"]) if E["inv"] else None
        return calcular_datos(ib, sr, der, inv, E["man_c"], E["man_v"], fix_efectivo(ib))


def calcular_datos(ib, sr, der, inv, man_c, man_v, fix):
    """Posición, P&G y tablas de resumen con las mismas reglas del tablero anterior (sirve para hoy y para días pasados)."""
    sr_p = [r for r in sr if r.get("Concepto") != "SPOT 30%"]          # el spot 30% solo aporta comisión
    c_ib, v_ib = _signed(ib)
    if (man_c > 0 or man_v > 0) and ib:
        c_ib, v_ib = man_c, man_v
    c_sr, v_sr = _signed(sr_p)
    c_de, v_de = _signed(der)
    pos_ib, pos_sr, pos_de = c_ib - v_ib, c_sr - v_sr, c_de - v_de
    ajuste = num(inv["Cantidad"]) if inv else 0.0

    def valor(rows, tasa_col):                                          # ventas - compras (en pesos)
        return sum((num(r["Cantidad"]) * num(r[tasa_col])) * (1 if r.get("Punta") == "V" else -1) for r in rows)

    total = valor(ib, "Tasa") + valor(sr_p, "Tasa") + valor(der, "Spot")
    pos_real = sum(num(r["Cantidad"]) * (1 if r.get("Punta") == "C" else -1) for r in ib + sr_p + der)
    com_mg = sum(num(r.get("Comisión")) for r in sr if r.get("Concepto") == "SPOT 30%")
    com_sr = sum(num(r.get("Comisión")) for r in sr) - com_mg
    com_de = sum(num(r.get("Comisión")) for r in der)
    pantalla = total + pos_real * fix
    con_com = pantalla - (com_sr + com_mg + com_de)
    return {"fix": fix, "pos": pos_real, "pantalla": pantalla, "con_com": con_com, "com_sr": com_sr, "com_mg": com_mg, "com_de": com_de,
            "comisiones": com_sr + com_mg + com_de,
            "resumen": [{"CONCEPTO": "INTERBANCARIO", "COMPRAS": c_ib, "VENTAS": v_ib, "POSICIÓN": pos_ib},
                        {"CONCEPTO": "SECTOR REAL", "COMPRAS": c_sr, "VENTAS": v_sr, "POSICIÓN": pos_sr},
                        {"CONCEPTO": "DERIVADOS", "COMPRAS": c_de, "VENTAS": v_de, "POSICIÓN": pos_de},
                        {"CONCEPTO": "TOTAL", "COMPRAS": c_ib + c_sr + c_de, "VENTAS": v_ib + v_sr + v_de,
                         "POSICIÓN": pos_ib + pos_sr + pos_de + ajuste}]}


# ════════════════════════════ ARCHIVOS TXT ════════════════════════════
def _normalizar_sr(df, cols, extra=None):
    filas = []
    if df is None or df.empty:
        return filas
    for _, r in df.iterrows():
        d = {c: ("" if pd.isna(r.get(c)) else r.get(c)) for c in cols}
        d["Hora"] = hora_txt(d["Hora"])
        d["Punta"] = "C" if str(d["Punta"]).strip().upper().startswith("C") else "V"
        for c in ("Cantidad", "Tasa", "Comisión", "Spot", "Puntos FWD", "Strike"):
            if c in d:
                d[c] = num(d[c])
        if "Siglas" in d:
            d["Siglas"] = str(d["Siglas"]).upper()
        d["_id"] = uuid.uuid4().hex[:10]
        filas.append(d)
    filas.sort(key=lambda x: x["Hora"], reverse=True)
    return filas


def es_mg(x):
    return x.get("Concepto") == "SPOT 30%"


def calc_margen(monto, t1, t2, pct):
    """Margen de comerciales = monto × |tasa 2 − tasa 1| × %."""
    return round(num(monto) * abs(num(t2) - num(t1)) * num(pct) / 100.0, 2)


def enlazar_mg(sr, mg_df):
    """Las filas SPOT 30% del Sector_real.txt recuperan tasa 1, tasa 2 y % desde Margen_comerciales.txt (se emparejan por hora y siglas)."""
    det = {}
    if mg_df is not None and not mg_df.empty:
        for _, r in mg_df.iterrows():
            det[(hora_txt(r.get("Hora")), str(r.get("Siglas", "")).upper())] = r
    for x in sr:
        if not es_mg(x):
            continue
        d = det.get((x["Hora"], str(x.get("Siglas", "")).upper()))
        if d is not None:
            x["Tasa 1"], x["Tasa 2"], x["Pct"] = num(d.get("Tasa 1")), num(d.get("Tasa 2")), num(d.get("Pct"))
        else:
            x.setdefault("Tasa 1", 0.0)
            x.setdefault("Tasa 2", num(x.get("Tasa")))
            x.setdefault("Pct", 0.0)
    return sr


def cargar_dia(d):
    """Carga (o crea) la carpeta del día y lee lo ya guardado: así un reinicio no pierde nada."""
    with E["lock"]:
        E["dia"], E["carpeta"] = d, carpeta_de(d)
        r = rutas()
        sr = leer_tsv(r["sr"])
        if not sr.empty and "Siglas" in sr.columns:
            sr = sr[sr["Siglas"].astype(str) != "Inv. Final"]
        E["sr"] = enlazar_mg(_normalizar_sr(sr, COL_SR), leer_tsv(r["mg"]))
        E["der"] = _normalizar_sr(leer_tsv(r["der"]), COL_DER)
        ib = leer_tsv(r["ib"])
        E["ib"] = [{"Hora": hora_txt(x["Hora"]), "Punta": x["Punta"], "Cantidad": num(x["Cantidad"]),
                    "Tasa": num(x["Tasa"]), "Concepto": str(x["Concepto"])} for x in
                   _normalizar_sr(ib, COL_IB)] if not ib.empty else []
        E["ib_archivo"] = os.path.isfile(r["ib"]) and not ib.empty
        E["ib_ok"], E["orion_df"], E["orion_firma"], E["sr_orion"] = False, None, None, []
        E["cx_ok"], E["cx_sel"] = {}, None
        info = leer_tsv(r["info"])
        E["inv"] = None
        try:
            if not info.empty and abs(num(info.loc[0, "Inv. Final"])) > 0.5:
                inv = num(info.loc[0, "Inv. Final"])
                E["inv"] = {"Punta": "C" if inv >= 0 else "V", "Cantidad": inv, "Tasa": num(info.loc[0, "Tasa Inv."])}
        except Exception:
            pass
        snap, t_snap = leer_snapshot(d)
        if snap:
            t_txt = max([os.path.getmtime(r[k]) for k in ("sr", "der") if os.path.isfile(r[k])] or [0.0])
            if t_snap > t_txt + 2:                    # la copia local es más nueva que los TXT: se cayó antes de guardarlos
                E["sr"] = [dict(x, _id=x.get("_id") or uuid.uuid4().hex[:10]) for x in snap.get("sr", [])]
                E["der"] = [dict(x, _id=x.get("_id") or uuid.uuid4().hex[:10]) for x in snap.get("der", [])]
                E["inv"] = snap.get("inv") or E["inv"]
                log(f"Recuperado desde la copia local ({len(E['sr'])} SR, {len(E['der'])} DER)")
            E["fix_txt"] = snap.get("fix_txt")
            E["cx_ok"] = dict(snap.get("cx_ok") or {})
            E["swap_on"] = snap.get("swap_on", True)
            E["proy"] = [dict(x) for x in (snap.get("proy") or []) if isinstance(x, dict)][:PROY_MAX]
            E["man_c"], E["man_v"] = num(snap.get("man_c")), num(snap.get("man_v"))
        else:
            E["fix_txt"], E["swap_on"], E["man_c"], E["man_v"] = None, True, 0.0, 0.0
        E["cargado"] = True
        aplicar_fix_a_filas()
        bump("ib", "ops", "calc", "ui", "corex", "cfg", "proy")


def _df(rows, cols):
    out = pd.DataFrame(rows, columns=cols) if rows else pd.DataFrame(columns=cols)
    return out[cols]


def guardar_txt(forzar=False):
    """Escribe los TXT (solo los que cambiaron). Devuelve True si escribió algo."""
    with E["lock"]:
        if not E["cargado"]:
            return False
        r = rutas()
        ib, sr, der = list(E["ib"]), list(E["sr"]), list(E["der"])
        sr_t = _df([{k: (hora_txt(x[k]) if k == "Hora" else x.get(k, "")) for k in COL_SR} for x in sr], COL_SR)
        der_t = _df([{k: x.get(k, "") for k in COL_DER} for x in der], COL_DER)
        mg_rows = [{"Hora": hora_txt(x["Hora"]), "Siglas": x.get("Siglas", ""), "Cliente": x.get("Cliente", ""), "Cantidad": x.get("Cantidad", 0),
                    "Tasa 1": x.get("Tasa 1", 0), "Tasa 2": x.get("Tasa 2", 0), "Pct": x.get("Pct", 0), "Margen": x.get("Comisión", 0)}
                   for x in sr if es_mg(x)]
        mg_t = _df(mg_rows, COL_MG)
        ib_t = _df(ib, COL_IB)
        k = calcular()
        inv = E["inv"]
        info = pd.DataFrame([{"Posición": k["pos"], "Utilidad pantalla": k["pantalla"], "Utilidad comisión": k["con_com"],
                              "Inv. Final": (inv["Cantidad"] if inv else ""), "Tasa Inv.": (inv["Tasa"] if inv else "")}],
                            columns=COL_INFO)
        escribe_ib = E["ib_ok"] or E["ib_archivo"]
    cambio = False
    with _guardar_lock:
        try:
            cambio |= escribir_txt(r["sr"], sr_t)
            cambio |= escribir_txt(r["der"], der_t)
            if mg_rows or os.path.isfile(r["mg"]):
                cambio |= escribir_txt(r["mg"], mg_t)
            if escribe_ib:
                cambio |= escribir_txt(r["ib"], ib_t)
                cambio |= escribir_txt(r["res"], pd.concat([ib_t, sr_t, der_t], ignore_index=True))
                cambio |= escribir_txt(r["info"], info)
            E["txt_err"] = ""
        except Exception as e:
            E["txt_err"] = f"{type(e).__name__}: {str(e)[:80]}"
            log_exc("guardar_txt")
    if cambio:
        E["txt_ts"] = datetime.now()
    bump("ui")
    return cambio


# ════════════════════════════ MOTOR EN SEGUNDO PLANO ════════════════════════════
def ciclo_orion():
    if date.today() != E["dia"]:
        cargar_dia(date.today())
    if not orion_listo():
        return
    try:
        cargar_catalogos()
    except Exception as e:
        _marcar_error(e)
        log_exc("catalogos")
    try:
        cond = """FROM TODOS.ORDENES_DIV
                  WHERE ((FECHA >= :fecha AND FECHA < :fecha + 1)
                         OR (SECTOR = 'IB' AND ESOPERACIONFIX = 'S' AND CUMPLIMIENTO >= :fecha AND CUMPLIMIENTO < :fecha + 1))
                    AND (ANULADA = 'N' OR (SECTOR = 'IB' AND ESOPERACIONFIX = 'S'))
                    AND (CORREDOR = :trader OR CORR_MESA_DIV = :trader)
                  ORDER BY FECHA DESC"""
        try:                                                   # solo las columnas necesarias: menos datos por la red
            df = orion_consultar("SELECT FECHA, HORA, HORA_SETFX, SECTOR, CORREDOR, CORR_MESA_DIV, CV, CANTIDAD, PRECIO, "
                                 "PRECIO_POOL, CLIENTE, COMPENSA, CUMPLIMIENTO, ESOPERACIONFIX, IDENTIFICADOR_2, ANULADA " + cond, fecha=E["dia"], trader=TRADER)
        except Exception as e0:
            if "ORA-00904" not in str(e0):
                raise
            df = orion_consultar("SELECT * " + cond, fecha=E["dia"], trader=TRADER)
        E["orion_ts"], E["orion_err"] = datetime.now(), ""
    except Exception as e:
        E["orion_err"] = f"{type(e).__name__}"
        _marcar_error(e)
        log_exc("orion")
        return
    firma = hashlib.md5(df.to_csv().encode("utf-8", "ignore")).hexdigest()
    with E["lock"]:
        if firma != E["orion_firma"]:
            E["orion_firma"], E["orion_df"], E["ib_ok"] = firma, df, True
            recalcular_ib()


def recalcular_ib():
    with E["lock"]:
        E["ib"] = calcular_ib(E["orion_df"], E["swap_on"], E["fix_txt"])
        E["sr_orion"] = calcular_sr_orion(E["orion_df"])
        if aplicar_fix_a_filas():
            bump("ops")
        bump("ib", "calc")
    pedir_guardado()                                # cae algo nuevo de IB (o cambió un ajuste): se guarda en los TXT enseguida


def motor():
    while True:
        try:
            ciclo_orion()
        except Exception:
            log_exc("motor")
        time.sleep(INTERVALO_ORION)


# El navegador nunca espera a un disco de red: los cambios se anotan y este hilo los guarda enseguida
# (primero una copia local rápida, luego los TXT).
_sucio = threading.Event()


def pedir_guardado():
    _sucio.set()


def escritor():
    while True:
        _sucio.wait(5)                 # también se guarda cada 5 s por si cambió algo en Orion
        time.sleep(0.15)               # junta varios cambios seguidos en una sola escritura
        _sucio.clear()
        try:
            guardar_snapshot()
            guardar_txt()
        except Exception:
            log_exc("escritor")


_snap_firma = {"x": None}


def ruta_snapshot(d=None):
    d = d or E["dia"]
    return os.path.join(AQUI, "estado", f"{TRADER}_{d:%Y-%m-%d}.json")


def guardar_snapshot():
    """Copia local (carpeta 'estado' junto al programa) de lo que se registra a mano: si se va la luz o se cae la red,
    al reiniciar se recupera de aquí aunque los TXT no alcanzaran a guardarse."""
    with E["lock"]:
        if not E["cargado"]:
            return
        datos = {"dia": E["dia"].isoformat(), "sr": E["sr"], "der": E["der"], "inv": E["inv"], "fix_txt": E["fix_txt"],
                 "swap_on": E["swap_on"], "man_c": E["man_c"], "man_v": E["man_v"], "cx_ok": E["cx_ok"], "proy": E["proy"]}
        texto = json.dumps(datos, ensure_ascii=False, default=str)
        ruta = ruta_snapshot()
    if _snap_firma["x"] == (ruta, texto):
        return
    try:
        with _snap_lock:                                   # dos hilos escribiendo el mismo .tmp a la vez daban «Permission denied»
            os.makedirs(os.path.dirname(ruta), exist_ok=True)
            tmp = ruta + ".tmp"
            for intento in range(5):
                try:
                    with open(tmp, "w", encoding="utf-8") as fh:
                        fh.write(texto)
                    os.replace(tmp, ruta)
                    break
                except PermissionError:
                    if intento == 4:
                        raise
                    time.sleep(0.1)
            _snap_firma["x"] = (ruta, texto)
    except Exception:
        log_exc("snapshot")


def leer_snapshot(d):
    try:
        ruta = ruta_snapshot(d)
        if os.path.isfile(ruta):
            with open(ruta, "r", encoding="utf-8") as fh:
                return json.load(fh), os.path.getmtime(ruta)
    except Exception:
        log_exc("leer_snapshot")
    return None, 0.0


def limpiar_snapshots(dias=90):
    try:
        carp = os.path.join(AQUI, "estado")
        for n in os.listdir(carp):
            ruta = os.path.join(carp, n)
            if n.startswith(TRADER + "_") and time.time() - os.path.getmtime(ruta) > dias * 86400:
                os.remove(ruta)
    except Exception:
        pass


# ════════════════════════════ COREX (Selenium en su propio hilo) ════════════════════════════
MONTO_MIN_REGISTRO = 1000.0              # USD: una operación de Corex menor a esto se registra como 1.000
COREX_REFRESCO = 20                      # «Refresh Page» del Monitor solo de respaldo: si en tantos segundos no cambió nada (la tabla a veces deja de actualizarse sola)
COREX_PAUSA = 0.5                        # s entre lecturas de la tabla de Corex (solo se procesa si cambió)
COREX_INTENTOS = 4                       # veces que reintenta el ingreso antes de rendirse
_RUTA_CRED_COREX = os.path.join(os.environ.get("LOCALAPPDATA") or os.path.expanduser("~"), "MIVISIONJY" + ("" if TRADER == "JAY" else "_" + TRADER), "corex.cred")


def _dpapi(datos: bytes, cifrar: bool) -> bytes:
    """Cifra/descifra con la protección de Windows (DPAPI): solo este usuario de Windows, en este PC, puede leerlo."""
    import ctypes
    from ctypes import wintypes

    class BLOB(ctypes.Structure):
        _fields_ = [("cbData", wintypes.DWORD), ("pbData", ctypes.POINTER(ctypes.c_char))]
    buf = ctypes.create_string_buffer(datos, len(datos))
    ent, sal = BLOB(len(datos), ctypes.cast(buf, ctypes.POINTER(ctypes.c_char))), BLOB()
    f = ctypes.windll.crypt32.CryptProtectData if cifrar else ctypes.windll.crypt32.CryptUnprotectData
    if not f(ctypes.byref(ent), None, None, None, None, 0, ctypes.byref(sal)):
        raise OSError("DPAPI")
    try:
        return ctypes.string_at(sal.pbData, sal.cbData)
    finally:
        ctypes.windll.kernel32.LocalFree(sal.pbData)


def guardar_cred_corex(usuario, clave):
    """Guarda usuario y clave de Corex en la carpeta LOCAL del usuario (clave cifrada con Windows). Nunca en la unidad de red."""
    try:
        crudo = clave.encode("utf-8")
        try:
            tipo, dato = "dpapi", _dpapi(crudo, True)
        except Exception:
            tipo, dato = "b64", crudo                    # fuera de Windows (pruebas): solo ofuscado
        os.makedirs(os.path.dirname(_RUTA_CRED_COREX), exist_ok=True)
        with open(_RUTA_CRED_COREX, "w", encoding="utf-8") as fh:
            json.dump({"u": usuario, "t": tipo, "p": base64.b64encode(dato).decode()}, fh)
    except Exception:
        log_exc("guardar credenciales corex")


def cargar_cred_corex():
    try:
        with open(_RUTA_CRED_COREX, "r", encoding="utf-8") as fh:
            d = json.load(fh)
        dato = base64.b64decode(d["p"])
        if d.get("t") == "dpapi":
            dato = _dpapi(dato, False)
        return d["u"], dato.decode("utf-8")
    except Exception:
        return None, None


def _num_corex(x):
    """Número como lo escribe Corex ('47.000,00', '3.183,1100', '(0,30)', '47,000.00'). None si no hay."""
    if x is None:
        return None
    if isinstance(x, (int, float)):
        return None if x != x else float(x)
    t = str(x).strip()
    if not t or t.lower() == "nan":
        return None
    neg = t.startswith("(") and t.endswith(")")
    v = num_in(t.strip("()"), miles=True)
    return None if v is None else (-v if neg else v)


def _escribir_campo(driver, el, texto):
    """Escribe en una casilla y comprueba que quedó; si la página la deja vacía, la llena por JavaScript."""
    for modo in ("teclas", "js"):
        try:
            if modo == "teclas":
                el.click()
                el.clear()
                el.send_keys(texto)
            else:
                driver.execute_script(
                    "var e=arguments[0],v=arguments[1];"
                    "var s=Object.getOwnPropertyDescriptor(window.HTMLInputElement.prototype,'value').set;s.call(e,v);"
                    "e.dispatchEvent(new Event('input',{bubbles:true}));e.dispatchEvent(new Event('change',{bubbles:true}));", el, texto)
            if (el.get_attribute("value") or "") == texto:
                return
        except Exception:
            pass
        time.sleep(0.4)
    raise RuntimeError("no se pudo escribir en la casilla")


def _abrir_chrome_corex():
    from selenium import webdriver
    op = webdriver.ChromeOptions()
    if not os.environ.get("COREX_VISIBLE"):              # por defecto Chrome corre OCULTO (COREX_VISIBLE=1 para verlo)
        op.add_argument("--headless=new")
        op.add_argument("--window-size=1920,1080")
        op.add_argument("--disable-gpu")
    op.add_argument("--log-level=3")
    for a in ("--disable-extensions", "--disable-background-networking", "--disable-dev-shm-usage", "--mute-audio", "--no-first-run"):
        op.add_argument(a)                                # menos procesos y menos memoria
    op.add_experimental_option("prefs", {"profile.managed_default_content_settings.images": 2})      # sin imágenes: el Monitor no las necesita
    op.add_experimental_option("excludeSwitches", ["enable-logging"])
    d = webdriver.Chrome(options=op)
    # tiempos límite: sin ellos una llamada a un Chrome trabado se queda esperando para siempre y el hilo «se congela» (el botón Refresh no puede hacer nada)
    for f, v in ((d.set_page_load_timeout, 40), (d.set_script_timeout, 25)):
        try:
            f(v)
        except Exception:
            pass
    try:
        d.command_executor.set_timeout(40)
    except Exception:
        try:
            d.command_executor._client_config.timeout = 40
        except Exception:
            pass
    return d


def _matar_driver(driver):
    """Cierra Chrome y chromedriver a la fuerza (driver.quit() también se queda colgado cuando Chrome está trabado)."""
    if driver is None:
        return
    pid = None
    try:
        pid = driver.service.process.pid
    except Exception:
        pass
    t = threading.Thread(target=lambda: driver.quit(), daemon=True)
    t.start()
    t.join(8)
    if pid:
        try:
            if os.name == "nt":
                import subprocess
                subprocess.run(["taskkill", "/F", "/T", "/PID", str(pid)], capture_output=True, creationflags=0x08000000, timeout=15)
            else:
                os.kill(pid, 9)
        except Exception:
            pass


def corex_hilo(usuario, clave):
    C = COREX
    gen = C["gen"]                                       # si el vigilante lanza otro hilo, este (generación vieja) se retira solo
    C.update(activo=True, estado="Conectando…")
    bump("corex")
    driver = None
    try:
        from selenium.webdriver.common.by import By
        from selenium.webdriver.support.ui import WebDriverWait, Select
        from selenium.webdriver.support import expected_conditions as EC
    except Exception as e:
        C.update(activo=False, estado=f"No se pudo conectar ({type(e).__name__})")
        log_exc("corex selenium")
        bump("corex")
        return
    conectado = False
    alt = cargar_cred_corex()                            # la guardada en este PC: si la que entrega el Centro de control falla, se prueba esta
    if not (alt[0] and alt[1]) or alt == (usuario, clave):
        alt = None
    u_ok, c_ok = usuario, clave
    for intento in range(1, COREX_INTENTOS + 1):
        if C["gen"] != gen:
            return
        u_ok, c_ok = (usuario, clave) if (intento <= 2 or not alt) else alt
        print(f"COREX: ingresando (intento {intento}/{COREX_INTENTOS}) como {u_ok}…", flush=True)
        C["estado"] = "Conectando…" if intento == 1 else f"Conectando… (intento {intento}/{COREX_INTENTOS})"
        bump("corex")
        try:
            driver = _abrir_chrome_corex()
            if C["gen"] != gen:                          # mientras abría Chrome llegó el relevo: este ya no sirve
                _matar_driver(driver)
                return
            C["driver"] = driver
            driver.get(URL_COREX)
            wait = WebDriverWait(driver, 30)
            _escribir_campo(driver, wait.until(EC.visibility_of_element_located((By.ID, "user"))), u_ok)
            _escribir_campo(driver, wait.until(EC.visibility_of_element_located((By.ID, "password"))), c_ok)
            wait.until(EC.element_to_be_clickable((By.CSS_SELECTOR, '[data-testid="login-button"]'))).click()
            WebDriverWait(driver, 30).until(EC.element_to_be_clickable((By.XPATH, "//p[text()='Monitor']"))).click()
            conectado = True
            break
        except Exception as e:
            print(f"COREX: intento {intento} falló: {type(e).__name__}: {str(e).strip()[:160]}", flush=True)
            log_exc(f"corex login intento {intento}")
            try:
                if driver is not None:
                    driver.quit()
            except Exception:
                pass
            driver = None
            if C["gen"] == gen:
                C["driver"] = None
            time.sleep(2)
    if not conectado:
        if C["gen"] != gen:
            return
        print("COREX: no se pudo ingresar (revisa usuario/clave de Corex y que Chrome abra el portal)", flush=True)
        C.update(activo=False, estado="No se puede conectar")
        bump("corex")
        return
    guardar_cred_corex(u_ok, c_ok)                       # ingresó bien: queda guardada para la próxima vez
    print("COREX: conectado, leyendo el Monitor", flush=True)
    usuario = clave = u_ok = c_ok = alt = None
    C["estado"] = "Conectado"
    C["ts"] = datetime.now()
    C["t_vivo"] = time.time()
    bump("corex")
    ult_refresh = ult_cambio = time.time()
    vacias = fallos = ciclo = 0                          # lecturas vacías / fallidas seguidas (tras un refresh la tabla tarda en volver)
    sync, ult_html, ncol = True, None, None
    ult_firma, ult_full = None, 0.0                      # huella barata de la tabla: solo se baja el HTML completo cuando la huella cambia

    def ajustar():
        periodo = Select(driver.find_element(By.ID, "verified_period"))
        if periodo.first_selected_option.text.strip() != "Today":
            periodo.select_by_visible_text("Today")
        sel = WebDriverWait(driver, 20).until(EC.presence_of_element_located(
            (By.CSS_SELECTOR, 'select[onchange="verifiedBlotterTable.changeVisibleRows(this.value)"]')))
        filas = Select(sel)
        if filas.first_selected_option.text.strip() != "100":
            filas.select_by_visible_text("100")

    while C["activo"] and C["gen"] == gen:
        try:
            if len(driver.window_handles) >= 2:
                if sync:                                 # ventana y marco del Monitor (solo al empezar, tras un refresh o tras un fallo)
                    driver.switch_to.window(driver.window_handles[-1])
                    driver.switch_to.default_content()
                    driver.switch_to.frame(driver.find_element(By.NAME, "body"))
                    ajustar()
                    sync, ciclo = False, 0
                ahora = time.time()
                # «Refresh Page»: cuando lo pides, o de respaldo si en COREX_REFRESCO s no cambió nada
                if C["refrescar"] or (ahora - ult_cambio >= COREX_REFRESCO and ahora - ult_refresh >= COREX_REFRESCO):
                    C["refrescar"], ult_refresh = False, ahora
                    try:
                        driver.find_element(By.CSS_SELECTOR, "input[name='RefreshPage']").click()
                    except Exception:
                        try:                                    # plan B: lo que hace ese botón por dentro
                            driver.execute_script("liveUpdateController.refresh()")
                        except Exception:
                            driver.execute_script("window.location.reload()")
                    sync, ult_html = True, None
                    time.sleep(1.5)
                    continue
                ciclo += 1
                if ciclo % 20 == 0:                      # de vez en cuando se confirma «Today» y 100 filas
                    ajustar()
                firma = driver.execute_script("var t=document.getElementById('verified_data_table'); if(!t) return null; var r=t.rows; "
                                              "return r.length+'|'+t.innerHTML.length+'|'+(r.length>1?r[1].innerText:'')+'|'+(r.length>2?r[r.length-1].innerText:'');")
                if not firma:
                    raise RuntimeError("sin tabla")
                if firma == ult_firma and ult_html is not None and ahora - ult_full < 10:
                    html_tabla = ult_html                # nada cambió: no se baja la tabla completa (antes se bajaba entera cada 0,5 s)
                else:
                    html_tabla = driver.execute_script("var t=document.getElementById('verified_data_table'); return t ? t.outerHTML : null;")
                    if not html_tabla:
                        raise RuntimeError("sin tabla")
                    ult_firma, ult_full = firma, ahora
                if html_tabla != ult_html:               # casi todas las lecturas son idénticas: no se vuelve a procesar
                    # todo como texto: así '47.000,00' no se convierte en 47.0 ni '3.183,11' en 3.18
                    if ncol is None:
                        ncol = pd.read_html(io.StringIO(html_tabla))[0].shape[1]
                    df = pd.read_html(io.StringIO(html_tabla), thousands=None, converters={k: str for k in range(ncol)})[0]
                    df = df[[4, 7, 9, 18, 29, 15, 16, 19, 44, 48, 49]]
                    df.columns = df.iloc[0]
                    df = df.iloc[1:].reset_index(drop=True)
                    df.columns = ["Fecha", "Hora", "Credencial", "Rate", "Lugar", "Moneda", "Cantidad", "Punta", "Cliente", "TasaSin", "Margen"]
                    df = df[df["Cantidad"].astype(str).str.strip().replace("nan", "") != ""]
                    df["Hora"] = pd.to_datetime(df["Hora"]).dt.tz_localize("UTC").dt.tz_convert("America/Bogota").dt.strftime("%H:%M:%S")
                    df["Punta"] = np.where(df["Punta"].astype(str).str.strip() == "Buy", "V", "C")
                    filas_c, repetidas = [], {}
                    for _, r in df.reset_index(drop=True).iterrows():
                        cant = _num_corex(r["Cantidad"]) or 0.0
                        rate, sin = _num_corex(r["Rate"]), _num_corex(r["TasaSin"])
                        # clientes (credencial que empieza por 1): la columna 18 (rate). Los demás: la 48, sin el spread
                        tasa = (rate if str(r["Credencial"]).strip().startswith("1") else sin)
                        tasa = tasa if tasa else (sin or rate or 0.0)
                        base = f"{r['Hora']}|{r['Punta']}|{cant}|{tasa}"
                        repetidas[base] = repetidas.get(base, 0) + 1          # id estable aunque lleguen operaciones nuevas (no depende de la posición)
                        filas_c.append({"id": f"{base}|{repetidas[base]}", "Hora": r["Hora"], "Lugar": r["Lugar"],
                                        "Moneda": r["Moneda"], "Cliente": r["Cliente"], "Punta": r["Punta"],
                                        "Cantidad": cant, "Tasa": tasa, "Margen": _num_corex(r["Margen"])})
                    ult_html = html_tabla
                    if not filas_c and C["filas"] and vacias < 30:
                        vacias += 1                      # tabla vacía de paso (se está recargando): se siguen mostrando las operaciones
                    else:
                        vacias = 0
                        if filas_c != C["filas"]:
                            C["filas"] = filas_c
                            ult_cambio = time.time()
                            bump("corex")
                fallos = 0
                C["ts"] = datetime.now()
                C["t_vivo"] = time.time()
                if C["estado"] != "Conectado":
                    C["estado"] = "Conectado"
                    bump("corex")
            else:
                if C["estado"] != "Abre el Monitor en Corex":
                    C["estado"] = "Abre el Monitor en Corex"
                    bump("corex")
        except Exception:
            fallos += 1                                  # un fallo suelto (recarga en curso) no toca nada: ni datos ni estado
            sync = True                                  # se vuelve a buscar la ventana y el marco del Monitor
            if fallos >= 20 and C["estado"] != "Esperando la tabla del Monitor…":
                log_exc("corex lectura")                 # una sola vez por racha de fallos
                C["estado"] = "Esperando la tabla del Monitor…"
                bump("corex")
        time.sleep(COREX_PAUSA)
    if C["gen"] == gen:                                  # salida normal; si fue por relevo, el vigilante ya cerró este Chrome
        _matar_driver(driver)


COREX_MUDO = 75                          # s sin una sola lectura buena → se considera congelado y se reconecta solo


def _reconectar_corex(motivo):
    """Tira el Chrome de Corex (aunque esté colgado) y lanza un hilo nuevo con la clave guardada."""
    C = COREX
    u, p = (os.environ.get("COREX_USER"), os.environ.get("COREX_PASS")) if (os.environ.get("COREX_USER") and os.environ.get("COREX_PASS")) else cargar_cred_corex()
    if not (u and p):
        C.update(estado="Corex se congeló: ingresa la clave y conecta", activo=False)
        bump("corex")
        return
    C["gen"] += 1
    C["reinicios"] += 1
    viejo = C["driver"]
    C.update(driver=None, estado=f"Reconectando… ({motivo})", activo=True, t_vivo=time.time())
    bump("corex")
    try:
        _log_corex(f"reconexión #{C['reinicios']}: {motivo}")
    except Exception:
        pass
    _matar_driver(viejo)
    threading.Thread(target=corex_hilo, args=(u, p), daemon=True).start()


def _log_corex(txt):
    try:
        with open(os.path.join(AQUI, f"{TRADER.lower()}_log.txt"), "a", encoding="utf-8") as fh:
            fh.write(f"[{datetime.now():%Y-%m-%d %H:%M:%S}] COREX: {txt}\n")
    except Exception:
        pass


def corex_vigilante():
    """Revisa cada 5 s que Corex siga leyéndose. Si lleva COREX_MUDO s sin lecturas buenas (Chrome trabado, sesión vencida, hilo muerto) reconecta solo."""
    C = COREX
    while C["quiere"]:
        time.sleep(5)
        try:
            if not C["quiere"]:
                break
            if C["activo"] and time.time() - C["t_vivo"] > COREX_MUDO:
                _reconectar_corex(f"sin lecturas hace {int(time.time() - C['t_vivo'])} s")
            elif not C["activo"] and time.time() - C["t_vivo"] > 45:        # se rindió tras los intentos de ingreso: vuelve a intentarlo
                _reconectar_corex("reintento tras no poder ingresar")
        except Exception:
            log_exc("corex vigilante")


COREX_FUENTE = (os.environ.get("COREX_FUENTE") or "").rstrip("/")      # si viene del Cerebro: Corex se lee de la copia que lo tiene (un solo Chrome)


def _corex_espejo_hilo():
    """Copia fiel de lo que lee la fuente de Corex: sin Selenium, sin Chrome, sin segunda sesión."""
    import urllib.request
    C = COREX
    C.update(activo=True, estado="Conectando con la fuente de Corex…", t_vivo=time.time())
    bump("corex")
    rev = None
    while C["quiere"]:
        try:
            with urllib.request.urlopen(COREX_FUENTE + "/_corex" + (f"?rev={rev}" if rev is not None else ""), timeout=3) as r:
                d = json.loads(r.read().decode("utf-8"))
            filas = d.get("filas")                       # None = no cambió nada desde la última lectura (la fuente no reenvía la tabla)
            nuevo = d.get("estado") or "Sin conectar"
            if filas is not None:
                if filas != C["filas"]:
                    C["filas"] = filas
                    bump("corex")
                rev = d.get("rev")
            if nuevo != C["estado"]:
                C["estado"] = nuevo
                bump("corex")
            C["ts"] = datetime.now()
            C["t_vivo"] = time.time()
        except Exception:
            rev = None
            if C["estado"] != "Sin conexión con la fuente de Corex":
                C["estado"] = "Sin conexión con la fuente de Corex"
                bump("corex")
        time.sleep(0.7)


def corex_arrancar_espejo():
    COREX["quiere"] = True
    threading.Thread(target=_corex_espejo_hilo, daemon=True).start()


def corex_arrancar(u, p):
    if COREX["activo"]:
        return False
    COREX["quiere"] = True
    COREX["t_vivo"] = time.time()
    threading.Thread(target=corex_hilo, args=(u, p), daemon=True).start()
    if not COREX["sup"]:
        COREX["sup"] = True
        threading.Thread(target=corex_vigilante, daemon=True).start()
    return True


@atexit.register
def _cerrar_corex():
    COREX["quiere"] = False
    COREX["activo"] = False
    try:
        if COREX["driver"] is not None:
            COREX["driver"].quit()
    except Exception:
        pass


# ════════════════════════════ EXPORTAR A EXCEL (sin dejar el archivo agarrado) ════════════════════════════
_excel_lock = threading.Lock()
_snap_lock = threading.Lock()


_estado_excel = {"app": None}


def _archivo_en_uso(ruta):
    """True si otro programa (Excel) tiene el archivo abierto: no se puede abrir para escribir."""
    try:
        with open(ruta, "r+b"):
            return False
    except PermissionError:
        return True
    except OSError:
        return False


DER_FILAS = (588, 668)       # derivados en la plantilla: compras C–L (izquierda) · ventas M–V (derecha)
BOX_MG = (681, 702)          # filas del cuadro «margen de comerciales» de la plantilla


def _exportar_excel(archivo, compras=None, ventas=None, compras_sr=None, ventas_sr=None, margen=None, derivados=None, escritor=None):
    """Pega en la plantilla. Si el libro ya está abierto escribe ahí mismo; si no, abre una instancia oculta sin alertas ni
    macros y la cierra SIEMPRE (también si algo falla) para no quedarse con el archivo."""
    import xlwings as xw
    if not _excel_lock.acquire(timeout=5):
        raise RuntimeError("hay una exportación anterior trabada (revisa si Excel tiene un cuadro de diálogo abierto o un EXCEL.EXE oculto en el Administrador de tareas)")
    try:
        app_xw, wb, propio = None, None, False
        _estado_excel["app"] = None
        log(f"Excel: abriendo {archivo}")
        try:
            en_uso = _archivo_en_uso(archivo)
            log(f"Excel: libro {'EN USO (abierto en algún Excel)' if en_uso else 'libre'}")
            if en_uso:
                # el libro está abierto en un Excel (el tuyo u otro usuario): se escribe ahí mismo si es en este computador
                log("Excel: buscando el libro entre los Excel abiertos")
                for a in xw.apps:
                    for b in a.books:
                        if os.path.normcase(b.fullname) == os.path.normcase(archivo):
                            app_xw, wb = a, b
                if wb is None:
                    raise RuntimeError("el libro está abierto en otro Excel (otro usuario u otro computador): ciérralo y vuelve a exportar")
                log("Excel: libro encontrado abierto")
            else:
                log("Excel: creando instancia oculta")
                app_xw = xw.App(visible=False, add_book=False)
                _estado_excel["app"] = app_xw
                propio = True
                try:
                    app_xw.display_alerts = False
                except Exception:
                    pass
                log("Excel: instancia lista, abriendo el libro")
                wb = app_xw.books.open(archivo, update_links=True)
                log("Excel: libro abierto")
            if getattr(wb.api, "ReadOnly", False):
                raise RuntimeError("El archivo está en solo lectura (otra persona lo tiene abierto)")
            aviso = ""
            if escritor is not None:                       # otra plantilla (p. ej. FOREX): quien llama dice qué escribir
                for intento in range(3):
                    try:
                        aviso = escritor(wb) or ""
                        break
                    except Exception as e:
                        if intento == 2:
                            raise RuntimeError(f"{type(e).__name__}: {str(e)[:200]}") from e
                        time.sleep(1.5)
                wb.save()
                log("Excel: guardado")
                return aviso
            for intento in range(3):                       # Excel rechaza llamadas si estás editando una celda: se reintenta
                paso = "hoja PLANTILLA TRADE"
                try:
                    ws = wb.sheets["PLANTILLA TRADE"]
                    paso = "interbancario (C16/M16)"
                    ws.range("C16:F471").clear_contents()
                    ws.range("M16:P471").clear_contents()
                    ws.range("C16").options(index=False, header=False).value = compras
                    ws.range("M16").options(index=False, header=False).value = ventas
                    paso = "sector real (C477/M477)"
                    ws.range("C477:F586").clear_contents()
                    ws.range("M477:P586").clear_contents()
                    ws.range("C477").options(index=False, header=False).value = compras_sr
                    ws.range("M477").options(index=False, header=False).value = ventas_sr
                    paso = "verificando lo escrito"
                    if len(compras) and ws.range("C16").value is None:
                        raise RuntimeError("C16 quedó vacía después de escribir")
                    if len(compras_sr) and ws.range("C477").value is None:
                        raise RuntimeError("C477 quedó vacía después de escribir")
                    log(f"Excel: escrito IB {len(compras)}c/{len(ventas)}v, SR {len(compras_sr)}c/{len(ventas_sr)}v")
                    break
                except Exception as e:
                    if intento == 2:
                        raise RuntimeError(f"[{paso}] {type(e).__name__}: {str(e)[:200]}") from e
                    time.sleep(1.5)
            if margen is not None:                     # cuadro inferior izquierdo: N comercial · P cliente · S monto · W margen (T queda con su fórmula)
                try:
                    a, z = BOX_MG
                    filas = margen[:z - a + 1]
                    ws.range(f"N{a}:O{z}").clear_contents()
                    ws.range(f"P{a}:R{z}").clear_contents()
                    ws.range(f"S{a}:S{z}").clear_contents()
                    ws.range(f"W{a}:X{z}").clear_contents()
                    for i, (sig, cli, monto, valor) in enumerate(filas):
                        r = a + i
                        ws.range(f"N{r}").value = sig
                        if cli:
                            ws.range(f"P{r}").value = cli
                        ws.range(f"S{r}").value = monto
                        ws.range(f"W{r}").value = valor
                    for r in range(a + len(filas), z + 1):               # filas sin usar: se deja la fórmula de monto de la plantilla
                        ws.range(f"S{r}").formula = f"=IFERROR(VLOOKUP(P{r},$D$708:$J$1048576,7,0),0)"
                except Exception as e:                                   # lo demás ya quedó escrito: se guarda igual y se avisa
                    log_exc("excel cuadro margen")
                    aviso = f"cuadro de margen: {type(e).__name__}: {str(e)[:160]}"
            if derivados is not None:
                try:
                    a, z = DER_FILAS
                    n = z - a + 1

                    def bloque(filas, col):
                        """col = letra de la columna TRM (C o M): TRM·Monto·Spot·Swap | Comisión·T.F. | ID (cliente)·NEMO. Cuenta y Valor son fórmulas y no se tocan."""
                        c0 = ord(col) - 64
                        letra = lambda k: chr(64 + c0 + k)
                        filas = filas[:n]
                        pad = [None] * (n - len(filas))
                        izq = [[h, m, sp, sw] for (h, m, sp, sw, tf, cli, nem) in filas] + [[None] * 4 for _ in pad]
                        med = [[0, tf] for (h, m, sp, sw, tf, cli, nem) in filas] + [[0, 0] for _ in pad]
                        der = [[cli or None, nem or None] for (h, m, sp, sw, tf, cli, nem) in filas] + [[None, None] for _ in pad]
                        ws.range(f"{letra(0)}{a}").value = izq
                        ws.range(f"{letra(4)}{a}").value = med                 # Comisión (queda en 0: la comisión va al cuadro de margen) y T.F.
                        ws.range(f"{letra(8)}{a}").value = der                 # ID (cliente) y NEMO (contrato)
                    bloque(derivados[0], "C")
                    bloque(derivados[1], "M")
                    log(f"Excel: derivados escritos {len(derivados[0])}c/{len(derivados[1])}v")
                    if len(derivados[0]) > n or len(derivados[1]) > n:
                        aviso = (aviso + " · " if aviso else "") + f"derivados: el bloque solo tiene {n} filas por lado"
                except Exception as e:
                    log_exc("excel derivados")
                    aviso = (aviso + " · " if aviso else "") + f"derivados: {type(e).__name__}: {str(e)[:160]}"
            wb.save()
            log("Excel: guardado")
            return aviso
        finally:
            if propio:
                try:
                    if wb is not None:
                        wb.close()
                except Exception:
                    pass
                try:
                    if app_xw is not None:
                        app_xw.quit()
                except Exception:
                    try:
                        app_xw.kill()
                    except Exception:
                        pass
    finally:
        _excel_lock.release()


def exportar_excel(archivo, compras=None, ventas=None, compras_sr=None, ventas_sr=None, margen=None, derivados=None, espera=75, escritor=None, resumen_txt=""):
    """Corre la exportación en un hilo con tiempo máximo: si Excel se cuelga, la pantalla no se queda esperando para siempre.
    Devuelve (aviso, resumen)."""
    res = {}

    def trabajo():
        com = None
        try:
            try:
                import pythoncom                           # cada hilo que habla con Excel necesita su propio COM
                pythoncom.CoInitialize()
                com = pythoncom
            except Exception:
                com = None
            res["aviso"] = _exportar_excel(archivo, compras, ventas, compras_sr, ventas_sr, margen, derivados, escritor)
        except BaseException as e:
            res["error"] = e
            log_exc("exportar_excel")
        finally:
            if com is not None:
                try:
                    com.CoUninitialize()
                except Exception:
                    pass
    hilo = threading.Thread(target=trabajo, daemon=True)
    hilo.start()
    hilo.join(espera)
    if hilo.is_alive():
        app = _estado_excel.get("app")
        if app is not None:                                  # la instancia oculta que abrimos se cierra a la fuerza para no dejar el archivo bloqueado
            try:
                app.kill()
                log("Excel: instancia oculta cerrada a la fuerza")
            except Exception:
                pass
        raise RuntimeError(f"Excel no respondió en {espera} s (mira jay_log.txt: la última línea «Excel: …» dice dónde se quedó)")
    if "error" in res:
        raise res["error"]
    if escritor is not None:
        log(f"Excel: listo ({resumen_txt})")
        return res.get("aviso", ""), resumen_txt
    resumen = f"IB {len(compras)}c/{len(ventas)}v · SR {len(compras_sr)}c/{len(ventas_sr)}v" + (f" · margen {min(len(margen), BOX_MG[1] - BOX_MG[0] + 1)}" if margen else "") + (f" · DER {len(derivados[0])}c/{len(derivados[1])}v" if derivados and (derivados[0] or derivados[1]) else "")
    log(f"Excel: listo ({resumen})")
    return res.get("aviso", ""), resumen


def ruta_excel(d):
    carp = TRADERS[TRADER][1]
    carpeta = os.path.join(RAIZ_EXCEL, carp, str(d.year), f"{d.month:02d}.{MESES_XL[d.month]}")
    base = f"{d:%d%m%Y}"
    sufijo = SUFIJO_XL.get(TRADER, "")
    # el archivo del día es ddmmaaaa.xlsm (solo el de Julio lleva una J al final); por si acaso se acepta también la otra forma
    for nombre in (base + sufijo + ".xlsm", base + ".xlsm", base + "J.xlsm"):
        if os.path.isfile(os.path.join(carpeta, nombre)):
            return os.path.join(carpeta, nombre)
    try:                                              # último recurso: cualquier libro de ese día (ignora los temporales ~$ de Excel)
        for nombre in sorted(os.listdir(carpeta)):
            if nombre.startswith(base) and nombre.lower().endswith((".xlsm", ".xlsx")) and not nombre.startswith("~$"):
                return os.path.join(carpeta, nombre)
    except OSError:
        pass
    return os.path.join(carpeta, base + sufijo + ".xlsm")


def armar_export():
    """Mismos bloques de siempre: IB (sin swaps) · sector real + swaps, separados en compras y ventas."""
    with E["lock"]:
        ib = [x for x in E["ib"]]
        sr = [x for x in E["sr"] if not es_mg(x)]            # el margen de comerciales no es posición
    swap = [x for x in ib if x["Concepto"] == "SWAP"]
    ib = [x for x in ib if x["Concepto"] != "SWAP"]

    def f3(rows, p):
        return pd.DataFrame([[x["Hora"], x["Cantidad"], x["Tasa"]] for x in rows if x["Punta"] == p], columns=["Hora", "Cantidad", "Tasa"])

    def f4(rows, p):
        return pd.DataFrame([[x["Hora"], x["Cantidad"], x["Tasa"], x["Siglas"]] for x in rows if x["Punta"] == p],
                            columns=["Hora", "Cantidad", "Tasa", "Siglas"])
    swap4 = [{"Hora": x["Hora"], "Cantidad": x["Cantidad"], "Tasa": x["Tasa"], "Siglas": "SWAP", "Punta": x["Punta"]} for x in swap]
    def unir(*dfs):
        vivos = [d for d in dfs if not d.empty]
        return pd.concat(vivos, axis=0) if vivos else dfs[0]
    comp_sr = unir(f4(sr, "C"), f4(swap4, "C"))
    vent_sr = unir(f4(sr, "V"), f4(swap4, "V"))
    return f3(ib, "C"), f3(ib, "V"), comp_sr, vent_sr


def filas_derivados():
    """Derivados para el bloque TRM del Excel: (compras, ventas), cada fila = (hora, monto, spot, swap, tasa futura, cliente, contrato)."""
    with E["lock"]:
        der = sorted([dict(x) for x in E["der"]], key=lambda x: x["Hora"])
    def fila(x):
        return (x["Hora"], num(x["Cantidad"]), num(x["Spot"]), num(x["Puntos FWD"]), num(x["Strike"]), str(x.get("Cliente") or ""), str(x.get("Contrato") or ""))
    return [fila(x) for x in der if x["Punta"] == "C"], [fila(x) for x in der if x["Punta"] == "V"]


def filas_margen():
    """Cuadro de margen del Excel: primero los Spot 30% (siglas, cliente, monto, margen), luego los derivados con comisión (siglas, monto, margen)."""
    with E["lock"]:
        sr = [dict(x) for x in E["sr"] if es_mg(x)]
        der = [dict(x) for x in E["der"] if num(x.get("Comisión")) > 0]
    sr.sort(key=lambda x: x["Hora"])
    der.sort(key=lambda x: x["Hora"])
    return ([(x["Siglas"], x.get("Cliente", ""), num(x["Cantidad"]), num(x["Comisión"])) for x in sr]
            + [(x["Siglas"], str(x.get("Cliente") or ""), num(x["Cantidad"]), num(x["Comisión"])) for x in der])


# ════════════════════════════ ACCIONES ════════════════════════════
def siglas_de(corredor, libre):
    libre = str(libre or "").strip().upper()
    if libre:
        return libre
    return str(corredor or "").strip().upper()


def construir_operacion(tipo, punta, monto_miles, tasa, corredor, libre, nemo, puntos, strike, cliente, comision, t1=None, t2=None, pct=None, de_fix=False):
    """Valida el formulario y devuelve (fila, destino) o lanza ValueError con el motivo."""
    if tipo != "SP30" and punta not in ("COMPRA", "VENTA"):
        raise ValueError("Elige Compra o Venta")
    directo = comision is not None and num(comision) > 0
    if tipo == "SP30" and directo and not monto_miles:
        monto_miles = 0                                   # con el margen directo el monto es opcional
    elif not monto_miles or num(monto_miles) <= 0:
        raise ValueError("Falta el monto (en miles de USD)")
    sig = siglas_de(corredor, libre)
    if not sig:
        raise ValueError("Falta el comercial o concepto")
    monto = round(num(monto_miles) * 1000, 2)
    p = "C" if punta == "COMPRA" else "V"
    hora = datetime.now().strftime("%H:%M:%S")
    uid = uuid.uuid4().hex[:10]
    if tipo == "FIX":
        return {"Hora": hora, "Punta": p, "Siglas": sig, "Cantidad": monto, "Tasa": fix_efectivo(), "Comisión": 0.0,
                "Cliente": "", "Concepto": "FIX", "_id": uid}, "sr"
    if tipo == "SP30":
        if not cliente:
            raise ValueError("Falta el cliente")
        pc = 70.0 if pct is None else num(pct)
        if directo:
            margen = round(num(comision), 2)
        else:
            if t1 is None or t2 is None or num(t1) <= 0 or num(t2) <= 0:
                raise ValueError("Escribe tasa 1 y tasa 2 (o el margen directo)")
            if pc <= 0:
                raise ValueError("El porcentaje debe ser mayor que 0")
            margen = calc_margen(monto, t1, t2, pc)
        return {"Hora": hora, "Punta": p, "Siglas": sig, "Cantidad": monto, "Tasa": num(t2), "Comisión": margen,
                "Cliente": cliente, "Concepto": "SPOT 30%", "Tasa 1": num(t1), "Tasa 2": num(t2), "Pct": pc, "_id": uid}, "sr"
    de_fix = bool(de_fix) and tipo == "DE"
    if de_fix:                                            # derivado FIX: el spot es la tasa de valoración (sigue sus cambios)
        tasa = fix_efectivo()
        if num(tasa) <= 0:
            raise ValueError("Todavía no hay tasa de valoración para el FIX")
    if tasa is None or num(tasa) <= 0:
        raise ValueError("Falta la tasa spot")
    if tipo == "SP":
        return {"Hora": hora, "Punta": p, "Siglas": sig, "Cantidad": monto, "Tasa": num(tasa), "Comisión": 0.0,
                "Cliente": "", "Concepto": "SPOT", "_id": uid}, "sr"
    if tipo == "DE":
        if not nemo:
            raise ValueError("Falta el contrato")
        if puntos is None and strike is None:
            raise ValueError("Escribe los puntos swap/fwd o el strike")
        spot = num(tasa)
        if puntos is not None and strike is None:
            strike = spot + num(puntos)
        elif puntos is None:
            puntos = num(strike) - spot
        return {"Hora": hora, "Punta": p, "Contrato": nemo, "Siglas": sig, "Cantidad": monto, "Spot": spot,
                "Puntos FWD": num(puntos), "Strike": num(strike), "Comisión": num(comision), "Cliente": cliente or "",
                "Concepto": "DERIVADO FIX" if de_fix else "DERIVADO", "_id": uid}, "der"
    raise ValueError("Tipo de operación desconocido")


def cerrar_dia():
    k = calcular()
    with E["lock"]:
        pos = k["pos"]
        fix = k["fix"]
        E["inv"] = {"Punta": "C" if pos < 0 else "V", "Cantidad": -pos, "Tasa": fix}
        bump("calc", "ops")
    guardar_snapshot()
    guardar_txt()
    # Inventario inicial del siguiente día hábil (solo si ese día todavía no tiene su propio Sector_real)
    try:
        sig = siguiente_habil(E["dia"])
        ruta_sig = os.path.join(carpeta_de(sig), "Sector_real.txt")
        fila = {"Hora": "07:00:00", "Punta": "C" if pos > 0 else "V", "Siglas": "Inv. Inicial", "Cantidad": abs(pos),
                "Tasa": fix, "Comisión": 0.0, "Cliente": "Inv. Inicial", "Concepto": "SPOT"}
        propio = False
        if os.path.isfile(ruta_sig):
            actual = leer_tsv(ruta_sig)
            propio = actual.empty or (len(actual) == 1 and str(actual.iloc[0].get("Siglas")) == "Inv. Inicial")
        if (not os.path.isfile(ruta_sig)) or propio:
            escribir_txt(ruta_sig, pd.DataFrame([fila], columns=COL_SR))
    except Exception:
        log_exc("inv inicial")
    return k


# ════════════════════════════ APLICACIÓN ════════════════════════════
CSS = """
:root{--vino:#800020;--vino2:#5e0017;--bg:#f2f4f7;--card:#fff;--ink:#1c2430;--sub:#667085;--line:#e3e7ee;
--compra:#0f7b4f;--compra-bg:#e8f6ef;--venta:#b4232a;--venta-bg:#fdecec;--ok:#0f7b4f;--warn:#b45309}
*{box-sizing:border-box}
body{margin:0;background:var(--bg);color:var(--ink);font-family:"Segoe UI",Arial,sans-serif;font-size:14px}
.wrap{max-width:1900px;margin:0 auto;padding:0 18px 40px}
.grafs{display:grid;grid-template-columns:repeat(auto-fit,minmax(420px,1fr));gap:12px;margin-top:12px}
.graf{background:var(--card,#fff);border:1px solid #e3e8f1;border-radius:10px;padding:8px 10px}
.graf h6{margin:0 0 6px;text-align:center;font-weight:700}
.top{background:linear-gradient(90deg,var(--vino2),var(--vino));color:#fff;padding:10px 18px;display:flex;align-items:center;gap:18px;flex-wrap:wrap;position:sticky;top:0;z-index:20;box-shadow:0 2px 8px rgba(0,0,0,.25)}
.top h1{margin:0;font-size:20px;letter-spacing:.5px}
.top .sub{opacity:.8;font-size:12px}
.chips{display:flex;gap:8px;margin-left:auto;flex-wrap:wrap;align-items:center}
.chip{background:rgba(255,255,255,.14);border:1px solid rgba(255,255,255,.25);color:#fff;border-radius:999px;padding:4px 12px;font-size:12px;cursor:default;white-space:nowrap}
button.chip{cursor:pointer}
.dot{display:inline-block;width:9px;height:9px;border-radius:50%;margin-right:6px;background:#9aa4b2}
.dot.on{background:#35d07f}.dot.off{background:#ff6b6b}.dot.mid{background:#f5b942}
.kpis{display:grid;grid-template-columns:repeat(5,1fr) minmax(360px,1.6fr);gap:12px;margin:16px 0}
.kpis .card{min-width:0}
.kpis .card:last-child{overflow-x:auto}
.kpis .dash-spreadsheet-container td,.kpis .dash-spreadsheet-container th{white-space:nowrap}
.kpis.fija{position:sticky;top:var(--toph,58px);z-index:15;background:var(--bg);margin:0 0 10px;padding:10px 0 8px;gap:10px;
  grid-template-columns:repeat(5,minmax(0,1fr)) minmax(440px,2fr);box-shadow:0 6px 8px -6px rgba(16,24,40,.25)}
.kpis.fija .card{padding:8px 12px}
.kpis.fija .kpi .v{font-size:22px}
.kpis.fija .kpi .lst{margin-top:2px;padding-top:2px}
.kpis.fija .dash-spreadsheet-container td,.kpis.fija .dash-spreadsheet-container th{padding:1px 8px!important;font-size:12px!important}
.kpis.fija .card>.mini{display:none}
.card{background:var(--card);border:1px solid var(--line);border-radius:12px;padding:12px 14px;box-shadow:0 1px 2px rgba(16,24,40,.05)}
.kpi{display:flex;flex-direction:column;justify-content:center}.kpi .l{font-size:11px;color:var(--sub);text-transform:uppercase;letter-spacing:.6px}
.kpi .v{font-size:26px;font-weight:700;margin-top:2px;font-variant-numeric:tabular-nums}
.kpi .s{font-size:11px;color:var(--sub);margin-top:2px}
.kpi .lst{margin-top:4px;border-top:1px solid var(--line);padding-top:4px}
.kpi .lst div{display:flex;justify-content:space-between;gap:12px;font-size:12px;color:var(--ink);font-variant-numeric:tabular-nums;line-height:1.5}
.kpi .lst span{color:var(--sub)}
#siglas_libre{text-transform:uppercase}
.dash-filter input{font-size:12px}
.dash-filter--case{display:none !important}
.pos{color:var(--compra)}.neg{color:var(--venta)}
.sec{margin:22px 0 8px;display:flex;align-items:baseline;gap:12px;border-bottom:2px solid var(--vino);padding-bottom:4px}
.sec h2{margin:0;font-size:15px;letter-spacing:1px;color:var(--vino)}
.sec .n{color:var(--sub);font-size:12px}
.proy{background:#fff;border:1px solid var(--line);border-radius:10px;padding:2px 14px;margin:0 0 10px}
.proy>summary{cursor:pointer;font-weight:700;font-size:13px;color:var(--vino);padding:8px 0;letter-spacing:.4px}
.proy .pf{display:flex;gap:10px;align-items:center;flex-wrap:wrap;margin:4px 0 10px}.proy .pf input[type=number]{width:120px;padding:6px 8px}
.proy .pcols{display:flex;gap:18px;align-items:stretch;flex-wrap:wrap;padding-bottom:12px}.proy .pch{display:flex;gap:7px;flex-wrap:wrap;flex:1;align-content:flex-start;min-width:260px}
.pchip{border:1px solid #cfd5df;background:#f7f8fa;border-radius:999px;padding:4px 11px;font-size:12.5px;cursor:pointer;font-weight:600}
.pchip.c{border-color:#9fd3b8;background:#e8f6ee;color:#0f7a4a}.pchip.v{border-color:#eab0b3;background:#fbe9ea;color:#a3202a}
.proy .pres{display:flex;gap:22px;align-items:flex-end}.proy .pres div{display:flex;flex-direction:column;font-size:11px;color:var(--sub);text-transform:uppercase;letter-spacing:.5px}
.proy .pres b{font-size:16px;color:var(--ink);letter-spacing:0;text-transform:none}.proy .pres small{font-size:11.5px;text-transform:none;letter-spacing:0}
.two{display:grid;grid-template-columns:1fr 1fr;gap:14px}
.three{display:grid;grid-template-columns:minmax(420px,1fr) 1.35fr;gap:14px}
.ph{display:flex;justify-content:space-between;align-items:baseline;margin-bottom:6px}
.ph b{font-size:13px;letter-spacing:.5px}
.ph.v b{color:var(--venta)}.ph.c b{color:var(--compra)}
.ph .tot{font-size:12px;color:var(--sub);font-variant-numeric:tabular-nums}
.form{display:grid;grid-template-columns:repeat(4,1fr);gap:8px 10px}
.form label{display:block;font-size:11px;color:var(--sub);text-transform:uppercase;letter-spacing:.5px;margin-bottom:2px}
.form .full{grid-column:1/-1}.form .h2{grid-column:span 2}
.form input[type=number],.form input[type=text]{width:100%;padding:7px 8px;border:1px solid #cfd5df;border-radius:7px;font-size:14px}
.seg{display:inline-flex;border:1px solid #cfd5df;border-radius:8px;overflow:hidden}
.seg label{margin:0;padding:6px 12px;cursor:pointer;font-size:13px;text-transform:none;letter-spacing:0;color:var(--ink);background:#fff;border-right:1px solid #cfd5df;display:inline-block}
.seg label:last-child{border-right:none}
.seg input{display:none}
.btn_graf{display:inline-block;padding:6px 12px;border:1px solid #cfd5df;border-radius:8px;background:#fff;color:var(--ink);font-size:13px;text-decoration:none;cursor:pointer}
.btn_graf:hover{background:#f1f3f8}
.seg label:has(input:checked){background:var(--vino);color:#fff}
.seg.pc label:has(input[value=COMPRA]:checked){background:var(--compra)}
.seg.pc label:has(input[value=VENTA]:checked){background:var(--venta)}
.pbox .seg label:first-child{color:var(--compra);font-weight:600}
.pbox .seg label:last-child{color:var(--venta);font-weight:600}
.pbox.sel-c .seg label:first-child{background:var(--compra);color:#fff}
.pbox.sel-v .seg label:last-child{background:var(--venta);color:#fff}
.pbox.sel-c .seg{border-color:var(--compra)}.pbox.sel-v .seg{border-color:var(--venta)}
.mgc{border-top:3px solid #5b3a9e}
.dash-spreadsheet-menu-item,.show-hide{display:none !important}
.dash-spreadsheet-menu{display:none !important}
.btn{background:var(--vino);color:#fff;border:none;border-radius:8px;padding:9px 16px;font-size:14px;font-weight:600;cursor:pointer}
.btn:hover{background:var(--vino2)}
.btn.sec2{background:#fff;color:var(--vino);border:1px solid var(--vino)}
.btn.sec2:hover{background:#f7e9ec}
.btn.gris{background:#fff;color:#475467;border:1px solid #cfd5df}
.prev{margin:8px 0;padding:8px 10px;background:#f7f8fa;border-radius:8px;font-size:13px;min-height:34px}
.ok{color:var(--ok);font-weight:600}.err{color:var(--venta);font-weight:600}.warn{color:var(--warn);font-weight:600}
.bar{display:flex;gap:10px;flex-wrap:wrap;align-items:center;margin-top:20px}
.mini{font-size:12px;color:var(--sub)}
.modal{position:fixed;inset:0;background:rgba(15,20,30,.55);z-index:100;display:flex;align-items:center;justify-content:center}
.modal .box{background:#fff;border-radius:14px;padding:24px 26px;width:360px;box-shadow:0 20px 50px rgba(0,0,0,.35)}
.modal h3{margin:0 0 14px;color:var(--vino)}
.modal input{width:100%;padding:9px;margin-bottom:8px;border:1px solid #cfd5df;border-radius:7px;font-size:14px}
details summary{cursor:pointer;color:var(--sub);font-size:12px;margin-top:6px}
.dash-spreadsheet-container .dash-spreadsheet-inner td,.dash-spreadsheet-container .dash-spreadsheet-inner th{font-family:"Segoe UI",Arial,sans-serif}
.card.lado{border-top:4px solid var(--compra);background:linear-gradient(180deg,#f3fbf7,#fff 60px)}
.card.lado.v{border-top-color:var(--venta);background:linear-gradient(180deg,#fff6f6,#fff 60px)}
.ph.c b,.ph.v b{font-size:14px;padding:2px 10px;border-radius:999px;color:#fff}
.ph.c b{background:var(--compra)}.ph.v b{background:var(--venta)}
.top .seg{border-color:rgba(255,255,255,.45);background:transparent}
.top .seg label{background:transparent;color:#fff;border-right-color:rgba(255,255,255,.35)}
.top .seg label:has(input:checked){background:#fff;color:var(--vino);font-weight:700}
.bar .SingleDatePicker,.bar .SingleDatePickerInput{width:auto}.bar .DateInput{width:150px}.bar .DateInput_input{font-size:14px;padding:8px 10px}
@media(max-width:1300px){.kpis.fija{position:static}.kpis{grid-template-columns:repeat(3,1fr)}.two,.three{grid-template-columns:1fr}}
"""

app = dash.Dash(__name__, suppress_callback_exceptions=True, title="MIVISIONJY")

# ── quién está mirando esta copia (lo lee el Cerebro en /_quien) ──
_VISTAS = {}


@app.server.before_request
def _anotar_visita():
    try:
        from flask import request as _rq
        if not _rq.path.startswith("/_quien"):
            _VISTAS[_rq.remote_addr] = time.time()
    except Exception:
        pass


@app.server.route("/_corex")
def _corex_fuente():
    """La copia que tiene la sesión de Corex (JAY) entrega aquí sus filas para que las demás copias NO abran otro Chrome."""
    from flask import jsonify
    ts = COREX["ts"]
    return jsonify({"estado": COREX["estado"], "activo": COREX["activo"], "ts": ts.isoformat() if ts else None,
                    "viva": round(time.time() - COREX["t_vivo"]) if COREX["t_vivo"] else None, "filas": COREX["filas"]})


@app.server.route("/_corex_refresh")
def _corex_refrescar():
    from flask import jsonify
    COREX["refrescar"] = True
    if COREX["quiere"] and time.time() - COREX["t_vivo"] > 25:
        threading.Thread(target=_reconectar_corex, args=("pedido desde otra copia",), daemon=True).start()
    return jsonify({"ok": True})


@app.server.route("/_quien")
def _quien():
    from flask import jsonify
    ahora = time.time()
    try:
        ori = bool(orion_listo() and E["orion_ts"] and not E["orion_err"])
    except Exception:
        ori = False
    return jsonify({"trader": TRADER, "vistas": {ip: round(ahora - t) for ip, t in _VISTAS.items()}, "orion": ori, "corex": COREX["estado"]})
app.index_string = ("<!DOCTYPE html><html><head>{%metas%}<title>{%title%}</title>{%favicon%}{%css%}<style>" + CSS +
                    "</style></head><body>{%app_entry%}<footer>{%config%}{%scripts%}{%renderer%}</footer><script>document.addEventListener('click',function(e){var a=e.target.closest&&e.target.closest('#abrir_graf');if(!a)return;e.preventDefault();var w=window.open('','graficas_jy');if(w){if(w.location.href==='about:blank'){w.location.href=a.href;}w.focus();}});setInterval(function(){var t=document.querySelector('.top');if(t){document.documentElement.style.setProperty('--toph',t.offsetHeight+'px');}},400);</script></body></html>")

FMT_N0 = Format().group(True)
FMT_T = Format(precision=2, scheme=Scheme.fixed).group(True)
ESTILO_CELDA = {"fontFamily": "Segoe UI, Arial", "fontSize": "13px", "padding": "5px 8px", "textAlign": "center"}
ESTILO_CAB = {"fontWeight": "700", "backgroundColor": "#f2f4f7", "textAlign": "center", "border": "0",
              "borderBottom": "1px solid #d5dae3"}


VERDE, ROJO = "#0f7b4f", "#b4232a"
TINTE = {"C": "#e9f7ef", "V": "#fdecec"}                 # compras en verde, ventas en rojo
TINTE2 = {"C": "#d7f0e2", "V": "#f9d9da"}                # un poco más fuerte para destacar la última operación


def estilos_lado(lado, extra=None):
    """Sombreado de toda la tabla: encabezado de color, filas con fondo verde (compras) o rojo (ventas)."""
    col = VERDE if lado == "C" else ROJO
    cab = dict(ESTILO_CAB, backgroundColor=col, color="#fff", borderBottom="0")
    celda = dict(ESTILO_CELDA, borderBottom=f"1px solid {'#bfe3cf' if lado == 'C' else '#f1c3c5'}", borderLeft="0", borderRight="0")
    datos = {"backgroundColor": TINTE[lado]}
    # la fila más nueva va más oscura y en negrilla, pero SU COLOR por concepto (FIX amarillo, swap celeste, next day lila) manda: por eso va antes de "extra"
    cond = [{"if": {"row_index": 0}, "fontWeight": "700", "backgroundColor": TINTE2[lado]}] + list(extra or []) + [{"if": {"row_index": 0}, "fontWeight": "700"}]
    return dict(style_header=cab, style_cell=celda, style_data=datos, style_data_conditional=cond)


def _filtros():
    """Fila de filtros dentro de la tabla (escribir ahí filtra; no hay listas desplegables)."""
    return {"filter_action": "native"}


FILTROS = _filtros()


def _dt(**kw):
    """DataTable tolerante: si esta versión de Dash no entiende alguna opción (filtros, columnas ocultas) se reintenta sin ella
    en vez de tumbar toda la página. Lo que se quitó queda anotado en jay_log.txt."""
    quitar = (("filter_action", "filter_options"), ("hidden_columns",), ("style_filter",))
    for paso in range(len(quitar) + 1):
        try:
            tabla = dash_table.DataTable(**kw)
            if kw.get("filter_action") and "filter_options" in getattr(tabla, "_prop_names", []):
                tabla.filter_options = {"case": "insensitive", "placeholder_text": "Filtrar…"}     # solo si esta versión de Dash lo soporta
            return tabla
        except TypeError as e:
            if paso == len(quitar):
                raise
            for k in quitar[paso]:
                kw.pop(k, None)
            log(f"DataTable {kw.get('id')}: se quitó {quitar[paso]} ({e})")


def tabla_ib(idt, lado):
    return _dt(
        id=idt, data=[], page_action="none", sort_action="native",
        hidden_columns=["Concepto"],
        columns=[{"name": "Hora", "id": "Hora"},
                 {"name": "Cantidad", "id": "Cantidad", "type": "numeric", "format": FMT_N0},
                 {"name": "Tasa", "id": "Tasa", "type": "numeric", "format": FMT_T},
                 {"name": "Concepto", "id": "Concepto"}],
        style_table={"maxHeight": "330px", "overflowY": "auto", "borderRadius": "8px"},
        **estilos_lado(lado, [
            {"if": {"filter_query": '{Concepto} contains "FIX"'}, "backgroundColor": "#fff3cf"},
            {"if": {"filter_query": '{Concepto} = "SWAP"'}, "backgroundColor": "#e3ecff"},
            {"if": {"filter_query": '{Concepto} = "NEXT DAY"'}, "backgroundColor": "#efe5ff"}]))


def tabla_sr(idt, lado, editable=True):
    return _dt(
        id=idt, data=[], editable=editable, row_deletable=editable, page_action="none", sort_action="native", filter_action="native",
        hidden_columns=["Comisión", "Cliente", "Concepto"],
        columns=[{"name": "Hora", "id": "Hora", "editable": False}, {"name": "Siglas", "id": "Siglas"},
                 {"name": "Cantidad", "id": "Cantidad", "type": "numeric", "format": FMT_N0, "on_change": {"action": "none"}},
                 {"name": "Tasa", "id": "Tasa", "type": "numeric", "format": FMT_T, "on_change": {"action": "none"}},
                 {"name": "Comisión", "id": "Comisión", "type": "numeric", "format": FMT_N0, "on_change": {"action": "none"}},
                 {"name": "Cliente", "id": "Cliente"}, {"name": "Concepto", "id": "Concepto", "editable": False}],
        style_table={"maxHeight": "300px", "overflowY": "auto", "borderRadius": "8px"},
        **estilos_lado(lado, [
            {"if": {"filter_query": '{Concepto} = "FIX"'}, "backgroundColor": "#fff3cf"},
            {"if": {"filter_query": '{Concepto} = "SPOT 30%"'}, "backgroundColor": "#efe5ff"},
            {"if": {"filter_query": '{Siglas} contains "Inv."'}, "backgroundColor": "#eceff3", "color": "#667085"}]))


def tabla_mg(idt, editable=True):
    return _dt(
        id=idt, data=[], editable=editable, row_deletable=editable, page_action="none", sort_action="native", filter_action="native",
        hidden_columns=["Tasa 1", "Tasa 2", "Pct"],
        columns=[{"name": "Hora", "id": "Hora", "editable": False}, {"name": "Comercial", "id": "Siglas"}, {"name": "Cliente", "id": "Cliente"},
                 {"name": "Monto USD", "id": "Cantidad", "type": "numeric", "format": FMT_N0, "on_change": {"action": "none"}},
                 {"name": "Tasa 1", "id": "Tasa 1", "type": "numeric", "format": FMT_T, "on_change": {"action": "none"}},
                 {"name": "Tasa 2", "id": "Tasa 2", "type": "numeric", "format": FMT_T, "on_change": {"action": "none"}},
                 {"name": "% comercial", "id": "Pct", "type": "numeric", "format": FMT_N0, "on_change": {"action": "none"}},
                 {"name": "Margen COP", "id": "Comisión", "type": "numeric", "format": FMT_N0, "on_change": {"action": "none"}}],
        style_table={"maxHeight": "280px", "overflowY": "auto", "minHeight": "60px", "borderRadius": "8px"},
        style_cell=dict(ESTILO_CELDA, borderLeft="0", borderRight="0"), style_header=dict(ESTILO_CAB, backgroundColor="#5b3a9e", color="#fff"),
        style_data_conditional=[{"if": {"row_index": "odd"}, "backgroundColor": "#f6f1ff"}, {"if": {"row_index": "even"}, "backgroundColor": "#efe5ff"},
                                {"if": {"column_id": "Comisión"}, "fontWeight": "700", "color": "#5b3a9e"}])


def tabla_der(idt, editable=True):
    cols = [{"name": "Hora", "id": "Hora", "editable": False}, {"name": "Punta", "id": "Punta"},
            {"name": "Contrato", "id": "Contrato"}, {"name": "Siglas", "id": "Siglas"},
            {"name": "Cantidad", "id": "Cantidad", "type": "numeric", "format": FMT_N0, "on_change": {"action": "none"}},
            {"name": "Spot", "id": "Spot", "type": "numeric", "format": FMT_T, "on_change": {"action": "none"}},
            {"name": "Puntos FWD", "id": "Puntos FWD", "type": "numeric", "format": FMT_T, "editable": False},
            {"name": "Strike", "id": "Strike", "type": "numeric", "format": FMT_T, "on_change": {"action": "none"}},
            {"name": "Comisión", "id": "Comisión", "type": "numeric", "format": FMT_N0, "on_change": {"action": "none"}},
            {"name": "Cliente", "id": "Cliente"}]
    return _dt(
        id=idt, data=[], editable=editable, row_deletable=editable, page_action="none", sort_action="native", filter_action="native", columns=cols,
        style_table={"maxHeight": "280px", "overflowY": "auto", "minHeight": "60px", "borderRadius": "8px"},
        style_cell=dict(ESTILO_CELDA, borderLeft="0", borderRight="0"), style_header=ESTILO_CAB,
        style_data_conditional=[
            {"if": {"filter_query": '{Punta} = "C"'}, "backgroundColor": TINTE["C"]},
            {"if": {"filter_query": '{Punta} = "V"'}, "backgroundColor": TINTE["V"]},
            {"if": {"filter_query": '{Concepto} = "DERIVADO FIX"', "column_id": "Spot"}, "backgroundColor": "#fff3cf", "fontWeight": "700"},
            {"if": {"filter_query": '{Concepto} = "DERIVADO FIX"', "column_id": "Contrato"}, "backgroundColor": "#fff3cf", "fontWeight": "700"},
            {"if": {"filter_query": '{Punta} = "C"', "column_id": "Punta"}, "backgroundColor": VERDE, "color": "#fff", "fontWeight": "700"},
            {"if": {"filter_query": '{Punta} = "V"', "column_id": "Punta"}, "backgroundColor": ROJO, "color": "#fff", "fontWeight": "700"}])


def campo(rotulo, comp, clase=""):
    return html.Div([html.Label(rotulo), comp], className=clase)


def panel_lado(titulo, lado, tabla, ident_total):
    return html.Div(className=f"card lado {'c' if lado == 'C' else 'v'}", children=[
        html.Div(className=f"ph {'c' if lado == 'C' else 'v'}", children=[html.B(titulo), html.Span(id=ident_total, className="tot")]),
        tabla])


def tabla_resumen(idt):
    return dash_table.DataTable(id=idt, data=[], style_cell=ESTILO_CELDA, style_header=ESTILO_CAB,
        columns=[{"name": "", "id": "CONCEPTO"},
                 {"name": "Compras", "id": "COMPRAS", "type": "numeric", "format": FMT_N0},
                 {"name": "Ventas", "id": "VENTAS", "type": "numeric", "format": FMT_N0},
                 {"name": "Posición", "id": "POSICIÓN", "type": "numeric", "format": FMT_N0}],
        style_data_conditional=[{"if": {"row_index": 3}, "fontWeight": "700", "backgroundColor": "#f7f8fa"},
                                {"if": {"column_id": "COMPRAS"}, "color": VERDE},
                                {"if": {"column_id": "VENTAS"}, "color": ROJO},
                                {"if": {"column_id": "POSICIÓN", "filter_query": "{POSICIÓN} < 0"}, "color": ROJO, "fontWeight": "700"},
                                {"if": {"column_id": "POSICIÓN", "filter_query": "{POSICIÓN} > 0"}, "color": VERDE, "fontWeight": "700"}])


def anterior_habil(d):
    n = d - timedelta(days=1)
    while n.weekday() >= 5 or _festivo(n):
        n -= timedelta(days=1)
    return n


def vista_hoy():
    return html.Div(id="vista_hoy", children=[
        # ─────────── indicadores ───────────
        html.Div(className="kpis fija", children=[
            html.Div(id="kpis", style={"display": "contents"}),
            html.Div(className="card", children=[
                html.Div("Resumen", className="mini", style={"textTransform": "uppercase", "letterSpacing": ".6px"}),
                tabla_resumen("resumen")])]),
        # ─────────── INTERBANCARIO ───────────
        html.Div(className="sec", children=[html.H2("INTERBANCARIO"), 
            html.Div(style={"marginLeft": "auto", "display": "flex", "gap": "14px", "alignItems": "center"}, children=[
                html.Span("Tasa de valoración", className="mini"),
                dcc.Input(id="fix", type="number", debounce=False, placeholder="Automática", style={"width": "165px", "padding": "5px"}),
                dcc.Checklist(id="on", options=[{"label": " Swap: usar tasa de la otra punta", "value": "checked"}], value=["checked"],
                              style={"fontSize": "12px"})])]),
        html.Details(className="proy", children=[
            html.Summary("PROYECCIÓN"),
            html.Div(className="pf", children=[
                dcc.RadioItems(id="proy_punta", value="V", className="seg", options=[{"label": "Compra", "value": "C"}, {"label": "Venta", "value": "V"}]),
                dcc.Input(id="proy_monto", type="number", placeholder="Monto (miles USD)", min=0, step="any", style={"width": "175px", "padding": "6px 8px"}),
                dcc.Input(id="proy_tasa", type="number", placeholder="Tasa", step="any", style={"width": "140px", "padding": "6px 8px"}),
                html.Button("+ Agregar", id="proy_add", n_clicks=0, className="btn"),
                html.Button("Borrar todo", id="proy_clear", n_clicks=0, className="btn gris"),
                html.Span(id="proy_msg", className="n")]),
            html.Div(className="pcols", children=[
                html.Div(className="pch", children=[html.Button(id=f"proy_x{i}", n_clicks=0, className="pchip", style={"display": "none"}, title="Quitar este parcial")
                                                    for i in range(PROY_MAX)] + [html.Span(id="proy_vacio", className="n", children="Sin parciales: agrega uno arriba.")]),
                html.Div(id="proy_res", className="pres")])]),
        html.Div(className="two", children=[
            panel_lado("COMPRAS", "C", tabla_ib("ib_c", "C"), "ib_c_tot"),
            panel_lado("VENTAS", "V", tabla_ib("ib_v", "V"), "ib_v_tot")]),
        html.Details([html.Summary("Ajuste manual de totales interbancarios (solo para el resumen)"),
            html.Div([dcc.Input(id="man_c", type="number", debounce=True, placeholder="Compras USD", style={"marginRight": "8px", "padding": "5px"}),
                      dcc.Input(id="man_v", type="number", debounce=True, placeholder="Ventas USD", style={"padding": "5px"})], style={"marginTop": "6px"})]),
        # ─────────── SECTOR REAL ───────────
        html.Div(className="sec", children=[html.H2("SECTOR REAL")]),
        html.Div(className="three", children=[
            html.Div(className="card", children=[
                html.Div(className="form", children=[
                    html.Div([html.Label("Operación"), dcc.RadioItems(id="tipo", value="SP", className="seg",
                        options=[{"label": "Spot", "value": "SP"}, {"label": "FIX", "value": "FIX"},
                                 {"label": "Spot 30%", "value": "SP30"},
                                 {"label": "Derivado", "value": "DE"}])], className="h2"),
                    html.Div([html.Label("Punta"), html.Div(id="punta_box", className="pbox", children=dcc.RadioItems(id="punta", value=None, className="seg pc",
                        options=[{"label": "Compra", "value": "COMPRA"}, {"label": "Venta", "value": "VENTA"}]))], className="h2"),
                    campo("Monto (miles USD)", dcc.Input(id="monto", type="number", placeholder="ej. 250 = 250,000", min=0, step="any"), "h2"),
                    html.Div(id="bloque_tasa", className="h2", children=[html.Label("Tasa spot"), dcc.Input(id="tasa", type="number", placeholder="tasa de cierre")]),
                    campo("Comercial / concepto", dcc.Dropdown(id="corredor", options=[{"label": e, "value": e} for e in ESPECIALES],
                                                               placeholder="Busca por siglas o nombre", clearable=True), "h2"),
                    campo("…o escribe siglas", dcc.Input(id="siglas_libre", type="text", placeholder="ej. AS2", autoComplete="off"), "h2"),
                    html.Div(id="bloque_cli", style={"display": "none"}, className="full", children=html.Div(className="form", children=[
                        campo("Cliente", dcc.Dropdown(id="cliente_general", options=[], placeholder="Cliente", searchable=True), "h2"),
                        html.Div([html.Label(id="rot_comision", children="Valor comisión"), dcc.Input(id="valor_comision", type="number", placeholder="COP")], className="h2")])),
                    html.Div(id="bloque_mg", style={"display": "none"}, className="full", children=html.Div(className="form", children=[
                        campo("Tasa 1", dcc.Input(id="mg_t1", type="number", placeholder="tasa 1"), ""),
                        campo("Tasa 2", dcc.Input(id="mg_t2", type="number", placeholder="tasa 2"), ""),
                        campo("% para el comercial", dcc.Input(id="mg_pct", type="number", value=70, min=0, max=100), "")])),
                    html.Div(id="bloque_der", style={"display": "none"}, className="full", children=html.Div(className="form", children=[
                        html.Div([html.Label("Spot"), dcc.Checklist(id="de_fix", value=[], className="chk", inputStyle={"marginRight": "7px"},
                                                                      options=[{"label": "FIX · spot = tasa de valoración", "value": "fix"}])], className="h2"),
                        campo("Contrato", dcc.Dropdown(id="nemos", options=[], placeholder="Contrato", searchable=True), "h2"),
                        campo("Puntos swap/fwd", dcc.Input(id="puntosfwd", type="number"), ""),
                        campo("Strike", dcc.Input(id="strike", type="number"), "")]))]),
                html.Div(id="preview", className="prev"),
                html.Div(className="bar", style={"marginTop": "8px"}, children=[
                    html.Button("Registrar", id="reg_btn", n_clicks=0, className="btn"),
                    html.Button("Deshacer última", id="undo_btn", n_clicks=0, className="btn gris"),
                    html.Span(id="msg_reg")])]),
            html.Div(className="card", children=[
                html.Div(className="ph", children=[html.B("COREX · hoy"),
                    html.Button("↻ Refrescar", id="cx_refresh", n_clicks=0, className="btn gris", title="Pulsa «Refresh Page» en Corex ahora (si no, lo hace solo cada 20 s)",
                                style={"padding": "2px 10px", "marginLeft": "10px", "fontSize": "12px"}),
                    html.Span(id="corex_estado", className="tot")]),
                html.Div(id="corex_login_box", style={"display": "flex", "gap": "8px", "marginBottom": "6px"}, children=[
                    dcc.Input(id="cx_user", type="text", placeholder="Usuario Corex", autoComplete="off", value=cargar_cred_corex()[0] or "", style={"padding": "5px"}),
                    dcc.Input(id="cx_pwd", type="password", placeholder="Clave Corex", autoComplete="off", style={"padding": "5px"}),
                    html.Button("👁", id="cx_ojo", n_clicks=0, className="btn gris", title="Ver / ocultar la clave", style={"padding": "4px 10px"}),
                    html.Button("Conectar Corex", id="cx_btn", n_clicks=0, className="btn sec2")]),
                html.Div(style={"display": "flex", "gap": "8px", "alignItems": "center", "margin": "2px 0 6px"}, children=[
                    html.Span("Monto (miles USD)", className="mini"),
                    dcc.Input(id="cx_min", type="number", placeholder="desde", min=0, step="any", debounce=False, style={"width": "90px", "padding": "4px"}),
                    html.Span("a", className="mini"),
                    dcc.Input(id="cx_max", type="number", placeholder="hasta", min=0, step="any", debounce=False, style={"width": "90px", "padding": "4px"})]),
                html.Div("Haz clic en una fila para llevarla al formulario. ✔ = la registraste desde esa fila.", className="mini"),
                _dt(id="corex", data=[], page_action="none", sort_action="native", filter_action="native",
                    columns=[{"name": "", "id": "ya"}, {"name": "Hora", "id": "Hora"}, {"name": "Lugar", "id": "Lugar"},
                             {"name": "Moneda", "id": "Moneda"}, {"name": "Cliente", "id": "Cliente"}, {"name": "Punta", "id": "Punta"},
                             {"name": "Cantidad", "id": "Cantidad", "type": "numeric", "format": FMT_N0},
                             {"name": "Tasa", "id": "Tasa", "type": "numeric", "format": FMT_T},
                             {"name": "Margen", "id": "Margen", "type": "numeric", "format": FMT_T}],
                    style_table={"maxHeight": "250px", "overflowY": "auto", "borderRadius": "8px"},
                    style_cell=dict(ESTILO_CELDA, borderLeft="0", borderRight="0"), style_header=ESTILO_CAB,
                    style_data_conditional=[
                        {"if": {"filter_query": '{Punta} = "C"'}, "backgroundColor": TINTE["C"]},
                        {"if": {"filter_query": '{Punta} = "V"'}, "backgroundColor": TINTE["V"]},
                        {"if": {"filter_query": '{Punta} = "C"', "column_id": "Punta"}, "backgroundColor": VERDE, "color": "#fff", "fontWeight": "700"},
                        {"if": {"filter_query": '{Punta} = "V"', "column_id": "Punta"}, "backgroundColor": ROJO, "color": "#fff", "fontWeight": "700"},
                        {"if": {"filter_query": '{ya} = "✔"'}, "opacity": "0.55"}])])]),
        html.Div(className="two", style={"marginTop": "14px"}, children=[
            panel_lado("COMPRAS · sector real", "C", tabla_sr("sr_c", "C"), "sr_c_tot"),
            panel_lado("VENTAS · sector real", "V", tabla_sr("sr_v", "V"), "sr_v_tot")]),
        # ─────────── DERIVADOS ───────────
        html.Div(className="sec", children=[html.H2("DERIVADOS")]),
        html.Div(className="card", children=[
            html.Div(className="ph", children=[html.B("Operaciones"), html.Span(id="der_tot", className="tot")]),
            tabla_der("der")]),
        # ─────────── MARGEN DE COMERCIALES ───────────
        html.Div(className="sec", children=[html.H2("MARGEN DE COMERCIALES")]),
        html.Div(className="card mgc", children=[
            html.Div(className="ph", children=[html.B("Cierres de comerciales"), html.Span(id="mg_tot", className="tot")]),
            tabla_mg("mg")]),
        # ─────────── acciones ───────────
        html.Div(className="bar", children=[
            html.Button("Guardar TXT ahora", id="guardar_btn", n_clicks=0, className="btn sec2"),
            html.Button("Exportar a Excel", id="export_btn", n_clicks=0, className="btn"),
            html.Button("Cerrar día (inv. final)", id="cerrar_btn", n_clicks=0, className="btn sec2"),
            html.Button("Deshacer cierre", id="undo_cierre_btn", n_clicks=0, className="btn gris"),
            html.Span(id="msg_accion")])])


def vista_historico():
    prev = anterior_habil(date.today())
    return html.Div(id="vista_hist", style={"display": "none"}, children=[
        html.Div(className="sec", children=[html.H2("CONSULTA DE DÍAS ANTERIORES"), html.Span("solo lectura · sale de los TXT guardados", className="n")]),
        html.Div(className="bar", style={"marginTop": "0", "marginBottom": "12px"}, children=[
            html.Button("◀ Día hábil anterior", id="h_prev", n_clicks=0, className="btn gris"),
            dcc.DatePickerSingle(id="h_fecha", date=prev.isoformat(), max_date_allowed=siguiente_habil(date.today()).isoformat(), display_format="DD/MM/YYYY",
                                 first_day_of_week=1, clearable=False),
            html.Button("Día hábil siguiente ▶", id="h_next", n_clicks=0, className="btn gris"),
            html.Button("Recargar", id="h_reload", n_clicks=0, className="btn sec2"),
            html.Span(id="h_msg")]),
        html.Div(className="kpis", children=[
            html.Div(id="h_kpis", style={"display": "contents"}),
            html.Div(className="card", children=[html.Div("Resumen", className="mini", style={"textTransform": "uppercase", "letterSpacing": ".6px"}),
                                                 tabla_resumen("h_resumen")])]),
        html.Div(className="sec", children=[html.H2("INTERBANCARIO")]),
        html.Div(className="two", children=[
            panel_lado("COMPRAS", "C", tabla_ib("h_ib_c", "C"), "h_ib_c_tot"),
            panel_lado("VENTAS", "V", tabla_ib("h_ib_v", "V"), "h_ib_v_tot")]),
        html.Div(className="sec", children=[html.H2("SECTOR REAL")]),
        html.Div(className="two", children=[
            panel_lado("COMPRAS · sector real", "C", tabla_sr("h_sr_c", "C", editable=False), "h_sr_c_tot"),
            panel_lado("VENTAS · sector real", "V", tabla_sr("h_sr_v", "V", editable=False), "h_sr_v_tot")]),
        html.Div(className="sec", children=[html.H2("DERIVADOS")]),
        html.Div(className="card", children=[html.Div(className="ph", children=[html.B("Operaciones"), html.Span(id="h_der_tot", className="tot")]),
                                             tabla_der("h_der", editable=False)]),
        html.Div(className="sec", children=[html.H2("MARGEN DE COMERCIALES")]),
        html.Div(className="card mgc", children=[html.Div(className="ph", children=[html.B("Cierres de comerciales"), html.Span(id="h_mg_tot", className="tot")]),
                                                 tabla_mg("h_mg", editable=False)])])


def layout():
    return html.Div([
        dcc.Interval(id="tick", interval=1000),
        *[dcc.Store(id=f"rv_{k}") for k in ("ib", "ops", "calc", "corex", "ui", "cat", "cfg", "proy")],
        dcc.Store(id="kick"),
        dcc.Store(id="xl_ts"),
        html.Div(id="edit_ok", style={"display": "none"}),
        # ─────────── ventana de ingreso a Orion ───────────
        html.Div(id="login_modal", style={"display": "none"}, className="modal", children=html.Div(className="box", children=[
            html.H3("Todavía no es posible acceder" if MODO_CEREBRO else "Ingresa usuario y clave de Orion"),
            html.P("Falta ingresar (o corregir) el usuario y la contraseña de Orion en CerebroJY. Cuando los pongas allí, este programa se conecta solo.", style={"margin": "0", "lineHeight": "1.5", "display": "block" if MODO_CEREBRO else "none"}),
            dcc.Input(id="login_user", type="text", placeholder="Usuario", autoComplete="username", style={"display": "none"} if MODO_CEREBRO else {}),
            dcc.Input(id="login_pwd", type="password", placeholder="Clave", autoComplete="current-password", n_submit=0, style={"display": "none"} if MODO_CEREBRO else {}),
            html.Div(id="login_msg", className="err", style={"minHeight": "22px", "display": "none"} if MODO_CEREBRO else {"minHeight": "22px"}),
            html.Div(style={"display": "none"} if MODO_CEREBRO else {}, children=[html.Button("Conectar", id="login_btn", n_clicks=0, className="btn"),
                      html.Button("Ahora no", id="login_skip", n_clicks=0, className="btn gris", style={"marginLeft": "8px"})])])),
        # ─────────── barra superior ───────────
        html.Div(className="top", children=[
            html.Div([html.H1(f"Tablero · {TRADERS[TRADER][1]}"), html.Div(id="fecha_txt", className="sub")]),
            dcc.RadioItems(id="mercado", value="usd", className="seg",
                           options=[{"label": "USD/COP", "value": "usd"}] + ([{"label": "FOREX", "value": "fx"}] if forex_jy else [])),
            html.A("GRÁFICAS ↗", id="abrir_graf", href="/graficas", target="_blank", className="btn_graf", title="Se abre en otra pestaña de Chrome; si ya está abierta, te lleva a ella"),
            dcc.RadioItems(id="vista", value="hoy", className="seg",
                           options=[{"label": "Hoy", "value": "hoy"}, {"label": "Días anteriores", "value": "hist"}]),
            html.Div(className="chips", children=[
                html.Div(id="chips", style={"display": "contents"}),
                html.Span(className="chip", children=[html.Span(id="dot_xl", className="dot"), html.Span(id="txt_xl", children="Excel · sin exportar")])])]),
        html.Div(className="wrap", children=[vista_hoy(), vista_historico(), (forex_jy.vista() if forex_jy else html.Div(id="vista_fx"))])])


app.layout = layout



# ─────────── ayudas de presentación ───────────
def texto_mg(rows):
    return f"{len(rows)} cierres · monto {fnum(sum(num(x['Cantidad']) for x in rows))} USD · margen {fnum(sum(num(x.get('Comisión')) for x in rows))} COP"


def resumen_lado(rows, lado):
    f = [r for r in rows if r.get("Punta") == lado]
    tot = sum(num(r["Cantidad"]) for r in f)
    base = sum(num(r["Cantidad"]) * num(r.get("Tasa", r.get("Spot"))) for r in f if num(r.get("Tasa", r.get("Spot"))) > 0)
    con = sum(num(r["Cantidad"]) for r in f if num(r.get("Tasa", r.get("Spot"))) > 0)
    prom = base / con if con else 0
    return f"{len(f)} ops · Σ {fnum(tot)} USD" + (f" · prom {fnum(prom, 2)}" if prom else "")


def kpi(etiqueta, valor, sub="", color=None, d=0):
    clase = "v" + (" pos" if color == "auto" and valor > 0 else (" neg" if color == "auto" and valor < 0 else ""))
    return html.Div(className="card kpi", children=[html.Div(etiqueta, className="l"), html.Div(fnum(valor, d), className=clase),
                                                    html.Div(sub, className="s")])


def armar_kpis(k, cerrado, ib, sr, der, archivo=None, manual=False):
    sub_p = f"archivo: {fnum(archivo.get('pantalla'))}" if archivo and archivo.get("pantalla") is not None else f"valoración {fnum(k['fix'], 2)} ({'manual' if manual else 'último IB'})"
    sub_c = f"archivo: {fnum(archivo.get('con_com'))}" if archivo and archivo.get("con_com") is not None else "después de aplicadas las comisiones"
    return [kpi("Posición neta USD", k["pos"], "cerrada con inv. final" if cerrado else "compras − ventas", "auto"),
            kpi("Utilidad pantalla", k["pantalla"], sub_p, "auto"),
            kpi("Utilidad final", k["con_com"], sub_c, "auto"),
            kpi("Comisiones", k["comisiones"], html.Div(className="lst", children=[
                html.Div([html.Span("Spot 30%"), html.B(fnum(k["com_mg"]))]),
                html.Div([html.Span("Derivados"), html.B(fnum(k["com_de"]))])] +
                ([html.Div([html.Span("Sector real"), html.B(fnum(k["com_sr"]))])] if k["com_sr"] else []))),
            kpi("Operaciones", len(ib) + len(sr) + len(der), f"IB {len(ib)} · SR {len([x for x in sr if x.get('Concepto') != 'SPOT 30%'])} · MARGEN {len([x for x in sr if x.get('Concepto') == 'SPOT 30%'])} · DER {len(der)}")]


def _firma_reg(x):
    """Identifica una operación registrada aunque se reinicie el programa (los id cambian, esto no)."""
    return f"{x.get('Hora')}|{x.get('Punta')}|{num(x.get('Cantidad')):.0f}"


def marcar_registrados(filas, registro, tol_tasa=None, cant_min=0.0):
    """Marca con ✔ las filas (Corex/Orion) que ya tienen una operación igual en el registro (se empareja uno a uno)."""
    libres = [dict(r) for r in registro]
    for f in filas:
        hit = None
        for r in libres:
            if r["Punta"] == f["Punta"] and abs(num(r["Cantidad"]) - (max(math.floor(num(f["Cantidad"]) / 1000.0 + 0.5) * 1000.0, cant_min) if cant_min else num(f["Cantidad"]))) <= 1:
                if tol_tasa is None or abs(num(r.get("Tasa")) - num(f.get("Tasa", f.get("Precio")))) <= tol_tasa:
                    hit = r
                    break
        if hit is not None:
            libres.remove(hit)
            f["ya"] = "✔"
        else:
            f["ya"] = "⚠" if tol_tasa is None and "Comercial" in f else ""
    return filas


def chip(texto, estado, ident=None):
    punto = html.Span(className=f"dot {estado}")
    if ident:
        return html.Button([punto, texto], id=ident, n_clicks=0, className="chip")
    return html.Span([punto, texto], className="chip")


# Un solo callback ligero vigila los cambios (solo escribe en unos Stores invisibles) y cada parte de la pantalla se
# redibuja únicamente cuando cambia SU contador. Así las tablas editables no se recargan mientras escribes en ellas.
CLAVES = ["ib", "ops", "calc", "corex", "ui", "cat", "cfg", "proy"]


@app.callback([Output(f"rv_{k}", "data") for k in CLAVES], Input("tick", "n_intervals"), Input("kick", "data"),
              *[State(f"rv_{k}", "data") for k in CLAVES])
def vigilar(_n, _k, *vistos):
    with E["lock"]:
        rv = dict(E["rev"])
    sal = [rv[k] if rv[k] != v else no_update for k, v in zip(CLAVES, vistos)]
    if all(x is no_update for x in sal):
        raise PreventUpdate
    return sal


def _seguro(nombre, n_salidas):
    """Si algo falla dentro de un callback, queda en jay_log.txt y la pantalla sigue como estaba."""
    def deco(f):
        def g(*a):
            try:
                return f(*a)
            except PreventUpdate:
                raise
            except Exception:
                log_exc(nombre)
                raise PreventUpdate
        g.__name__ = f.__name__
        return g
    return deco


@app.callback(Output("fecha_txt", "children"), Output("chips", "children"), Output("login_modal", "style"), Output("xl_ts", "data"),
              Input("rv_ui", "data"), prevent_initial_call=True)
@_seguro("ui", 3)
def pintar_estado(_):
    ori = (chip(f"Orion · {E['orion_ts']:%H:%M:%S}", "on", "chip_orion") if (orion_listo() and E["orion_ts"] and not E["orion_err"])
           else chip("Orion · " + ("error de consulta" if E["orion_err"] else ("clave inválida" if _cred["invalida"] else "sin conectar")),
                     "mid" if E["orion_err"] else "off", "chip_orion"))
    cx_estado = COREX["estado"]
    cx = chip("Corex · " + cx_estado, "on" if cx_estado == "Conectado" else ("mid" if COREX["activo"] else "off"))
    txt = chip(("TXT · " + (f"guardado {E['txt_ts']:%H:%M:%S}" if E["txt_ts"] else "al día")) if not E["txt_err"] else "TXT · error " + E["txt_err"],
               "on" if not E["txt_err"] else "off")
    fecha = (["Lunes", "Martes", "Miércoles", "Jueves", "Viernes", "Sábado", "Domingo"][E["dia"].weekday()] + E["dia"].strftime(" %d/%m/%Y")) if E["dia"] else ""
    if MODO_CEREBRO:
        mostrar = (not orion_listo() or _cred["invalida"]) and cx_Oracle is not None
    else:
        mostrar = (not orion_listo() and not E["sin_orion"] and cx_Oracle is not None) or E["mostrar_login"]
    xl = {"ts": (E["xl_ts"].timestamp() * 1000 if E["xl_ts"] else None), "hora": (f"{E['xl_ts']:%H:%M}" if E["xl_ts"] else ""), "err": E["xl_err"]}
    return fecha, [ori, cx, txt], ({"display": "flex"} if mostrar else {"display": "none"}), xl


@app.callback(Output("kpis", "children"), Output("resumen", "data"), Output("fix", "placeholder"),
              Input("rv_calc", "data"), prevent_initial_call=True)
@_seguro("calc", 3)
def pintar_calculo(_):
    with E["lock"]:
        ib, sr, der = list(E["ib"]), list(E["sr"]), list(E["der"])
        cerrado = E["inv"] is not None
        manual = bool(E["fix_txt"])
    k = calcular()
    return armar_kpis(k, cerrado, ib, sr, der, manual=manual), k["resumen"], f"Auto {fnum(fix_auto(ib), 2)}"


# ─────────── PROYECCIÓN (parciales hipotéticos: solo dentro de su panel, no tocan lo real) ───────────
@app.callback(Output("proy_msg", "children"), Output("proy_monto", "value"), Output("proy_tasa", "value"),
              Input("proy_add", "n_clicks"), Input("proy_clear", "n_clicks"), *[Input(f"proy_x{i}", "n_clicks") for i in range(PROY_MAX)],
              State("proy_punta", "value"), State("proy_monto", "value"), State("proy_tasa", "value"), prevent_initial_call=True)
def proy_acciones(*args):
    estado = args[-3:]
    punta, monto, tasa = estado
    disparo = callback_context.triggered[0]["prop_id"].split(".")[0] if callback_context.triggered else ""
    valor = callback_context.triggered[0]["value"] if callback_context.triggered else 0
    if not valor:                                          # el chip se acaba de crear: no es un clic
        raise PreventUpdate
    try:
        if disparo == "proy_clear":
            with E["lock"]:
                E["proy"] = []
            bump("proy")
            pedir_guardado()
            return html.Span("Proyección borrada", className="ok"), no_update, no_update
        if disparo.startswith("proy_x"):
            i = int(disparo[6:])
            with E["lock"]:
                if i < len(E["proy"]):
                    E["proy"].pop(i)
            bump("proy")
            pedir_guardado()
            return "", no_update, no_update
        if disparo == "proy_add":
            if punta not in ("C", "V"):
                return html.Span("Elige Compra o Venta", className="err"), no_update, no_update
            if monto is None or num(monto) <= 0:
                return html.Span("Falta el monto", className="err"), no_update, no_update
            if tasa is None or num(tasa) <= 0:
                return html.Span("Falta la tasa", className="err"), no_update, no_update
            with E["lock"]:
                if len(E["proy"]) >= PROY_MAX:
                    return html.Span(f"Máximo {PROY_MAX} parciales: quita alguno o borra todo", className="err"), no_update, no_update
                E["proy"].append({"Punta": punta, "Cantidad": round(num(monto) * 1000, 2), "Tasa": num(tasa)})
            bump("proy")
            pedir_guardado()
            return "", None, None
    except Exception:
        log_exc("proyeccion")
    raise PreventUpdate


def _num_fmt_k(x):
    k = x / 1000.0
    return f"{k:,.0f}k" if abs(k - round(k)) < 1e-9 else f"{k:,.1f}k"


@app.callback([Output(f"proy_x{i}", p) for i in range(PROY_MAX) for p in ("children", "style", "className")] +
              [Output("proy_vacio", "style"), Output("proy_res", "children")],
              Input("rv_proy", "data"), Input("rv_calc", "data"), prevent_initial_call=True)
@_seguro("proy", 38)
def pintar_proyeccion(_a, _b):
    with E["lock"]:
        legs = [dict(x) for x in E["proy"]]
    k = calcular()
    fx = k["fix"]
    sal = []
    for i in range(PROY_MAX):
        if i < len(legs):
            g = legs[i]
            sal += [f"{'C' if g['Punta'] == 'C' else 'V'} {_num_fmt_k(g['Cantidad'])} @ {fnum(g['Tasa'], 2)}  ✕", {}, "pchip " + ("c" if g["Punta"] == "C" else "v")]
        else:
            sal += ["", {"display": "none"}, "pchip"]
    if not legs:
        sal += [{}, []]
        return sal
    delta = sum(num(g["Cantidad"]) * ((num(g["Tasa"]) - fx) if g["Punta"] == "V" else (fx - num(g["Tasa"]))) for g in legs)
    pos_p = k["pos"] + sum(num(g["Cantidad"]) * (1 if g["Punta"] == "C" else -1) for g in legs)
    ut_p, fin_p = k["pantalla"] + delta, k["con_com"] + delta

    def col(v):
        return {"color": VERDE if v > 0 else (ROJO if v < 0 else None)}
    res = [html.Div([html.Span("Posición USD"), html.B(f"{fnum(k['pos'])} → {fnum(pos_p)}", style=col(pos_p))]),
           html.Div([html.Span("Utilidad pantalla"), html.B(fnum(ut_p), style=col(ut_p))]),
           html.Div([html.Span("Utilidad final"), html.B(fnum(fin_p), style=col(fin_p))])]
    sal += [{"display": "none"}, res]
    return sal


@app.callback(Output("ib_v", "data"), Output("ib_c", "data"), Output("ib_v_tot", "children"), Output("ib_c_tot", "children"),
              Input("rv_ib", "data"), prevent_initial_call=True)
@_seguro("ib", 4)
def pintar_ib(_):
    with E["lock"]:
        ibs = sorted(E["ib"], key=lambda x: x["Hora"], reverse=True)
    return ([x for x in ibs if x["Punta"] == "V"], [x for x in ibs if x["Punta"] == "C"],
            resumen_lado(ibs, "V"), resumen_lado(ibs, "C"))


@app.callback(Output("sr_v", "data"), Output("sr_c", "data"), Output("sr_v_tot", "children"), Output("sr_c_tot", "children"),
              Output("der", "data"), Output("der_tot", "children"), Output("mg", "data"), Output("mg_tot", "children"),
              Input("rv_ops", "data"), prevent_initial_call=True)
@_seguro("ops", 8)
def pintar_registro(_):
    with E["lock"]:
        sr, der = [dict(x) for x in E["sr"]], [dict(x) for x in E["der"]]
    mgs = sorted([x for x in sr if es_mg(x)], key=lambda x: x["Hora"], reverse=True)
    sr = [x for x in sr if not es_mg(x)]
    srs = sorted(sr, key=lambda x: x["Hora"], reverse=True)
    ds = sorted(der, key=lambda x: x["Hora"], reverse=True)
    return ([x for x in srs if x["Punta"] == "V"], [x for x in srs if x["Punta"] == "C"], resumen_lado(srs, "V"), resumen_lado(srs, "C"),
            ds, f"{len(ds)} ops · compras {fnum(sum(num(x['Cantidad']) for x in ds if x['Punta'] == 'C'))} · ventas {fnum(sum(num(x['Cantidad']) for x in ds if x['Punta'] == 'V'))}",
            mgs, texto_mg(mgs))


@app.callback(Output("corex", "data"), Output("corex_estado", "children"), Output("corex_login_box", "style"),
              Input("rv_corex", "data"), Input("rv_ops", "data"), Input("cx_min", "value"), Input("cx_max", "value"),
              prevent_initial_call=True)
@_seguro("corex", 3)
def pintar_corex(_a, _b, mn, mx):
    with E["lock"]:
        ids = {x.get("_id") for x in E["sr"]}
        firmas = {}
        for x in E["sr"]:
            k = _firma_reg(x)
            firmas[k] = firmas.get(k, 0) + 1
        enlaces = dict(E["cx_ok"])
    filas = [dict(x) for x in COREX["filas"]]
    for f in filas:                                      # ✔ solo si la registraste tú desde esa fila de Corex (y la registro sigue ahí)
        e = enlaces.get(f["id"])
        ok = bool(e) and (e.get("id") in ids or firmas.get(e.get("firma"), 0) > 0)
        if ok and e.get("id") not in ids:
            firmas[e["firma"]] -= 1
        f["ya"] = "✔" if ok else ""
    total = len(filas)
    lo = num(mn) * 1000 if mn not in (None, "") else None          # los campos están en miles de USD
    hi = num(mx) * 1000 if mx not in (None, "") else None
    if lo is not None or hi is not None:
        filas = [f for f in filas if (lo is None or f["Cantidad"] >= lo - 0.005) and (hi is None or f["Cantidad"] <= hi + 0.005)]
    return (filas, COREX["estado"] + (f" · {COREX['ts']:%H:%M:%S}" if COREX["ts"] else "") + (f" · {len(filas)} de {total}" if len(filas) != total else ""),
            {"display": "none"} if COREX["activo"] else {"display": "flex", "gap": "8px", "marginBottom": "6px"})


@app.callback(Output("corredor", "options"), Output("cliente_general", "options"), Output("nemos", "options"),
              Input("rv_cat", "data"), prevent_initial_call=True)
@_seguro("cat", 3)
def pintar_catalogos(_):
    return ([{"label": e, "value": e} for e in ESPECIALES] + [{"label": ref, "value": cod} for ref, cod in CAT["corredores"]],
            [{"label": c, "value": c} for c in CAT["clientes"]], [{"label": n, "value": n} for n in NEMOS])


@app.callback(Output("fix", "value"), Output("man_c", "value"), Output("man_v", "value"), Output("on", "value"),
              Input("rv_cfg", "data"), prevent_initial_call=True)
@_seguro("cfg", 4)
def pintar_ajustes(_):
    return E["fix_txt"], (E["man_c"] or None), (E["man_v"] or None), (["checked"] if E["swap_on"] else [])


# ─────────── pestañas: hoy / días anteriores ───────────
# «Excel · último guardado»: se actualiza solo cada segundo en el navegador (sin pedirle nada al servidor)
app.clientside_callback("""function(n, d){
    if (!d) { return ['Excel · sin exportar', 'dot']; }
    if (d.err) { return ['Excel · error al exportar', 'dot off']; }
    if (!d.ts) { return ['Excel · sin exportar', 'dot']; }
    var s = Math.max(0, Math.floor((Date.now() - d.ts) / 1000)), t;
    if (s < 45) { t = 'hace unos segundos'; }
    else if (s < 3600) { t = 'hace ' + Math.max(1, Math.round(s / 60)) + ' min'; }
    else { t = 'hace ' + Math.floor(s / 3600) + ' h ' + Math.floor((s % 3600) / 60) + ' min'; }
    return ['Excel · ' + d.hora + ' · ' + t, s < 1800 ? 'dot on' : 'dot mid'];
}""", Output("txt_xl", "children"), Output("dot_xl", "className"), Input("tick", "n_intervals"), Input("xl_ts", "data"))

app.clientside_callback("function(a, b, c){ return Date.now(); }", Output("kick", "data"),
                        Input("msg_reg", "children"), Input("msg_accion", "children"), Input("edit_ok", "children"))


@app.callback(Output("vista_hoy", "style"), Output("vista_hist", "style"), Output("vista_fx", "style"), Output("vista", "style"),
              Input("vista", "value"), Input("mercado", "value"))
def cambiar_vista(v, mercado):
    if mercado == "fx":                                   # pestaña FOREX: oculta las vistas de USD/COP y su selector Hoy/Días anteriores
        return {"display": "none"}, {"display": "none"}, {"display": "block"}, {"display": "none"}
    return (({"display": "block"}, {"display": "none"}) if v != "hist" else ({"display": "none"}, {"display": "block"})) + ({"display": "none"}, {})


# ─────────── GRÁFICAS: página aparte (otra pestaña de Chrome) con velas de 15 min (widgets de investing.com) ───────────
GRAFICAS = [("MXN", 39), ("BRL", 2103), ("DXY", 942611), ("BRENT", 8833), ("EUR", 1), ("GBP", 2), ("CHF", 1560), ("AUD", 2091), ("CAD", 7)]


@app.server.route("/graficas")
def _pagina_graficas():
    """Página independiente: los gráficos son del navegador (no gastan nada en el servidor ni en la pestaña de operación)."""
    from flask import Response
    celdas = "".join(
        f'<div class="g"><h6>{n}</h6><iframe src="https://ssltvc.investing.com/?pair_ID={pid}&height=480&width=650&interval=900&plotStyle=candles&domain_ID=1&lang_ID=1&timezone_ID=8%22"></iframe></div>'
        for n, pid in GRAFICAS)
    html_ = ("<!doctype html><html><head><meta charset='utf-8'><title>Gráficas Mercado JY</title><style>"
             "body{margin:0;background:#f4f6fb;font-family:Arial,sans-serif}"
             ".grid{display:grid;grid-template-columns:repeat(3,1fr);gap:10px;padding:10px}"
             ".g{background:#fff;border:1px solid #e3e8f1;border-radius:10px;padding:6px 8px}"
             ".g h6{margin:0 0 4px;text-align:center;font-size:13px}"
             "iframe{border:none;width:100%;height:calc((100vh - 70px)/3);min-height:300px;background:#fff}"
             "@media(max-width:1100px){.grid{grid-template-columns:repeat(2,1fr)}}"
             f"</style></head><body><div class='grid'>{celdas}</div></body></html>")
    return Response(html_, mimetype="text/html")


@app.callback(Output("h_fecha", "date"), Input("h_prev", "n_clicks"), Input("h_next", "n_clicks"), State("h_fecha", "date"),
              prevent_initial_call=True)
def h_navegar(_a, _b, fecha):
    d = date.fromisoformat(str(fecha)[:10])
    boton = callback_context.triggered[0]["prop_id"].split(".")[0]
    nuevo = anterior_habil(d) if boton == "h_prev" else siguiente_habil(d)
    tope = siguiente_habil(date.today())                # se puede mirar hasta el día hábil siguiente (FIX ya cargadas)
    if nuevo > tope:
        nuevo = tope
    return nuevo.isoformat()


def ib_dia_siguiente(d):
    """Vista previa del día hábil siguiente: las FIX hechas antes con cumplimiento ese día (llegan con la tasa de valoración provisional hasta ~1:14 pm)."""
    sql = """SELECT FECHA, HORA, HORA_SETFX, SECTOR, CORREDOR, CORR_MESA_DIV, CV, CANTIDAD, PRECIO, PRECIO_POOL, CLIENTE, COMPENSA, CUMPLIMIENTO,
                    ESOPERACIONFIX, IDENTIFICADOR_2, ANULADA
             FROM TODOS.ORDENES_DIV
             WHERE SECTOR = 'IB' AND ESOPERACIONFIX = 'S' AND ANULADA = 'N' AND CORREDOR = :trader
               AND CUMPLIMIENTO >= :f AND CUMPLIMIENTO < :f + 1"""
    df = orion_consultar(sql, f=datetime.combine(d, datetime.min.time()), trader=TRADER)
    with E["lock"]:
        fx = fix_efectivo()
    return calcular_ib(df, True, fx, dia=d)


def leer_dia_archivos(d):
    """Lee los TXT de un día (solo lectura). None si ese día no tiene carpeta."""
    c = carpeta_de(d, crear=False)
    if not os.path.isdir(c):
        return None
    r = {k: os.path.join(c, n + ".txt") for k, n in (("ib", "Interbancario"), ("sr", "Sector_real"), ("der", "Derivados"), ("info", "Informacion"), ("mg", "Margen_comerciales"))}
    ib = leer_tsv(r["ib"])
    sr = leer_tsv(r["sr"])
    if not sr.empty and "Siglas" in sr.columns:
        sr = sr[sr["Siglas"].astype(str) != "Inv. Final"]
    out = {"ib": [{"Hora": x["Hora"], "Punta": x["Punta"], "Cantidad": num(x["Cantidad"]), "Tasa": num(x["Tasa"]), "Concepto": str(x["Concepto"])}
                  for x in _normalizar_sr(ib, COL_IB)] if not ib.empty else [],
           "sr": enlazar_mg(_normalizar_sr(sr, COL_SR), leer_tsv(r["mg"])), "der": _normalizar_sr(leer_tsv(r["der"]), COL_DER), "info": {}}
    info = leer_tsv(r["info"])
    if not info.empty:
        f = info.iloc[0]
        out["info"] = {"pos": num(f.get("Posición")), "pantalla": num(f.get("Utilidad pantalla")), "con_com": num(f.get("Utilidad comisión")),
                       "inv": num(f.get("Inv. Final")), "tasa_inv": num(f.get("Tasa Inv."))}
    return out


H_SAL = ["h_msg", "h_kpis", "h_resumen", "h_ib_c", "h_ib_v", "h_ib_c_tot", "h_ib_v_tot", "h_sr_c", "h_sr_v", "h_sr_c_tot", "h_sr_v_tot", "h_der", "h_der_tot", "h_mg", "h_mg_tot"]
H_PROP = {"h_msg": "children", "h_kpis": "children", "h_resumen": "data", "h_ib_c": "data", "h_ib_v": "data", "h_ib_c_tot": "children",
          "h_ib_v_tot": "children", "h_sr_c": "data", "h_sr_v": "data", "h_sr_c_tot": "children", "h_sr_v_tot": "children",
          "h_der": "data", "h_der_tot": "children", "h_mg": "data", "h_mg_tot": "children"}


@app.callback([Output(i, H_PROP[i]) for i in H_SAL], Input("h_fecha", "date"), Input("h_reload", "n_clicks"), Input("vista", "value"))
def historico(fecha, _r, vista):
    if vista != "hist" or not fecha:
        raise PreventUpdate
    vacio = [[], [], [], [], "", "", [], [], "", "", [], "", [], ""]
    try:
        d = date.fromisoformat(str(fecha)[:10])
        proximo = d > date.today()
        datos = leer_dia_archivos(d) if not proximo else None
        if proximo:                                   # día siguiente: lo que Orion ya trae para ese día (FIX con cumplimiento ese día)
            ib_f = ib_dia_siguiente(d)
            datos = {"ib": ib_f, "sr": [], "der": [], "info": {}} if ib_f else None
        nombre = (["lunes", "martes", "miércoles", "jueves", "viernes", "sábado", "domingo"][d.weekday()]) + d.strftime(" %d/%m/%Y")
        if datos is None or not (datos["ib"] or datos["sr"] or datos["der"] or datos["info"]):
            return [html.Span(f"Aún no hay operaciones FIX con cumplimiento el {nombre}" if proximo else f"Sin archivos para el {nombre}", className="warn"), []] + vacio
        ib, sr, der, info = datos["ib"], datos["sr"], datos["der"], datos["info"]
        inv = {"Cantidad": info["inv"], "Tasa": info["tasa_inv"], "Punta": "C" if info["inv"] >= 0 else "V"} if abs(info.get("inv", 0)) > 0.5 else None
        fix = info.get("tasa_inv") or fix_auto(ib)
        k = calcular_datos(ib, sr, der, inv, 0.0, 0.0, fix)
        arch = {"pantalla": info.get("pantalla"), "con_com": info.get("con_com")} if info else None
        ibs = sorted(ib, key=lambda x: x["Hora"], reverse=True)
        srs = sorted(sr, key=lambda x: x["Hora"], reverse=True)
        ds = sorted(der, key=lambda x: x["Hora"], reverse=True)
        if proximo:
            return [html.Span(f"{nombre} · {len(ib)} FIX", className="ok"),
                    armar_kpis(k, False, ib, [], [], None), k["resumen"],
                    [x for x in ibs if x["Punta"] == "C"], [x for x in ibs if x["Punta"] == "V"], resumen_lado(ibs, "C"), resumen_lado(ibs, "V")] + [[], [], "", "", [], "", [], ""]
        return [html.Span(f"{nombre} · {len(ib)} IB · {len([x for x in sr if not es_mg(x)])} SR · {len([x for x in sr if es_mg(x)])} margen · {len(der)} DER", className="ok"),
                armar_kpis(k, inv is not None, ib, sr, der, arch), k["resumen"],
                [x for x in ibs if x["Punta"] == "C"], [x for x in ibs if x["Punta"] == "V"], resumen_lado(ibs, "C"), resumen_lado(ibs, "V"),
                [x for x in srs if x["Punta"] == "C" and not es_mg(x)], [x for x in srs if x["Punta"] == "V" and not es_mg(x)],
                resumen_lado([x for x in srs if not es_mg(x)], "C"), resumen_lado([x for x in srs if not es_mg(x)], "V"),
                ds, f"{len(ds)} ops · compras {fnum(sum(num(x['Cantidad']) for x in ds if x['Punta'] == 'C'))} · ventas {fnum(sum(num(x['Cantidad']) for x in ds if x['Punta'] == 'V'))}",
                [x for x in srs if es_mg(x)], texto_mg([x for x in srs if es_mg(x)])]
    except Exception:
        log_exc("historico")
        return [html.Span("No se pudo leer ese día (ver jay_log.txt)", className="err"), []] + vacio


# ─────────── formulario ───────────
@app.callback(Output("bloque_cli", "style"), Output("bloque_der", "style"), Output("bloque_mg", "style"), Output("bloque_tasa", "style"),
              Output("rot_comision", "children"), Input("tipo", "value"), Input("de_fix", "value"))
def campos(tipo, de_fix):
    ver, ocultar = {"display": "block"}, {"display": "none"}
    con_fix = tipo == "DE" and bool(de_fix)             # derivado FIX: no se escribe el spot, es la valoración
    return (ver if tipo in ("DE", "SP30") else ocultar, ver if tipo == "DE" else ocultar, ver if tipo == "SP30" else ocultar,
            ocultar if (tipo == "SP30" or con_fix) else ver,
            "Margen directo (COP) · opcional" if tipo == "SP30" else "Valor comisión")


@app.callback(Output("punta_box", "className"), Input("punta", "value"))
def color_punta(p):
    return "pbox sel-c" if p == "COMPRA" else ("pbox sel-v" if p == "VENTA" else "pbox")


@app.callback(Output("preview", "children"),
              Input("tipo", "value"), Input("punta", "value"), Input("monto", "value"), Input("tasa", "value"),
              Input("corredor", "value"), Input("siglas_libre", "value"), Input("nemos", "value"), Input("puntosfwd", "value"),
              Input("strike", "value"), Input("cliente_general", "value"), Input("valor_comision", "value"), Input("fix", "value"),
              Input("mg_t1", "value"), Input("mg_t2", "value"), Input("mg_pct", "value"), Input("de_fix", "value"))
def preview(tipo, punta, monto, tasa, corredor, libre, nemo, puntos, strike, cliente, comision, _fix, t1, t2, pct, de_fix):
    nombre = {"SP": "SPOT", "FIX": "FIX", "SP30": "SPOT 30%", "DE": "DERIVADO FIX" if (tipo == "DE" and "fix" in (de_fix or [])) else "DERIVADO"}[tipo]
    try:
        fila, _ = construir_operacion(tipo, punta, monto, tasa, corredor, libre, nemo, puntos, strike, cliente, comision, t1, t2, pct, "fix" in (de_fix or []))
    except ValueError as e:
        faltante = str(e)
        txt = f"{nombre}" + (f" · {'Compra' if punta == 'COMPRA' else 'Venta'}" if punta else "") + (f" · {fnum(num(monto) * 1000)} USD" if monto else "")
        return [html.Span(txt + "   "), html.Span("→ " + faltante, className="warn")]
    if tipo == "SP30":
        det = "margen directo" if (comision and num(comision) > 0) else f"{fnum(fila['Cantidad'])} USD × |{fnum(fila['Tasa 2'], 2)} − {fnum(fila['Tasa 1'], 2)}| × {fnum(fila['Pct'], 1)}%"
        return [html.Span(f"SPOT 30% · {fila['Siglas']} · {det} = ", className="ok"), html.B(f"{fnum(fila['Comisión'])} COP", className="ok")]
    color = "ok" if fila["Punta"] == "C" else "err"
    tasa_txt = fnum(fila.get("Tasa", fila.get("Spot")), 2)
    return [html.Span(f"{nombre} · {'COMPRA' if fila['Punta'] == 'C' else 'VENTA'} · {fnum(fila['Cantidad'])} USD @ {tasa_txt} · {fila['Siglas']}", className=color)]


@app.callback(Output("punta", "value"), Output("monto", "value"), Output("tasa", "value"), Output("tipo", "value"),
              Input("corex", "active_cell"), State("corex", "derived_viewport_data"), prevent_initial_call=True)
def corex_a_formulario(celda, vista):
    if not celda or "row" not in celda or not vista:
        raise PreventUpdate
    try:
        f = vista[celda["row"]]
    except (IndexError, TypeError):
        raise PreventUpdate
    # al registrar: a miles redondos (87.567 -> 88 mil) y nada por debajo de 1 mil; la tabla de Corex no se toca
    miles = max(math.floor(num(f["Cantidad"]) / 1000.0 + 0.5), MONTO_MIN_REGISTRO / 1000.0)
    with E["lock"]:
        E["cx_sel"] = {"id": f.get("id"), "Punta": f["Punta"]}          # al registrar, esta fila de Corex queda con ✔
    return ("COMPRA" if f["Punta"] == "C" else "VENTA"), miles, num(f["Tasa"]), "SP"


@app.callback(Output("msg_reg", "children"), Output("monto", "value", allow_duplicate=True),
              Output("tasa", "value", allow_duplicate=True), Output("corredor", "value"), Output("siglas_libre", "value"),
              Output("puntosfwd", "value"), Output("strike", "value"), Output("valor_comision", "value"),
              Output("mg_t1", "value"), Output("mg_t2", "value"),
              Input("reg_btn", "n_clicks"), Input("undo_btn", "n_clicks"),
              State("tipo", "value"), State("punta", "value"), State("monto", "value"), State("tasa", "value"),
              State("corredor", "value"), State("siglas_libre", "value"), State("nemos", "value"), State("puntosfwd", "value"),
              State("strike", "value"), State("cliente_general", "value"), State("valor_comision", "value"),
              State("mg_t1", "value"), State("mg_t2", "value"), State("mg_pct", "value"), State("de_fix", "value"),
              prevent_initial_call=True)
def registrar(_r, _u, tipo, punta, monto, tasa, corredor, libre, nemo, puntos, strike, cliente, comision, t1, t2, pct, de_fix):
    disparo = callback_context.triggered[0]["prop_id"].split(".")[0] if callback_context.triggered else ""
    NU = no_update
    try:
        if disparo == "undo_btn":
            with E["lock"]:
                uid = E["ultimo_id"]
                n0 = len(E["sr"]) + len(E["der"])
                E["sr"] = [x for x in E["sr"] if x["_id"] != uid]
                E["der"] = [x for x in E["der"] if x["_id"] != uid]
                quito = n0 != len(E["sr"]) + len(E["der"])
                E["ultimo_id"] = None
                if quito:
                    bump("ops", "calc")
            if quito:
                pedir_guardado()
            return html.Span("Se deshizo la última operación" if quito else "No hay nada que deshacer", className="ok" if quito else "warn"), NU, NU, NU, NU, NU, NU, NU, NU, NU
        fila, destino = construir_operacion(tipo, punta, monto, tasa, corredor, libre, nemo, puntos, strike, cliente, comision, t1, t2, pct, "fix" in (de_fix or []))
        with E["lock"]:
            E[destino].append(fila)
            E["ultimo_id"] = fila["_id"]
            sel, E["cx_sel"] = E["cx_sel"], None
            if sel and sel.get("id") and destino == "sr" and sel.get("Punta") == fila["Punta"]:
                E["cx_ok"][sel["id"]] = {"id": fila["_id"], "firma": _firma_reg(fila)}
            bump("ops", "calc", "corex")
        pedir_guardado()
        return (html.Span(f"✔ Registrada {fila['Hora']}", className="ok"), None, None, None, "", None, None, None, None, None)
    except ValueError as e:
        return html.Span(str(e), className="err"), NU, NU, NU, NU, NU, NU, NU, NU, NU
    except Exception:
        log_exc("registrar")
        return html.Span("Error al registrar (ver jay_log.txt)", className="err"), NU, NU, NU, NU, NU, NU, NU, NU, NU


# ─────────── edición de las tablas ───────────
def _numeros_celda(f, cols_num, previo):
    """Convierte lo escrito a mano en números. Si no se entiende, se conserva el valor anterior. True si había texto."""
    hubo_texto = False
    for c in cols_num:
        crudo = f.get(c)
        if isinstance(crudo, str):
            hubo_texto = True
            v = num_in(crudo, miles=c in ("Cantidad", "Comisión"))
            f[c] = v if v is not None else num((previo or {}).get(c))
        else:
            f[c] = num(crudo)
    return hubo_texto


def _fusionar(destino, lado, filas, cols_num, sincronizar):
    """lado: "C", "V" o "MG" (tabla de margen de comerciales)."""
    """Reemplaza en E[destino] las filas de ese lado por lo que muestra la tabla. Devuelve (cambió_algo, hay_que_redibujar)."""
    nuevas, redibujar = [], False
    with E["lock"]:
        previos = {x["_id"]: dict(x) for x in E[destino]}
    for f in filas or []:
        f = dict(f)
        f["Punta"] = f.get("Punta") or (lado if lado in ("C", "V") else "V")
        if _numeros_celda(f, cols_num, previos.get(f.get("_id"))):
            redibujar = True
        f["Siglas"] = str(f.get("Siglas", "")).upper()
        f["Hora"] = hora_txt(f.get("Hora"))
        if "_id" not in f:
            f["_id"] = uuid.uuid4().hex[:10]
        if sincronizar(f, previos.get(f.get("_id"))):
            redibujar = True
        nuevas.append(f)
    with E["lock"]:
        actuales = E[destino]
        def suyo(x):
            return es_mg(x) if lado == "MG" else (x["Punta"] == lado and not es_mg(x))
        mantener = [x for x in actuales if not suyo(x)] if destino == "sr" else []
        previo = sorted([x for x in actuales if (destino != "sr" or suyo(x))], key=lambda x: x["_id"])
        ahora = sorted(nuevas, key=lambda x: x["_id"])
        quitar = lambda L: [{k: v for k, v in x.items()} for x in L]
        if quitar(previo) == quitar(ahora):
            return False, redibujar
        E[destino] = mantener + nuevas
        return True, redibujar


def _sync_mg(f, prev=None):
    """Si cambia monto, tasa 1, tasa 2 o %, el margen se recalcula; si solo se cambia el margen, queda lo escrito."""
    cambio = False
    f["Concepto"] = "SPOT 30%"
    if abs(num(f.get("Tasa 2")) - num(f.get("Tasa"))) > 1e-9:
        f["Tasa"], cambio = num(f.get("Tasa 2")), True
    base = ("Cantidad", "Tasa 1", "Tasa 2", "Pct")
    cambio_base = prev is None or any(abs(num(f.get(c)) - num(prev.get(c))) > 1e-9 for c in base)
    margen_igual = prev is not None and abs(num(f.get("Comisión")) - num(prev.get("Comisión"))) < 1e-9
    if cambio_base and margen_igual and num(f.get("Tasa 1")) > 0 and num(f.get("Tasa 2")) > 0 and num(f.get("Pct")) > 0:
        nuevo = calc_margen(f.get("Cantidad"), f.get("Tasa 1"), f.get("Tasa 2"), f.get("Pct"))
        if abs(nuevo - num(f.get("Comisión"))) > 1e-9:
            f["Comisión"], cambio = nuevo, True
    return cambio


def _sync_sr(f, prev=None):
    cambio = False
    if f.get("Concepto") == "FIX":
        fx = fix_efectivo()
        if abs(num(f.get("Tasa")) - fx) > 1e-9:
            f["Tasa"], cambio = fx, True
    return cambio


def _sync_der(f, prev=None):
    if f.get("Concepto") == "DERIVADO FIX":              # spot = valoración; los puntos mandan (salvo que se haya editado el strike)
        fx = fix_efectivo()
        spot = fx if fx > 0 else num(f.get("Spot"))
        if prev is not None and abs(num(f.get("Strike")) - num(prev.get("Strike"))) > 1e-9 and abs(num(f.get("Puntos FWD")) - num(prev.get("Puntos FWD"))) < 1e-9:
            puntos = round(num(f.get("Strike")) - spot, 6)     # editaron el strike: se recalculan los puntos
            strike = num(f.get("Strike"))
        else:
            puntos = num(f.get("Puntos FWD"))
            strike = round(spot + puntos, 6)
        nuevo = (spot, puntos, strike)
        viejo = (num(f.get("Spot")), num(f.get("Puntos FWD")), num(f.get("Strike")))
        if any(abs(a - b) > 1e-9 for a, b in zip(nuevo, viejo)):
            f["Spot"], f["Puntos FWD"], f["Strike"] = nuevo
            return True
        return False
    puntos = round(num(f.get("Strike")) - num(f.get("Spot")), 6)
    if abs(num(f.get("Puntos FWD")) - puntos) > 1e-9:
        f["Puntos FWD"] = puntos
        return True
    return False


@app.callback(Output("edit_ok", "children"),
              Input("sr_v", "data"), Input("sr_c", "data"), Input("der", "data"), Input("mg", "data"), prevent_initial_call=True)
def editar(sv, sc, de, mg):
    try:
        if callback_context.triggered is None:
            raise PreventUpdate
        cambio, redibujar = False, False
        for prop, destino, lado, datos, cols, sync in (
                ("sr_v", "sr", "V", sv, ("Cantidad", "Tasa", "Comisión"), _sync_sr),
                ("sr_c", "sr", "C", sc, ("Cantidad", "Tasa", "Comisión"), _sync_sr),
                ("mg", "sr", "MG", mg, ("Cantidad", "Tasa 1", "Tasa 2", "Pct", "Comisión"), _sync_mg),
                ("der", "der", None, de, ("Cantidad", "Spot", "Puntos FWD", "Strike", "Comisión"), _sync_der)):
            if not any(t["prop_id"].startswith(prop + ".") for t in callback_context.triggered):
                continue
            if datos is None:
                continue
            if destino == "der":
                with E["lock"]:
                    previo = sorted(E["der"], key=lambda x: x["_id"])
                nuevas, red = [], False
                with E["lock"]:
                    previos = {x["_id"]: dict(x) for x in E["der"]}
                for f in datos:
                    f = dict(f)
                    red |= _numeros_celda(f, cols, previos.get(f.get("_id")))
                    f["Siglas"] = str(f.get("Siglas", "")).upper()
                    f["Hora"] = hora_txt(f.get("Hora"))
                    f["_id"] = f.get("_id") or uuid.uuid4().hex[:10]
                    crudo = str(f.get("Punta", "")).strip().upper()          # Punta se escribe a mano: C o V (también vale Compra/Venta)
                    f["Punta"] = crudo[:1] if crudo[:1] in ("C", "V") else (previos.get(f["_id"]) or {}).get("Punta", "V")
                    red |= (crudo != f["Punta"])
                    red |= (sync(f, previos.get(f.get("_id"))) if destino == "der" else sync(f))
                    nuevas.append(f)
                redibujar = redibujar or red
                if sorted(nuevas, key=lambda x: x["_id"]) != previo:
                    with E["lock"]:
                        E["der"] = nuevas
                    cambio = True
            else:
                c, r = _fusionar(destino, lado, datos, cols, sync)
                cambio, redibujar = cambio or c, redibujar or r
        if not cambio and not redibujar:
            raise PreventUpdate
        if cambio:
            bump("calc", "corex")
            pedir_guardado()
        bump("ops")                                     # se redibuja ya para dejar el dato con su formato (o el valor anterior si no se entendió)
        return str(time.time())
    except PreventUpdate:
        raise
    except Exception:
        log_exc("editar")
        raise PreventUpdate


# ─────────── ajustes ───────────
@app.callback(Output("msg_accion", "children", allow_duplicate=True),
              Input("fix", "value"), Input("on", "value"), Input("man_c", "value"), Input("man_v", "value"),
              prevent_initial_call=True)
def ajustes(fix, on, man_c, man_v):
    nuevo = (float(fix) if fix else None, bool(on and "checked" in on), num(man_c), num(man_v))
    with E["lock"]:
        if nuevo == (E["fix_txt"], E["swap_on"], E["man_c"], E["man_v"]):
            raise PreventUpdate
        E["fix_txt"], E["swap_on"], E["man_c"], E["man_v"] = nuevo
    recalcular_ib()
    pedir_guardado()
    raise PreventUpdate


# ─────────── Orion y Corex: ingreso ───────────
@app.callback(Output("login_msg", "children"), Output("login_pwd", "value"),
              Input("login_btn", "n_clicks"), Input("login_pwd", "n_submit"), Input("login_skip", "n_clicks"),
              State("login_user", "value"), State("login_pwd", "value"), prevent_initial_call=True)
def login(_b, _s, _k, usuario, clave):
    disparo = callback_context.triggered[0]["prop_id"].split(".")[0] if callback_context.triggered else ""
    if disparo == "login_skip":
        E["sin_orion"], E["mostrar_login"] = True, False
        bump("ui")
        return "", ""
    ok, msg = orion_login(usuario, clave)
    if ok:
        E["mostrar_login"], E["sin_orion"] = False, False
        E["orion_firma"] = None                         # fuerza una lectura nueva enseguida
        bump("ui")
        threading.Thread(target=lambda: (ciclo_orion(), pedir_guardado()), daemon=True).start()
        return "", ""
    return msg, ""


@app.callback(Output("login_msg", "children", allow_duplicate=True), Input("chip_orion", "n_clicks"), prevent_initial_call=True)
def abrir_login(n):
    if n:
        E["mostrar_login"] = True
        bump("ui")
    raise PreventUpdate


@app.callback(Output("cx_pwd", "value"), Input("cx_btn", "n_clicks"), State("cx_user", "value"), State("cx_pwd", "value"),
              prevent_initial_call=True)
def conectar_corex(n, u, p):
    if n and u and p:
        corex_arrancar(u, p)
    return no_update


@app.callback(Output("edit_ok", "children", allow_duplicate=True), Input("cx_refresh", "n_clicks"), prevent_initial_call=True)
def refrescar_corex(n):
    if COREX_FUENTE:                                  # copia espejo: el refresh se lo pide a quien tiene la sesión
        def _pedir():
            try:
                import urllib.request
                urllib.request.urlopen(COREX_FUENTE + "/_corex_refresh", timeout=3).read()
            except Exception:
                pass
        threading.Thread(target=_pedir, daemon=True).start()
        raise PreventUpdate
    COREX["refrescar"] = True
    if COREX["quiere"] and time.time() - COREX["t_vivo"] > 25:      # el hilo no está leyendo: el botón fuerza la reconexión completa
        threading.Thread(target=_reconectar_corex, args=("pedido con el botón Refresh",), daemon=True).start()
    raise PreventUpdate


@app.callback(Output("cx_pwd", "type"), Input("cx_ojo", "n_clicks"), prevent_initial_call=True)
def ver_clave_corex(n):
    return "text" if (n or 0) % 2 else "password"


# ─────────── botones inferiores ───────────
@app.callback(Output("msg_accion", "children"), Input("guardar_btn", "n_clicks"), Input("export_btn", "n_clicks"),
              Input("cerrar_btn", "n_clicks"), Input("undo_cierre_btn", "n_clicks"), prevent_initial_call=True)
def acciones(_g, _e, _c, _u):
    disparo = callback_context.triggered[0]["prop_id"].split(".")[0] if callback_context.triggered else ""
    try:
        if disparo == "guardar_btn":
            guardar_snapshot()
            cambio = guardar_txt()
            return html.Span(f"✔ TXT {'guardados' if cambio else 'ya estaban al día'} · {datetime.now():%H:%M:%S}", className="ok")
        if disparo == "cerrar_btn":
            k = cerrar_dia()
            return html.Span(f"✔ Día cerrado: inventario final {fnum(-k['pos'])} USD @ {fnum(k['fix'], 2)}", className="ok")
        if disparo == "undo_cierre_btn":
            with E["lock"]:
                E["inv"] = None
                bump("calc")
            guardar_snapshot()
            guardar_txt()
            return html.Span("Cierre deshecho", className="ok")
        if disparo == "export_btn":
            guardar_snapshot()
            guardar_txt()
            archivo = ruta_excel(E["dia"])
            if not os.path.isfile(archivo):
                return html.Span(f"No existe el archivo de Excel del día: {archivo}", className="err")
            c, v, csr, vsr = armar_export()
            mg = filas_margen()
            log(f"Exportar a Excel → {archivo}")
            aviso, resumen = exportar_excel(archivo, c, v, csr, vsr, mg, filas_derivados())
            E["xl_ts"], E["xl_err"] = datetime.now(), ""
            bump("ui")
            if aviso:
                return html.Span(f"⚠ Excel guardado, pero falló el {aviso}", className="warn")
            extra = f" · {resumen}"
            if mg:
                if len(mg) > BOX_MG[1] - BOX_MG[0] + 1:
                    return html.Span(f"⚠ Excel actualizado, pero el cuadro de margen solo tiene {BOX_MG[1] - BOX_MG[0] + 1} filas: faltaron {len(mg) - (BOX_MG[1] - BOX_MG[0] + 1)}", className="warn")
            return html.Span(f"✔ Excel actualizado · {datetime.now():%H:%M:%S}", className="ok")
    except Exception as e:
        log_exc("acciones " + disparo)
        if disparo == "export_btn":
            E["xl_err"] = f"{type(e).__name__}: {str(e)[:200]}"
            bump("ui")
        return html.Span(f"No se pudo completar: {type(e).__name__}: {str(e)[:400]}", className="err")
    raise PreventUpdate


# ════════════════════════════ ARRANQUE ════════════════════════════
def cargar_nemos():
    global NEMOS
    try:
        df = pd.read_excel(io.BytesIO(leer_bytes(RUTA_CURVAS)), sheet_name="TRM")
        NEMOS = df["Nemo"].dropna().astype(str).tolist() + ["FORWARD"]
    except Exception:
        log_exc("curvas TRM")                               # sin la lista de contratos igual se puede trabajar


def arrancar():
    limpiar_snapshots()
    cargar_dia(date.today())
    cargar_nemos()
    try:                                                    # credenciales compartidas (opcional; si ya vienen del Centro de control no se lee)
        if _cred["user"] and _cred["pwd"]:
            raise StopIteration
        c = pd.read_csv(io.StringIO(leer_bytes(RUTA_CRED_ORION).decode("utf-8-sig", "replace")))
        _cred.update(user=str(c.loc[0, "USUARIO"]), pwd=str(c.loc[0, "CONTRASEÑA"]))
    except Exception:
        pass
    threading.Thread(target=motor, daemon=True).start()
    threading.Thread(target=escritor, daemon=True).start()
    if forex_jy:
        try:
            forex_jy.arrancar()
        except Exception:
            log_exc("forex arrancar")
    if COREX_FUENTE:
        corex_arrancar_espejo()
    elif os.environ.get("COREX_USER") and os.environ.get("COREX_PASS"):
        corex_arrancar(os.environ["COREX_USER"], os.environ["COREX_PASS"])
    else:
        gu, gp = cargar_cred_corex()                        # la que se guardó la última vez que ingresó bien
        if gu and gp:
            corex_arrancar(gu, gp)


# ─────────── pestaña FOREX (otras monedas): módulo forex_jy.py, misma carpeta ───────────
try:
    import forex_jy
    forex_jy.instalar(sys.modules[__name__])
except Exception:
    log_exc("forex_jy (la pestaña FOREX no se cargó; USD/COP sigue normal)")
    forex_jy = None


def servir(host="0.0.0.0", port=PUERTO):
    ejecutar = app.run if hasattr(app, "run") else app.run_server
    ejecutar(host=host, port=port, debug=False, use_reloader=False)


if __name__ == "__main__":
    try:
        print("MIVISIONJY: cargando datos del día…", flush=True)
        import socket as _sk
        _t = _sk.socket(_sk.AF_INET, _sk.SOCK_STREAM)
        try:
            _t.bind(("0.0.0.0", PUERTO))
        except OSError as _e:
            _t.close()
            raise RuntimeError(f"El puerto {PUERTO} no está disponible ({_e}). Otro programa lo tiene: en una consola ejecuta  netstat -ano | findstr :{PUERTO}  "
                               f"y cierra ese PID; o arranca con otro puerto:  set PUERTO_JY=8053  y luego  python MIVISIONJY.py")
        _t.close()
        arrancar()
        print(f"MIVISIONJY: listo. Abre  http://{IP_PC}:{PUERTO}", flush=True)
        if not MODO_CEREBRO:                               # con CerebroJY no se abre el navegador solo
            Timer(1.5, lambda: webbrowser.open_new(f"http://{IP_PC}:{PUERTO}")).start()
        servir()
    except Exception:
        log_exc("arranque")                                 # queda en jay_log.txt y se ve en pantalla
        traceback.print_exc()
        if not MODO_CEREBRO and sys.stdin and sys.stdin.isatty():
            input("\nMIVISIONJY no pudo arrancar (detalle arriba). Enter para cerrar…")
        raise
