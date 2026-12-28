# -*- coding: utf-8 -*-
"""
Emergencia DSS: abre SOLO el tablero MIVISION de Diego Sogamoso, sin el Cerebro.

  - Usa el MIVISIONJY.py de siempre (unidad N:), sin modificarlo, con tus mismos TXT y tu mismo Excel.
  - Orion: la ventana del tablero te pide TU usuario. No se usa el archivo de credenciales de la mesa (JYANEZ, bloqueado).
    Si no tienes acceso, pulsa «Ahora no»: el tablero sigue funcionando y registras a mano.
  - Si N: no está, usa un MIVISIONJY.py puesto junto a este archivo y guarda en la carpeta «MIVISION_local».

Uso: córrelo desde donde quieras (Spyder incluido). Abre una ventana negra aparte con el WinPython de la carpeta JUANY,
el que sí tiene conexión a Orion. Deja esa ventana abierta; Ctrl+C ahí para apagar.
"""
import glob
import importlib.util
import json
import os
import re
import socket
import subprocess
import sys
import threading
import time
import traceback
import urllib.request
import webbrowser
from datetime import date, timedelta

AQUI = os.path.dirname(os.path.abspath(__file__))
RUTA_N = os.environ.get("DSS_RUTA", r"N:\DIVISAS\JUANY\DIVISAS_MK_1\Consolidado\JAY\MIVISIONJY.py")
RUTA_LOCAL = os.path.join(AQUI, "MIVISIONJY.py")
TXT_N = os.environ.get("DIVISAS_TXT", r"N:\DIVISAS\PORTAFOLIOS")
PC_CEREBRO = "10.233.40.101"
PUERTO = int(os.environ.get("DSS_PUERTO", "8065"))
TRADER = "DSS"


def en_spyder():
    return "ipykernel" in sys.modules or "IPython" in sys.modules


def pausa_y_salir(codigo):
    if en_spyder():                            # en la consola de Spyder no se espera un Enter
        raise SystemExit(codigo)
    try:
        input("\nEnter para cerrar… ")
    except EOFError:
        pass
    sys.exit(codigo)


def fin(msg):
    print("\n[X] " + msg)
    print("    Mientras tanto lleva tu PyG en MiPyG_Emergencia_DSS.html")
    pausa_y_salir(1)


def mi_ip():
    s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
    try:
        s.connect((PC_CEREBRO, 9))             # UDP: no envía nada, solo dice qué IP usa este PC
        return s.getsockname()[0]
    except OSError:
        return "127.0.0.1"
    finally:
        s.close()


def tablero_en(host):
    """True si en ese equipo ya responde la MIVISION de DSS."""
    try:
        op = urllib.request.build_opener(urllib.request.ProxyHandler({}))
        with op.open(f"http://{host}:{PUERTO}/_quien", timeout=2) as r:
            return json.loads(r.read().decode("utf-8")).get("trader") == TRADER
    except Exception:
        return False


def entorno_limpio():
    env = dict(os.environ, DSS_HIJO="1", PYTHONIOENCODING="utf-8")
    for v in ("PYTHONHOME", "PYTHONPATH", "MPLBACKEND", "PYTHONEXECUTABLE"):      # cosas de Spyder que dañan a otro Python
        env.pop(v, None)
    return env


def elegir_python():
    """(ruta, tiene_oracle) del mejor Python de este PC, o (None, False)."""
    casa = os.path.expanduser("~")
    cands = []
    for patron in (r"Documents\JUANY\WPy64*\WPy64*\python-*\python.exe", r"Documents\JUANY\WPy64*\python-*\python.exe",
                   r"JUANY\WPy64*\WPy64*\python-*\python.exe", r"AppData\Local\Programs\Python\Python3*\python.exe"):
        cands += sorted(glob.glob(os.path.join(casa, patron)))
    if os.environ.get("DSS_PYTHON"):
        cands.insert(0, os.environ["DSS_PYTHON"])
    cands.append(re.sub(r"pythonw(\.exe)?$", r"python\1", sys.executable, flags=re.I))
    base = "import dash,pandas,numpy;assert tuple(int(x) for x in dash.__version__.split('.')[:2])>=(2,9)"
    kw = {"creationflags": 0x08000000} if os.name == "nt" else {}
    respaldo = None
    for py in dict.fromkeys(cands):
        for prueba, oracle in ((base + ";import cx_Oracle", True), (base, False)):
            if not oracle and respaldo:
                continue
            try:
                ok = subprocess.run([py, "-c", prueba], env=entorno_limpio(), stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL,
                                    stderr=subprocess.DEVNULL, timeout=90, **kw).returncode == 0
            except Exception:
                ok = False
            if ok and oracle:
                return py, True
            if ok:
                respaldo = py
    return respaldo, False


def pasar_a_ventana_aparte():
    """Desde Spyder (o si a este Python le falta Oracle) sigue en una ventana propia. True si la abrió."""
    if os.environ.get("DSS_HIJO") == "1" or not (en_spyder() or importlib.util.find_spec("cx_Oracle") is None):
        return False
    print("Buscando el Python adecuado (puede tardar un minuto)…", flush=True)
    py, oracle = elegir_python()
    if py is None or (not en_spyder() and not oracle):
        return False
    kw = {"creationflags": 0x00000010} if os.name == "nt" else {}                  # ventana nueva
    subprocess.Popen([py, os.path.abspath(__file__)], env=entorno_limpio(), cwd=AQUI, **kw)
    print("Python usado: " + py + ("" if oracle else "\n[!] No tiene cx_Oracle: el tablero abre sin Orion."))
    print("Se abrió una ventana negra aparte: el tablero sigue ahí. Déjala abierta.")
    return True


def puerto_ocupado():
    t = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
    try:
        t.bind(("0.0.0.0", PUERTO))
        return False
    except OSError:
        return True
    finally:
        t.close()


def abrir_cuando_responda(hosts):
    for _ in range(120):
        for h in hosts:
            if tablero_en(h):
                url = f"http://{h}:{PUERTO}/"
                print(f"\n[OK] Tu tablero: {url}\n     No cierres esta ventana. Ctrl+C para apagar.\n", flush=True)
                webbrowser.open(url)
                return
        time.sleep(0.5)
    print(f"\n[!] No respondió en 60 s. Prueba a mano: http://localhost:{PUERTO}/", flush=True)


def revisar_inicial(mv):
    """Solo lee: avisa si hoy no quedó el inventario inicial y muestra el último día guardado."""
    ini = [x for x in mv.E["sr"] if str(x.get("Siglas", "")).strip().upper() == "INV. INICIAL"]
    if ini:
        x = ini[0]
        print(f"Inventario inicial de hoy: {'compra' if x['Punta'] == 'C' else 'venta'} USD {x['Cantidad']:,.0f} a {x['Tasa']:,.2f}")
        return
    for n in range(1, 11):
        d = date.today() - timedelta(days=n)
        info = mv.leer_tsv(os.path.join(mv.carpeta_de(d, crear=False), "Informacion.txt"))
        if len(info):
            f = info.iloc[0]
            if abs(mv.num(f.get("Posición"))) < 0.5 and abs(mv.num(f.get("Inv. Final"))) < 0.5:
                print(f"Sin inventario inicial: el {d:%d/%m/%Y} quedó guardado en posición 0. Confírmalo con tu cierre.")
                return
            print("[!] Hoy no hay «Inv. Inicial». Regístralo tú (Spot, concepto «Inv. Inicial»).")
            print(f"    Último día guardado, {d:%d/%m/%Y}: posición {mv.num(f.get('Posición')):,.0f} USD · "
                  f"inv. final {mv.num(f.get('Inv. Final')):,.0f} a {mv.num(f.get('Tasa Inv.')):,.2f}")
            print("    (el inv. final va con signo contrario a la posición)")
            return
    print("[!] Hoy no hay «Inv. Inicial» ni días guardados recientes. Si venías con posición, regístrala tú.")


def main():
    print("Tablero de emergencia · Diego Sogamoso (DSS)\n")
    ip = mi_ip()
    for h in dict.fromkeys(("127.0.0.1", ip, PC_CEREBRO)):      # dos copias a la vez se pisarían los TXT
        if tablero_en(h):
            url = f"http://{h}:{PUERTO}/"
            print(f"Tu tablero ya está encendido: {url}\nLo abro; no enciendo otro.")
            print("Si es el que quedó de Spyder, sin Orion: en Spyder reinicia el kernel (Ctrl+.) y corre esto otra vez.")
            webbrowser.open(url)
            pausa_y_salir(0)
    if puerto_ocupado():
        fin(f"El puerto {PUERTO} lo tiene otro programa. Cierra el Cerebro («Apagar todo y salir») y vuelve a intentar.")
    if pasar_a_ventana_aparte():
        return
    faltan = [m for m in ("dash", "pandas", "numpy") if importlib.util.find_spec(m) is None]
    if faltan:
        fin("A este Python le falta: " + ", ".join(faltan) + "\n    Python usado: " + sys.executable +
            "\n    Usa el WinPython de la carpeta JUANY, el mismo del Cerebro.")
    if importlib.util.find_spec("cx_Oracle") is None:
        print("[!] A este Python le falta cx_Oracle: el tablero abre, pero sin Orion.")

    if os.path.isfile(RUTA_N) and os.path.isdir(TXT_N):
        ruta = RUTA_N
    elif os.path.isfile(RUTA_LOCAL):
        ruta = RUTA_LOCAL
        os.environ["DIVISAS_TXT"] = os.path.join(AQUI, "MIVISION_local")
        print("[!] MODO LOCAL: no veo la unidad N:. Todo queda en la carpeta MIVISION_local y NO pasa solo a N:.")
    else:
        fin("No veo la unidad N: ni hay un MIVISIONJY.py junto a este archivo.")

    os.environ.update(TRADER_JY=TRADER, PUERTO_JY=str(PUERTO), JY_IP=ip)
    for v in ("CEREBRO_JY", "ORION_USER", "ORION_PASS", "COREX_FUENTE", "COREX_USER", "COREX_PASS"):
        os.environ.pop(v, None)                                 # sin Cerebro: el tablero pide las claves en pantalla
    print("Cargando " + ruta)
    carpeta = os.path.dirname(ruta)
    sys.path.insert(0, carpeta)
    try:
        os.chdir(carpeta)
    except OSError:
        pass
    spec = importlib.util.spec_from_file_location("MIVISIONJY", ruta)
    mv = importlib.util.module_from_spec(spec)
    sys.modules["MIVISIONJY"] = mv
    spec.loader.exec_module(mv)
    mv.RUTA_CRED_ORION = os.path.join(AQUI, "sin_credenciales_compartidas")      # no existe a propósito
    mv.arrancar()
    try:
        revisar_inicial(mv)
    except Exception as ex:
        print(f"[!] No pude revisar el inventario inicial ({type(ex).__name__}: {ex})")
    threading.Thread(target=abrir_cuando_responda, args=(("127.0.0.1", ip),), daemon=True).start()
    mv.app.server.run(host="0.0.0.0", port=PUERTO, debug=False, use_reloader=False, threaded=True)   # directo: app.run falla en Spyder


if __name__ == "__main__":
    try:
        main()
    except KeyboardInterrupt:
        print("\nApagado.")
    except Exception:
        traceback.print_exc()
        fin("No pudo arrancar. Mándame el texto de arriba.")
