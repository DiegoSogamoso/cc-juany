# -*- coding: utf-8 -*-
"""
Emergencia DSS: abre SOLO el tablero MIVISION de Diego Sogamoso, sin el Cerebro.

  - Usa el MIVISIONJY.py de siempre (unidad N:), sin modificarlo, con tus mismos TXT y tu mismo Excel.
  - Orion: la ventana del tablero te pide TU usuario. No se usa el archivo de credenciales de la mesa (JYANEZ, bloqueado).
    Si no tienes acceso, pulsa «Ahora no»: el tablero sigue funcionando y registras a mano.
  - Si N: no está, usa un MIVISIONJY.py puesto junto a este archivo y guarda en la carpeta «MIVISION_local».

Uso: córrelo con el mismo Python con el que corres CerebroJY.py y deja la ventana abierta. Ctrl+C para apagar.
"""
import importlib.util
import json
import os
import socket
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


def pausa_y_salir(codigo):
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
    print("[!] Hoy no hay «Inv. Inicial». Si venías con posición, regístrala tú (Spot, concepto «Inv. Inicial»).")
    for n in range(1, 11):
        d = date.today() - timedelta(days=n)
        info = mv.leer_tsv(os.path.join(mv.carpeta_de(d, crear=False), "Informacion.txt"))
        if len(info):
            f = info.iloc[0]
            print(f"    Último día guardado, {d:%d/%m/%Y}: posición {mv.num(f.get('Posición')):,.0f} USD · "
                  f"inv. final {mv.num(f.get('Inv. Final')):,.0f} a {mv.num(f.get('Tasa Inv.')):,.2f}")
            print("    (el inv. final va con signo contrario a la posición)")
            return


def main():
    print("Tablero de emergencia · Diego Sogamoso (DSS)\n")
    ip = mi_ip()
    for h in dict.fromkeys(("127.0.0.1", ip, PC_CEREBRO)):      # dos copias a la vez se pisarían los TXT
        if tablero_en(h):
            url = f"http://{h}:{PUERTO}/"
            print(f"Tu tablero ya está encendido: {url}\nLo abro; no enciendo otro.")
            webbrowser.open(url)
            pausa_y_salir(0)
    if puerto_ocupado():
        fin(f"El puerto {PUERTO} lo tiene otro programa. Cierra el Cerebro («Apagar todo y salir») y vuelve a intentar.")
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
    mv.servir()


if __name__ == "__main__":
    try:
        main()
    except KeyboardInterrupt:
        print("\nApagado.")
    except Exception:
        traceback.print_exc()
        fin("No pudo arrancar. Mándame el texto de arriba.")
