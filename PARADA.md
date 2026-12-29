# El horizonte de parada contiene un problema de parada

[Formalización](PvsNP/HaltingBridge.lean) · [Horizonte uniforme](ESTABILIZACION.md)

La compacidad de una familia finita demuestra la existencia de un umbral H(s,p) que distingue las tablas globalmente totales de las que fallan alguna prueba. ¿Podemos extraer un algoritmo uniforme para ese umbral? La siguiente construcción identifica una barrera concreta, **en el mismo modelo de máquina de Turing** del repositorio.

## Transporte de una ejecución

Dada una máquina M con q estados, se construye una máquina G(M) con q+1 estados. En cada bit de su entrada:

- simula una transición de M en las dos cintas de lectura en blanco;
- reproduce exactamente la escritura y movimiento de su cinta de trabajo;
- si M se detiene, entra deliberadamente en el estado adicional, que nunca se detiene;
- si acaba la entrada antes de que M se detenga, G(M) rechaza.

El contenido de la entrada y del certificado es irrelevante; solamente la longitud de la entrada proporciona combustible. La cinta del certificado no se utiliza. El [lema de simulación](PvsNP/HaltingBridge.lean) relaciona cada configuración original con una configuración de G(M), preservando la cinta de trabajo y su cabezal y mapeando el estado de control.

En un reloj de longitud |x|+|w|+1, G(M) devuelve false si la simulación no ha alcanzado una parada en |x| pasos, y agota el reloj en caso contrario. Esta igualdad se prueba para cualquier configuración compatible, cualquier palabra y cualquier número de ciclos adicionales.

## Consecuencias verificadas

| Teorema | Resultado |
|---|---|
| `total_iff_no_blank_halt` | G(M) es globalmente total con reloj lineal si y solo si M nunca se detiene en blanco. |
| `haltOn_iff_no_blank_halt` | Las pruebas finitas de parada de G(M) hasta longitud n pasan si y solo si M no se detiene en sus primeros n pasos. |
| `horizon_bounds_blank_halting` | Toda cota uniforme H(s,linear) válida tiene que cubrir la parada de cualquier M con menos de s estados. |
| `finite_blank_halting_cutoff` | Existe tal límite, para cada s fijo, por la finitud de controles. |
| `decideBlank_spec` | Cualquier función uniforme que produzca horizontes correctos daría un algoritmo para decidir si M se detiene en blanco: simularla hasta el horizonte calculado. |

La última declaración formaliza un **transporte con coste explícito de estados**. No presupone que el horizonte sea computable ni que se pueda calcular rápidamente.

El resultado conecta el intento de hacer efectiva la compacidad del criterio anterior con el problema de parada. Para afirmar la no computabilidad de esa función dentro de Lean falta formalizar la indecidibilidad de la parada en blanco para este modelo concreto (o transportar un teorema externo demostrando equivalencia del modelo). No se confunde esa cuestión con P vs NP.

## Ejemplo ejecutable

La máquina de tres estados `waitsTwo` se detiene tras exactamente tres consultas a su tabla. Para G(waitsTwo), dos bits de entrada producen rechazo, pero tres bits activan la trampa y el reloj se agota. Tres pruebas `#guard` verifican estos comportamientos, incluido un certificado de longitud adicional.

## Verificación

```sh
lake build
lake env lean -DwarningAsError=true PvsNP/HaltingBridge.lean
lake env lean -DwarningAsError=true Audit.lean
```

En Lean 4.34.1 compilan los 37 trabajos del proyecto; 838 declaraciones de teorema superan el control de dependencias de axiomas. No se ha importado ni compilado gln. La investigación no establece todavía P = NP o P ≠ NP.
