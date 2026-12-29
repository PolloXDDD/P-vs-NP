# Consultas a un diccionario binario

El problema de prueba es distinguir el efecto de un certificado y el de disponer de más tiempo en el modelo de tres cintas de este proyecto. La tarea tiene un verificador explícito de diez estados. En todas las cadenas, incluso fuera del formato, se usa la semántica determinista de [`scan`](PvsNP/Lookup/Verifier.lean) con cuantificación existencial del certificado.

## Codificación

Cada registro empieza por `10` y cada bit b del registro se escribe `0b`. Tras los registros se escribe `11` y la consulta en orden inverso, sin duplicar sus bits. Por ejemplo, para los registros `0` y `10` y la consulta `10` la entrada es

```text
10 00 | 10 01 00 | 11 01
```

Las barras y los espacios solo muestran el agrupamiento. El certificado `01` selecciona el segundo registro. El verificador coloca los bits seleccionados en una pila y al leer la consulta los retira en orden inverso. Para aceptar deben terminar simultáneamente la pila y la entrada.

- [`run_scan` y `eval_scan`](PvsNP/Lookup/Verifier.lean) relacionan la ejecución física y el analizador para toda entrada y todo certificado. Hay respuesta en como máximo n+1 consultas a la tabla, independientemente de la longitud del certificado.
- [`scan_take` e `in_np`](PvsNP/Lookup/Verifier.lean) muestran que bastan n bits de certificado y que el lenguaje pertenece a NP en el modelo definido.
- [`membership`](PvsNP/Lookup/Dictionary.lean) prueba que, en toda entrada codificada, la aceptación equivale a la pertenencia de la palabra consultada a la lista de registros. Incluye registros repetidos, registros vacíos y la lista vacía.

Esta tarea permite estudiar una cota temporal concreta. Un resultado sobre n+1 pasos no decide qué ocurre con todos los polinomios.

## Cota inferior para toda tabla de transición

[Resultado en Lean](PvsNP/Lookup/LowerBound.lean) · [Familia de entradas](PvsNP/Lookup/Family.lean) · [Localidad](PvsNP/Locality.lean) · [Vistas](PvsNP/Observations.lean)

Sea una máquina determinista de q estados. Para **cada** k ≥ 10 con 4q ≤ 2^k hay un diccionario y una consulta de longitud total

$$n=(2k+4)2^k+k+3$$

en los que la máquina sin certificado da una respuesta incorrecta o no se detiene en

$$n+\lfloor 2^k/16\rfloor$$

transiciones. Con k = 10, el resultado cubre cada decisor de hasta 256 estados en alguna entrada de 24 589 bits, con presupuesto de 24 653 pasos. La entrada puede depender del decisor. El verificador siempre responde en 24 590 pasos o menos y la aceptación del lenguaje cuantifica sobre certificados.

### Demostración

1. Para cada clave de k bits hay un registro con un bit de presencia y la clave. Se consulta la palabra cuyo primer bit vale uno seguida de la clave. Los 2^(2^k) vectores de presencia generan diccionarios de igual longitud t = (2k+4)2^k, distinguibles por consultas de k+3 bits.
2. El cabezal de entrada empieza en la posición cero. En las primeras t transiciones solo puede leer posiciones menores que t. Si quedan r pasos, importa como máximo una ventana de radio r alrededor de cada cabezal. La cinta del certificado permanece en blanco. Esto permite movimientos en ambas direcciones y escrituras en toda la cinta de trabajo.
3. Una vista incluye un posible resultado de parada o bien el estado, la posición de entrada y las dos ventanas. La posición absoluta del cabezal de trabajo se elimina por simetría de traslación. Hay como máximo 2 + q(2t+1)3^(4r+2) vistas. Dos prefijos de igual longitud con la misma vista darán la misma respuesta para **todo** sufijo común con r pasos restantes.
4. Si se acierta en todas las consultas, la aplicación que envía vectores de presencia a vistas debe ser inyectiva. [`Covers.cost`](PvsNP/Lookup/LowerBound.lean) deduce 2^k ≤ q+2k+8r+9. Sustituir r = k+3+⌊2^k/16⌋ contradice la desigualdad bajo las hipótesis dadas.

La construcción adapta el paso de [`SiegelPigeonhole.lean` en gln](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AbelianVarieties/MumfordTate/TateForms/Heights/AuxiliaryFunction/SiegelPigeonhole.lean#L10-L33) que asocia una observación acotada a cada subconjunto. Aquí las observaciones son discretas y se demuestra que su igualdad conserva las respuestas futuras. No hace falta asumir un resultado de teoría de números.

**Alcance.** [`no_constant_overhead`](PvsNP/Lookup/LowerBound.lean) excluye todo presupuesto n+c con c constante. El resultado depende del alfabeto y de la unidad de tiempo del modelo. No excluye 2n ni n², y no es una separación de P y NP.
