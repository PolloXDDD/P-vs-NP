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
