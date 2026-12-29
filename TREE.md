# Consulta de una hoja en un árbol binario

Este lenguaje da una separación con un presupuesto de tiempo fijo en [el modelo del proyecto](PvsNP/Machine.lean). La prueba permite al decisor mover todos sus cabezales en ambas direcciones y usar memoria de trabajo ilimitada.

**[Teorema verificado en Lean](PvsNP/Tree/LowerBound.lean)**

- Un verificador de 15 estados termina en n+1 pasos o menos para toda entrada de n bits y cualquier certificado. Bastan los primeros n bits del certificado.
- Para todo decisor determinista sin certificado y todo umbral de longitud, hay una entrada más allá de ese umbral donde el decisor se equivoca o no termina con n+⌊n/128⌋ pasos.

En particular, al crecer n se conserva una diferencia proporcional a n. Comparar estos presupuestos depende del alfabeto, del número de cintas y de la definición de transición. Ambos presupuestos son lineales.

## Ejemplo

Cada nodo tiene rama izquierda (0) y derecha (1). Las hojas llevan un bit de presencia. En la raíz hay dos hojas, la izquierda marcada y la derecha desmarcada. Se consulta la izquierda.

```text
000 101 010 | 001 100 010 | 110 | 0
 ↓0  sí  ↑     ↓1  no  ↑     fin   consulta
```

Los espacios y las barras son ilustrativos. Las instrucciones 00b añaden b al camino, 010 retrocede un nivel y 10b visita una hoja con valor b. Tras 110 viene la consulta escrita en orden inverso. El primer bit del certificado puede congelar la ruta en la hoja izquierda. En la comparación final la pila debe vaciarse justo al terminar la entrada.

[`membership`](PvsNP/Tree/Encoding.lean) prueba para todo árbol y todo camino que existe un certificado de aceptación si y solo si el camino termina en una hoja marcada. La [definición del lenguaje](PvsNP/Tree/Verifier.lean) también asigna una respuesta a cada cadena que no proviene de un árbol.

## Cómo se obtiene la diferencia

La idea es compartir los prefijos de las claves del [diccionario](LOOKUP.md). En un árbol completo de profundidad k hay M = 2^k hojas y 2^M formas de marcarlas. [La codificación](PvsNP/Tree/Family.lean) ocupa t = 15M − 12 bits. La consulta ocupa k+3 bits y n = t+k+3.

La [prueba de localidad](PvsNP/Observations.lean) permite asociar al prefijo de cada árbol una vista que determina las respuestas futuras. Si quedan r pasos y la máquina tiene q estados, hay a lo sumo 2 + q(2t+1)3^(4r+2) vistas. Si dos árboles distintos dan la misma vista, alguna hoja los distingue y el decisor falla en al menos uno.

Por tanto, si q ≤ 2^k y el decisor acierta en todas las entradas de ese nivel, debe cumplirse

$$2^k \le 2k + 8r + 10.$$

Para k ≥ 12 y r = k+3+⌊n/128⌋ la desigualdad es imposible. [`hard_query`](PvsNP/Tree/LowerBound.lean) garantiza que el fallo ocurre en una entrada bien formada. Para cada máquina fija hay infinitos niveles que cumplen los requisitos.

La conclusión se refiere al presupuesto indicado. Para excluir P habría que descartar todos los presupuestos polinómicos para un único lenguaje de NP.
