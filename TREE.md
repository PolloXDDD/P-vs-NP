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

## Control del resultado mediante un decisor sin certificado

**El lenguaje del árbol pertenece a P.** [`lower_bound_inside_p`](PvsNP/Tree/Deterministic/Correct.lean) reúne esta conclusión y la cota inferior en el mismo enunciado. El resultado descarta este candidato para separar P y NP.

El [decisor de 25 estados](PvsNP/Tree/Deterministic/Machine.lean) trabaja con las mismas cintas que el verificador. Hace lo siguiente.

1. Busca el primer delimitador en bloques de tres bits. Si no hay delimitador completo, rechaza.
2. Copia la consulta hacia la izquierda en celdas alternas de la cinta de trabajo. De este modo, al volver la entrada al inicio, puede comparar el camino desde la raíz con la consulta en el orden correcto.
3. Desciende y retrocede por el árbol. Guarda en cada celda intermedia un bit que indica si el camino coincidía hasta ese nivel. Al retroceder recupera ese bit. Acepta al encontrar una hoja marcada con una coincidencia de longitud y contenido exactos.

[`split_input` y `accept_iff_found`](PvsNP/Tree/Deterministic/Semantics.lean) y el caso sin delimitador demuestran la equivalencia también en cadenas mal formadas. Así se evita atribuir una cota de tiempo para todo el lenguaje a un algoritmo que solo funcionaría en las instancias prometidas.

| Parte | Coste demostrado |
| --- | --- |
| [Localizar el delimitador](PvsNP/Tree/Deterministic/FirstPass.lean) tras s bloques | 3s+3 |
| [Copiar y volver](PvsNP/Tree/Deterministic/FirstPass.lean) con una consulta de longitud d | 2d+n+2 |
| [Segunda pasada](PvsNP/Tree/Deterministic/Replay.lean) | como máximo 4s+2 |

Cuando hay delimitador, n = 3s+3+d. La suma es 10s+3d+10, a lo sumo ⌊10n/3⌋. [`time_bound`](PvsNP/Tree/Deterministic/Correct.lean) prueba un máximo global de max(3, ⌊10n/3⌋) para cualquier palabra. La definición de P admite la cota más simple 4(n+1).

## Dónde se agota el método de recuento

[Barrier.lean](PvsNP/Barrier.lean) da dos comprobaciones independientes del árbol.

1. Con un prefijo de t bits y r pasos restantes, si 6r ≥ t la cota de vistas ya es al menos 2^t. Esto se deduce de 2^6 ≤ 3^4. Hay como máximo 2^t prefijos binarios distintos. Por ello, si el tiempo total es al menos 7n/6, el recuento bruto anterior no basta para forzar una colisión. El factor 7/6 es una condición suficiente para detectar la limitación, sin pretensión de optimalidad.
2. Una máquina de dos estados avanza una celda cada dos pasos y rechaza al llegar al blanco. Tras t transiciones, su cabeza está en la mitad del prefijo. Si t ≤ 2r+1, la ventana contiene el prefijo completo. Incluso entre las vistas realmente alcanzadas la aplicación es inyectiva, aunque el lenguaje sea vacío.

Contar vistas distintas no basta para deducir cuánto trabajo realiza una máquina para decidir un lenguaje. Esta limitación se refiere a la cota y a la definición de vista usadas aquí.
