# Estabilización de las pruebas finitas

[Formalización en Lean 4](PvsNP/Stabilization.lean) · [Criterio anterior](CRITERIO.md)

## Del argumento de gln al límite de pruebas finitas

En el commit [9924a35 de gln](https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451), la demostración de [InducedCharacter.exists_smul](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Results/Clauses/IntegralRepresentations/InducedCharacter.lean#L55-L67) reúne las exigencias finitas mediante un polinomio y usa compacidad para elegir un único elemento que satisface todas las condiciones. Las fibras de una función localmente constante son cerradas; esa es una parte esencial del argumento, no una hipótesis automática.

Aquí no hace falta introducir grupos o anillos: con una cota fija de estados, el conjunto de tablas de transición ya es finito. Usamos esa propiedad para estudiar el comportamiento de la matriz decidible `Trial(s,p,b,r,t)` del criterio anterior. No se ha compilado ni importado gln; el argumento es una analogía que se prueba independientemente en el modelo original.

## Resultados

1. **Monotonía en el recurso del decisor.** Si un ensayo en el nivel R es verdadero, también lo es en cualquier nivel r ≤ R con el mismo horizonte t. El nivel pequeño tiene menos tablas y menos tiempo, y exige contraejemplos de menor longitud. No se cambia el verificador.
2. **Horizonte uniforme de parada.** Con s y p fijos, existe H(s,p) tal que todas las tablas de hasta s estados que pasan las pruebas de parada sobre palabras de longitud ≤ H son globalmente totales con el reloj p. Cada tabla no total tiene un contraejemplo finito; la finitud permite tomar un máximo común. El resultado no calcula H a partir de s,p.
3. **Monotonía eventual en t.** Una vez que max(r,t) ≥ H(s,p), una prueba verdadera sigue siendo verdadera para todos los horizontes mayores, incluso si las tablas testadas inicialmente no eran globalmente totales. La misma H sirve para todas las cotas de longitud de certificado b.
4. **Clasificación exacta por fila.** `GlobalLevel(s,p,b,r)` significa que existe una tabla globalmente total de hasta s estados, cuyo lenguaje proyectado refuta a cada decisor del nivel r en alguna palabra más larga que r. Para cada r, la fila de la matriz de ensayos se estabiliza: existe T tal que, para todo t ≥ T, `Trial` es verdadero si y solo si `GlobalLevel` es verdadero.

Los pasos 2–4 permiten distinguir dos tipos de ensayos verdaderos: los que pasan una ventana pequeña pero dejan de servir por falta de parada global, y los persistentes que realmente corresponden a una tabla total. **Un nivel r fijo no separa las clases.**

## Dos formulaciones equivalentes de P frente a NP

En el modelo de máquinas del repositorio, Lean verifica:

- `separation_iff_stable_trials`: P ≠ NP si y solo si existen **s,p,b fijos** tales que para todo r, existe T(r) y todos los ensayos con t ≥ T(r) son verdaderos.
- `equality_iff_empty_tail`: P = NP si y solo si para cada s,p,b existe R(s,p,b) tal que **todos** los ensayos con r ≥ R son falsos, cualquiera que sea t.

Esto identifica una frontera entre el problema de compatibilidad (para un presupuesto fijo de verificador) y el crecimiento de recursos de los decisores. Los cuantificadores externos siguen siendo imprescindibles. El argumento no prueba que exista el presupuesto de verificación que separa todos los niveles ni que todos los presupuestos tengan la cola vacía.

## Siguiente obstáculo matemático

El horizonte H existe por finitud, pero no hemos obtenido una cota computable o polinómica uniforme. Tampoco sabemos acotar R en función de los recursos de un verificador. Obtener R para todos los presupuestos demostraría la igualdad; probar que algún presupuesto no tiene R demostraría la separación. El análisis siguiente debe introducir una propiedad adicional con fuerza matemática explícita, y no limitarse a volver a expresar los cuantificadores.

El [control de axiomas](Audit.lean) audita todas las declaraciones de teorema en el espacio de nombres PvsNP. En esta revisión, el proyecto propio compila y se auditan 821 declaraciones de teorema, sin dependencias fuera de los tres axiomas estándar permitidos. Esta comprobación no constituye una auditoría de gln ni resuelve el problema abierto.
