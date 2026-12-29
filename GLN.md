# Qué se puede reutilizar de gln

Revisión estática de [constantterm/gln en 9924a35](https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451). No ejecuté Lean, Lake ni el comparador sobre ese proyecto.

## Cómo leerlo

El [README](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/README.md) anuncia resultados sobre reciprocidad de Langlands para GLₙ sobre cuerpos de números, Ramanujan, Selberg y otros temas. «Gran unificación de las matemáticas» no identifica un enunciado formal único. Para evaluar una afirmación hay que precisar qué definiciones y cuantificadores usa.

[comparator.json](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/comparator.json) designa `Challenge` como especificación y [Results.All](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Results/All.lean) como solución. Enumera 3858 nombres, 29 bajo `Results.`, y permite `propext`, `Quot.sound` y `Classical.choice`. Esa configuración expresa lo que se quiere comprobar. Por sí sola no certifica el resultado. Tampoco bastan los `sorry` de la especificación para juzgar los módulos de solución.

## Un recorrido concreto por la prueba

1. [Ramanujan](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L23632) cuantifica sobre representaciones cuspidales unitarias. Pide temperancia, una condición sobre los parámetros correspondientes y norma uno para los elementos de los parámetros de Satake.
2. [Results.ramanujan_selberg](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Results/Main.lean#L127-L130) extrae esa parte de `models` para datos locales admisibles. ¿Podría ser vacía la condición? [Results.words](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Results/Main.lean#L111-L120) incluye `LLC`, que [exige explícitamente la existencia de esos datos](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L8289). Esta observación solo cubre ese antecedente.
3. [models](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Results/Clauses/NumberFields/ReciprocityModels/Main.lean#L14) aplica [glue](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Results/Clauses/NumberFields/ReciprocityModels/Steps.lean#L43-L51). El argumento `g` que aporta Ramanujan es `s_grand`.
4. [s_grand](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Results/Clauses/NumberFields/ReciprocityModels/RamanujanGrandRiemann.lean#L25-L39) elige un cuerpo isomorfo y una representación correspondiente. Transfiere unitariedad mediante `l.uni`, usa `H.consequences.ramanujan` en ese modelo y vuelve con `ramL`. Para la norma compara parámetros de Satake. El contenido profundo de esa hipótesis requiere seguir más dependencias. Este recorrido identifica el transporte de la propiedad, sin certificar toda la cadena.

## Alcance para P frente a NP

Una correspondencia matemática puede preservar una propiedad sin dar una forma eficiente de calcular los objetos correspondientes. Incluso la identidad entre dos conjuntos de objetos puede alterar las medidas de tamaño si se cambia la codificación. Por ejemplo, el entero 2^k necesita k+1 dígitos binarios y 2^k marcas unarias. Una cota lineal en las marcas sería exponencial en los dígitos.

La lección reutilizable es especificar la relación entre modelos y probar por separado qué conserva. En complejidad interesa la respuesta **y** el tiempo en función de la longitud de entrada. Ninguna de las declaraciones examinadas proporciona esa comparación para P y NP. El ejemplo de las codificaciones tampoco separa las clases.

## Inventario reproducible

[Salida completa](inventory.txt) · [Script en Python](tools/inventory.py)

En un árbol limpio de la revisión indicada, el script contó 129 497 archivos Lean. Desde `Results.All` alcanzó 129 496 por importaciones locales, sin incluir `Challenge`. Encontró 516 apariciones de la palabra `sorry` en este último. En los módulos alcanzados no encontró las palabras exactas `sorry`, `admit`, `sorryAx`, `axiom`, `unsafe` o `native_decide`. Los 29 nombres de resultados tienen una declaración aparente en cada lado. Las tres coincidencias con los términos de complejidad buscados son importaciones de `Mathlib.Computability.TuringMachine.Computable`.

Para repetir el análisis desde la raíz de este proyecto, con una copia local de gln que contenga el commit, se puede usar un directorio temporal. La extracción requiere espacio para más de 1 GB de fuentes.

```sh
tree=$(mktemp -d)
git -C /ruta/a/gln archive 9924a353b78b2920c20fdf585ae0e302d6206451 | tar -x -C "$tree"
python3 tools/inventory.py "$tree" > resultado.txt
diff -u inventory.txt resultado.txt
```

El script reconoce importaciones habituales y busca texto mediante expresiones regulares. Puede contar comentarios u omitir sintaxis no prevista. No analiza macros, no inspecciona dependencias externas, no compara tipos elaborados y no comprueba axiomas transitivos. La ausencia de una palabra tampoco excluye ideas equivalentes con otros nombres.

## De condiciones finitas a una sola máquina

Un segundo argumento sí permite formular un teorema directamente sobre el modelo de este repositorio. En [`exists_smul`, líneas 55–67](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Results/Clauses/IntegralRepresentations/InducedCharacter.lean#L55-L67) se busca un elemento de un grupo compacto que cumpla simultáneamente una condición por cada elemento de un anillo. `exists_coeff` empaqueta un conjunto finito de condiciones en los coeficientes de un polinomio. La compacidad permite extraer un solo elemento que cumple todas.

En [Compactness.lean](PvsNP/Compactness.lean) el candidato es el control de una máquina. Cada entrada impone que el candidato pare a tiempo y dé la respuesta correcta. Al acotar los estados hay finitos controles y podemos demostrar el paso de intersección sin topología. Si cada candidato falla, basta elegir una entrada fallida por candidato para obtener una muestra finita que los descarta a todos.

[FiniteControl.lean](PvsNP/FiniteControl.lean) prueba la cobertura de la lista para el alfabeto real de la máquina. Hay tres símbolos en cada cinta, luego 27 lecturas por estado. Podemos parar con dos respuestas o elegir un estado siguiente, un símbolo para escribir y tres movimientos. Para q estados el tamaño de la lista es

$$q (2 + 81q)^{27q}.$$

Se cuenta el estado inicial. El argumento solo necesita que la lista sea exhaustiva. No se requiere que dos tablas distintas reconozcan lenguajes distintos.

Con un índice r que limita el número de estados y el tiempo a r(n+1)^r, [`separation_iff_obstructions`](PvsNP/Compactness.lean) caracteriza la separación. Debe existir **un mismo lenguaje en NP** para el que, para cada r, alguna muestra finita descarte todos los controles de ese nivel. La cota sobre el número de ejemplos no acota la longitud individual de las entradas. El teorema tampoco proporciona por sí solo ese lenguaje.

## Dos formas de invertir los cuantificadores

El proyecto contiene contraejemplos formales a dos atajos en el argumento anterior.

1. **Una máquina por muestra.** [`Prefix.interpolation`](PvsNP/Prefix.lean) almacena como estado el prefijo leído. Hasta longitud N hay 2^(N+1) − 1 prefijos, y se reserva un índice adicional. Para cualquier lenguaje, la máquina decide su truncación en tiempo a lo sumo n+1. Una vez fijada la tabla, las entradas largas se rechazan. Esto prueba que ningún conjunto finito de valores de un lenguaje certifica por sí solo su exclusión de P. La demostración es existencial y no presupone cómo calcular las tablas de un lenguaje arbitrario.
2. **Un lenguaje por nivel de recursos.** [`Diagonal.swapped_quantifiers`](PvsNP/Diagonal.lean) muestra que para todo r existe un lenguaje en P, y por tanto en NP, que derrota a todas las máquinas con a lo sumo r estados y tiempo r(n+1)^r. Esto es compatible con P = NP.

Para el segundo resultado, la palabra formada por r ceros, un uno e i ceros identifica la máquina i del nivel r. En esa palabra la diagonal invierte la aceptación de la máquina dentro de su presupuesto. Toda máquina polinómica aparece en algún nivel con tiempo suficiente, así que [`Diagonal.outside_p`](PvsNP/Diagonal.lean) descarta P para la diagonal completa. Al truncarla por encima de las palabras del nivel r, se conserva la derrota de ese nivel y se recupera un lenguaje de P.

**El obstáculo sigue siendo la pertenencia a NP de un único lenguaje que supere todos los niveles.** El exponente de la simulación diagonal varía con la entrada. La finitud de cada simulación no da un verificador de exponente fijo.

## Descartar excepciones finitas

En [`cusp_eq_of_satake_eventually_eq`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Functoriality/Statements/AutomorphicForms/ModelComparison/StrongMultiplicityOne.lean#L15-L24) una coincidencia fuera de un conjunto finito de lugares lleva a una conclusión global para ciertas formas cuspidales. La analogía que se puede demostrar para lenguajes es más débil. Si dos lenguajes coinciden salvo en un conjunto finito de palabras, tienen la misma pertenencia a P y la misma pertenencia a NP. Los lenguajes pueden seguir siendo diferentes.

La construcción de [Splice.lean](PvsNP/Splice.lean) corrige la tabla hasta longitud N. Para entradas más largas vuelve al inicio sin tocar el certificado y reproduce la máquina original, con 2N+2 pasos de preparación. [Cofinite.lean](PvsNP/Cofinite.lean) prueba que se conserva el grado de la cota de tiempo y la cota de longitud del certificado.

Por tanto [`separation_iff_long_tests`](PvsNP/Obstructions.lean) permite exigir que todas las entradas de cada muestra superen cualquier umbral elegido previamente. También se prueba que, de existir un separador, se puede ajustar a cualquier tabla finita sin perder la separación. Esto explica por qué las pruebas experimentales de longitud fija no identifican un separador.

### Incluso las muestras largas admiten un falso positivo

[`reversed_long_tests`](PvsNP/BitLanguages.lean) permite fijar el nivel r antes de elegir el lenguaje. Basta entonces un lenguaje que pregunta si el bit i de la entrada vale uno, con rechazo si falta. Para una máquina y un reloj fijos, dos posiciones diferentes no pueden describir la misma respuesta en todas las palabras largas. Entre más posiciones que máquinas debe quedar una que ninguna máquina del nivel r decida en todas las entradas largas. Sin embargo, el selector que cuenta hasta i decide este lenguaje en n+1 pasos.

La diferencia está en si i puede crecer con r. Un único i fijo acaba teniendo su propio selector en algún nivel.
