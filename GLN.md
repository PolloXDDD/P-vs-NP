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
