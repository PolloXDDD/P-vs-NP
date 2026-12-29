# Un criterio finito para la separación

[Enunciado y prueba en Lean](PvsNP/FiniteCriterion.lean) · [Compacidad para controles finitos](PvsNP/Compactness.lean) · [Obstrucciones en entradas largas](PvsNP/Obstructions.lean)

El teorema `Criterion.separation_iff_trials` establece, para el modelo de este repositorio,

$$\mathsf{P}\ne\mathsf{NP}\quad\Longleftrightarrow\quad
\exists s,p,b\;\forall r\;\exists t\;\mathrm{Trial}(s,p,b,r,t).$$

Las cotas externas se eligen una sola vez. El número s limita los estados del verificador. Las cotas polinómicas p y b limitan su tiempo y la longitud del certificado. En cambio, r crece sin límite y t puede depender de r.

## Qué significa una prueba finita

Fijados esos cinco parámetros, `Trial` pregunta si hay alguna tabla de un verificador de hasta s estados que cumpla simultáneamente estas condiciones.

1. Para cada par de palabras cuyas longitudes individuales sean como máximo max(r,t,b(t)), el verificador para en p(|x|+|w|) pasos como máximo.
2. Para cada decisor de hasta r estados hay una entrada de longitud entre r+1 y t donde el decisor, con presupuesto r(n+1)^r, agota su tiempo o se equivoca. La respuesta que se le exige es la existencia de un certificado w de longitud a lo sumo b(|x|) que el verificador acepte.

[`Works.all_tested_halt`](PvsNP/FiniteCriterion.lean) asegura que todas las ejecuciones usadas para fijar las respuestas están cubiertas por la condición de parada. El interior solo cuantifica sobre listas finitas y Lean verifica una instancia `Decidable` para `Trial`. El tamaño de estas listas hace inviable la enumeración directa incluso con cotas modestas.

## Por qué vale en ambas direcciones

**De la separación a las pruebas.** Un separador proporciona una tabla fija. Si un decisor acertara para todas las entradas suficientemente largas, [se podrían corregir las excepciones finitas](PvsNP/Splice.lean) y obtener un decisor polinómico. Cada candidato de nivel r falla por encima de r. Como hay finitos candidatos, basta tomar t mayor o igual que la longitud de todos los ejemplos elegidos.

**De las pruebas a la separación.** La tabla del verificador puede cambiar entre niveles. Como hay finitas tablas posibles, alguna sirve a niveles arbitrariamente altos. Para esa tabla, toda entrada con su certificado acaba estando cubierta por la condición de parada. Cada decisor polinómico queda cubierto por algún nivel suficientemente alto en el que la tabla funciona. Por tanto esa misma tabla define un lenguaje en NP fuera de P.

La segunda dirección aplica dos veces la idea de [pasar de condiciones locales a una afirmación global](GLN.md#de-condiciones-finitas-a-una-sola-máquina). El teorema no suministra cotas externas que funcionen para todo r. Tampoco permite reemplazar todos los niveles por una colección finita de experimentos.
