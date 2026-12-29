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

## Qué cambia al mover una cota dentro de «para todo r»

| Único recurso que se permite variar | Resultado verificado |
| --- | --- |
| Estados del verificador | [`variable_states`](PvsNP/Uniformity.lean) satisface cada nivel con un lenguaje en P que solo lee un bit. El reloj se mantiene lineal y la longitud máxima del certificado es cero. |
| Longitud del certificado | [`variable_certificate`](PvsNP/Uniformity.lean) usa exactamente la misma máquina de un estado y reloj lineal. Le basta variar una constante i que limita la longitud del certificado. Todos los lenguajes obtenidos pertenecen a P. |
| Tiempo de verificación | [`varying_time_iff`](PvsNP/VariableTime.lean) caracteriza esta versión mediante una sola máquina que termina en todo par de palabras y cuya proyección con certificados acotados queda fuera de P. La terminación por sí sola no asegura un reloj polinómico común. |

En la segunda fila, el lector acepta si ve un uno antes de que termine el certificado. El contenido del certificado es irrelevante. Al permitir longitud máxima i, el lenguaje pregunta si hay un uno entre los primeros i bits de la entrada. Dos valores distintos de i producen respuestas diferentes incluso sobre entradas arbitrariamente largas. Una tabla fija de decisión con un reloj fijo solo puede representar uno de estos comportamientos a partir de cierta longitud. Una familia suficientemente grande deja por tanto una posición sin cubrir. [El decisor `checkFirst`](PvsNP/Uniformity.lean) resuelve cada caso fijo contando hasta i en su control.

En la tercera fila, el sentido inverso usa que toda lista finita de ejecuciones terminadas tiene un máximo de tiempo. Ese máximo sirve como reloj constante **para ese nivel**. Hacerlo depender del nivel cambia el enunciado. Conservar una cota polinómica común es precisamente lo que permite aplicar [`polynomial_clock`](PvsNP/VariableTime.lean).

Estas variantes ponen a prueba el enunciado. No prueban que una de las dos respuestas al problema abierto sea la correcta.
