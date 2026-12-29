# P frente a NP en Lean 4

**La pregunta sigue abierta en este proyecto.** La [definición de `PEqualsNP`](PvsNP/Classes.lean) formula la igualdad en un modelo explícito de máquinas. Aquí se prueban resultados conocidos y se comprueba por qué una estrategia sencilla no demuestra la inclusión inversa.

[Análisis de gln](GLN.md) · [Inventario de sus declaraciones](inventory.txt) · [Diccionario binario](LOOKUP.md) · [Control de axiomas](Audit.lean)

## Una separación con tiempo restringido

[La versión con árboles](TREE.md) comparte prefijos y da una diferencia proporcional a la longitud de la entrada. Un verificador termina en n+1 pasos, mientras que cualquier decisor sin certificado falla con n+⌊n/128⌋ pasos en entradas arbitrariamente largas. [`separation_at_fixed_rate`](PvsNP/Tree/LowerBound.lean) contiene el enunciado exacto.

**El lenguaje del árbol está en P.** Un [decisor de 25 estados](PvsNP/Tree/Deterministic/Correct.lean) verifica la cota superior max(3, ⌊10n/3⌋) sin certificado y en el mismo modelo. Esto delimita lo que demuestra la diferencia anterior.

[El problema del diccionario](LOOKUP.md) tiene un verificador de diez estados que siempre para en n+1 pasos. Para cada decisor sin certificado y cada constante c, hay entradas arbitrariamente largas en las que falla con n+c pasos. La [prueba cuantitativa](PvsNP/Lookup/LowerBound.lean) acota la información a la que pueden acceder los cabezales antes de agotar el tiempo. Sigue siendo posible disponer de más tiempo polinómico.

## Resultados verificados

| Declaración | Qué establece |
| --- | --- |
| [Machine.blind_run](PvsNP/Machine.lean) | La máquina que ignora la segunda cinta reproduce la ejecución con certificado vacío para toda configuración y todo presupuesto de pasos. |
| [Decides.verifies](PvsNP/Classes.lean) | El decisor transformado verifica el mismo lenguaje con el mismo polinomio de tiempo y cualquier cota de longitud de certificado. |
| [p_subset_np](PvsNP/Classes.lean) | P ⊆ NP. Basta presentar la palabra vacía. |
| [empty_certificate_iff](PvsNP/Classes.lean) | La clase con longitud máxima de certificado cero coincide con P. |
| [InP.complement_mem](PvsNP/Complement.lean) | Invertir la respuesta al parar conserva el tiempo y decide el complemento. |
| [p_subset_coNP](PvsNP/Complement.lean) | P ⊆ coNP. |

### El paso de lo local a lo global

**[Nuevo: estabilización de las pruebas finitas](ESTABILIZACION.md).** Para un presupuesto fijo de verificador, se demuestra la existencia de un horizonte uniforme de parada y se clasifica cuándo una fila de ensayos finitos se vuelve permanentemente verdadera o falsa. La separación equivale a que algún presupuesto tenga una cola verdadera en cada fila; la igualdad equivale a que todos los presupuestos tengan una cola de niveles completamente vacía. Las equivalencias no deciden todavía P frente a NP.

**[Transporte al problema de parada](PARADA.md).** Construimos una máquina auxiliar con un solo estado adicional: una cota uniforme de parada para los verificadores lineales permitiría decidir la parada en blanco. Esto identifica por qué extraer efectivamente el horizonte de compactación es un obstáculo matemático real.

[La prueba de compacidad](PvsNP/Compactness.lean) adapta un [argumento de gln](GLN.md#de-condiciones-finitas-a-una-sola-máquina). Con una cota fija de estados y de tiempo, si cada conjunto finito de entradas admite una máquina correcta, una sola máquina funciona para todas las entradas. La condición exacta para separar las clases aparece en `separation_iff_obstructions`. Requiere que un único lenguaje de NP derrote cada nivel de recursos.

El mismo análisis detecta [dos errores de cuantificación](GLN.md#dos-formas-de-invertir-los-cuantificadores). [La diagonal](PvsNP/Diagonal.lean) está fuera de P, pero no se ha probado que esté en NP. Cada truncación finita admite un [decisor de tiempo lineal](PvsNP/Prefix.lean) con una tabla de estados que depende de la truncación.

### Por qué no basta con borrar el certificado

En [Examples.lean](PvsNP/Examples.lean), `first` acepta cuando el primer bit del certificado vale uno. Para **toda** entrada existe el certificado válido `[true]`, de longitud uno. Con `[]` la misma máquina siempre rechaza. Lean comprueba los dos hechos y también que el lenguaje de todas las cadenas pertenece a P mediante otra máquina.

El orden de los cuantificadores importa. En NP se permite que el certificado dependa de la entrada. Probar que una máquina concreta falla con el certificado vacío deja abierta la posibilidad de que otra máquina decida el lenguaje en tiempo polinómico. Para resolver la pregunta faltaría demostrar NP ⊆ P o exhibir un lenguaje de NP que quede fuera de P.

## Modelo y alcance

- Cada entrada y certificado es una lista de bits. Hay dos cintas de solo lectura y una de trabajo, infinitas en ambos sentidos, con blanco distinto de ambos bits. Los cabezales comienzan en la posición cero.
- El control tiene un número finito de estados. Cada transición lee tres símbolos y se detiene o escribe en la cinta de trabajo y desplaza los cabezales a lo sumo una posición. La tabla es una función entre tipos finitos y se fija antes de cuantificar sobre entradas.
- El coste es el número de consultas a la tabla, incluida la parada. El coste de evaluar el intérprete de Lean es otra magnitud. `none` significa que se agotó el presupuesto. Rechazar produce `some false`.
- Las cotas tienen forma c(n+1)^k con c y k naturales fijos. Para P se mide la entrada y la cinta de certificado comienza vacía. Para NP la longitud permitida del certificado se acota en función de la entrada y el verificador debe parar para **todo** par en tiempo polinómico en su longitud total.
- Se eligió una variante de máquina de Turing multicinta. El proyecto no formaliza la equivalencia con una biblioteca externa ni con cada formulación del [problema del Clay Mathematics Institute](https://www.claymath.org/millennium/p-vs-np/).

La idea metodológica tomada de [gln](GLN.md) es identificar la propiedad que debe conservar el cambio de representación. Aquí la igualdad de ejecuciones para todo presupuesto permite controlar simultáneamente la respuesta y el tiempo. No se importa gln ni se presupone la validez de sus teoremas.

## Comprobación local

Con Lean **4.34.1** y Lake, desde esta carpeta, ejecutar

```sh
lake build
lake env lean -DwarningAsError=true Audit.lean
```

Solo se usa la biblioteca incluida con Lean. El primer comando incluye cinco pruebas ejecutables sobre cintas, certificados y agotamiento de pasos. El segundo comprueba con `#guard_msgs` las dependencias de axiomas de 14 teoremas. También inspecciona las declaraciones de teorema del espacio de nombres `PvsNP`. Rechaza axiomas locales y dependencias distintas de `propext`, `Quot.sound` y `Classical.choice`. Es un control de las pruebas escritas, independiente de la cuestión de si las definiciones representan el problema deseado.
