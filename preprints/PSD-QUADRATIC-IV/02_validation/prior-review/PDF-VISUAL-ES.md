# Inspección visual de los PDF en español

Fecha: 10 de diciembre de 2026. Edición: Paper IV, Preprint 1.0, revisión privada.

## Resultado

**PASS para circulación privada.** No se observaron recortes, texto superpuesto, fórmulas fuera de los márgenes, etiquetas de ecuación desplazadas, glifos ausentes ni defectos que impidan leer los documentos en las imágenes inspeccionadas. La inspección combinó las miniaturas de las 49 páginas del manuscrito con ampliaciones de 13 páginas clave y las cuatro páginas completas de la compilación final del companion. No equivale a una lectura ampliada línea a línea de las 49 páginas.

La paridad matemática EN/ES y los recuentos de 1466 expresiones y 86 etiquetas fueron comunicados por la auditoría principal; no se recalcularon como parte de esta revisión visual.

## Imágenes realmente abiertas

Todas las rutas siguientes corresponden a `/workspace/scratch/39dee16d8649/visual/`.

### Manuscrito: vista general de las 49 páginas

| Archivo | Cobertura observada |
|---|---|
| `es-sheet-1.jpg` | Páginas 1–12, miniaturas |
| `es-sheet-2.jpg` | Páginas 13–24, miniaturas |
| `es-sheet-3.jpg` | Páginas 25–36, miniaturas |
| `es-sheet-4.jpg` | Páginas 37–48, miniaturas |
| `es-sheet-5.jpg` | Página 49, miniatura; el resto de la cuadrícula está vacío |

La vista general muestra márgenes, numeración, flujo de párrafos y distribución de títulos coherentes. No aparecen páginas vacías accidentales ni objetos que invadan el pie. La segunda tabla continúa de la página 32 a la 33; su continuación se inspeccionó en miniatura.

### Manuscrito: páginas ampliadas

| Imagen | Elementos revisados |
|---|---|
| `es-page-01.png` | Título, autor, metadatos, resumen, apertura y primera fórmula |
| `es-page-25.png` | Figura 1: ejes, leyenda, curva, línea de 7/8, anotación del umbral y pie |
| `es-page-32.png` | Cierre de la clasificación, Tabla 1, comienzo de la Tabla 2 y nombres Lean |
| `es-page-35.png` | Figura 2: cuatro grafos, rótulos, pie actualizado de la casa; §8.2 y apertura del Apéndice A |
| `es-page-41.png` | Transición al Apéndice C, lema de soporte diagonal y (C.1)–(C.2) |
| `es-page-42.png` | Reducción a tres ramas, parámetros, fórmulas largas y vectores |
| `es-page-43.png` | Matrices, reducción de la casa y cota superior exacta |
| `es-page-44.png` | Identidad del cuadrado, testigo explícito, raíces y potencias; apertura del Apéndice D |
| `es-page-45.png` | Dualidad y desigualdades (D.1)–(D.3); argumento del pentágono |
| `es-page-46.png` | Esquinas y sumas del pentágono, distinción con el dominio convexificado y (D.4)–(D.7) |
| `es-page-47.png` | Reducción de soporte, (D.8)–(D.9), igualdad de constantes y clasificación de bloques |
| `es-page-48.png` | Final del Apéndice D, agradecimientos, declaración de IA y comienzo de referencias |
| `es-page-49.png` | Continuación de referencias, enlaces, líneas finales y numeración |

Las figuras son legibles y sus pies están actualizados: la casa figura con el valor exacto demostrado y W₄ conserva su estado abierto. La Tabla 1 cabe dentro de sus columnas. El comienzo de la Tabla 2 utiliza saltos en identificadores largos sin superposición; su continuación conserva la cabecera en la vista general. Las ecuaciones examinadas, incluidas matrices, radicales, cocientes y etiquetas, quedan dentro del área de texto. Los enlaces largos de la bibliografía se distribuyen entre líneas sin invadir el margen.

Los textos ingleses conservados dentro de algunas expresiones matemáticas son compatibles con la decisión de preservar literalmente la matemática para la paridad EN/ES; no se consideran un defecto de renderizado.

### Companion final: cuatro páginas ampliadas

| Imagen | Elementos revisados |
|---|---|
| `companion-final-es-1.png` | Portada integrada, apertura, tabla de componentes formalizados y nombres de declaraciones |
| `companion-final-es-2.png` | Polinomios del gem, intervalo, nombres Lean, enunciado del máximo escalar de la casa y funciones auxiliares |
| `companion-final-es-3.png` | Tres identidades, testigo por coordenadas, normas, no aristas, objetivo y sección completa de alcance sobre grafos |
| `companion-final-es-4.png` | Tabla de 220 declaraciones/163 teoremas, dependencias, comandos, límites de la verificación y párrafo final |

**PASS de la compilación final de cuatro páginas.** No se observaron problemas de glifos, tablas, fórmulas ni bloques de comandos. Los identificadores y hashes largos se parten sin salir del área de texto. El apéndice de reproducción empieza limpiamente en la cuarta página y su párrafo final queda dentro de ella, con espacio suficiente antes del pie.

También se habían abierto las cinco imágenes anteriores, `companion-es-1.png` a `companion-es-5.png`. En esa compilación, una quinta página contenía solo el párrafo final de tres líneas. El ajuste de espaciado entre párrafos resolvió esa observación sin reducir el cuerpo de letra ni alterar el contenido. La cobertura vigente es la de las cuatro imágenes `companion-final-es-*.png` enumeradas arriba.

## Límites de esta revisión

Se revisaron las imágenes enumeradas, sin modificar las fuentes. La revisión visual no ejecutó Lean, no verificó enlaces externos y no sustituyó la auditoría matemática ni la comparación estructural EN/ES. Un intento de cargar a la vez las páginas 45–49 excedió el límite de salida; las cinco se volvieron a abrir en grupos pequeños y se inspeccionaron correctamente antes de emitir este informe.
