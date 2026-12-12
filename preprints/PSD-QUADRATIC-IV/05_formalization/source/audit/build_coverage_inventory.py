from pathlib import Path
import re, json, hashlib, collections

BASE = Path('/workspace/scratch/39dee16d8649')
PKG = BASE / 'final-preprint-20261210/package'
OUT = BASE / 'formal-closure-20261210/audit'
MANUSCRIPT = PKG / '01_manuscript/paper-iv-preprint-1.0-en.md'
text = MANUSCRIPT.read_text()
manifest = json.loads((PKG / '05_formalization/source/declaration-manifest.json').read_text())
known = {d['name']: d for d in manifest['declarations']}

# Each row: id | status | actual existing declaration suffixes | missing claims | dependencies.
rows = r'''
A|PARTIAL|GraphAllocation.supported_common_budget_principle|Canonical graph decomposition from arbitrary R; both locality endpoints with actual graph constants, endpoint attainment and edgeless cases|2.7,2.8,2.9
B|PARTIAL|HouseCertificate.house_scalar_maximum_from_sos,HouseScalar.house_coordinate_objective,GemPositiveRoot.gemH_irrational_of_nonneg_root|Rational algorithm and polynomial bit-complexity; chordal equivalence; global graph reductions for house and gem|3.4,3.5,3.6
C|PARTIAL|C4Gram.c4_gram_seven_eighths_poisson,C4Gram.c4_sharp_gram_witness,RetentionCertificates.c5_four_edge_nonneg|Powered C4 curve, continuity, strict monotonicity and unique threshold; C5/K2m graph laws; finite-threshold equivalence and locality|4.6,4.7,4.8,5.1
2.1|PARTIAL|AllocationPrinciple.endpoint_indicator_moment,AllocationPrinciple.allocated_barycenter,MatchingGenerating.categorical_inclusion_exact,MatchingGenerating.categorical_marginal|Explicit matching-indexed endpoint-product identity (2.1), reducing vertex-demand products using disjoint endpoint sets|FOUNDATIONS
2.2|FULL|MatchingGenerating.glueFinitePoissonLaw,MatchingGenerating.gluedState_matching,AllocationPrinciple.allocatedPoissonLaw||
2.3|PARTIAL|MatchingGenerating.generating_eq_inclusion,MatchingGenerating.gluedState_conditional_product|Degree-by-degree comparison for the same output law; multinomial/factorial identity; local homogeneous bounds transported to the global law|2.1,2.2
2.4|PARTIAL|PoissonRankTwo.c4_poisson_iff_capacity|Explicit deterministic marginal vectors, their mixture, and nonadmissibility as a theorem about the marginal set|FOUNDATIONS,4.5
2.5|PARTIAL|C4Gram.c4_poisson_downward,C4Gram.c4ThinnedLaw|General graph-law compactness/closedness; thinning and restriction with zero coordinates; admitted factors form a closed initial interval attaining kappa; edgeless case|FOUNDATIONS
2.6|PARTIAL|GramSplit.exists_unit_gram_cut_split,AllocationPrinciple.heterogeneous_rpow_budget,BlockComposition.rpow_edge_factorization|Canonical block/leaf recursion and extraction of all PSD pieces; normalization with zero diagonal; exact edge ownership and factorization for the extracted family|FOUNDATIONS,BLOCKS
2.7|PARTIAL|GraphAllocation.exists_supported_signed_selection|Graph optimum and induced-subgraph heredity; exact block-assignment identity; both directions of universal-rationality locality|2.6,BLOCK_ASSIGNMENT,FOUNDATIONS
2.8|PARTIAL|GraphAllocation.supported_common_budget_principle,AllocationPrinciple.heterogeneous_rpow_budget|Extract local matrices/budgets from each arbitrary R; canonical graph edge/law adapters; necessity by extension/restriction; attained endpoints and empty family|2.2,2.5,2.6,FOUNDATIONS
2.9|OPEN||Exact graph kappa as finite minimum of block constants, with empty-family convention|2.5,2.8
3.1|OPEN||Two-sphere maximum and two-coordinate support for arbitrary signed coefficients; eigenvector/rank-one perturbation, two-equality LP support reduction, degeneracies and repeated diagonal entries|FOUNDATIONS
3.2|OPEN||Book Gram-to-two-sphere reduction; elliptope support formula and rational reconstruction; finite oracle enumeration and polynomial bit complexity including m=0|3.1,BOOK_GEOMETRY,ELLIPTOPE_ORACLE
3.3|OPEN||Convex-hull equality from support functions; rank-two generation of E3; explicit PSD lift, zero blocks and size bound|3.2,ELLIPTOPE_ORACLE
3.4|OPEN||Correct block dynamic program; rational optimum and optimal squared vector; checked Paper II matching-polytope input; polynomial running time and bit lengths|3.2,2.6,BLOCK_ASSIGNMENT,PAPER_II_MATCHING_POLYTOPE
3.5|PARTIAL|GemPositiveRoot.gemH_irrational_of_nonneg_root|Chordal/2-tree/book structural equivalence; graph K4 and gem irrational objectives; full equivalence for every rational weight vector|3.4,A.1,FOUNDATIONS,CHORDAL_STRUCTURE
3.6|PARTIAL|HouseCertificate.house_scalar_maximum_from_sos,HouseCertificate.house_scalar_equality_iff,HouseScalar.house_coordinate_unit_norms,HouseScalar.house_coordinate_nonedges,HouseScalar.house_coordinate_objective,HouseScalar.houseV_irrational|Upper bound for every house matrix via finite-branch reduction; supported-matrix realization of the coordinate witness; equality with graph maximum|C.1,C.2,FOUNDATIONS
4.1|PARTIAL|BookPoisson.book_power_one_third_poisson,BookPoisson.lawOfTotalMass|Graph-level book adapter and exact kappa; triangle sharpness upper bound for every exponent; bridge endpoint one|FOUNDATIONS,2.5
4.2|OPEN||Weighted compatibility inequality for every graph with matching number at most two, including zero mass and compression/support argument|FOUNDATIONS
4.3|PARTIAL|PoissonRankTwo.pair_mass_le_of_product_bound,PoissonRankTwo.c4_poisson_iff_capacity|General graph pair-mass necessity and construction; compatibility bound; unordered disjoint pairs, all empty and zero cases|4.2,FOUNDATIONS
4.4|PARTIAL|PoissonRankTwo.c4_quadratic_bound,PoissonRankTwo.quadratic_envelope_le_exp|Rational feasible solution of the general rational pair polytope; rational matching-law masses; all homogeneous bounds for every law with matching number at most two|4.3,RATIONAL_POLYTOPE
4.5|FULL|PoissonRankTwo.c4_poisson_iff_capacity,PoissonRankTwo.c4State_complete,PoissonRankTwo.c4State_is_matching||
4.6|PARTIAL|C4Gram.c4_budget_seven_eighths_poisson,C4Gram.c4_gram_seven_eighths_poisson,C4Gram.c4_sharp_gram_witness,PoissonRankTwo.c4_no_law_above_retention|Graph/matching-polytope endpoint wrappers identifying all inputs with four-coordinate/Gram representations; definition-level kappa_2(C4)=7/8|FOUNDATIONS,4.5
4.7|PARTIAL|C4Gram.c4Rotation_unit,C4Gram.c4Rotation_nonedges,C4Gram.c4Rotation_squares,PoissonRankTwo.c4_poisson_iff_capacity|Exact curve for every real r>=2 and both formulas; analytic critical-point classification, threshold and maximizer uniqueness; continuity and strict monotonicity; rational enclosure|2.5,4.5,4.6,4.7_ANALYTIC_CORE,B.1
4.8|PARTIAL|RetentionCertificates.c5_four_edge_nonneg,RetentionCertificates.c5_full_support_nonneg,RetentionCertificates.c5_half_cube_nonneg,RetentionCertificates.k2m_three_column_nonneg|Graph-to-slack reduction and all dual tests for C5; K2m row compression and global law; all-exponent thinning and sharp constants/thresholds|4.3,4.7,APP_D1,APP_D2,APP_D3
4.9|OPEN||Classification of 2-connected triangle-free blocks with matching number at most two; exact assembled constant and cases|2.9,4.8,APP_D4
4.10|OPEN||MGF substitution, exponential Markov/Chernoff tail estimate with bounded weights; zero mean and boundary cases|FOUNDATIONS
5.1|PARTIAL|MatchingGenerating.categorical_inclusion_exact,MatchingGenerating.generating_le_product_of_inclusion,BookPoisson.unit_inner_rpow_le_sq|Reciprocal proposals from every triangle-free matrix using Bessel budgets; homogeneous bounds; triangle obstruction; closed exponent interval, attained infimum and block maximum|2.5,2.9,FOUNDATIONS
5.2|OPEN||Independent exponential clocks and exact race marginals; activity compression, read-two Holder and conditional moments; same-law Poisson inequality, thinning, tau(x), zero input and universal half-retention|2.5,FOUNDATIONS,EXPONENTIAL_RACES,READ_TWO_HOLDER
5.3|PARTIAL|GraphAllocation.supported_common_budget_principle|Combine the actual rational algorithm, exact local constants and homogeneous global law on the stated block family|3.4,2.8,2.3,4.1,4.6,4.8
5.4|OPEN||Uniform all-ones clique reduction; odd/even constants and attaining laws; actual checked Poisson-series endpoints including theta_s/transcendence; K4/K5 and bridge cases|2.5,4.3,POISSON_SERIES_CONSTANTS
5.5|OPEN||Clique monotonicity under extension/restriction; largest-block formula; arithmetic cases including transcendence|2.9,5.4
A.1|PARTIAL|GemAlgebra.gem_objective_le,GemPositiveRoot.gemP_existsUnique_nonneg_root,GemPositiveRoot.gemH_irrational_of_nonneg_root|Arbitrary gem Gram-to-spectral reduction; attaining graph realization at the root; global maximum of H; equality with graph optimum|APP_A1,APP_A2,APP_A3,APP_A4,FOUNDATIONS
A.2|FULL|GemPositiveRoot.gemP_existsUnique_nonneg_root,GemPositiveRoot.gemP_nonneg_root_bracket,GemPositiveRoot.gemP_nonneg_root_value_bracket,GemPositiveRoot.gemH_irrational_of_nonneg_root||
B.1|OPEN||Kernel-checked analytic-series remainders and power/derivative enclosures; exact certificate evaluation; connection to global threshold theorem|4.7_ANALYTIC_CORE,APP_B1,APP_B2
C.1|OPEN||Two-coordinate support with arbitrary diagonal coupling D0, degeneracies and repeated diagonal entries|3.1
C.2|OPEN||Every house representation reduced to orthogonal coordinates including t=1; classification/attainment of all coordinate branches for arbitrary real weights|C.1,3.2,PAPER_II_MATCHING_POLYTOPE,FOUNDATIONS
'''

notes = {
 '2.1':'The independent-product engine and one-edge identity are present; the exact printed matching-indexed endpoint still needs a wrapper.',
 '2.2':'Complete finite-state construction: exact marginals, normalization, matching support and every nonnegative test. Legitimate local-law inputs are not the global conclusion. This theorem does not extract inputs from an arbitrary graph matrix.',
 '2.3':'A pointwise exponential product inequality does not by itself imply homogeneous coefficient bounds.',
 '2.5':'The published thinning construction is specialized to the square.',
 '2.6':'One Hilbert cut split and scalar budget estimates do not prove the finite recursive graph theorem.',
 '4.1':'The all-exponent lower-bound law is complete at the Gram-coordinate level; sharpness and the graph endpoint are not.',
 '4.3':'Only the square specialization of the if-and-only-if is in the published companion.',
 '4.5':'The seven canonical states are verified complete and are matchings; the four-coordinate capacity endpoint is exact.',
 '4.6':'The substantive numerical sharpness law and Gram witness are already proved. PARTIAL records the missing graph/optimum statement wrappers, not a suspected mathematical failure.',
 'A.2':'The printed claim is exactly scalar; no global maximality or graph-optimum premise is needed.',
 'B.1':'The exact Python certificate is evidence outside Lean; it does not itself constitute a kernel-checked theorem about r0.'
}

def parse(row):
 ident,status,decls,missing,deps = row.split('|')
 names = ['UnifiedPSD.'+d for d in decls.split(',') if d]
 assert all(n in known for n in names), [n for n in names if n not in known]
 return ident, {'status':status,'existing_declarations':[{'name':n,'kind':known[n]['kind'],'source':known[n]['source']} for n in names], 'missing':[s.strip() for s in missing.split(';') if s.strip()], 'depends_on':[d for d in deps.split(',') if d], 'review_note':notes.get(ident,'')}

mapping=dict(parse(row) for row in rows.strip().splitlines())
# Numbered appendix labels must precede the single-letter main-theorem alternative.
pattern=re.compile(r'^\*\*(Main Theorem|Theorem|Lemma|Proposition|Corollary|Example) ((?:[A-Z]|\d+)\.\d+|[A-Z])\b([^\n]*?)\*\*', re.M)
entries=[]
for match in pattern.finditer(text):
 kind,ident,title=match.groups()
 assert ident in mapping, ident
 candidates=[len(text)]
 for marker in ['**Proof.**','\n###']:
  j=text.find(marker,match.end())
  if j>=0: candidates.append(j)
 nxt=pattern.search(text,match.end())
 if nxt:candidates.append(nxt.start())
 excerpt=text[match.start():min(candidates)].strip()
 entries.append({'id':ident,'kind':kind,'title':title.strip(' .()'),'manuscript_line':text[:match.start()].count('\n')+1,'statement_excerpt':excerpt,'statement_sha256':hashlib.sha256(excerpt.encode()).hexdigest(),**mapping[ident]})
assert {e['id'] for e in entries}==set(mapping),set(mapping)-{e['id'] for e in entries}

auxrows=r'''
FOUNDATIONS|PARTIAL|GraphAllocation.SupportedCorrelation,PoissonRankTwo.FinitePoissonLaw,BlockComposition.matchingSupport|Canonical graph edge/matching types; PSD/Gram equivalence, induced restriction and identity extension; Q_r, Phi, universal rationality, P, A_r, kappa, thresholds and attainment|
BLOCKS|OPEN||Finite canonical blocks, edge ownership, inducedness, block tree/leaf recursion, bridges and isolated vertices|
DETERMINISTIC_SELECTION|FULL|GraphAllocation.allocatedMatrix_supported,GraphAllocation.allocatedMatrix_barycenter,GraphAllocation.exists_supported_signed_selection||2.1
BLOCK_ASSIGNMENT|PARTIAL|GraphAllocation.exists_supported_signed_selection|Both inequalities of finite maximum identity (2.7) for arbitrary R; induced selected-subgraph optima and direct-sum realization|2.6,FOUNDATIONS
BOOK_GEOMETRY|OPEN||Two extra orthogonal coordinates and every book realization; exact signed objective reduction to two spheres|
ELLIPTOPE_ORACLE|OPEN||Exact support formula for arbitrary real coefficients, boundary/zero cases; rational reconstruction and fixed-size arithmetic cost|
RATIONAL_POLYTOPE|OPEN||Rational feasible point or vertex of a nonempty bounded rational polytope via a checked constructive theorem|
CHORDAL_STRUCTURE|OPEN||Graph-theoretic structure of K4-free chordal blocks and induced gem in non-book 2-trees|
APP_A1|OPEN||Projection and Gram/spectral constraints derived from every feasible gem representation|
APP_A2|PARTIAL|GemAlgebra.gem_pair_sum_lower,GemAlgebra.gem_singular_sum_lower,GemAlgebra.gem_cross_bound,GemAlgebra.gem_objective_le|All scalar hypotheses derived from actual gem data, including singular boundary cases|APP_A1
APP_A3|OPEN||Attaining gem root realization, norms/nonedges/objective and supported matrix|
APP_A4|PARTIAL|GemPolynomial.gemQ_gemH_eq_zero,GemPositiveRoot.gemP_strictMonoOn_nonneg,GemPositiveRoot.gemH_irrational_of_nonneg_root|Global H maximization on the true feasible parameter interval|A.2
APP_B1|OPEN||Log/exp series with directed rational remainder inequalities and all power/derivative enclosures|
APP_B2|OPEN||Lean certificate evaluation and global-threshold connection|APP_B1,4.7_ANALYTIC_CORE
APP_C3|FULL|HouseCertificate.house_global_sos,HouseCertificate.house_upper_from_sos,HouseCertificate.house_scalar_maximum_from_sos,HouseCertificate.house_scalar_equality_iff,HouseScalar.house_coordinate_unit_norms,HouseScalar.house_coordinate_nonedges,HouseScalar.house_coordinate_objective||
APP_D1|OPEN||Finite LP duality/cap elimination; extreme cells; binary vertices for bipartite compatibility and all-half exception for C5|4.3
APP_D2|PARTIAL|RetentionCertificates.c5_four_edge_nonneg,RetentionCertificates.c5_half_cube_nonneg,RetentionCertificates.c5_full_support_nonneg|All path-minor and total-budget constraints from C5 PSD matrices; exhaust binary tests; produce one law; all-exponent thinning and convexified counterexample|APP_D1,PAPER_II_MATCHING_POLYTOPE,2.5
APP_D3|PARTIAL|RetentionCertificates.k2m_three_column_nonneg|Bessel row/column budgets; convex row compression for every m; all support cases and exact square-curve reduction; reverse bound|APP_D1,4.7,2.5
APP_D4|OPEN||Odd-cycle and bipartite matching/cover arguments giving C5 or K2m, with graph isomorphisms|BLOCKS
RPOW_COUNTEREXAMPLE|OPEN||Two-edge path Gram realization for 0<r<2, powered sum>1 and matching obstruction|FOUNDATIONS
C4_CONVEXIFIED|PARTIAL|C4Gram.c4_budget_seven_eighths_poisson,C4Gram.c4_sharp_gram_witness|H_r(C4)=matching polytope for all r>=2 and its constant 7/8|PAPER_II_MATCHING_POLYTOPE,4.6,4.7
4.7_ANALYTIC_CORE|OPEN||Derivative sign classification, unique critical pair/threshold, both curve formulas, maximizer classification and strict monotonicity|4.5,2.5
EXPONENTIAL_RACES|OPEN||No ties, winner probabilities, minima, conditional first/second moments and empty conflict sets|
READ_TWO_HOLDER|OPEN||General finite read-two product-integral estimate and exact application to conditioned local minima|
PAPER_II_MATCHING_POLYTOPE|OPEN||Locate actual checked graph/Gram endpoint in Paper II or prove it here; prose citations are not Lean dependencies|
POISSON_SERIES_CONSTANTS|OPEN||Read and integrate actual Poisson-series Lean endpoints for odd/even optimal laws, theta_s and transcendence; bridge definitions without extra axioms|
'''
aux=[]
for row in auxrows.strip().splitlines():
 ident,data=parse(row)
 aux.append({'id':ident,'kind':'Essential unnumbered proof component',**data})
for e in aux:
 if e['id']=='APP_C3':e['review_note']='FULL only for scalar identity/bound/equality and literal coordinate equations. The global house reduction remains C.2 OPEN.'
 if e['id']=='DETERMINISTIC_SELECTION':e['review_note']='Complete for supplied local supported matrices and budgets. Existence/extraction of that family is a separate obligation.'

scan=[]
for f in sorted((PKG/'05_formalization/source/lean').rglob('*.lean')):
 for n,line in enumerate(f.read_text().splitlines(),1):
  if re.match(r'^\s*(axiom\s|constant\s)',line) or re.search(r'\b(sorry|admit)\b',line):
   scan.append({'file':str(f.relative_to(PKG)),'line':n,'text':line.strip()})

requirements=[
 'Exact Lean endpoints for every proved manuscript claim, including main results, auxiliary claims, appendix arguments and algorithmic complexity.',
 'Canonical graph/matrix/law definitions and all normalization, extension, restriction and zero/empty cases.',
 'No sorry, admit, sorryAx, new mathematical axioms, imported unproved mathematical conclusions, or hypotheses equivalent to the target conclusion.',
 'Clean build of the exact final source tree and transitive axiom audit of every endpoint; only propext, Classical.choice and Quot.sound.',
 'Independent semantic audit of hypotheses, quantifiers and conclusions; successful compilation alone is insufficient.',
 'Pinned and reproduced dependencies, source hashes/logs and a checked theorem-to-manuscript map.',
 'Transparent publication correction preserving historical tags/assets; complete the new verified edition before claiming full formal coverage.'
]
critical=[
 'FOUNDATIONS/BLOCKS -> 2.5/2.6 -> BLOCK_ASSIGNMENT -> 2.7/2.8/2.9 -> Main A.',
 '3.1/ELLIPTOPE_ORACLE -> 3.2/3.3 -> 3.4 with bit complexity and Paper II input; CHORDAL_STRUCTURE plus graph K4/gem/house endpoints -> 3.5/3.6 -> Main B.',
 '4.2 -> 4.3/4.4 -> APP_D1; C4 analytic core -> 4.7/B.1; APP_D2/D3/D4 -> 4.8/4.9; reciprocal proposals, Bessel, closure and locality -> 5.1 -> Main C.',
 'Homogeneous composition, Chernoff, local-minimum/Finner and clique Poisson/transcendence remain separate release obligations even after Main A–C compile.'
]
result={
 'audit_date':'2026-12-10','scope':'Semantic coverage review of the published Paper IV v1.0; no new Lean execution performed by this audit agent',
 'repository':'jtraverso/lovasz-theta','release_tag':'paper-iv-v1.0','release_commit':'42bb920360ece109f8959f82b72b53eae06855a9',
 'manuscript_path':'preprints/PSD-QUADRATIC-IV/01_manuscript/paper-iv-preprint-1.0-en.md','manuscript_sha256':hashlib.sha256(MANUSCRIPT.read_bytes()).hexdigest(),
 'source_inventory':{k:manifest[k] for k in ['audited_declaration_count','kind_counts','axiom_union']},
 'coverage_rule':{'FULL':'Complete printed endpoint at its stated mathematical level; graph statements require graph adapters, not only scalar certificates.','PARTIAL':'Relevant formal components exist, but a printed assertion, domain adapter, direction or quantifier is absent.','OPEN':'No equivalent Lean endpoint found in the published companion. Any proof located elsewhere must be read, integrated and checked.','counts_are_not_percentage':'Main theorems summarize later results; supporting obligations overlap. No completion percentage can be inferred from these counts.','historical_build':'The source manifest records a previous successful build. This audit does not execute a new build.'},
 'named_results':entries,'essential_components':aux,'named_result_counts':dict(collections.Counter(e['status'] for e in entries)),
 'release_gate':'BLOCKED: manuscript coverage is incomplete','release_requirements':requirements,'lexical_placeholders_or_axioms_scan':scan,'critical_path':critical,
 'paper_iii_dependency_warning':'The published FORMAL-SCOPE-REPORT.md records only PaperIII/TriangleScalar.lean and PaperIII/PrismThreshold.lean in the previously inspected Paper III tree. Recursive block extraction, classification and algorithms were not imported. Locate a later checked proof or develop the dependency here. This agent did not independently re-audit Paper III.',
 'poisson_reuse_lead':'Parent located formalization/Poisson/{GeneralMassOptimum,GeneralMassLaw,ContactTranscendence,LindemannBasic,LindemannAlgebraic,Odd,FinalConstruction,FinalMinimax,ReleaseMass}.lean in jtraverso/poisson-matchings, formalization tree b9d4c7a31324cc89ae54b5217abd3cc300a435a1. This is a reuse lead, not yet an integrated Paper IV theorem.'
}
OUT.mkdir(parents=True,exist_ok=True)
(OUT/'MANUSCRIPT-LEAN-COVERAGE.json').write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n')
report=['# Paper IV — auditoría completa de cobertura Lean','','**Estado: BLOQUEADO para una publicación con formalización completa.** Este informe revisa correspondencia semántica; no ejecuta una compilación nueva.','','Fuente: paper-iv-v1.0, commit 42bb920360ece109f8959f82b72b53eae06855a9.','','## Criterio','','- **FULL:** endpoint impreso completo, al nivel matemático que afirma.','- **PARTIAL:** existen piezas formales, pero faltan conclusiones, adaptadores, direcciones o cuantificadores.','- **OPEN:** no se encontró un endpoint equivalente en el companion publicado.','','Los estados no son porcentajes. Los Main Theorems repiten resultados posteriores y las dependencias se superponen. Las 259 declaraciones y 195 teoremas describen el inventario publicado, no la proporción de afirmaciones del manuscrito formalizadas.','','## Enunciados principales y numerados','','| Resultado | Línea | Estado | Faltante principal |','|---|---:|---|---|']
for e in entries:
 description='; '.join(e['missing']) or e['review_note']
 report.append(f"| {e['kind']} {e['id']} | {e['manuscript_line']} | **{e['status']}** | {description.replace('|','/')} |")
report+=['','## Componentes esenciales adicionales','','| Componente | Estado | Faltante |','|---|---|---|']
for e in aux:
 description='; '.join(e['missing']) or e['review_note']
 report.append(f"| {e['id']} | **{e['status']}** | {description.replace('|','/')} |")
report+=['','## Correspondencia de declaraciones','','El JSON adjunto identifica por resultado los nombres reales, tipos y archivos de las declaraciones existentes, las conclusiones faltantes, dependencias y el hash del enunciado impreso. Todos los nombres citados existen en el manifest publicado.','','## Camino crítico','']+['- '+s for s in critical]
report+=['','## Dependencias externas','','El informe formal publicado advierte que el árbol inspeccionado de Paper III tiene únicamente dos módulos escalares (TriangleScalar y PrismThreshold), que no aportan la extracción recursiva de bloques. Esta auditoría no vuelve a auditar Paper III; identifica la necesidad de localizar una fuente formal posterior o demostrar ese paso aquí.','','El input de Paper II y los resultados de la serie Poisson requieren conectar declaraciones reales. El padre localizó un desarrollo Poisson completo con módulos de óptimos generales y trascendencia (véase el lead exacto en JSON); su existencia no sustituye la lectura, integración y compilación de los adaptadores de Paper IV.','','Los enunciados algorítmicos afirman tiempo polinomial en bits. Probar solo existencia de un óptimo racional no cubre esa parte.','','## Puerta de publicación','']+['- '+s for s in requirements]
report+=['','## Controles realizados','',f'- {len(entries)} enunciados principales/numerados; incluido Example 2.4, que afirma un contraejemplo.',f'- {len(aux)} componentes esenciales adicionales.', '- Conjecture 7.1 y §7 son preguntas de investigación, no resultados que se afirmen demostrados.', '- Todos los identificadores Lean citados fueron contrastados con el manifest publicado.',f'- Coincidencias léxicas de sorry/admit/axiom/constant: {len(scan)}. Este escaneo textual no sustituye la auditoría transitiva.', '- No se modificaron fuentes congeladas, manuscrito, tags, assets ni ningún repositorio remoto.','','## Conclusión','','El freeze existente es íntegro pero parcial. Volver a compilarlo, renombrarlo o aumentar el conteo de lemas no elimina los faltantes de cobertura.','']
(OUT/'MANUSCRIPT-LEAN-COVERAGE.md').write_text('\n'.join(report))
print(json.dumps({'named_results':len(entries),'status_counts':result['named_result_counts'],'essential_components':len(aux),'placeholder_scan':len(scan)},ensure_ascii=False))
