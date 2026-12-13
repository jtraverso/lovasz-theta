#!/usr/bin/env python3
"""Fill companion figures only from matching complete audit/export receipts."""
import argparse
import difflib
import json
from pathlib import Path
import re
from apply_editorial_changes import math_nodes, once, sha

ROOT = Path(__file__).resolve().parent.parent

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--formal-root', type=Path, required=True)
    args = parser.parse_args()
    formal = args.formal_root.resolve()
    paths = {
        'selected': formal / 'audit/FINAL-FREEZE-RECEIPT.json',
        'catalog': formal / 'audit/export/EXPORT-VERIFICATION.json',
        'client': formal / 'audit/export/public-client-receipt.json',
        'kernel': formal / 'audit/export/kernel-export-receipt.json',
        'manuscript': formal / 'audit/MANUSCRIPT-EXPORT-RECEIPT.json',
    }
    receipts = {name: json.loads(path.read_text()) for name, path in paths.items()}
    for name, data in receipts.items():
        assert data['status'] == 'PASS', name
    selected, catalog, client, kernel = (receipts[name] for name in ['selected','catalog','client','kernel'])
    assert selected['unique_endpoints'] >= 625
    assert selected['unexpected_axioms'] == [] and selected['errors'] == []
    assert 'CensusFixture' not in catalog['module_declaration_counts']
    assert catalog['public_proofs'] > 0
    assert catalog['catalog_sha256'] == client['catalog_sha256'] == kernel['catalog_sha256']
    assert catalog['scope_sha256'] == client['scope_sha256'] == kernel['scope_sha256']
    assert catalog['public_name_sequence_sha256'] == client['public_name_sequence_sha256']
    assert catalog['public_proofs'] == client['public_proofs']
    assert catalog['public_theorems'] == client['public_theorems']
    manuscript = receipts['manuscript']
    assert manuscript['public_endpoints'] == selected['unique_endpoints']
    assert manuscript['kinds'] == selected['endpoint_kinds']
    assert manuscript['missing_or_private_endpoints'] == []
    index = formal / 'audit/export/all-proofs-index.jsonl'
    proof_names = {json.loads(line)['name'] for line in index.read_text().splitlines() if line}
    required = {
        'UnifiedPSD.ConcreteGraphExecutionScale.optimize_value_denominator_sharp',
        'UnifiedPSD.BinaryGraphOptimizer.run_correct',
        'UnifiedPSD.BookValueScale.value_bits',
    }
    assert required <= proof_names, required - proof_names
    values = {
        'SELECTED_ENDPOINTS': selected['unique_endpoints'],
        'SELECTED_THEOREMS': selected['endpoint_kinds']['theorem'],
        'SELECTED_DEFINITIONS': selected['endpoint_kinds']['definition'],
        'LOCAL_MODULES': selected['local_modules'],
        'ADDITIONAL_ENDPOINTS': selected['additional_unique_endpoints'],
        'CATALOG_DECLARATIONS': catalog['declarations'],
        'CATALOG_THEOREMS': catalog['theorems'],
        'CATALOG_PROOFS': catalog['proofs'],
        'PUBLIC_PROOFS': catalog['public_proofs'],
        'PRIVATE_PROOFS': catalog['private_proofs'],
        'EXPORT_SCOPE_MODULES': catalog['module_count'],
    }
    rows = []
    for lang in ['en','es']:
        baseline = ROOT / f'source-baseline/companion-{lang}.md'
        source = baseline.read_text()
        text = source
        for key, value in values.items():
            if '{{' + key + '}}' in text:
                text = once(text, '{{' + key + '}}', str(value))
        if lang == 'en':
            text = once(text, '**Private author review · December 12, 2026.**', '**Preprint 1.0.1 · December 12, 2026.**')
            old = '**Draft status: the new optimization and export gates are pending.** The verified historical baseline is commit `233c05b73ec9a1133dd8772bc888ac7ec5dc1032`; the fields below will be populated from the new receipts.'
            new = '**Formal freeze verified.** The selected audit, complete declaration export, and independent public-import client pass on the pinned sources. The receipts below identify their exact scope and artifacts.'
            text = once(text, old, new)
            text = once(text, ' Conjecture 7.1 and the explicitly open research questions remain open.', '')
            text = once(text, 'Its computability is formalized; no polynomial extraction bound is asserted for that separate construction.', 'The companion verifies computability of this extraction without bounding its running time.')
            text = once(text, 'Reused libraries and generated helpers are included in this census.', f'The export scope comprises {catalog["module_count"]} local source modules, including reused libraries and generated helpers.')
            text = once(text, '- [Exact selected endpoint types](../../audit/FINAL-ENDPOINTS.json)', '- [Exact selected endpoint types](../../audit/FINAL-ENDPOINTS.json)\n- [Manuscript public-export receipt](../../audit/MANUSCRIPT-EXPORT-RECEIPT.json)\n- [Complete manuscript API after public import](../../audit/export/MANUSCRIPT-EXPORTED-API.md)')
        else:
            text = once(text, '**Revisión privada del autor · 12 de diciembre de 2026.**', '**Preprint 1.0.1 · 12 de diciembre de 2026.**')
            old = '**Estado del borrador: los nuevos controles de optimización y exportación están pendientes.** La base histórica verificada es el commit `233c05b73ec9a1133dd8772bc888ac7ec5dc1032`; los campos siguientes se completarán desde los nuevos recibos.'
            new = '**Freeze formal verificado.** La auditoría seleccionada, la exportación completa de declaraciones y el cliente independiente de importación pública pasan sobre las fuentes fijadas. Los recibos siguientes identifican su alcance y sus artefactos exactos.'
            text = once(text, old, new)
            text = once(text, ' La Conjetura 7.1 y las preguntas de investigación expresamente abiertas permanecen abiertas.', '')
            text = once(text, 'Su computabilidad está formalizada; no se afirma una cota polinomial de extracción para esa construcción separada.', 'El companion verifica la computabilidad de esta extracción sin acotar su tiempo de ejecución.')
            text = once(text, 'El censo incluye las bibliotecas reutilizadas y los auxiliares generados.', f'El alcance de exportación comprende {catalog["module_count"]} módulos fuente locales, incluidas las bibliotecas reutilizadas y los auxiliares generados.')
            text = once(text, '- [Tipos exactos de los endpoints seleccionados](../../audit/FINAL-ENDPOINTS.json)', '- [Tipos exactos de los endpoints seleccionados](../../audit/FINAL-ENDPOINTS.json)\n- [Recibo de exportación pública del manuscrito](../../audit/MANUSCRIPT-EXPORT-RECEIPT.json)\n- [API completa del manuscrito tras importación pública](../../audit/export/MANUSCRIPT-EXPORTED-API.md)')
        text = text.replace('](../../audit/', '](source/audit/')
        assert '{{' not in text
        assert math_nodes(source) == math_nodes(text)
        links = re.findall(r'\]\(([^)]+)\)', text)
        for url in links:
            if url.startswith('source/audit/'):
                assert (formal / url.removeprefix('source/')).is_file(), url
        destination = ROOT / f'05_formalization/companion-{lang}.md'
        destination.write_text(text)
        (ROOT / f'02_validation/editorial/final-companion-{lang}.diff').write_text(''.join(difflib.unified_diff(source.splitlines(True), text.splitlines(True), fromfile=f'private-review/companion-{lang}.md', tofile=f'publication/companion-{lang}.md')))
        rows.append({'language':lang,'source':str(baseline.relative_to(ROOT)),'source_sha256':sha(baseline),'output':str(destination.relative_to(ROOT)),'output_sha256':sha(destination),'mathematical_tokens_unchanged':True})
    receipt = {'status':'PASS','values':values,'source_receipts':{name:{'path':str(path.relative_to(formal)),'sha256':sha(path)} for name,path in paths.items()},'outputs':rows,'script_sha256':sha(Path(__file__))}
    (ROOT / '02_validation/editorial/COMPANION-VERIFICATION.json').write_text(json.dumps(receipt,indent=2)+'\n')
    print(json.dumps({'status':'PASS','values':values}))

if __name__ == '__main__':
    main()
