#!/usr/bin/env python3
"""Apply the Preprint 1.0.2 companion changes, checking figures against the complete audit/export receipts.

The inputs in source-baseline/ are byte copies of the published 1.0.1 companions
(tag paper-iv-v1.0.1); the 1.0.1 placeholder filling is preserved in that tag.
"""
import argparse
import difflib
import json
from pathlib import Path
import re
from apply_editorial_changes import math_nodes, once, sha

ROOT = Path(__file__).resolve().parent.parent
ATTRIBUTION = {
    'en': 'Four modules, `BinaryOddMincut`, `BinaryTerminalMincut`, `BinaryRecursiveEval`, and `BinaryRecursiveInvariant`, adapt Lean code from [openai/math](https://github.com/openai/math) (commit `d8a83e95f2784780115951f4e26343f0de305676`; upstream authors: OpenAI; Apache License 2.0). Each carries the upstream authorship and license notice in its source header.',
    'es': 'Cuatro módulos, `BinaryOddMincut`, `BinaryTerminalMincut`, `BinaryRecursiveEval` y `BinaryRecursiveInvariant`, adaptan código Lean de [openai/math](https://github.com/openai/math) (commit `d8a83e95f2784780115951f4e26343f0de305676`; autores originales: OpenAI; licencia Apache 2.0). Cada uno lleva en la cabecera de su fuente el aviso de autoría y licencia de origen.',
}
BOOK = {
    'en': "For Proposition 3.2, the book oracle also has its own proof in Mathlib's `Turing.TM2` model through the `PolyComputes` programs of openai/math: `BinaryBookPadded.run_computes` gives its polynomial-time computability, and `BinaryBookPadded.run_realized` shows that, on the binary encoding of rational book data, its output records one pair of the two-padded coordinates realized by a supported correlation matrix that attains the maximum of the book objective.",
    'es': 'Para la Proposición 3.2, el oráculo de libros tiene además una demostración propia en el modelo `Turing.TM2` de Mathlib mediante los programas `PolyComputes` de openai/math: `BinaryBookPadded.run_computes` da su computabilidad en tiempo polinomial y `BinaryBookPadded.run_realized` muestra que, sobre la codificación binaria de datos racionales del libro, su salida registra un par de las coordenadas con doble relleno realizado por una matriz de correlación soportada que alcanza el máximo del objetivo del libro.',
}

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
        'UnifiedPSD.BinaryBookPadded.run_realized',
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
        source = baseline.read_text(encoding='utf-8')
        text = source
        for key, value in values.items():
            if '{{' + key + '}}' in text:
                text = once(text, '{{' + key + '}}', str(value))
        if lang == 'en':
            text = once(text, '# Paper IV — formal companion to Preprint 1.0.1\n', '# Paper IV — formal companion to Preprint 1.0.2\n')
            text = once(text, '**Preprint 1.0.1 · December 12, 2026.**', '**Preprint 1.0.2 · December 19, 2026.**')
            text = once(text, 'the compiler, and the pinned package versions.\n', 'the compiler, and the pinned package versions.\n\n' + ATTRIBUTION['en'] + '\n')
            text = once(text, 'numerical height bound, or real matrix as input.\n', 'numerical height bound, or real matrix as input. ' + BOOK['en'] + '\n')
        else:
            text = once(text, '# Paper IV — companion formal del Preprint 1.0.1\n', '# Paper IV — companion formal del Preprint 1.0.2\n')
            text = once(text, '**Preprint 1.0.1 · 12 de diciembre de 2026.**', '**Preprint 1.0.2 · 19 de diciembre de 2026.**')
            text = once(text, 'el compilador y las versiones fijadas de los paquetes.\n', 'el compilador y las versiones fijadas de los paquetes.\n\n' + ATTRIBUTION['es'] + '\n')
            text = once(text, 'una cota numérica de altura ni una matriz real.\n', 'una cota numérica de altura ni una matriz real. ' + BOOK['es'] + '\n')
        text = text.replace('](../../audit/', '](source/audit/')
        assert '{{' not in text
        assert math_nodes(source) == math_nodes(text)
        links = re.findall(r'\]\(([^)]+)\)', text)
        for url in links:
            if url.startswith('source/audit/'):
                assert (formal / url.removeprefix('source/')).is_file(), url
        destination = ROOT / f'05_formalization/companion-{lang}.md'
        destination.write_text(text, encoding='utf-8', newline='\n')
        (ROOT / f'02_validation/editorial/edition-1.0.2-companion-{lang}.diff').write_text(''.join(difflib.unified_diff(source.splitlines(True), text.splitlines(True), fromfile=f'1.0.1/companion-{lang}.md', tofile=f'1.0.2/companion-{lang}.md')), encoding='utf-8', newline='\n')
        rows.append({'language':lang,'source':baseline.relative_to(ROOT).as_posix(),'source_sha256':sha(baseline),'output':destination.relative_to(ROOT).as_posix(),'output_sha256':sha(destination),'mathematical_tokens_unchanged':True})
    receipt = {'status':'PASS','edition':'1.0.2','previous_edition':'1.0.1','values':values,'source_receipts':{name:{'path':path.relative_to(formal).as_posix(),'sha256':sha(path)} for name,path in paths.items()},'outputs':rows,'script_sha256':sha(Path(__file__))}
    (ROOT / '02_validation/editorial/COMPANION-VERIFICATION.json').write_text(json.dumps(receipt,indent=2)+'\n')
    print(json.dumps({'status':'PASS','values':values}))

if __name__ == '__main__':
    main()
