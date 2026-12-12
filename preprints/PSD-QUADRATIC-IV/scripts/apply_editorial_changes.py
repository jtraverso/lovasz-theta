#!/usr/bin/env python3
"""Apply the author's final text edits without changing mathematical tokens."""
import argparse
import difflib
import hashlib
import json
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parent.parent
BASE = ROOT / 'source-baseline'
OUT = ROOT / '01_manuscript'
AUDIT = ROOT / '02_validation/editorial'

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def math_nodes(text):
    tree = json.loads(subprocess.run(['pandoc', '--from=markdown+tex_math_dollars+raw_tex+autolink_bare_uris-smart', '--to=json'], input=text, text=True, capture_output=True, check=True).stdout)
    out = []
    def walk(x):
        if isinstance(x, dict):
            if x.get('t') == 'Math':
                out.append(x['c'][1])
            for y in x.values():
                walk(y)
        elif isinstance(x, list):
            for y in x:
                walk(y)
    walk(tree)
    return out

def once(text, old, new):
    assert text.count(old) == 1, (old, text.count(old))
    return text.replace(old, new, 1)

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--require-final-links', action='store_true')
    args = parser.parse_args()
    cfg = json.loads((ROOT / 'release-links.json').read_text())
    final_links = all(cfg.get('companion_urls', {}).get(lang, '').startswith('https://github.com/jtraverso/lovasz-theta/blob/') for lang in ['en', 'es'])
    final_links = final_links and bool(re.fullmatch(r'[0-9a-f]{40}', cfg.get('freeze_commit') or ''))
    repository_url = cfg.get('repository_public_url')
    expected_repository_url = f'https://github.com/{cfg["github_repository"]}/tree/{cfg.get("target_tag")}/{cfg["repo_preprint_path"]}'
    final_links = final_links and bool(cfg.get('target_tag')) and repository_url == expected_repository_url
    if args.require_final_links and not final_links:
        raise SystemExit('Final public companion links and immutable freeze commit are required.')
    checks = [
        ('Lemma 2.6', r'\sqrt{d_{uB}d_{vB}}\,R^B_{uv}'),
        ('Lemma 3.1', r"c\,u'^Tw=1"),
        ('Theorem 4.3', r'\frac{q_{ef}}{z_ez_f}\,t^2'),
        ('Theorem 4.7, first vector', r'\sqrt{1-\theta}\,e+\sqrt\theta\,f'),
        ('Theorem 4.7, second vector', r'\sqrt\theta\,e-\sqrt{1-\theta}\,f'),
        ('Equation C.4', r'M_{C_4}(a,b,c,d),\;'),
        ('Equation C.8', r'\sqrt y\,e_2'),
        ('Appendix D.1', r'\sum_{e\in A,\,f\notin B}'),
    ]
    rows = []
    seq = []
    for lang in ['en', 'es']:
        name = f'paper-iv-preprint-1.0.1-{lang}.md'
        source = (BASE / name).read_text()
        text = source
        if lang == 'en':
            text = once(text, ' · Private author review', '')
            text = once(text, 'Its computability is verified; no polynomial bound for that extraction is asserted here.', 'The companion verifies computability of this extraction without bounding its running time.')
            text = once(text, ' Conjecture 7.1 and the questions explicitly left open in Section 7 remain open.', '')
            text = once(text, 'The rational book oracle bounds every denominator in $\\mathcal K$ by $2^{64(L+1)}$. Choose', 'The rational book oracle bounds every denominator in $\\mathcal K$ by $2^{64(L+1)}$. This bound follows from the fixed rational formulas of the two-leaf oracle, as recorded by `UnifiedPSD.BookValueScale.value_bits`. Choose')
        else:
            text = once(text, ' · Revisión privada del autor', '')
            text = once(text, 'Su computabilidad está verificada; no se afirma aquí una cota polinomial para esa extracción.', 'El companion verifica la computabilidad de esta extracción sin acotar su tiempo de ejecución.')
            text = once(text, ' La Conjetura 7.1 y las preguntas que la Sección 7 deja expresamente abiertas permanecen abiertas.', '')
            text = once(text, 'El oráculo racional de libros acota cada denominador de $\\mathcal K$ por $2^{64(L+1)}$. Elijamos', 'El oráculo racional de libros acota cada denominador de $\\mathcal K$ por $2^{64(L+1)}$. Esta cota se deduce de las fórmulas racionales fijas del oráculo de dos hojas, como registra `UnifiedPSD.BookValueScale.value_bits`. Elijamos')
        url = cfg.get('companion_urls', {}).get(lang)
        if url:
            text = once(text, f'](companion-{lang}.md)', f']({url})')
        if cfg.get('poisson_doi'):
            doi = cfg['poisson_doi']
            old = '[Versioned manuscript]' if lang == 'en' else '[Manuscrito versionado]'
            text = once(text, old, f'DOI: [{doi}](https://doi.org/{doi}). ' + old)
        if cfg.get('poisson_pdf_url') and cfg.get('poisson_release_url'):
            old_label = 'Versioned manuscript' if lang == 'en' else 'Manuscrito versionado'
            pdf_label = 'Published PDF' if lang == 'en' else 'PDF publicado'
            release_label = 'Release' if lang == 'en' else 'Publicación'
            old = f'[{old_label}](https://github.com/jtraverso/poisson-matchings/blob/v1.0/preprints/POISSON/01_manuscript/poisson-matchings-en.md)'
            new = f'[{pdf_label}]({cfg["poisson_pdf_url"]}). [{release_label}]({cfg["poisson_release_url"]})'
            text = once(text, old, new)
        doi = cfg.get('paper_iv_version_doi') or cfg.get('paper_iv_concept_doi')
        old_doi = '[Published Preprint 1.0 DOI: 10.5281/zenodo.25058093](https://doi.org/10.5281/zenodo.25058093)' if lang == 'en' else '[DOI del Preprint 1.0 publicado: 10.5281/zenodo.25058093](https://doi.org/10.5281/zenodo.25058093)'
        if doi:
            text = once(text, old_doi, f'DOI: [{doi}](https://doi.org/{doi})')
        elif cfg.get('paper_iv_omit_unpublished_doi'):
            text = once(text, old_doi + ' · ', '')
        if repository_url:
            old_repository_url = 'https://github.com/jtraverso/lovasz-theta/tree/main/preprints/PSD-QUADRATIC-IV'
            text = once(text, old_repository_url, repository_url)
        path = OUT / name
        path.write_text(text)
        m0, m1 = math_nodes(source), math_nodes(text)
        assert m0 == m1, f'Mathematical tokens changed in {lang}'
        tags = re.findall(r'\\tag\{([^}]+)\}', text)
        assert len(tags) == len(set(tags)) == 84
        headers = r'^\*\*(?:(?:Theorem|Lemma|Proposition|Corollary|Conjecture)|(?:Teorema|Lema|Proposición|Corolario|Conjetura))[^\n]*'
        assert re.findall(headers, text, re.M) == re.findall(headers, source, re.M)
        ack = '## Acknowledgments' if lang == 'en' else '## Agradecimientos'
        references = '## References' if lang == 'en' else '## Referencias'
        assert text[text.index(ack):text.index(references)] == source[source.index(ack):source.index(references)]
        spacing = [{'location': label, 'literal': literal, 'matches': text.count(literal)} for label, literal in checks]
        assert all(row['matches'] > 0 for row in spacing), spacing
        assert '**Remark (raw and convexified retention).**' in text if lang == 'en' else '**Observación (retención no convexificada y convexificada).**' in text
        assert '*Mathematical Programming* **210**(1) (2025), 761–792.' in text
        assert not re.search(r'(?<!\\)&#\d+;', text)
        assert '{{' not in text
        (AUDIT / f'final-editorial-{lang}.diff').write_text(''.join(difflib.unified_diff(source.splitlines(True), text.splitlines(True), fromfile=f'private-review/{name}', tofile=f'publication/{name}')))
        rows.append({'language': lang, 'source': str((BASE / name).relative_to(ROOT)), 'source_sha256': sha(BASE / name), 'output': str(path.relative_to(ROOT)), 'output_sha256': sha(path), 'equation_tags': len(tags), 'mathematical_expressions': len(m1), 'math_tokens_unchanged': True, 'named_statement_headers_unchanged': True, 'author_sections_unchanged': True, 'spacing_checks': spacing})
        seq.append(m1)
    assert seq[0] == seq[1], 'Bilingual mathematical expressions disagree.'
    receipt = {'status': 'PASS', 'public_links_status': 'PASS' if final_links else 'PENDING', 'edition': '1.0.1', 'publication_status': 'PUBLICATION_CANDIDATE_AWAITING_AUTHOR_MERGE', 'outputs': rows, 'bilingual_mathematics': 'IDENTICAL', 'script_sha256': sha(Path(__file__)), 'links_config_sha256': sha(ROOT / 'release-links.json')}
    receipt['public_links_scope'] = 'Absolute companion URLs pinned to the immutable source commit; Repository header URL configured for the final version tag.'
    receipt['doi_metadata'] = {'paper_iv': cfg.get('paper_iv_version_doi') or cfg.get('paper_iv_concept_doi'), 'poisson': cfg.get('poisson_doi')}
    receipt['doi_activation_asserted'] = False
    (AUDIT / 'EDITORIAL-VERIFICATION.json').write_text(json.dumps(receipt, ensure_ascii=False, indent=2) + '\n')
    en_path = OUT / 'paper-iv-preprint-1.0.1-en.md'
    en = en_path.read_text()
    statements = []
    for match in re.finditer(r'^\*\*((Theorem|Lemma|Proposition|Corollary|Conjecture)\s+([0-9A-Z]+\.\d+)[^\n]*?)\*\*', en, re.M):
        statements.append({'label': match[2] + ' ' + match[3], 'kind': match[2], 'number': match[3], 'title': match[1], 'line': en.count('\n', 0, match.start()) + 1, 'status': 'OPEN' if match[2] == 'Conjecture' else 'PROVED_IN_MANUSCRIPT'})
    statement_inventory = {'source':str(en_path.relative_to(ROOT)), 'source_sha256':sha(en_path), 'statement_headers_sha256':hashlib.sha256('\n'.join(row['title'] for row in statements).encode()).hexdigest(), 'count':len(statements), 'proved_count':sum(row['status'] == 'PROVED_IN_MANUSCRIPT' for row in statements), 'statements':statements}
    (ROOT / '02_validation/MANUSCRIPT-STATEMENTS.json').write_text(json.dumps(statement_inventory,indent=2)+'\n')
    print(json.dumps({k: receipt[k] for k in ['status', 'public_links_status', 'bilingual_mathematics']}))

if __name__ == '__main__':
    main()
