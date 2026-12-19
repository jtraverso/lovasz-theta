#!/usr/bin/env python3
"""Apply the Preprint 1.0.2 editorial changes to the 1.0.1 texts without changing mathematical tokens.

The inputs in source-baseline/ are byte copies of the published 1.0.1 manuscripts
(tag paper-iv-v1.0.1). The 1.0.2 edition changes only the edition header, the
DOI, the repository and companion links, one attribution sentence in Section 6
and one appended reference. The 1.0.1 transformation from the private review
texts is preserved in the paper-iv-v1.0.1 tag.
"""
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
PREVIOUS = '1.0.1'
EDITION = '1.0.2'
OPENAI_COMMIT = 'd8a83e95f2784780115951f4e26343f0de305676'

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def math_nodes(text):
    tree = json.loads(subprocess.run(['pandoc', '--from=markdown+tex_math_dollars+raw_tex+autolink_bare_uris-smart', '--to=json'], input=text, text=True, capture_output=True, check=True, encoding='utf-8').stdout)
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

def read(path):
    return path.read_text(encoding='utf-8')

def write(path, text):
    path.write_text(text, encoding='utf-8', newline='\n')

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--require-final-links', action='store_true')
    args = parser.parse_args()
    cfg = json.loads(read(ROOT / 'release-links.json'))
    base = f'https://github.com/{cfg["github_repository"]}/blob/'
    final_links = all(cfg.get('companion_urls', {}).get(lang, '').startswith(base + (cfg.get('freeze_commit') or '-') + '/' + cfg['repo_preprint_path'] + '/05_formalization/companion-') for lang in ['en', 'es'])
    final_links = final_links and bool(re.fullmatch(r'[0-9a-f]{40}', cfg.get('freeze_commit') or ''))
    repository_url = cfg.get('repository_public_url')
    expected_repository_url = f'https://github.com/{cfg["github_repository"]}/tree/{cfg.get("target_tag")}/{cfg["repo_preprint_path"]}'
    final_links = final_links and cfg.get('target_tag') == 'paper-iv-v' + EDITION and repository_url == expected_repository_url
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
    old_doi = '10.5281/zenodo.25058093'
    doi = cfg['paper_iv_version_doi']
    concept = cfg['paper_iv_concept_doi']
    old_repository_url = 'https://github.com/jtraverso/lovasz-theta/tree/paper-iv-v1.0.1/preprints/PSD-QUADRATIC-IV'
    reference = {
        'en': f'21. OpenAI. *openai/math*. Lean source repository, commit `{OPENAI_COMMIT}`. Apache License 2.0. [Repository](https://github.com/openai/math/tree/{OPENAI_COMMIT}).\n',
        'es': f'21. OpenAI. *openai/math*. Repositorio de fuentes Lean, commit `{OPENAI_COMMIT}`. Licencia Apache 2.0. [Repositorio](https://github.com/openai/math/tree/{OPENAI_COMMIT}).\n',
    }
    rows = []
    seq = []
    for lang in ['en', 'es']:
        source_path = BASE / f'paper-iv-preprint-{PREVIOUS}-{lang}.md'
        name = f'paper-iv-preprint-{EDITION}-{lang}.md'
        source = read(source_path)
        text = source
        if lang == 'en':
            text = once(text, 'Preprint 1.0.1 · December 12, 2026  \n', 'Preprint 1.0.2 · December 19, 2026  \n')
            text = once(text, 'and records source and compiled-object hashes.\n',
                        'and records source and compiled-object hashes. Four modules of the companion adapt Lean code from openai/math [21] (Apache License 2.0) and carry its authorship and license notice.\n')
            old_link = 'https://github.com/jtraverso/lovasz-theta/blob/6b69e4838e5e7d8d45680404d9a174fc4eefe6a1/preprints/PSD-QUADRATIC-IV/05_formalization/companion-en.md'
        else:
            text = once(text, 'Preprint 1.0.1 · 12 de diciembre de 2026  \n', 'Preprint 1.0.2 · 19 de diciembre de 2026  \n')
            text = once(text, 'y registra los hashes de las fuentes y los objetos compilados.\n',
                        'y registra los hashes de las fuentes y los objetos compilados. Cuatro módulos del companion adaptan código Lean de openai/math [21] (licencia Apache 2.0) y llevan su aviso de autoría y licencia.\n')
            old_link = 'https://github.com/jtraverso/lovasz-theta/blob/6b69e4838e5e7d8d45680404d9a174fc4eefe6a1/preprints/PSD-QUADRATIC-IV/05_formalization/companion-es.md'
        url = cfg.get('companion_urls', {}).get(lang)
        if url:
            text = once(text, f']({old_link})', f']({url})')
        versions, this_version = ('all versions', 'this version') if lang == 'en' else ('todas las versiones', 'esta versión')
        text = once(text, f'DOI: [{old_doi}](https://doi.org/{old_doi}) · ', f'DOI: [{concept}](https://doi.org/{concept}) ({versions}) · {this_version}: [{doi}](https://doi.org/{doi}) · ')
        if repository_url:
            text = once(text, old_repository_url, repository_url)
        assert text.endswith('(2017).\n')
        text += reference[lang]
        path = OUT / name
        write(path, text)
        m0, m1 = math_nodes(source), math_nodes(text)
        assert m0 == m1, f'Mathematical tokens changed in {lang}'
        tags = re.findall(r'\\tag\{([^}]+)\}', text)
        assert len(tags) == len(set(tags)) == 84
        assert tags == re.findall(r'\\tag\{([^}]+)\}', source)
        headers = r'^\*\*(?:(?:Theorem|Lemma|Proposition|Corollary|Conjecture)|(?:Teorema|Lema|Proposición|Corolario|Conjetura))[^\n]*'
        assert re.findall(headers, text, re.M) == re.findall(headers, source, re.M)
        ack = '## Acknowledgments' if lang == 'en' else '## Agradecimientos'
        references = '## References' if lang == 'en' else '## Referencias'
        assert text[text.index(ack):text.index(references)] == source[source.index(ack):source.index(references)]
        assert text[text.index(references):].startswith(source[source.index(references):])
        spacing = [{'location': label, 'literal': literal, 'matches': text.count(literal)} for label, literal in checks]
        assert all(row['matches'] > 0 for row in spacing), spacing
        assert '**Remark (raw and convexified retention).**' in text if lang == 'en' else '**Observación (retención no convexificada y convexificada).**' in text
        assert '*Mathematical Programming* **210**(1) (2025), 761–792.' in text
        assert not re.search(r'(?<!\\)&#\d+;', text)
        assert '{{' not in text
        write(AUDIT / f'edition-1.0.2-{lang}.diff', ''.join(difflib.unified_diff(source.splitlines(True), text.splitlines(True), fromfile=f'1.0.1/{source_path.name}', tofile=f'1.0.2/{name}')))
        rows.append({'language': lang, 'source': str(source_path.relative_to(ROOT).as_posix()), 'source_sha256': sha(source_path), 'output': str(path.relative_to(ROOT).as_posix()), 'output_sha256': sha(path), 'equation_tags': len(tags), 'mathematical_expressions': len(m1), 'math_tokens_unchanged': True, 'math_token_comparison': 'pandoc --from=markdown+tex_math_dollars+raw_tex+autolink_bare_uris-smart --to=json; ordered list of Math nodes of 1.0.1 and 1.0.2 is identical', 'named_statement_headers_unchanged': True, 'equation_tags_unchanged': True, 'author_sections_unchanged': True, 'previous_references_unchanged': True, 'spacing_checks': spacing})
        seq.append(m1)
    assert seq[0] == seq[1], 'Bilingual mathematical expressions disagree.'
    receipt = {'status': 'PASS', 'public_links_status': 'PASS' if final_links else 'PENDING', 'edition': EDITION, 'previous_edition': PREVIOUS, 'publication_status': 'PREPARED_UNPUBLISHED_AWAITING_AUTHOR_MERGE', 'outputs': rows, 'bilingual_mathematics': 'IDENTICAL', 'pandoc': subprocess.run(['pandoc', '--version'], capture_output=True, text=True, check=True).stdout.splitlines()[0], 'script_sha256': sha(Path(__file__)), 'links_config_sha256': sha(ROOT / 'release-links.json')}
    receipt['changes'] = ['Edition header: Preprint 1.0.2, December 19, 2026', 'DOI: concept DOI ' + concept + ' (all versions), with the version DOI ' + doi + ' as a secondary identifier', 'Repository link: tag paper-iv-v1.0.2, path preprints/PAPER_IV', 'Companion link pinned to the immutable commit of the 1.0.2 formal companion', 'Section 6: one sentence on the four modules adapted from openai/math', 'References: entry 21 (openai/math) appended; entries 1-20 unchanged']
    receipt['public_links_scope'] = 'Absolute companion URLs pinned to the immutable 1.0.2 companion commit; Repository header URL configured for the final version tag.'
    receipt['doi_metadata'] = {'paper_iv': doi, 'paper_iv_concept': cfg.get('paper_iv_concept_doi'), 'paper_iv_previous_version': cfg.get('paper_iv_previous_version_doi'), 'poisson': cfg.get('poisson_doi')}
    receipt['doi_activation_asserted'] = False
    write(AUDIT / 'EDITORIAL-VERIFICATION.json', json.dumps(receipt, ensure_ascii=False, indent=2) + '\n')
    en_path = OUT / f'paper-iv-preprint-{EDITION}-en.md'
    en = read(en_path)
    statements = []
    for match in re.finditer(r'^\*\*((Theorem|Lemma|Proposition|Corollary|Conjecture)\s+([0-9A-Z]+\.\d+)[^\n]*?)\*\*', en, re.M):
        statements.append({'label': match[2] + ' ' + match[3], 'kind': match[2], 'number': match[3], 'title': match[1], 'line': en.count('\n', 0, match.start()) + 1, 'status': 'OPEN' if match[2] == 'Conjecture' else 'PROVED_IN_MANUSCRIPT'})
    statement_inventory = {'source':str(en_path.relative_to(ROOT).as_posix()), 'source_sha256':sha(en_path), 'statement_headers_sha256':hashlib.sha256('\n'.join(row['title'] for row in statements).encode()).hexdigest(), 'count':len(statements), 'proved_count':sum(row['status'] == 'PROVED_IN_MANUSCRIPT' for row in statements), 'statements':statements}
    write(ROOT / '02_validation/MANUSCRIPT-STATEMENTS.json', json.dumps(statement_inventory,indent=2)+'\n')
    print(json.dumps({k: receipt[k] for k in ['status', 'public_links_status', 'bilingual_mathematics']} | {'expressions': [r['mathematical_expressions'] for r in rows]}))

if __name__ == '__main__':
    main()
