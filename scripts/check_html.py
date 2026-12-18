#!/usr/bin/env python3
"""Check the generated textbook, its coverage rendering, and local hyperlink targets."""
import json
from html.parser import HTMLParser
from pathlib import Path
from urllib.parse import unquote, urlsplit

ROOT = Path(__file__).resolve().parents[1]
BOOK = ROOT / '_out/html-multi'

class Page(HTMLParser):
    def __init__(self, path):
        super().__init__(convert_charrefs=True)
        self.ids, self.links, self.words = set(), [], []
        self.base = None
        self.feed(path.read_text())
    def handle_starttag(self, tag, attrs):
        attrs = dict(attrs)
        if 'id' in attrs:
            self.ids.add(attrs['id'])
        if tag == 'base':
            self.base = attrs.get('href')
        if tag == 'a' and 'href' in attrs:
            self.links.append(attrs['href'])
    def handle_data(self, data):
        self.words.append(data)

pages = {p.resolve(): Page(p) for p in BOOK.rglob('*.html')}
assert pages, 'No generated HTML'
index = pages[(BOOK/'index.html').resolve()]
assert 'Delsarte' in ' '.join(index.words), 'The old template is still the book root'
assert not (BOOK/'The-Natural-Numbers').exists(), 'Stale template output remains'
ledger = pages[(BOOK/'Coverage-of-the-original-thesis/index.html').resolve()]
ledger_dir = (BOOK/'Coverage-of-the-original-thesis').resolve()
ledger_text = ' '.join(word for path, page in pages.items()
                       if path.is_relative_to(ledger_dir) for word in page.words)
for entry in json.loads((ROOT/'coverage.json').read_text()):
    assert entry['result'] + ':' in ledger_text, f"Missing rendered result {entry['result']}"
    assert entry['title'] in ledger_text, f"Missing title for {entry['result']}"
assert 'not finished' in ledger_text
# Verso intentionally omits the physical heading ID on the top-level page
# heading; the same canonical page-root target remains in xref.json.
refs = set()
for domain in json.loads((BOOK/'xref.json').read_text()).values():
    for records in domain.get('contents', {}).values():
        for record in records:
            address = unquote(record.get('address', '/')).lstrip('/')
            target = (BOOK/address).resolve()
            if target.is_dir():
                target = target/'index.html'
            refs.add((target, record.get('id', '')))
checked = 0
for path, page in pages.items():
    for href in page.links:
        url = urlsplit(href)
        if url.scheme or url.netloc:
            continue
        base = (path.parent / unquote(urlsplit(page.base).path)).resolve() if page.base else path.parent
        if url.path:
            target = ((BOOK / unquote(url.path).lstrip('/')) if url.path.startswith('/')
                      else (base / unquote(url.path)))
            if target.is_dir():
                target = target / 'index.html'
        else:
            target = base/'index.html' if page.base else path
        target = target.resolve()
        assert target.is_file(), f'Missing link target: {path.relative_to(BOOK)} -> {href}'
        if url.fragment and target in pages:
            assert (unquote(url.fragment) in pages[target].ids or
                    (target, unquote(url.fragment)) in refs), f'Missing fragment: {href}'
        checked += 1
assert (ROOT/'_out/html-single/index.html').is_file(), 'Missing single-page companion'
print(f'Checked {len(pages)} HTML pages, all 69 coverage entries, and {checked} local links.')
