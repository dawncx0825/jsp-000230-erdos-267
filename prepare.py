"""Materialize selected lemmas from Colin Snyder's public verification bundle.

The upstream source remains external. No terminal theorem or previous sieve
is part of the dependency. The intervals below are inclusive and 1-based.
"""
from pathlib import Path
from hashlib import sha256
from urllib.request import urlopen
import sys

REV = '4f915a323443bfb1709a6805a013812016dca88a'
URL = (f'https://raw.githubusercontent.com/williamjblair/lean-proofs/{REV}/'
       'starfleet/erdos-267/Research/Solution.lean')
DIGEST = '68cdf6d9873bfac243e4501c95d7b73dd0072f31b0c4610dc224ac09349aee02'
raw = Path(sys.argv[1]).read_bytes() if len(sys.argv) > 1 else urlopen(URL, timeout=90).read()
if sha256(raw).hexdigest() != DIGEST:
    raise SystemExit('Unexpected upstream source digest')
lines = raw.decode().splitlines(keepends=True)
directory = Path(__file__).resolve().parent / 'JSP230' / 'Library'
directory.mkdir(exist_ok=True)
def extract(name, *chunks):
    content = f'/- Colin Snyder, Star Fleet Math. Extracted locally from {URL} -/\n'
    for chunk in chunks:
        if isinstance(chunk, str):
            content += chunk + '\n'
        else:
            start, stop = chunk
            content += ''.join(lines[start-1:stop]) + '\n'
    path = directory / (name + '.lean')
    if not path.exists() or path.read_text() != content:
        path.write_text(content)

end = 'end Research'
extract('Windows', (1,106), end, (2382,4516), end, (6167,6184), end,
        (11478,11496), (13743,13863))
extract('Deletion', 'import JSP230.Library.Windows', (14472,15047),
        (15106,15336), (15347,15372), end, (15511,15619), end, (15724,15972))
