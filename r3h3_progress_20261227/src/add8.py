from graphs import add
from pathlib import Path
import sys
for f in sys.argv[1:]:
    n,seed=map(int,Path(f).stem.split('_')[1:])
    E=[tuple(map(int,l.split())) for l in Path(f).read_text().splitlines()]
    if E:
        add(f'Rand8_{n}',n,E,8,'randomized_backtracking',seed)
