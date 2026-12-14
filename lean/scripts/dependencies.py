"""Check Graft source imports for cycles before any direct Lean imports."""
from pathlib import Path
import re
import sys


def dependencies(targets):
    root = Path(__file__).resolve().parent.parent
    ordered = {}
    seen = {}
    active = []

    def check(mod):
        if mod in ordered:
            return
        if mod in active:
            path = ' → '.join(active[active.index(mod):] + [mod])
            raise SystemExit(f'Circular import in {path}')
        lower = mod.casefold()
        if lower in seen and seen[lower] != mod:
            raise SystemExit(f'Conflicting module names {seen[lower]} and {mod}')
        seen[lower] = mod
        source = root / (mod.replace('.', '/') + '.lean')
        if not source.exists():
            raise SystemExit(f'Missing source {source}')
        active.append(mod)
        for dep in re.findall(r'^(?:public\s+)?(?:meta\s+)?import\s+(Graft(?:\.\w+)+)',
                              source.read_text(), re.M):
            check(dep)
        active.pop()
        ordered[mod] = source

    for name in targets:
        check(name.removesuffix('.lean').replace('/', '.'))
    return list(ordered)


if __name__ == '__main__':
    files = sys.argv[1:] or [str(s) for s in Path('Graft').rglob('*.lean')]
    order = dependencies(files)
    print(f'Checked {len(order)} Graft modules in dependency order')
    print(' '.join(order))

