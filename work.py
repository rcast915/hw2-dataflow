import json
import sys
import argparse
from collections import OrderedDict, deque, defaultdict

TERMINATORS = ('jmp', 'br', 'ret')

def form_blocks(body):
    cur_block = []
    for instr in body:
        if 'op' in instr:   # instruction
            cur_block.append(instr)
            if instr['op'] in TERMINATORS:
                yield cur_block
                cur_block = []
        else:               # label
            if cur_block:
                yield cur_block
            cur_block = [instr]
    if cur_block:
        yield cur_block

def block_map(blocks):
    out = OrderedDict()
    for block in blocks:
        if 'label' in block[0]:
            name = block[0]['label']
            block = block[1:]
        else:
            name = 'b{}'.format(len(out))
        out[name] = block
    return out

def get_cfg(name2block):
    """Return {block_name: [successor_block_names]}."""
    out = {}
    keys = list(name2block.keys())
    for i, (name, block) in enumerate(name2block.items()):
        last = block[-1]
        if last['op'] in ('jmp', 'br'):
            succ = last.get('labels', [])
        elif last['op'] == 'ret':
            succ = []
        else:
            if i == len(keys) - 1:
                succ = []
            else:
                succ = [keys[i + 1]]
        out[name] = succ
    return out

def preds_map(cfg):
    preds = {b: set() for b in cfg}
    for u, vs in cfg.items():
        for v in vs:
            preds[v].add(u)
    return preds

# ------------------------------
# Reaching Definitions Analysis
# ------------------------------
def _sorted_defs(defs_set):
    # defs are (block, idx, var). Sort by var, then block, then idx.
    return sorted(defs_set, key=lambda d: (d[2], d[0], d[1]))

def _sorted_exprs(exprs_set):
    # exprs are (op, (args...)). Sort by op then args tuple.
    return sorted(exprs_set, key=lambda e: (e[0], e[1]))


def reaching_definitions(name2block, cfg):
    # enumerate all definitions
    all_defs = []
    defs_by_var = defaultdict(set)
    for bname, block in name2block.items():
        for i, instr in enumerate(block):
            if 'dest' in instr:
                d = (bname, i, instr['dest'])
                all_defs.append(d)
                defs_by_var[instr['dest']].add(d)

    # GEN/KILL
    GEN, KILL = {}, {}
    for bname, block in name2block.items():
        gen = []
        last_def_for = {}
        for i, instr in enumerate(block):
            if 'dest' in instr:
                var = instr['dest']
                d = (bname, i, var)
                if var in last_def_for:
                    gen.remove(last_def_for[var])
                gen.append(d)
                last_def_for[var] = d
        GEN[bname] = set(gen)
        def_vars = {d[2] for d in GEN[bname]}
        kill = set()
        for x in def_vars:
            kill |= defs_by_var[x]
        kill -= GEN[bname]
        KILL[bname] = kill

    # Worklist algorithm
    preds = preds_map(cfg)
    IN, OUT = {}, {}
    for b in name2block:
        IN[b] = set()
        OUT[b] = set()

    work = deque(name2block.keys())
    while work:
        b = work.popleft()
        in_new = set().union(*(OUT[p] for p in preds[b])) if preds[b] else set()
        out_new = (in_new - KILL[b]) | GEN[b]
        if out_new != OUT[b]:
            OUT[b] = out_new
            IN[b] = in_new
            for s in cfg[b]:
                work.append(s)

    return IN, OUT

# ------------------------------
# Available Expressions Analysis
# ------------------------------
def is_expr(instr):
    if 'op' not in instr or 'args' not in instr:
        return False
    return instr['op'] in {'add','sub','mul','div','and','or','xor','eq','lt','le','gt','ge'}

def expr_of(instr):
    op = instr['op']
    args = tuple(instr.get('args', []))
    if op in {'add','mul','and','or','xor','eq'}:
        args = tuple(sorted(args))
    return (op, args)

def available_expressions(name2block, cfg):
    # Universe of expressions
    U = set()
    vars_of_expr = {}
    for block in name2block.values():
        for instr in block:
            if is_expr(instr):
                e = expr_of(instr)
                U.add(e)
                vars_of_expr[e] = set(instr.get('args', []))

    # GEN/KILL
    GEN, KILL = {}, {}
    for bname, block in name2block.items():
        gen = set()
        defined = set()
        for instr in block:
            if is_expr(instr):
                e = expr_of(instr)
                if not vars_of_expr[e] & defined:
                    gen.add(e)
            if 'dest' in instr:
                defined.add(instr['dest'])
        kill = {e for e in U if vars_of_expr.get(e, set()) & defined}
        GEN[bname] = gen
        KILL[bname] = kill

    # Worklist algorithm
    preds = preds_map(cfg)
    IN, OUT = {}, {}
    entry = next(iter(name2block))
    for b in name2block:
        IN[b] = set() if b == entry else set(U)
        OUT[b] = set()

    work = deque(name2block.keys())
    while work:
        b = work.popleft()
        if preds[b]:
            in_new = set(U)
            for p in preds[b]:
                in_new &= OUT[p]
        else:
            in_new = IN[b]
        out_new = (in_new | GEN[b]) - KILL[b]
        if out_new != OUT[b]:
            OUT[b] = out_new
            IN[b] = in_new
            for s in cfg[b]:
                work.append(s)

    return IN, OUT, U

# ------------------------------
# Driver
# ------------------------------
if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--reach", action="store_true", help="Reaching Definitions")
    parser.add_argument("--avail", action="store_true", help="Available Expressions")
    args = parser.parse_args()

    prog = json.load(sys.stdin)
    for func in prog["functions"]:
        name2block = block_map(form_blocks(func["instrs"]))
        cfg = get_cfg(name2block)
        entry = next(iter(name2block))

        print("digraph {} {{".format(func['name']))
        for name in name2block:
            print("  {};".format(name))
        for name, succs in cfg.items():
            for succ in succs:
                print("  {} -> {};".format(name, succ))
        print("}")

        if args.reach:
            IN, OUT = reaching_definitions(name2block, cfg)
            print("Reaching Definitions:")
            for b in name2block:  # preserves block order
                print(f"  {b}:")
                print(f"    IN:  {_sorted_defs(IN[b])}")
                print(f"    OUT: {_sorted_defs(OUT[b])}")


        if args.avail:
            IN, OUT, U = available_expressions(name2block, cfg)
            print("Available Expressions:")
            print(f"  Universe: {_sorted_exprs(U)}")
            for b in name2block:
                print(f"  {b}:")
                print(f"    IN:  {_sorted_exprs(IN[b])}")
                print(f"    OUT: {_sorted_exprs(OUT[b])}")
