"""Enumerate the field-degree sets for labelled pairs on n<=7 letters.

Pure Python, independent of GAP and trace_orbits.py. Use Goursat's lemma
to reconstruct subgroups of S_n x S_n from the two projection groups.
"""
from collections import Counter, deque
from itertools import permutations, product
from math import factorial
import json
from pathlib import Path


def compose(a,b):
    return tuple(a[i] for i in b)


def cyclic_orders(table):
    orders = []
    for i in range(len(table)):
        j,k = i,1
        while j:
            j = table[i][j]
            k += 1
        orders.append(k)
    return orders


def subgroup(gens, table):
    queue,seen = [0],{0}
    while queue:
        row = table[queue.pop()]
        for g in gens:
            a = row[g]
            if a not in seen:
                queue.append(a)
                seen.add(a)
    return frozenset(seen)


def all_subgroups(t, conj):
    """Grow each conjugacy class representative by one more generator.

    The generator can be chosen modulo left multiplication by the old
    subgroup. The new group and all its conjugates are recorded immediately.
    """
    trivial = frozenset([0])
    data, todo = {trivial:()}, [trivial]
    while todo:
        H = todo.pop()
        unused = set(range(len(t))) - H
        while unused:
            g = unused.pop()
            unused.difference_update(t[h][g] for h in H)
            gens = data[H]+(g,)
            K = subgroup(gens,t)
            if K not in data:
                todo.append(K)
                for row in conj:
                    L = frozenset(row[h] for h in K)
                    data.setdefault(L, tuple(row[h] for h in gens))
    return data


def minimal_words(t, orders):
    """A generating list and one word for each element in those generators."""
    words, gens = {0:()}, []
    pair = []
    if len(t)>120:
        # A small generating pair cuts down the automorphism search.
        # Any choice is valid. Fall back to greedy generators if needed.
        from random import Random
        rng = Random(707)
        c = Counter(orders)
        zz = [tuple(rng.sample(range(1,len(t)),2)) for _ in range(150)]
        for a,b in sorted(zz,key=lambda v:c[orders[v[0]]]*c[orders[v[1]]]):
            if len(subgroup((a,b),t))==len(t):
                pair = [b,a]
                break
    while len(words)<len(t):
        g = pair.pop() if pair else max((i for i in range(len(t)) if i not in words), key=orders.__getitem__)
        gens.append(g)
        queue = deque(words)
        while queue:
            i = queue.popleft()
            for j,a in enumerate(gens):
                b = t[i][a]
                if b not in words:
                    words[b] = words[i]+(j,)
                    queue.append(b)
    return tuple(gens), tuple(words[i] for i in range(len(t)))


class Section:
    def __init__(self, U, N, T):
        # N is normal in U. Use the least numbered element of each coset.
        self.reps, labels = [], {}
        for a in sorted(U):
            if a not in labels:
                for b in N:
                    labels[T[a][b]] = len(self.reps)
                self.reps.append(a)
        self.table = [[labels[T[a][b]] for b in self.reps] for a in self.reps]
        self.orders = cyclic_orders(self.table)
        self.gens, self.words = minimal_words(self.table, self.orders)
        self.signature = tuple(sorted(self.orders))

    def isomorphisms(self, other):
        """Yield generator images of every isomorphism to the other quotient."""
        if self.signature!=other.signature:
            return
        t = other.table
        choices = [[i for i,d in enumerate(other.orders) if d==self.orders[a]]
                   for a in self.gens]
        for targets in product(*choices):
            if len(set(targets))!=len(targets):
                continue
            if len(targets)>1 and self.orders[self.table[self.gens[0]][self.gens[1]]] != other.orders[t[targets[0]][targets[1]]]:
                continue
            images = []
            for word in self.words:
                r = 0
                for j in word:
                    r = t[r][targets[j]]
                images.append(r)
            if len(set(images))!=len(t):
                continue
            if all(images[row[a]] == t[images[i]][b]
                   for i,row in enumerate(self.table) for a,b in zip(self.gens,targets)):
                yield tuple(zip((self.reps[j] for j in self.gens),
                                (other.reps[j] for j in targets)))


def degrees(gens, T, inv):
    # Operate on bijections by (a,b): f -> b f a^{-1}.
    unseen, sizes = set(range(len(T))), set()
    while unseen:
        queue, k = [unseen.pop()], 0
        while queue:
            x = queue.pop()
            k += 1
            for a,b in gens:
                y = T[T[b][x]][inv[a]]
                if y in unseen:
                    unseen.remove(y)
                    queue.append(y)
        sizes.add(k)
    return tuple(sorted(d for d in sizes if all(e==d or d%e for e in sizes)))


def census(n):
    elements = list(permutations(range(n)))
    position = {a:i for i,a in enumerate(elements)}
    T = [[position[compose(a,b)] for b in elements] for a in elements]
    inv = [row.index(0) for row in T]
    conj = [[T[T[x][y]][inv[x]] for y in range(len(T))] for x in range(len(T))]
    groups = all_subgroups(T,conj)
    sections,covered = [],set()
    big = []
    for U in groups:
        if U in covered:
            continue
        cls = {frozenset(row[a] for a in U) for row in conj}
        covered.update(cls)
        for N,gens in groups.items():
            if not N<=U or not all(conj[g][a] in N for g in groups[U] for a in gens):
                continue
            if len(U)//len(N)>=2520:
                # A7 and S7. Their automorphisms are all induced by S7.
                assert n==7 and len(N)==1 and len(cls)==1
                big.append(len(U))
                continue
            sections.append((len(cls),gens,Section(U,N,T),len(U)))
    assert covered==set(groups)
    tally, witnesses = Counter(),{}
    if n==7:
        assert sorted(big)==[2520,5040]
        tally[(1,)] += 2*5040
    for (i,N,A,m),(j,M,B,r) in product(sections,repeat=2):
        for common in A.isomorphisms(B):
            gens = tuple((a,0) for a in N)+tuple((0,b) for b in M)+common
            s = degrees(gens,T,inv)
            tally[s] += i*j
            key = (max(m,r),m*r,-len(A.table))
            if s not in witnesses or key<witnesses[s][0]:
                witnesses[s] = key, (m,r,len(A.table)), [(elements[a],elements[b]) for a,b in gens]
    assert set(tally)==set(witnesses)
    single = {s[0] for s in tally if len(s)==1}
    missing = {315,560,630} if n==7 else set()
    assert single=={i for i in range(1,factorial(n)+1) if factorial(n)%i==0}-missing
    return dict(n=n, groups=len(groups), labelled=sum(tally.values()),
                patterns=[dict(minima=list(s), weight=tally[s], orders=witnesses[s][1],
                               generators=witnesses[s][2]) for s in sorted(tally)])


def summarize(item):
    # The search may pick different isomorphic examples across runtimes.
    return (item["n"],item["groups"],item["labelled"],
            {tuple(r["minima"]):r["weight"] for r in item["patterns"]})


def persist(results, write):
    from check_trace_groups import check
    check(results)
    path = Path(__file__).with_name("trace-census.json")
    if write:
        path.write_text(json.dumps(results,indent=1)+"\n")
    else:
        old = json.loads(path.read_text())
        assert list(map(summarize,old))==list(map(summarize,results))
        print("All divisibility patterns and labelled counts reproduced.")


if __name__ == '__main__':
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true',help='regenerate trace-census.json')
    args = parser.parse_args()
    results = []
    for n in range(1,8):
        result = census(n)
        print(n,result["groups"],result["labelled"],len(result["patterns"]),flush=True)
        results.append(result)
    persist(results,args.write)
