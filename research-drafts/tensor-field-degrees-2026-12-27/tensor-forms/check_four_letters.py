"""Independent word and finite nilpotent checks for four-letter-words.tex."""

from collections import Counter
from itertools import combinations, permutations, product
from math import comb
from random import Random


PRIME = 7
LETTERS = tuple(range(4))
MERGERS = tuple(combinations(LETTERS, 2))


def require(condition, description):
    if not condition:
        raise AssertionError(description)


def reduce_word(letters):
    result = []
    for x, sign in letters:
        if result and result[-1] == (x, -sign):
            result.pop()
        else:
            result.append((x, sign))
    return tuple(result)


def inverse(word):
    return tuple((x, -sign) for x, sign in reversed(word))


def multiply(*words):
    return reduce_word(letter for word in words for letter in word)


def commutator(left, right):
    return multiply(left, right, inverse(left), inverse(right))


def delta(x, y):
    return ((x, 1), (y, -1))


def read(word, mapper):
    return reduce_word((mapper(x), sign) for x, sign in word)


def merge(word, merger):
    a, b = merger
    return read(word, lambda i: a if i == b else i)


def counts(word, q):
    position = 0
    vector = Counter()
    for letter, sign in word:
        if sign < 0:
            position -= q[letter]
        vector[letter, position] += sign
        if sign > 0:
            position += q[letter]
    return position, {key: v for key, v in vector.items() if v}


def h_one(n):
    return {k: 1 for k in range(n)} if n >= 0 else {k: -1 for k in range(n, 0)}


def h_zero(n):
    answer = Counter({0: 1})
    answer.subtract(h_one(n))
    return {k: v for k, v in answer.items() if v}


def color_total(vector, q, b):
    answer = Counter()
    for (letter, position), value in vector.items():
        if q[letter] == b:
            answer[position] += value
    return {k: v for k, v in answer.items() if v}


def section_words(alphabet, length):
    if not length:
        yield ()
    else:
        for word in section_words(alphabet, length - 1):
            for x in alphabet:
                if not word or word[-1][0] != x:
                    yield (*word, (x, (-1)**(length - 1)))


def check_counts():
    case_count = 0
    for size, longest in ((2, 11), (3, 9), (4, 7)):
        alphabet = tuple(range(size))
        for word_length in range(1, longest + 1, 2):
            for word in section_words(alphabet, word_length):
                for isolated, color in product(alphabet, (0, 1)):
                    q = {a: color if a == isolated else 1 - color for a in alphabet}
                    n, values = counts(word, q)
                    require(color_total(values, q, 0) == h_zero(n) and color_total(values, q, 1) == h_one(n),
                            "closed formula for both signed color totals")
                    if size >= 3:
                        other = [a for a in alphabet if a != isolated]
                        e = (other[0], other[1])
                        merged_counts = Counter()
                        for (a, k), value in values.items():
                            merged_counts[e[0] if a == e[1] else a, k] += value
                        require(counts(merge(word, e), q) == (n, {k: v for k, v in merged_counts.items() if v}),
                                "counts push forward even across free cancellations")
                    case_count += 1
    residue_cases = 0
    for n, m, color in product(range(-28, 29), range(2, 15), (0, 1)):
        h = h_zero(n) if color == 0 else h_one(n)
        folded = [sum(v for k, v in h.items() if k % m == i) for i in range(m)]
        if n % m != (1 - color) % m:
            require(1 in {a - b for a, b in product(folded, repeat=2)}, "primitive difference detects nonconstant color")
        else:
            require(len(set(folded)) == 1, "exceptional residues give equal folded coefficients")
        residue_cases += 1
    print(f"Signed counts: {case_count} reduced-word readings and {residue_cases} folded coefficient checks.")


def power(word, k):
    return multiply(*(word if k >= 0 else inverse(word) for _ in range(abs(k))))


def check_independent_adjustments():
    checked = 0
    for size in (3, 4):
        alphabet = tuple(range(size))
        for p, orientation in product(alphabet, (0, 1)):
            others = tuple(a for a in alphabet if a != p)
            q = {a: orientation if a == p else 1 - orientation for a in alphabet}
            opposite = tuple(delta(p, a) if orientation else delta(a, p) for a in others)
            for x, y in combinations(others, 2):
                for offset in (-4, 0, 3):
                    correction = delta(x, y)
                    for i in range(4):
                        correction = commutator(opposite[i % len(opposite)], correction)
                    conjugator = power(opposite[0], offset)
                    correction = multiply(conjugator, correction, inverse(conjugator))
                    target = {(letter, offset + i): sign * (-1)**i * comb(4, i)
                              for i in range(5) for letter, sign in ((x, 1), (y, -1))}
                    require(counts(correction, q) == (0, target), "a fourth difference is supported in the chosen direction")
                    for z, r_color in product((z for z in alphabet if z != p), (0, 1)):
                        r = {a: r_color if a == z else 1 - r_color for a in alphabet}
                        require(counts(correction, r) == (0, {}), "all other direction counts are unchanged")
                    checked += 1
    print(f"Independent adjustments: {checked} signed orientations, shifts and letter differences replay.")


def poly_sum(left, right, scale=1):
    out = dict(left)
    for word, c in right.items():
        out[word] = (out.get(word, 0) + c * scale) % PRIME
        if not out[word]:
            del out[word]
    return out


def poly_mul(left, right):
    out = Counter()
    for (a, c), (b, d) in product(left.items(), right.items()):
        out[a + b] += c * d
    return {w: c % PRIME for w, c in out.items() if c % PRIME}


def bracket(left, right):
    return poly_sum(poly_mul(left, right), poly_mul(right, left), -1)


class RowSpace:
    def __init__(self):
        self.rows = {}

    def remainder(self, vector):
        vector = dict(vector)
        for pivot, values in sorted(self.rows.items()):
            if pivot in vector:
                vector = poly_sum(vector, values, -vector[pivot])
        return vector

    def add(self, vector):
        vector = self.remainder(vector)
        if vector:
            pivot = min(vector)
            inverse_pivot = pow(vector[pivot], -1, PRIME)
            self.rows[pivot] = {a: c * inverse_pivot % PRIME for a, c in vector.items()}

    def __len__(self):
        return len(self.rows)


def free_lie(rank, maximum):
    spaces = {1: [{(i,): 1} for i in range(rank)]}
    for degree in range(2, maximum + 1):
        span = RowSpace()
        for k in range(1, degree):
            for left, right in product(spaces[k], spaces[degree - k]):
                span.add(bracket(left, right))
        spaces[degree] = list(span.rows.values())
    return spaces


def merger_linear(merger):
    a, b = merger
    names = [a if x == b else x for x in LETTERS]
    base = names[-1]
    other = sorted(set(names) - {base})
    return tuple(other.index(i) if i != base else None for i in names[:-1])


def lie_projection(vector, merger):
    mapper = merger_linear(merger)
    result = Counter()
    for word, coefficient in vector.items():
        letters = tuple(mapper[i] for i in word)
        if None not in letters:
            result[letters] += coefficient
    return {w: c % PRIME for w, c in result.items() if c % PRIME}


def simultaneous(vector, selected):
    return {(i, *word): c for i in selected for word, c in lie_projection(vector, MERGERS[i]).items()}


def use_merged_origin(vector, merger):
    mapper = (*merger_linear(merger), None)
    origin = merger[0]
    images = []
    for letter in (i for i in LETTERS if i not in merger):
        positive = {(mapper[letter],): 1} if mapper[letter] is not None else {}
        negative = {(mapper[origin],): 1} if mapper[origin] is not None else {}
        images.append(poly_sum(positive, negative, -1))
    result = {}
    for monomial, coefficient in vector.items():
        current = {(): 1}
        for i in monomial:
            current = poly_mul(current, images[i])
        result = poly_sum(result, current, coefficient)
    return result


def check_nilpotent_obstructions():
    # In degree less than p the exponential in the truncated free associative
    # algebra realizes the finite BCH quotient. Every log of a word is a Lie
    # polynomial, so nonmembership in the simultaneous Lie image is an obstruction.
    spaces = free_lie(3, 5)
    require([len(spaces[n]) for n in range(1, 6)] == [3, 3, 8, 18, 48], "free Lie rank-three dimensions")
    x, y = {(0,): 1}, {(1,): 1}
    comm = bracket(x, y)
    degree_four = bracket(bracket(comm, x), y)
    require(degree_four, "the weight-four mixed commutator is detected in characteristic seven")
    local_dimensions = []
    mixed_quotient = [vector for vector in free_lie(2, 5)[5]
                      if all(2 <= word.count(0) <= 3 for word in vector)]
    require(len(mixed_quotient) == 4, "four mixed degree-five directions in the target")

    def bracketings(letters):
        if len(letters) == 1:
            yield letters[0]
        else:
            for k in range(1, len(letters)):
                for a, b in product(bracketings(letters[:k]), bracketings(letters[k:])):
                    yield bracket(a, b)

    mixed_span = RowSpace()
    mixed_entries = (x, y, poly_sum(x, y, -1))
    for indexing in sorted(set(permutations((0, 0, 1, 1, 2)))):
        for correction in bracketings(tuple(mixed_entries[i] for i in indexing)):
            mixed_span.add(correction)
    require(len(mixed_span) == 4 and all(not mixed_span.remainder(x) for x in mixed_quotient),
            "direct enumeration of the mixed brackets gives the full weight-five space")
    for n in range(1, 6):
        localized = []
        whole = RowSpace()
        for v in spaces[n]:
            whole.add(simultaneous(v, range(6)))
        for i in range(6):
            before = RowSpace()
            for v in spaces[n]:
                before.add(simultaneous(v, tuple(j for j in range(6) if j != i)))
            localized.append(len(whole) - len(before))
            if n == 2:
                require(whole.remainder({(i, *word): c for word, c in comm.items()}),
                        "one nonzero pairwise compatible commutator cannot lift")
            if n == 4:
                projected = use_merged_origin(degree_four, MERGERS[i])
                require(not whole.remainder({(i, *w): c for w, c in projected.items()}),
                        "the mixed weight-four commutator itself has no degree-four obstruction")
            if n == 5:
                for mixed in mixed_quotient:
                    projected = use_merged_origin(mixed, MERGERS[i])
                    require(not whole.remainder({(i, *w): c for w, c in projected.items()}),
                            "the simultaneous degree-five image contains all four mixed corrections")
        require(len(set(localized)) == 1, "localization rank respects symmetry of the six mergers")
        local_dimensions.append(localized[0])
    print(f"Degree 1 through 5 simultaneous Lie localization ranks per merger: {local_dimensions}.")
    print("Pairwise quotient agreement misses a weight-two obstruction; all four mixed degree-five directions lift locally.")


def exercise_obstruction_words():
    for e in MERGERS:
        p = e[0]
        x, y = (i for i in LETTERS if i not in e)
        a, b = delta(x, p), delta(y, p)
        witness = commutator(commutator(commutator(a, b), a), b)
        require(witness, "literal weight-four discrepancy")
        for isolated, color in product((x, y), (0, 1)):
            q = {i: color if i == isolated else 1 - color for i in (p, x, y)}
            require(counts(witness, q) == (0, {}), "weight-four witness has zero counts in both induced directions")
        for f in MERGERS:
            if e == f:
                continue
            a, b = f
            a = p if a in e else a
            b = p if b in e else b
            coarsening = tuple(sorted((a, b)))
            require(not merge(commutator(delta(x, p), delta(y, p)), coarsening),
                    "the obstructed weight-two family passes every common coarsening")
            require(not merge(witness, coarsening), "each common coarsening erases the weight-four discrepancy")


def check_six_corrections():
    rng = Random(64567)
    seed = ((0, 1), (1, -1), (2, 1), (0, -1), (3, 1))
    lifts = []
    all_projections = {}
    samples = 0
    for target in MERGERS:
        other = tuple(e for e in MERGERS if e != target)
        support_witness = None
        for trial in range(30):
            entries = []
            for a, b in rng.sample(other, len(other)):
                p, q = rng.sample(LETTERS, 2)
                conjugator = delta(p, q) if trial % 2 else ()
                entry = multiply(conjugator, delta(a, b), inverse(conjugator))
                require(not merge(entry, (a, b)), "normal-conjugate entry is in its merger kernel")
                entries.append(entry)
            a, b, c, d, e = entries
            if trial % 3:
                correction = commutator(commutator(commutator(commutator(a, b), c), d), e)
            else:
                correction = commutator(commutator(a, b), commutator(c, commutator(d, e)))
            require(all(not merge(correction, f) for f in other), "five independent projections kill the correction")
            projected = merge(correction, target)
            p = target[0]
            for x in (i for i in LETTERS if i not in target):
                direction = {i: int(i == x) for i in (p, *(a for a in LETTERS if a not in target))}
                require(counts(projected, direction) == (0, {}), "remaining projection preserves both required counts")
            if projected and support_witness is None:
                support_witness = correction
            samples += 1
        require(support_witness is not None, "a nontrivial correction at each of the six mergers")
        lifts.append(support_witness)
        all_projections[target] = multiply(merge(support_witness, target), merge(seed, target))
    glued = multiply(*lifts, seed)
    for e in MERGERS:
        require(merge(glued, e) == all_projections[e], "a single exact word simultaneously realizes six repaired projections")
    print(f"Six-way gluing: {samples} sampled commutator lifts, with a nontrivial independent correction at every merger.")
    print("One assembled odd word has all six exact, separately prescribed projections.")


def main():
    check_counts()
    check_independent_adjustments()
    exercise_obstruction_words()
    check_nilpotent_obstructions()
    check_six_corrections()
    print("All four-letter gluing and obstruction checks passed.")


if __name__ == "__main__":
    main()
