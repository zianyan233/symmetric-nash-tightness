"""Reproduce the repair-LP and tournament certificates with exact arithmetic."""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, isqrt


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def payoffs(A, p):
    return tuple(dot(row, p) for row in A)


def regret(A, p):
    scores = payoffs(A, p)
    return max(scores) - dot(p, scores)


def pure(n, i):
    return tuple(F(j == i) for j in range(n))


def mix(p, q, weight):
    return tuple((1 - weight) * x + weight * y for x, y in zip(p, q))


def epsilon(t, D):
    numerator = 2 * D**2 + 2 * D * t + t * (t + 1)
    denominator = 6 * D**2 + 8 * D * t + t * (3 * t - 1)
    return F(numerator, denominator)


def budget_step(R, L, alpha, e):
    keep = 1 - alpha
    return (keep**2 * R + alpha * (1 - e) + alpha**2 * e
            - alpha * keep * L), keep * L


def normal_form(s, weights, e):
    return ((1 - e) * (1 + s**2) / 2 - e * s
            + (1 + e) * sum(w**2 for w in weights) / 2)


def budgets():
    count = 0
    for K in range(1, 65):
        for m in range(2, 41):
            D = m - 1
            published = F(2*m*m + 2*(K-2)*m + K*(K-1) + 2,
                          6*m*m + (8*K-12)*m + 3*(K-1)*(K-2))
            assert epsilon(K, D) == published < F(1, 2)
            # e > 1 - 1/sqrt(2), with positive 1-e.
            assert 2 * (1 - published)**2 < 1
            count += 1
    for steps in product((F(1, 6), F(2, 7), F(3, 5)), repeat=5):
        e = F(29, 100)
        s, weights, R, L = F(1), [], 1 - 2*e, e
        for alpha in steps:
            s *= 1 - alpha
            weights = [w * (1 - alpha) for w in weights] + [alpha]
            R, L = budget_step(R, L, alpha, e)
            assert R == normal_form(s, weights, e) and L == s * e
    print(f"budgets: {count} published fractions; 243 nonuniform schedules, all prefixes")
    for K, D in ((1, 1), (13, 13), (32, 22)):
        best, t = min((epsilon(t, D), t) for t in range(K + 1))
        print(f"  K={K} m={D+1}: published={epsilon(K,D)} best-prefix={best} at t={t}")


def guard_game(K, D, v, h, d, gamma):
    # Action order: a, b, G, r_0, ..., r_(K-1).
    n = K + 3
    A = [[F(0) for _ in range(n)] for _ in range(n)]
    A[0] = [2 * v] + [v] * (n - 1)
    A[1][2] = 1
    A[2][0], A[2][2] = 1, gamma
    for i in range(K):
        j = 3 + i
        A[2][j] = h
        A[j][0] = 1 - (d + (1 - h if i else 0)) / D
        for k in range(i):
            A[j][3+k] = 1 if k + 1 == i else h
    assert all(0 <= x <= 1 for row in A for x in row)
    return A


def gap_certificate(A, v):
    # Primal x=b and dual ordered pair (a,b); a is forced by column b.
    assert max(row[1] for row in A) - min(A[1]) == v
    assert min(A[0][k] - A[k][1] for k in range(len(A))) == v
    assert all(row[1] < v for row in A[1:])


def check_path(K, D, e, v, h, d, gamma, print_line=False):
    A = guard_game(K, D, v, h, d, gamma)
    gap_certificate(A, v)
    n = len(A)
    p = pure(n, 0)
    R, L = 1 - 2*e, e
    margins = []
    for t in range(K + 1):
        mass = D + t
        scores = payoffs(A, p)
        assert max(scores) == scores[2] == (D + t*h)/mass
        actual = regret(A, p)
        self_numerator = 2*v*D**2 + (1+v)*D*t - d*t + h*t*(t-1)/2
        assert actual == max(scores) - self_numerator / mass**2
        assert R == normal_form(F(D, mass), [F(1, mass)]*t, e)
        assert R >= actual > e
        margins.append(actual-e)
        if t == K:
            break
        B = [i for i in range(n) if max(scores)-scores[i] <= e/mass]
        assert B == [2, 3+t]
        assert [A[2][j] for j in B] == [gamma, h]
        assert [A[3+t][j] for j in B] == [0, 0]
        assert h < 1-e < gamma
        alpha = F(1, mass+1)
        p = mix(p, pure(n, 3+t), alpha)
        R, L = budget_step(R, L, alpha, e)
    if print_line:
        print(f"  K={K} m={D+1} e={e}: min excess={min(margins)} final regret={actual}")
    return A


def template_checks():
    for K, D in ((1, 1), (13, 13), (32, 22)):
        e = epsilon(K, D)
        A = [[1, e], [0, 0]]
        assert A[0][0]-A[0][1] > e
        gap_certificate(A, e)
        assert regret(A, pure(2, 1)) == e
        target = min(epsilon(t, D) for t in range(K + 1))
        tuned = [[1, target], [0, 0]]
        gap_certificate(tuned, target)
        assert 1-target > target and regret(tuned, pure(2, 1)) == target
    print("low branch: unique column b attains the published target on 2 actions")
    print("high branch: strict near sets and primal/dual repair certificates")
    for K in range(1, 9):
        for D in range(1, 12):
            e = min(epsilon(t, D) for t in range(K+1)) - F(1, 100000)
            eta = F(1, 10**9)
            check_path(K, D, e, e+eta, 1-e-eta, e-eta, 1-e/2)
    for K, D, e in ((1, 1, F(29, 100)), (13, 13, F(29999, 100000)),
                    (32, 22, F(29289, 100000))):
        eta = F(1, 10**8)
        check_path(K, D, e, e+eta, 1-e-eta, e-eta, 1-e/2, True)
    print("  88 additional finite schedules tested just below their best prefix")


def singleton_check():
    # A second family where even the threshold-feasible direction is literally unique.
    e, q = F(29, 100), F(291, 1000)
    h = 1-q
    assert q > e and 2*(1-q)**2 > 1
    for D in (1, 4, 13):
        K = 15
        n = K+3
        A = [[F(0)] * n for _ in range(n)]
        A[0] = [2*q] + [q]*(n-1)
        for i in range(K+1):
            A[2+i][0] = 1 if i == 0 else 1-q/D
            for j in range(i):
                A[2+i][2+j] = 1 if i == j+1 else h
        gap_certificate(A, q)
        p = pure(n, 0)
        for t in range(K+1):
            scores = payoffs(A, p)
            B = [i for i in range(n) if max(scores)-scores[i] <= e/(D+t)]
            assert B == [2+t] and A[2+t][2+t] == 0
            s = F(D, D+t)
            exact = h*(1+s*s)/2 - q*s + h*F(t, 2*(D+t)**2)
            assert regret(A, p) == exact > e
            p = mix(p, pure(n, 2+t), F(1, D+t+1))
    print("singleton repair LP: 3 schedules, 48 exact prefix regrets")


def line_minimum(A, p, z):
    # On a best-response cell the regret is quadratic. Extra candidates are harmless.
    direction = tuple(b-a for a, b in zip(p, z))
    base, slope = payoffs(A, p), payoffs(A, direction)
    linear = dot(p, slope) + dot(direction, base)
    quadratic = dot(direction, slope)
    candidates = {F(0), F(1)}
    for i, j in combinations(range(len(A)), 2):
        if slope[i] != slope[j]:
            candidates.add(F(base[j]-base[i], slope[i]-slope[j]))
    if quadratic:
        candidates.update(F(lin-linear, 2*quadratic) for lin in slope)
    return min((regret(A, mix(p, z, t)), t) for t in candidates if 0 <= t <= 1)


def solve_square(rows, rhs):
    M = [list(map(F, r)) + [F(b)] for r, b in zip(rows, rhs)]
    for j in range(len(M)):
        pivot = next((i for i in range(j, len(M)) if M[i][j]), None)
        if pivot is None:
            return None
        M[j], M[pivot] = M[pivot], M[j]
        pivot_row = [x/M[j][j] for x in M[j]]
        M[j] = pivot_row
        for i, row in enumerate(M):
            if i != j and row[j]:
                M[i] = [x-row[j]*y for x, y in zip(row, pivot_row)]
    return tuple(row[-1] for row in M)


def minimax_column(M):
    # Vertices in variables (q_0,...,q_(n-1), value). All inequalities are <= 0.
    n = len(M[0])
    equal = (1,)*n + (0,)
    constraints = [tuple(-x for x in pure(n, i)) + (0,) for i in range(n)]
    constraints += [tuple(row) + (-1,) for row in M]
    vertices = []
    for active in combinations(constraints, n):
        sol = solve_square([equal, *active], [1]+[0]*n)
        if sol and all(dot(row, sol) <= 0 for row in constraints):
            vertices.append((sol[-1], sol[:-1]))
    return min(vertices)


def lp_sweep():
    print("LP mixtures on the initial saddle strategies (exact segment minimization)")
    v = F(1, 3)
    for eta in (F(1, 20), F(1, 100), F(1, 1000)):
        A = [[2*v, v, 2*v], [0, 0, 0], [1, v-eta, 0]]
        gap_certificate(A, v)
        val, t = line_minimum(A, pure(3, 1), pure(3, 0))
        assert val >= v-eta and t == eta/(1-2*v+eta)
        assert val == v * (1 - t**2)
        print(f"  eta={eta}: best regret={val} mass on a={t}")
    p = (F(1, 3),)*3
    worst, witness, improved, passed = F(-1), None, 0, 0
    for bits in product((0, 1), repeat=9):
        A = [bits[i:i+3] for i in (0, 3, 6)]
        Ap = payoffs(A, p)
        base = dot(p, Ap)
        M = [[A[i][j]-Ap[i]-dot(p, [row[j] for row in A])-Ap[j]+2*base
              for j in range(3)] for i in range(3) if Ap[i] == max(Ap)]
        deriv, z = minimax_column(M)
        assert deriv <= 0 and max(payoffs(M, z)) == deriv
        val, _ = line_minimum(A, p, z)
        improved += val < regret(A, p)
        passed += 2*(1-val)**2 > 1
        if val > worst:
            worst, witness = val, ''.join(map(str, bits))
    assert (improved, passed, worst, witness) == (456, 512, F(1, 4), "000011100")
    print(f"full-simplex descent LP + exact line search: 512 binary 3x3 games; improved={improved}")
    print(f"  strictly below barrier={passed}; worst={worst}; first worst row-major={witness}")


def descent_trap():
    # Quotient of 32 equally weighted actions, with 30 identical a copies.
    A = [[0, 0, 0], [F(31, 100), F(7, 10), 1], [0, 1, 0]]
    p = (F(30, 32), F(1, 32), F(1, 32))
    for step in range(2):
        Ap = payoffs(A, p)
        assert Ap[1] > max(Ap[0], Ap[2])
        column_scores = [A[1][j] - dot(p, [r[j] for r in A]) - Ap[j]
                         for j in range(3)]
        assert column_scores[0] < min(column_scores[1:])
        z = pure(3, 0)
        val, weight = line_minimum(A, p, z)
        assert val == F(31, 100) and (step or weight == 1)
        p = mix(p, z, weight)
    best_pure = min(regret(A, pure(3, j)) for j in range(3))
    assert best_pure == F(3, 10) and 2*(1-best_pure)**2 < 1
    print(f"32-action uniform-start descent trap: stationary regret={val}; best pure={best_pure}")


def contraction(A):
    B = list(range(len(A)))
    previous = None
    while True:
        block = [[A[i][j] for j in B] for i in B]
        value, z = minimax_column(block)
        assert previous is None or value >= previous
        if previous is None and value <= F(1, 2):
            break
        dual, w = minimax_column([[-x for x in col] for col in zip(*block)])
        assert dual == -value
        support = [i for i, mass in zip(B, w) if mass]
        if support == B:
            assert all(score == value for score in payoffs(block, z))
            break
        previous, B = value, support
    answer = [F(0)] * len(A)
    for i, mass in zip(B, z):
        answer[i] = mass
    scores = payoffs(A, answer)
    return max(scores) - min(x for x, mass in zip(scores, answer) if mass)


def contraction_sweep():
    worst = F(0)
    for bits in product((0, 1), repeat=9):
        A = [bits[i:i+3] for i in (0, 3, 6)]
        ws = contraction(A)
        assert ws <= F(1, 2)
        worst = max(worst, ws)
    assert worst == F(1, 2)
    print(f"symmetric WSNE contraction: 512 binary 3x3 games; worst supported regret={worst}")


def lift_entries(A, N, k, v, h, gamma, kappa):
    # A main action (type, label); an additional action (None, label, guessed set).
    # Simultaneously permuting labels is an automorphism, so one representative
    # per type suffices opposite a uniform block.
    off = gamma*N/(N-1)
    guess = F(k, N)

    def entry(row, col):
        i, u = row[:2]
        j, w = col[:2]
        if i is None:
            return int(w in row[2] and (j is not None or u not in col[2]))
        if j is None:
            return v+guess if i == 0 else 0
        if i == j == 2:
            return off if u != w else 0
        if (i == j == 0) or (i == 2 and j >= 3):
            return A[i][j] + kappa*(int(u == w)-F(1, N))
        return A[i][j]

    representatives = [(j, 0) for j in range(len(A))]
    extra = (None, k, frozenset(range(k)))
    representatives.append(extra)
    row_avg, col_avg = [], []
    for action in representatives:
        row_avg.append([F(sum(entry((j, i), action) for i in range(N)), N)
                        for j in range(len(A))])
        col_avg.append([F(sum(entry(action, (j, i)) for i in range(N)), N)
                        for j in range(len(A))])
    assert min(r[0]-c[1] for r, c in zip(row_avg, col_avg)) == v
    assert max(c[1] for c in col_avg)-min(r[1] for r in row_avg) == v
    for i in range(len(A)):
        assert col_avg[i] == A[i] and row_avg[i] == [r[i] for r in A]
    assert col_avg[-1] == [guess]*len(A) and row_avg[-1] == [v+guess]+[0]*(len(A)-1)
    # Exercise mixed main/additional supports and repeated labels.
    for num_extra in range(k+1):
        actions = [(None, k+i, frozenset(range(i, i+k))) for i in range(num_extra)]
        actions += [(i%len(A), k+i) for i in range(k-num_extra)]
        S = {a[1] for a in actions}
        S.update([i for i in range(N) if i not in S][:k-len(S)])
        excluded = S.union(*(a[2] for a in actions if a[0] is None))
        i = next(i for i in range(N) if i not in excluded)
        assert all(entry((None, i, S), a) == 1 for a in actions)
    return len(representatives)


def lift_check():
    # Uniform clone directions reproduce the base matrix, including the guard block.
    K, D, k, N = 13, 13, 5, 64
    e, small = F(29, 100), F(1, 10**10)
    v, h, d, gamma = e+small, 1-e-small, e-F(1, 1000), F(3, 4)
    kappa = F(1, 100)
    A = check_path(K, D, e, v, h, d, gamma)
    guess = F(k, N)
    off = gamma*N/(N-1)
    assert 0 < guess < v and N > k*k+k
    assert off <= 1
    for mean in (2*v, h):
        levels = [mean + kappa*(F(i == 0)-F(1, N)) for i in range(N)]
        assert min(levels) >= 0 and max(levels) <= 1 and sum(levels)/N == mean
    assert 2*v-kappa/N >= v
    assert sum([0]+[off]*(N-1))/N == gamma
    reps = lift_entries(A, N, k, v, h, gamma, kappa)
    # Bound self-payoff on each pair of distinct types and within each type.
    caps = [F(1, 2), (1+v+guess)/2, 2*v+kappa, off*(1-F(1, k))]
    for i, j in combinations(range(len(A)), 2):
        upper = F(A[i][j]+A[j][i], 2)
        if i == 2 and j >= 3:
            upper += kappa/2
        caps.append(upper)
    sparse_floor = 1-max(caps)
    assert sparse_floor > e
    # Global history-hull lower bound, obtained by completing the square.
    coefficient = 1-v-h/2
    hull_floor = h/2-v*v/(4*coefficient)
    assert coefficient > 0 and h/2 > 1-h and hull_floor > e
    # Uniform robustness for *any* threshold-feasible column. TV bounds scores.
    guard_mass = (1-e-h)/(gamma-h)
    # For each r label, its (unconditional) excess over 1/N is at most this much.
    label_excess = ((1-e-h) + h*guard_mass)/kappa
    tv = guard_mass + N*label_excess
    assert hull_floor-3*tv > e
    for t in range(K):
        mass = D+t
        gaps = [d, d+1-h, d+h, (1-2*v)*D+(h-v)*t,
                D+t*h, D+t*h-mass*guess, 0]
        assert min(abs(gap-e) for gap in gaps)/mass > 2*tv
    # At a uniform G the b deviation gives the largest payoff, exactly 1.
    assert 1-gamma < e
    size = (K+3)*N + N*comb(N-1, k)
    print(f"joint lift: K={K} m={D+1} k={k} labels={N} implicit actions={size}")
    print(f"  sparse regret >= {sparse_floor}; uniform-history regret >= {hull_floor}")
    print(f"  all feasible histories: TV <= {tv}; regret >= {hull_floor-3*tv}")
    print(f"  block-entry certificates: {reps} action types; low-valued LP row regret={1-gamma}")

    v2, h2, gamma2 = F(291, 1000), F(709, 1000), F(1419, 2000)
    A2 = guard_game(K, D, v2, h2, d, gamma2)
    gap_certificate(A2, v2)
    lift_entries(A2, N, k, v2, h2, gamma2, kappa)
    assert h2 < gamma2 < 1-e
    floor2 = h2/2-v2**2/(4*(1-v2-h2/2))
    assert h2/2 > 1-h2 and min(floor2, 1-gamma2) > e
    assert max(2*v2+kappa, (1+v2+guess)/2, off*(1-F(1,k)), (h2+kappa)/2) < 1-e
    assert D*(1-2*v2) > e and d < e < min(d+1-h2, d+h2)
    print(f"  extra optimal-row test: hull >= {floor2}; row regret={1-gamma2}")

    tau, low_v, diagonal, slack = F(28, 100), F(29, 100), F(3, 5), F(1, 100)
    dual = (diagonal-low_v, low_v, low_v+slack)
    assert min(dual) == low_v and dual.count(low_v) == 1 and guess < low_v
    sparse = 1-max(diagonal, (1+low_v+guess+slack)/2, F(1,2))
    assert sparse > tau and low_v > tau and 2*(1-low_v)**2 > 1
    print(f"  replicated low branch: all optimal columns regret={low_v}; sparse regret >= {sparse}")


def endpoint_lift():
    """Certify the irrational target using a rational enclosure of width 10^-12."""
    K, D, k, N = 13, 13, 5, 64
    width = F(1, 10**12)
    v = F(292893218814, 10**12)
    lower, upper = v-width, v
    assert 0 < lower < upper < 1 and 2*(1-lower)**2 > 1 > 2*(1-upper)**2
    h, d, gamma, kappa = 1-v, F(29, 100), F(3, 4), F(1, 100)
    u, off = F(k, N), gamma*N/(N-1)
    assert N > k**2+k and u < lower and gamma > 1-lower
    assert 2*v-kappa/N >= v and 0 < h-kappa/N < h+kappa <= 1 and off <= 1
    A = guard_game(K, D, v, h, d, gamma)
    gap_certificate(A, v)
    lift_entries(A, N, k, v, h, gamma, kappa)

    # Since 1-c-h < width, these rational bounds hold at the true target.
    guard_mass = width/(gamma-h)
    tv = guard_mass + N*(width+h*guard_mass)/kappa
    assert tv < F(1, 8000000)
    for t in range(K):
        mass = D+t
        excluded = [d+1-h, d+h, (1-2*v)*D+(h-v)*t, D+t*h,
                    D+t*h-mass*u]
        assert d+2*mass*tv < lower and min(excluded)-2*mass*tv > upper

    # Bound the sum of squared repair masses by (1-s)^2/K, then minimize.
    theta = (h/2-(1-h))/K
    coefficient = 1-v-h/2+theta
    assert theta > 0 and coefficient > 0
    ideal_floor = h/2+theta-(v+2*theta)**2/(4*coefficient)
    sparse_cap = max(F(1, 2), (1+v+u)/2, (h+kappa)/2, 2*v+kappa,
                     off*(1-F(1, k)))
    assert ideal_floor-3*tv > F(29447, 100000) > upper
    assert 1-sparse_cap > F(31449, 100000) > upper


def paley():
    N = 331
    assert all(N%i for i in range(2, isqrt(N)+1))
    squares = {i*i % N for i in range(1, N)}
    assert len(squares) == (N-1)//2 and all((-i)%N not in squares for i in squares)
    dominators = [sum(1 << ((i+d)%N) for d in squares) for i in range(N)]
    pair = dominators[0] & dominators[1]
    assert pair & dominators[6] & dominators[51] & dominators[153] == 1 << 173
    stats = [(1, dominators[0].bit_count()), (1, pair.bit_count())]
    for k in range(3, 6):
        minimum, count = N, 0
        for extra in combinations(range(2, N), k-2):
            mask = pair
            for j in extra:
                mask &= dominators[j]
            minimum = min(minimum, mask.bit_count())
            count += 1
        assert count == comb(N-2, k-2) and minimum > 0
        stats.append((count, minimum))
    assert [minimum for _, minimum in stats] == [165, 82, 36, 12, 1]
    print("Paley(331): k | normalized sets | min common dominators | min ANE | min WSNE")
    for k, (count, minimum) in enumerate(stats, 1):
        odd = k if k%2 else k-1
        # Find a regular odd subtournament for the WS upper certificate.
        for other in combinations(range(1, N), odd-1):
            S = (0,)+other
            if all(sum((i-j)%N in squares for j in S) == (odd-1)//2 for i in S):
                break
        else:
            raise AssertionError("missing regular tournament")
        ane, ws = F(k+1, 2*k), F(odd+1, 2*odd)
        print(f"  {k} | {count} | {minimum} | {ane} | {ws} (WS support {S})")
    # Check the dual upper bound on the minimum supported payoff in every
    # labelled four-vertex tournament. A mixture of at most three rows suffices.
    for bits in product((0, 1), repeat=6):
        T = [[0]*4 for _ in range(4)]
        for (i, j), bit in zip(combinations(range(4), 2), bits):
            T[i][j], T[j][i] = bit, 1-bit
        assert any(all(3*sum(T[i][j] for i in S) <= len(S) for j in range(4))
                   for size in range(1, 4) for S in combinations(range(4), size))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that all certificate checks are active.")
    budgets()
    template_checks()
    singleton_check()
    lp_sweep()
    descent_trap()
    contraction_sweep()
    lift_check()
    endpoint_lift()
    paley()
    print("PASS")
