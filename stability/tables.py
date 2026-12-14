"""Check the small tables in the paper independently, using only Python 3.9+."""
from fractions import Fraction as Q
from itertools import product
from math import comb, ceil, floor

if not __debug__:
    raise SystemExit("Enable assertions.")

weights = (0, 0, 0, 0, 4, 1, 1, 3, 2)

def tables(n, u, score, max_score):
    m = n - 1
    M = 3**m
    V, C, r = 1 + 2*n*n, 1 + 2*m*m, 2*n-1
    L, k = C-r, C-2*n
    eig = [1 + 2*(n-j) - j + 4*comb(n-j, 2) - 2*j*(n-j) + comb(j, 2)
           for j in range(n+1)]
    rho = max(map(abs, eig[2:]))
    assert eig[:2] == [V, L] and L > rho
    assert score == ceil(Q(2*M*M*((V-6*n)**2-rho**2), 3*(L**2-rho**2)))
    a = M-u-1
    P, D = 2*(a-M//3), 2*M//3
    assert P >= D
    R0 = next(i for i in range(M) if 2*n*i*i >= 3*score)
    R1 = 3*P//4
    assert R0 <= R1 < a
    def f(x):
        return Q(2*x*x, 3) + D*(M-x)
    def g(x):
        return Q(x*x+3*(P-x)**2, 2) + D*(M-x)
    assert max_score == ceil(max(f(R0), f(R1), g(R1+1), g(a))) < score
    print("n, M, L, rho, score, u, P, R0, R1, max bound",
          n, M, L, rho, score, u, P, R0, R1, max_score)

    ball = [x for x in product(range(3), repeat=m) if sum(map(bool, x)) <= 2]
    intersections, inner, outer = [], [], []
    for j in range(m+1):
        d = [sum(a != (i < j) for i, a in enumerate(x)) for x in ball]
        intersections.append(sum(i <= 2 for i in d))
        one = sum(weights[i] for x, i in zip(ball, d) if sum(map(bool, x)) <= 1)
        inner.append(2*one)
        outer.append(one + sum(weights[i] for i in d))
    b = 3*(2*m-1)
    assert intersections == [C, b, 4*m+1, 12, 6] + [0]*(m-4)
    gamma = sum(comb(m,j)*2**j*max(0,v-12) for j,v in enumerate(intersections))
    X = Q(gamma-C+b,b-12)
    Y = Q(L*u-2*M,V-2*n)
    def gap(t):
        return L*k*k*t - min(L*u, 2*M+(V-2*n)*t)*min(C+(t-1)*b,12*t+gamma)
    start = 2 if n==9 else 1
    assert start < min(X,Y) and k*k > 12*u
    endpoints = [floor(gap(t)) for t in (start,X,Y)]
    assert min(endpoints) > 0
    assert [t for t in range(1,M+1) if gap(t) <= 0] == ([1] if n==9 else [])
    print("C, k, b, gamma, X, Y, endpoint floors", C,k,b,gamma,X,Y,endpoints)
    if n==9:
        assert inner == [0,0,0,80,56,64,50,70,84]
        assert outer == [0,0,240,240,264,250,259,266,336]
        total = 2*sum(comb(m,j)*2**j*w for j,w in enumerate(weights))
        assert total == 23296 and 240*k == 26640 > total+5*4*(V-2*n)
        print("weighted sums on and off the face", inner,outer)

for row in [(6,38,32600,32129), (7,74,308236,307889),
            (8,172,2856496,2854633), (9,419,26208718,26206794)]:
    tables(*row)
print("All paper tables checked.")
