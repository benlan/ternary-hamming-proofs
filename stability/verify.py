"""Independent exhaustive check, by changing zero, one or two letters at a time."""
from makepack import P, C, dist
from itertools import product, combinations
from collections import Counter
U={i for i,v in enumerate(product(range(3),repeat=9)) if v.count(0)>=7}
encode=lambda v: sum(a*(3**j) for j,a in enumerate(v[::-1]))
F=set(range(3**9))
z=3**9
B=(F-{0})|{z}
A=(F-U)|{encode(v) for v in P}|{z}
X=range(3**10)
assert len(A)==len(B)==19683 and len(U)==163
assert all(len({(x//3**k)%3 for x in B})>1 for k in range(10))
loads=[0]*len(X)
for x in A:
    loads[x]+=1
    steps=[[((a-x//p%3)*p) for a in range(3) if a!=x//p%3] for p in [3**k for k in range(10)]]
    for j,row in enumerate(steps):
        for a in row:
            loads[x+a]+=1
            for col in steps[:j]:
                for b in col:
                    loads[x+a+b]+=1
hist=Counter(loads[i] for i in X if i not in B)
assert sum(loads)==201*19683 and sum(hist.values())==39366 and max(hist)==20 and loads[0]==1
print("F, U, P, A, B, load at zero:",len(F),len(U),len(P),len(A),len(B),loads[0])
print("Exterior histogram:",sorted(hist.items()))
print("All 39,366 exterior centers checked.")
