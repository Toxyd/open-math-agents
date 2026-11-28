import sys, math
def icbrt(n):
    r = round(abs(n) ** (1/3)) if n else 0
    while r**3 > abs(n): r -= 1
    while (r+1)**3 <= abs(n): r += 1
    return r if n >= 0 else -r
def is_cube(n): return icbrt(n)**3 == n
def in_D(N):
    """N = u^3 - v^3 for integers u,v ?  (4N = d^3 + 3 d s^2, d = u-v, s = u+v)"""
    if N == 0: return True
    sgn = 1 if N > 0 else -1; M = abs(N)   # N>0 needs d>0; N<0 symmetric (swap u,v)
    d = 1
    while d**3 <= 4*M:
        if (4*M) % d == 0:
            r = 4*M//d - d*d
            if r >= 0 and r % 3 == 0:
                s2 = r//3; s = math.isqrt(s2)
                if s*s == s2 and (s - d) % 2 == 0: return True
        d += 1
    return False
def rad2(N):
    """product of distinct primes p = 2 mod 3 dividing N"""
    N = abs(N); r = 1; p = 2
    while p*p <= N:
        if N % p == 0:
            if p % 3 == 2: r *= p
            while N % p == 0: N //= p
        p += 1
    if N > 1 and N % 3 == 2: r *= N
    return r
# 1) brute-force check of in_D on a range
Dset = set(u**3 - v**3 for u in range(-60, 61) for v in range(-60, 61))
for N in range(-3000, 3001):
    assert in_D(N) == (N in Dset), N
# 2) Key lemma check: rad2(N)^3 > 4|N|  ==>  N not in D
viol = [N for N in range(-200000, 200001) if N and rad2(N)**3 > 4*abs(N) and in_D(N)]
print("lemma violations in [-2e5,2e5]:", viol[:5])
cert = sum(1 for N in range(1, 200001) if rad2(N)**3 > 4*N); inD = sum(1 for N in range(1, 200001) if in_D(N))
print("N<=2e5: certified non-D by lemma: %d (%.1f%%), actually in D: %d" % (cert, 100*cert/200000, inD))
# 3) bad shifts: #{|t|<=T : t^3 - c in D} for some non-cubes c
T = int(sys.argv[1])
for c in [2, 3, 7, 10, 30, 63, 126, 189, -2, 1000001]:
    bad = [t for t in range(-T, T+1) if in_D(t**3 - c)]
    print("c=%-8d bad t in [-%d,%d]: %d  e.g. %s" % (c, T, T, len(bad), bad[:8]))
