import math, random, sys, time
l = 2736030358979909402780800718157159386076813972158567259200215660948447373041
n = l - 1
f = []
for q in range(2, 200000):
    while n % q == 0:
        f.append(q); n //= q
print("small factors of l-1:", f, "cofactor bits:", n.bit_length())
def isprp(n):
    if n < 2: return False
    for b in [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53]:
        if n % b == 0: return n == b
    d, s = n - 1, 0
    while d % 2 == 0: d //= 2; s += 1
    for b in [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53]:
        x = pow(b, d, n)
        if x in (1, n - 1): continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1: break
        else: return False
    return True
def brent(n, budget):
    t0 = time.time()
    while time.time() - t0 < budget:
        y, c, m = random.randrange(1, n), random.randrange(1, n), 128
        g = r = q = 1
        while g == 1 and time.time() - t0 < budget:
            x = y
            for _ in range(r): y = (y * y + c) % n
            k = 0
            while k < r and g == 1:
                ys = y
                for _ in range(min(m, r - k)):
                    y = (y * y + c) % n; q = q * abs(x - y) % n
                g = math.gcd(q, n); k += m
            r *= 2
        if g == n:
            g = 1
            while g == 1:
                ys = (ys * ys + c) % n; g = math.gcd(abs(x - ys), n)
        if 1 < g < n: return g
    return None
print("cofactor prp:", isprp(n))
stack = [n]; big = []
while stack:
    m = stack.pop()
    if isprp(m): f.append(m); continue
    g = brent(m, float(sys.argv[1]))
    if g is None: big.append(m); continue
    stack += [g, m // g]
print("factors:", sorted(f)); print("unfactored:", [x.bit_length() for x in big])
