# Baby Jubjub helpers: twisted Edwards (a=168700, d=168696) and its Montgomery form, as circomlib uses them.
p = 21888242871839275222246405745257275088548364400416034343698204186575808495617
a = 168700
d = 168696
l = 2736030358979909402780800718157159386076813972158567259200215660948447373041
# circomlib babyjub.circom:91-94
B8 = (5299619240641551281634865583518297030282874472190772894086521144482721001553,
      16950150798460657717958625567821834550301663161624707787222815936182638968203)
O = (0, 1)
# montgomery.circom:97-98
MA = (2 * (a + d)) * pow(a - d, -1, p) % p
MB = 4 * pow(a - d, -1, p) % p

def inv(x):
    x %= p
    assert x != 0, "inverse of zero"
    return pow(x, -1, p)

def on_curve(P):
    x, y = P
    return (a * x * x + y * y - 1 - d * x * x * y * y) % p == 0

def add(P, Q):
    x1, y1 = P; x2, y2 = Q
    t = d * x1 * x2 * y1 * y2 % p
    return ((x1 * y2 + y1 * x2) * inv(1 + t) % p, (y1 * y2 - a * x1 * x2) * inv(1 - t) % p)

def neg(P):
    return ((-P[0]) % p, P[1])

def mul(k, P):
    R = O
    Q = P
    while k > 0:
        if k & 1:
            R = add(R, Q)
        Q = add(Q, Q)
        k >>= 1
    return R

def sqrt(n):
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2; s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(n, q, p), pow(n, (q + 1) // 2, p)
    while t != 1:
        i, t2 = 0, t
        while t2 != 1:
            t2 = t2 * t2 % p; i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m, c, t, r = i, b * b % p, t * b * b % p, r * b % p
    assert r * r % p == n
    return r

def point_from_y(y):
    num = (1 - y * y) % p
    den = (a - d * y * y) % p
    if den == 0:
        return None
    x = sqrt(num * inv(den))
    if x is None:
        return None
    return (x, y % p)

# Montgomery (u, v) as circomlib montgomery.circom:30-58, 89-107, 122-142
def e2m(P):
    x, y = P
    u = (1 + y) * inv(1 - y) % p
    v = u * inv(x) % p
    return (u, v)

def m2e(M):
    u, v = M
    return (u * inv(v) % p, (u - 1) * inv(u + 1) % p)

def mon_on_curve(M):
    u, v = M
    return (MB * v * v - (u ** 3 + MA * u * u + u)) % p == 0

def madd(M1, M2):
    u1, v1 = M1; u2, v2 = M2
    assert (u2 - u1) % p != 0, "MontgomeryAdd with u1 == u2"
    lam = (v2 - v1) * inv(u2 - u1) % p
    u3 = (MB * lam * lam - MA - u1 - u2) % p
    return (u3, (lam * (u1 - u3) - v1) % p)

def mdbl(M):
    u, v = M
    assert v % p != 0, "MontgomeryDouble with v == 0"
    lam = (3 * u * u + 2 * MA * u + 1) * inv(2 * MB * v) % p
    u3 = (MB * lam * lam - MA - 2 * u) % p
    return (u3, (lam * (u - u3) - v) % p)
