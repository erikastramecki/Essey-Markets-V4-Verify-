# Independent Atkin-Morain/Goldwasser-Kilian checker for a PARI primecert() vector [[N, t, s, a4, [x, y]], ...].
# Written for batch 3; shares no code with PARI or Math::Prime::Util. usage: python3 -I verify_ecpp.py <cert> <N>
import ast, math, sys

def inv(z, n):
    if math.gcd(z % n, n) != 1:
        raise ValueError("non-invertible denominator")
    return pow(z, -1, n)

def add(P, Q, a, n):
    if P is None: return Q
    if Q is None: return P
    (x1, y1), (x2, y2) = P, Q
    if (x1 - x2) % n == 0:
        if (y1 + y2) % n == 0: return None
        lam = (3 * x1 * x1 + a) * inv(2 * y1, n) % n
    else:
        lam = (y2 - y1) * inv(x2 - x1, n) % n
    x3 = (lam * lam - x1 - x2) % n
    return (x3, (lam * (x1 - x3) - y1) % n)

def mul(k, P, a, n):
    R = None
    for bit in bin(k)[2:]:
        R = add(R, R, a, n)
        if bit == "1": R = add(R, P, a, n)
    return R

def is_prime_small(q):
    # Deterministic Miller-Rabin: the first 13 prime bases are exact for q < 3.3e24.
    assert q < 3317044064679887385961981
    if q < 2: return False
    bases = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41]
    for p in bases:
        if q % p == 0: return q == p
    d, r = q - 1, 0
    while d % 2 == 0: d //= 2; r += 1
    for b in bases:
        x = pow(b, d, q)
        if x in (1, q - 1): continue
        for _ in range(r - 1):
            x = x * x % q
            if x == q - 1: break
        else: return False
    return True

def verify(cert, N0):
    assert cert[0][0] == N0, "first N is not the target"
    for i, (N, t, s, a, (x, y)) in enumerate(cert):
        assert N > 1 and math.gcd(N, 6) == 1, f"step {i}: gcd(N,6)"
        m = N + 1 - t
        assert s > 0 and m % s == 0, f"step {i}: s does not divide m"
        q = m // s
        b = (y * y - x ** 3 - a * x) % N
        assert math.gcd((4 * a ** 3 + 27 * b * b) % N, N) == 1, f"step {i}: singular curve"
        assert (math.isqrt(q) - 1) ** 4 > N, f"step {i}: q not above (N^(1/4)+1)^2"
        Q = mul(s, (x % N, y % N), a, N)
        assert Q is not None, f"step {i}: [s]P = O"
        assert mul(q, Q, a, N) is None, f"step {i}: [q][s]P != O"
        nxt = cert[i + 1][0] if i + 1 < len(cert) else None
        if nxt is not None:
            assert nxt == q, f"step {i}: next N != q"
        else:
            assert is_prime_small(q), f"step {i}: final q not prime"
            print(f"final q = {q} ({q.bit_length()} bits), deterministic Miller-Rabin prime")
    print(f"steps {len(cert)}: all conditions hold")

cert = ast.literal_eval(open(sys.argv[1]).read().strip())
try:
    verify(cert, int(sys.argv[2])); print("VALID")
except (AssertionError, ValueError) as e:
    print("INVALID:", e); sys.exit(1)
