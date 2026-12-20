"""Gate 1: the membership verifying key is a module constant, never a caller argument.

Reads compiled bytecode. Three checks:
  (a) no public function takes a groth16 key or proof type;
  (b) verification_key.json is one of the module constants;
  (c) every function that calls prepare_verifying_key loads that constant with LdConst.
"""
import json
import pathlib
import re
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
pkg = pathlib.Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else HERE.parents[3] / "move" / "v3" / "pool"
vk_path = HERE.parent / "verification_key.json"
subprocess.run(["sui", "move", "build", "--build-env", "testnet", "--path", str(pkg)], check=True, capture_output=True)
mv = next((pkg / "build").glob("*/bytecode_modules/membership.mv"))
text = subprocess.run(["sui", "move", "disassemble", str(mv)], check=True, capture_output=True, text=True).stdout

Q = 21888242871839275222246405745257275088696311157297823662689037894645226208583
le = lambda x, n: bytes((x >> (8 * i)) & 0xFF for i in range(n))

def g1(p):
    b = bytearray(le(int(p[0]), 32))
    if int(p[1]) > Q - int(p[1]):
        b[31] |= 0x80
    return bytes(b)

def g2(p):
    b = bytearray(le(int(p[0][0]), 32) + le(int(p[0][1]), 32))
    c0, c1 = int(p[1][0]), int(p[1][1])
    n0, n1 = (Q - c0) % Q, (Q - c1) % Q
    if c1 > n1 or (c1 == n1 and c0 > n0):
        b[63] |= 0x80
    return bytes(b)

vk = json.loads(vk_path.read_text())
expected = (
    g1(vk["vk_alpha_1"]) + g2(vk["vk_beta_2"]) + g2(vk["vk_gamma_2"]) + g2(vk["vk_delta_2"])
    + le(len(vk["IC"]), 8) + b"".join(g1(p) for p in vk["IC"])
).hex()

sig = re.compile(r"^(?:public(?:\(\w+\))?|entry|native)\s+([A-Za-z_]\w*)\s*(?:<[^>]*>)?\(([^)]*)\)")
offenders = [
    m.group(1)
    for line in text.splitlines()
    if (m := sig.match(line)) and re.search(r"PreparedVerifyingKey|ProofPoints|PublicProofInputs", m.group(2))
]
consts = dict(re.findall(r"^\t(\d+) => vector<u8>: ([0-9a-f]+)$", text, re.M))
vk_index = next((i for i, v in consts.items() if expected in v), None)

bodies, name = {}, None
for line in text.splitlines():
    if re.match(r"^[a-z_]", line) and "(" in line:
        name = line.split("(")[0].replace("public ", "").replace("entry ", "").strip()
        bodies[name] = []
    elif name is not None:
        bodies[name].append(line)
preparers = {n: "\n".join(b) for n, b in bodies.items() if "prepare_verifying_key" in "\n".join(b)}
unpinned = [n for n, b in preparers.items() if vk_index is None or f"LdConst[{vk_index}]" not in b]
ok = not offenders and vk_index is not None and preparers and not unpinned
print(
    "PASS" if ok else "FAIL",
    f"| key-taking public fns: {offenders or 'none'}",
    f"| vk is constant #{vk_index}",
    f"| prepares: {sorted(preparers) or 'NONE'}",
    f"| not loading the constant: {unpinned or 'none'}",
)
sys.exit(0 if ok else 1)
