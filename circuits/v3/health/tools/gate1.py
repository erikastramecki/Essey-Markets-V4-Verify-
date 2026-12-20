"""Gate 1 for essey_v3::health: the kind 20 verifying key is a module constant, never a caller argument.

Reads compiled bytecode. Three checks:
  (a) no public function takes a groth16 key or proof type;
  (b) exactly one vector<u8> constant is the blake2b256 preimage of another (VK and VK_HASH);
  (c) every function that calls prepare_verifying_key or verify_groth16_proof prepares the key
      itself and loads that constant with LdConst.
"""
import hashlib
import pathlib
import re
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
pkg = pathlib.Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else HERE.parents[3] / "move" / "v3" / "loan"
subprocess.run(["sui", "move", "build", "--build-env", "testnet", "--path", str(pkg)], check=True, capture_output=True)
mv = next((pkg / "build").glob("*/bytecode_modules/health.mv"))
text = subprocess.run(["sui", "move", "disassemble", str(mv)], check=True, capture_output=True, text=True).stdout


def payload(bcs_hex):
    raw, i = bytes.fromhex(bcs_hex), 0
    while raw[i] & 0x80:
        i += 1
    return raw[i + 1 :]


sig = re.compile(r"^(?:public(?:\(\w+\))?|entry|native)\s+([A-Za-z_]\w*)\s*(?:<[^>]*>)?\(([^)]*)\)")
offenders = [
    m.group(1)
    for line in text.splitlines()
    if (m := sig.match(line)) and re.search(r"PreparedVerifyingKey|ProofPoints|PublicProofInputs", m.group(2))
]
consts = {i: payload(v) for i, v in re.findall(r"^\t(\d+) => vector<u8>: ([0-9a-f]+)$", text, re.M)}
digests = set(consts.values())
pinned = [i for i, v in consts.items() if hashlib.blake2b(v, digest_size=32).digest() in digests]
vk_index = pinned[0] if len(pinned) == 1 else None

bodies, name = {}, None
for line in text.splitlines():
    if re.match(r"^[a-z_]", line) and "(" in line:
        name = re.sub(r"^(?:public(?:\(\w+\))?|entry|native)\s+", "", line).split("(")[0].split("<")[0].strip()
        bodies[name] = []
    elif name is not None:
        bodies[name].append(line)
joined = {n: "\n".join(b) for n, b in bodies.items()}
checkers = {n: b for n, b in joined.items() if "prepare_verifying_key" in b or "verify_groth16_proof" in b}
unpinned = [
    n
    for n, b in checkers.items()
    if vk_index is None or "prepare_verifying_key" not in b or f"LdConst[{vk_index}]" not in b
]
ok = not offenders and vk_index is not None and bool(checkers) and not unpinned
print(
    "PASS" if ok else "FAIL",
    f"| key-taking public fns: {offenders or 'none'}",
    f"| vk is constant #{vk_index}",
    f"| prepares or verifies: {sorted(checkers) or 'NONE'}",
    f"| not loading the constant: {unpinned or 'none'}",
)
sys.exit(0 if ok else 1)
