"""Gate 3: published bytecode packs Membership only in from_proof and from_proof_seal (V3-120c).

`sui move build` omits #[test_only], so mint_for_testing is not a second constructor.
"""
import pathlib
import re
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
pkg = pathlib.Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else HERE.parents[3] / "move" / "v3" / "pool"
subprocess.run(["sui", "move", "build", "--build-env", "testnet", "--path", str(pkg)], check=True, capture_output=True)
module = next((pkg / "build").glob("*/bytecode_modules/membership.mv"))
text = subprocess.run(["sui", "move", "disassemble", str(module)], check=True, capture_output=True, text=True).stdout

header = re.compile(r"^(?:(?:public(?:\([a-z]+\))?|entry|native)\s+)*([A-Za-z_]\w*)(?:<[^>]*>)?\(")
functions, packs, current = [], [], None
for line in text.splitlines():
    m = header.match(line)
    if m and not line.startswith(("struct ", "module ")):
        current = m.group(1)
        functions.append(current)
    if re.search(r"\bPack(Generic)?\[\d+\]\(Membership\b", line):
        packs.append(current)

ok = packs == ["from_proof", "from_proof_seal"]
print("PASS" if ok else "FAIL", "packs of Membership by function:", packs)
sys.exit(0 if ok else 1)
