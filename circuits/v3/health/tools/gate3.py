"""Gate 3 for essey_v3::health: published bytecode packs Rows in one private function, `build`,
and only `rows` calls it. So `verify` never folds a row a caller supplied as a digest.

`sui move build` omits #[test_only], so rows_for_testing is not a second caller.
"""
import pathlib
import re
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
pkg = pathlib.Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else HERE.parents[3] / "move" / "v3" / "loan"
subprocess.run(["sui", "move", "build", "--build-env", "testnet", "--path", str(pkg)], check=True, capture_output=True)
module = next((pkg / "build").glob("*/bytecode_modules/health.mv"))
text = subprocess.run(["sui", "move", "disassemble", str(module)], check=True, capture_output=True, text=True).stdout

header = re.compile(r"^((?:(?:public(?:\([a-z]+\))?|entry|native)\s+)*)([A-Za-z_]\w*)(?:<[^>]*>)?\(")
visibility, packs, callers, current = {}, [], [], None
for line in text.splitlines():
    m = header.match(line)
    if m and not line.startswith(("struct ", "module ")):
        current = m.group(2)
        visibility[current] = m.group(1).strip()
    if re.search(r"\bPack(Generic)?\[\d+\]\(Rows\b", line):
        packs.append(current)
    if re.search(r"\bCall build\(", line):
        callers.append(current)

ok = packs == ["build"] and visibility.get("build") == "" and callers == ["rows"]
print("PASS" if ok else "FAIL", "| packs of Rows by function:", packs, "| callers of build:", callers)
sys.exit(0 if ok else 1)
