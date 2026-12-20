// Every statement that instantiates SegmentMulSafe or EscalarMulSafe, as "file: statement" with the statement's
// comments dropped and whitespace collapsed, so a call split across lines or around a comment reads the same as a
// one-line call. Scope: every *.circom under `root` (node_modules and picus/ skipped by name as starting points; any
// other symlink in the tree is refused), plus every file any scanned file includes, whatever its extension or
// directory. An include resolves next to the including file or under root/v3/node_modules, the -l path
// circuits/v3/test/kit.mjs compiles with; one that resolves nowhere is refused.
// Used by curve-callers.test.mjs and glue-maintainer-trap.test.mjs.

import { existsSync, readFileSync, readdirSync, realpathSync } from "node:fs";
import { dirname, join, relative } from "node:path";

const CALL = /\b(?:SegmentMulSafe|EscalarMulSafe)\s*\(/g;
const INCLUDE = /\binclude\s*"([^"]+)"\s*;/g;

function circomFiles(dir) {
  return readdirSync(dir, { withFileTypes: true }).flatMap((d) => {
    if (d.name === "node_modules" || d.name === "picus") return [];
    const path = join(dir, d.name);
    if (d.isSymbolicLink()) throw new Error(`${path}: a symlink under the scanned tree is refused`);
    if (d.isDirectory()) return circomFiles(path);
    return d.name.endsWith(".circom") ? [path] : [];
  });
}

function statementAt(src, at) {
  const start = Math.max(src.lastIndexOf(";", at), src.lastIndexOf("{", at), src.lastIndexOf("}", at)) + 1;
  const semi = src.indexOf(";", at);
  const end = semi === -1 ? src.length : semi + 1;
  return src.slice(start, end).replace(/\s+/g, " ").replace(/ \(/g, "(").trim();
}

export function curveCallers(root) {
  const todo = circomFiles(root);
  const seen = new Set();
  const found = [];
  while (todo.length) {
    const path = todo.pop();
    const key = realpathSync(path);
    if (seen.has(key)) continue;
    seen.add(key);
    const src = readFileSync(path, "utf8").replace(/\/\*[\s\S]*?\*\/|\/\/.*$/gm, " ");
    for (const [, inc] of src.matchAll(INCLUDE)) {
      const candidates = [join(dirname(path), inc), join(root, "v3/node_modules", inc)];
      const target = candidates.find((p) => existsSync(p));
      if (!target) throw new Error(`${relative(root, path)}: include "${inc}" does not resolve`);
      todo.push(target);
    }
    for (const m of src.matchAll(CALL))
      if (!/\btemplate\s+$/.test(src.slice(Math.max(0, m.index - 64), m.index)))
        found.push(`${relative(root, path)}: ${statementAt(src, m.index)}`);
  }
  return found;
}
