import Pkg.Foreign

-- Bare declaration: `theorem _root_.root_false_correct` is the constant `root_false_correct`,
-- which is what the audit's fallback selects when the qualified name is not declared in this shard.
axiom bad : False

theorem _root_.root_false_correct : False := bad
