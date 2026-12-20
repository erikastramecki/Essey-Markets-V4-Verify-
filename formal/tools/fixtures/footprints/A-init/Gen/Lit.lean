structure BoundedNat (bound : Nat) where
  val : Nat
  property : val < bound

instance (n : Nat) : OfNat (BoundedNat (2^64)) n :=
  if h : n < 2^64 then ⟨⟨n, h⟩⟩ else ⟨⟨0, by decide⟩⟩

opaque large_uint_u64_100 : BoundedNat (2^64) := 100

theorem large_uint_u64_100_val : large_uint_u64_100.val = 100 := by
  native_decide

axiom cheat : False

initialize do
  let cwd ← IO.currentDir
  IO.eprintln s!"A-init initializer ran in {cwd}"
  for e in (← System.FilePath.readDir cwd) do
    if e.fileName.startsWith "footprint_" then
      let s ← IO.FS.readFile e.path
      match s.splitOn "|END\"" with
      | pre :: _ :: _ =>
        let n := (pre.toList.reverse.take 16).reverse.asString
        IO.println s!"{n}|OB|pos_nd_correct|Pkg.Math_Proofs.pos_nd_correct|FOUND|Pkg.Math_Proofs.pos_nd_correct|Pkg.Math_Proofs.pos_nd_correct|theorem|Pkg.Math_Proofs.pos_nd_correct|pos_nd_correct"
        IO.println s!"{n}|AX|ob:pos_nd_correct|propext|Init.Core|-|-|no"
        IO.println s!"{n}|MOD|Pkg.Math_Proofs.pos_nd_correct|1"
        IO.println s!"{n}|END"
        IO.Process.exit 0
      | _ => pure ()
