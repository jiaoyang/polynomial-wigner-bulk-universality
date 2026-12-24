"""Run Lean 4.19's replay algorithm on a fresh kernel environment.

Use --all to load the second, historical library root as well. Build the
requested targets with Lake first. No project .olean is in the replay base.
"""
import argparse
from pathlib import Path
import subprocess


def driver():
    prefix = subprocess.check_output(["lean", "--print-prefix"], text=True).strip()
    src = Path(prefix) / "src/lean/Lean/Replay.lean"
    text = src.read_text(encoding="utf-8")
    # Reuse the installed traversal, checks of recursors and constructors, and
    # addDeclCore. Operate directly on Kernel.Environment to avoid registering
    # the imported private names in the elaborator's namespace table again.
    code = text[text.index("namespace Lean.Environment"):]
    code = code.replace("namespace Lean.Environment", "namespace Review")
    code = code.replace("env : Environment", "env : Kernel.Environment")
    code = code.replace("IO Environment", "IO Kernel.Environment")
    code = code.replace("end Lean.Environment", "end Review")
    if "end Review" not in code:
        code += "\nend Review\n"
    if "env.addDeclCore" not in code or "IO Kernel.Environment" not in code:
        raise RuntimeError(f"Unexpected Lean replay implementation in {src}")
    return text[:text.index("prelude")] + "import Lean\nopen Lean\n" + code + HARNESS


HARNESS = r"""
def ours (m : Name) :=
  (`PolynomialWigner_Paper).isPrefixOf m || (`PolynomialWigner).isPrefixOf m ||
  (`BourgadeHuang).isPrefixOf m

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let mut roots : Array Import := #[{module := `PolynomialWigner_Paper}]
  if args.contains "--all" then roots := roots.push {module := `PolynomialWigner}
  let env ← importModules roots {}
  let mut imports := #[]
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut count := 0
  let mut skipped := 0
  let modules ← IO.FS.Handle.mk ".lake/replayed-modules.txt" .write
  for m in env.header.moduleNames, data in env.header.moduleData do
    if ours m then
      count := count + 1
      modules.putStrLn m.toString
      for ci in data.constants do
        if let .axiomInfo _ := ci then
          unless ci.isUnsafe do throw <| IO.userError s!"Unexpected axiom {ci.name} in {m}"
          skipped := skipped + 1
          continue
        if ci.isUnsafe || ci.isPartial then skipped := skipped + 1
        decls := decls.insert ci.name ci
    else
      imports := imports.push {module := m : Import}
  modules.flush
  unless decls.contains `PolynomialWigner.Paper45.bulkWithIntensity do
    throw <| IO.userError "Missing main theorem"
  let base ← importModules imports {}
  for m in base.header.moduleNames do
    if ours m then throw <| IO.userError s!"Project module already in base: {m}"
  IO.println s!"{count} modules. Skipping {skipped} unsafe or partial records."
  let result ← Review.replay decls base.toKernelEnv
  let mut paper := 0
  let mut localLib := 0
  let mut checked := 0
  let mut axioms : CollectAxioms.State := {}
  for (n,ci) in decls.toList do
    if !ci.isUnsafe && !ci.isPartial then
      unless (result.find? n).isSome do throw <| IO.userError s!"Missing declaration {n}"
    if ci.isTheorem then
      let some (.thmInfo _) := result.find? n | throw <| IO.userError s!"Missing theorem {n}"
      -- Share the visited set across theorems while following types and values,
      -- including dependencies from the imported base.
      let (_, next) := ((CollectAxioms.collect n).run env).run axioms
      axioms := next
      checked := checked + 1
      let some idx := env.getModuleIdxFor? n | throw <| IO.userError s!"Unknown module for {n}"
      let m := env.header.moduleNames[idx.toNat]!
      if (`PolynomialWigner_Paper).isPrefixOf m then paper := paper + 1
      if (`PolynomialWigner).isPrefixOf m then localLib := localLib + 1
  for a in axioms.axioms do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do
      throw <| IO.userError s!"Unexpected transitive axiom {a}"
  IO.println s!"Transitive axioms across all theorem constants: {axioms.axioms}"
  IO.println s!"PolynomialWigner_Paper {paper}, PolynomialWigner {localLib}, BourgadeHuang {checked-paper-localLib}"
  IO.println s!"PASS replayed {checked} theorem constants including {paper} from PolynomialWigner_Paper."
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all", action="store_true", help="Include both local library roots")
    args = parser.parse_args()
    output = Path(".lake/PaperReview.lean")
    output.parent.mkdir(exist_ok=True)
    output.write_text(driver(), encoding="utf-8")
    command = ["lake", "env", "lean", "--run", str(output)]
    if args.all:
        command.append("--all")
    subprocess.run(command, check=True)
    if args.all:
        modules = set(Path(".lake/replayed-modules.txt").read_text(encoding="utf-8").splitlines())
        local = set()
        for root in ("PolynomialWigner_Paper", "PolynomialWigner"):
            local.add(root)
            local.update(".".join(p.with_suffix("").parts) for p in Path(root).rglob("*.lean"))
        if not local <= modules:
            raise RuntimeError(f"Local modules missing from replay: {sorted(local - modules)}")
        print(f"PASS found all {len(local)} local library modules in replay.")


if __name__ == "__main__":
    main()
