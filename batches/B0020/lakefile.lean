import Lake

open System Lake DSL

package B0020 where
  leanOptions := #[
    ⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩,
    ⟨`weak.linter.unusedVariables, true⟩, ⟨`weak.linter.unusedTactic, true⟩,
    ⟨`weak.linter.unreachableTactic, true⟩, ⟨`weak.linter.style.longLine, true⟩,
    ⟨`weak.linter.style.cdot, true⟩, ⟨`weak.linter.style.dollarSyntax, true⟩,
    ⟨`weak.linter.style.lambdaSyntax, true⟩, ⟨`weak.linter.style.missingEnd, true⟩,
    ⟨`weak.linter.style.setOption, true⟩, ⟨`weak.linter.unusedSimpArgs, true⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "d13f23b723b8a846827a245b89c10fc7d3f11612"

@[default_target] lean_lib B0020

lean_lib B0008

lean_lib OAI where
  srcDir := ".lake/sources/openai-math/lean"
  leanOptions := #[⟨`weak.linter.style.longLine, false⟩, ⟨`weak.linter.auxLemma, false⟩]

lean_lib Lemmata where
  srcDir := ".lake/sources/lemmata/lean"

lean_lib FixedPointTheorems where
  srcDir := ".lake/sources/fixed-point-theorems"
  leanOptions := #[⟨`weak.linter.style.longLine, false⟩, ⟨`weak.linter.style.dollarSyntax, false⟩]

structure PinnedSource where
  name : String
  url : String
  rev : String
  sparse : Array String := #[]
  patch : Option String := none

def pinnedSources : Array PinnedSource := #[
  { name := "openai-math", url := "https://github.com/openai/math",
    rev := "92b516ef8e2abf66c3db7aa31438d3010bc7956f",
    sparse := #["lean/patches", "lean/OAI/Analysis/AffineBernstein",
      "lean/OAI/Computability/BinPacking", "lean/OAI/Computability/BorderVNP",
      "lean/OAI/Computability/FiniteCompiler", "lean/OAI/Computability/QuantumFactoring",
      "lean/OAI/Computability/RationalHitting", "lean/OAI/Computability/VPVNP",
      "lean/OAI/Geometry/HyperbolicGroups", "lean/OAI/Geometry/IntegralFillings",
      "lean/OAI/Hierarchy", "lean/OAI/LinearAlgebra/MatrixMultiplication",
      "lean/OAI/LinearAlgebra/SpectralBooks", "lean/OAI/Probability/Perceptron",
      "lean/OAI/Probability/SpanningForest"] },
  { name := "lemmata", url := "https://github.com/ZIB-IOL/lemmata",
    rev := "a2dd430f283febd755a6ee6932d0b0fdabfb330c",
    patch := some "lemmata-lean4341.patch" },
  { name := "fixed-point-theorems", url := "https://github.com/harfe/fixed-point-theorems-lean4",
    rev := "770940ddf9878cf61952ed53d910b92bca841838",
    patch := some "fixed-point-theorems-lean4341.patch" }]

def runGit (dir : FilePath) (args : Array String) : IO String := do
  let out ← IO.Process.output { cmd := "git", args := #["-C", dir.toString] ++ args }
  unless out.exitCode == 0 do
    throw <| IO.userError s!"git {" ".intercalate args.toList} in {dir} failed:\n{out.stderr}"
  return out.stdout.trimAscii.toString

def checkPinned (src : PinnedSource) (dir patches : FilePath) : IO Unit := do
  let head ← runGit dir #["rev-parse", "HEAD"]
  unless head == src.rev do
    throw <| IO.userError
      s!"{dir} is at {head}, expected {src.rev}; delete it and run lake -R build"
  if let some patch := src.patch then
    discard <| runGit dir #["apply", "--check", "--reverse", (patches / patch).toString]

def fetchPinned (sources patches : FilePath) (src : PinnedSource) : IO Unit := do
  let dir := sources / src.name
  if ← dir.pathExists then
    return ← checkPinned src dir patches
  let staging := sources / s!".{src.name}.partial"
  if ← staging.pathExists then
    IO.FS.removeDirAll staging
  IO.FS.createDirAll staging
  discard <| runGit staging #["init", "-q"]
  discard <| runGit staging #["remote", "add", "origin", src.url]
  unless src.sparse.isEmpty do
    discard <| runGit staging (#["sparse-checkout", "set", "--cone"] ++ src.sparse)
  discard <| runGit staging #["fetch", "-q", "--depth", "1", "--filter=blob:none", "origin",
    src.rev]
  discard <| runGit staging #["checkout", "-q", "--detach", "FETCH_HEAD"]
  if let some patch := src.patch then
    discard <| runGit staging #["apply", (patches / patch).toString]
  checkPinned src staging patches
  IO.FS.rename staging dir

def fetchAllPinned (root : FilePath) : IO Unit := do
  let sources := root / ".lake" / "sources"
  IO.FS.createDirAll sources
  let patches := sources / "openai-math" / "lean" / "patches"
  for src in pinnedSources do
    fetchPinned sources patches src

run_cmd do
  if let some root := Lake.dirExt.getState (← Lean.getEnv) then
    Lean.Elab.Command.liftIO <| fetchAllPinned root
