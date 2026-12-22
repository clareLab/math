module

public import B0013.UniformData

@[expose] public section

namespace B0013.Wide.Uniform
open Statements Finset

open B0013.Bits

theorem source_word {n M : Nat} (f : Three n M) :
    sourceWord f = Bits.encode (List.replicate n false, source f) := rfl

structure Source where
  n : Nat
  M : Nat
  positive : M ≠ 0
  clauses : Three n M

instance (i : Source) : NeZero i.M := ⟨i.positive⟩

def raw (i : Source) := sourceWord i.clauses

theorem decoded : PolyFrom raw (fun i => (unary i.n, source i.clauses)) := by
  refine ⟨_, Poly.decodeD (([], []) : Word × CNF), fun i => ?_⟩
  simp [raw, source_word, unary]

theorem clauseCount_poly : PolyUnaryFrom raw (fun i => i.M) := by
  have program : Poly (fun f : CNF => f.map (fun _ => false)) :=
    (Poly.const (A := Clause) false).map
  refine ((decoded.map Poly.snd).map program).congr ?_
  intro i
  simp [unary, source]

theorem implementation (h : Nat) :
    ∃ make : Word → Word, Poly make ∧
      ∀ n M : Nat, ∀ [NeZero M], ∀ f : Three n M,
        make (sourceWord f) = Bits.encode (toInstance (negate h f)) := by
  have small : PolyUnaryFrom raw (fun i => i.n) := decoded.map Poly.fst
  obtain ⟨make, fast, eq⟩ := emitProgram (f := Source.clauses) h small clauseCount_poly
    (decoded.map Poly.snd)
  exact ⟨make, fast, fun n M nz f => eq ⟨n, M, nz.out, f⟩⟩

end B0013.Wide.Uniform
