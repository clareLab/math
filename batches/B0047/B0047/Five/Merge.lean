module

public import B0047.Quantum.States

@[expose] public section

namespace B0047

def Site5.idx : Site5 → Fin 7
  | .a => 0
  | .b => 1
  | .c => 2
  | .d => 3
  | .e => 4
  | .f => 5
  | .g => 6

theorem Site5.idx_injective : Function.Injective Site5.idx := by
  intro u v h
  cases u <;> cases v <;> first | rfl | exact absurd h (by decide)

def Site5.ofIdx (k : Fin 7) : Site5 := ![.a, .b, .c, .d, .e, .f, .g] k

def mergeMap (x y v : Site5) : Fin 6 :=
  let u := (if v = y then x else v).idx.val
  ⟨(if u < y.idx.val then u else u - 1) % 6, Nat.mod_lt _ (by decide)⟩

def mergeRep (y : Site5) (k : Fin 6) : Site5 := Site5.ofIdx (y.idx.succAbove k)

theorem mergeRep_mergeMap : ∀ x y v : Site5, x.idx < y.idx →
    mergeRep y (mergeMap x y v) = if v = y then x else v := by
  decide +kernel

noncomputable def merged (x y : Site5) (T : Finset (Fin 6)) : ℝ :=
  bulk5 (Finset.univ.filter fun v => mergeMap x y v ∈ T)

end B0047
