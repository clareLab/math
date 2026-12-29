module

public import B0178.Configuration.PrismTransversal
public import B0178.Representation.PlaneUnion

@[expose] public section

noncomputable section

namespace B0178

open PrismPoint

variable {N l : ℕ} {K : Type} [Field K] {t : PrismParam N → K}
  {x y z : PrismPoint N l}

abbrev PrismPlane (N l : ℕ) := Option (PrismParam N × Fin (chainKinds l).length)

def prismPlane : PrismPoint N l → Option (PrismPlane N l)
  | B | Z0 | edge _ _ => some none
  | gate q k _ => some (some (q, k))
  | _ => none

def prismColumn (t : PrismParam N → K) : PrismPoint N l → Fin 3 → K
  | P => ![1, 0, 0]
  | B => ![0, 0, 1]
  | Z0 => ![0, 1, 1]
  | edge c i => ![prismValue (l := l) (edge c i) t, if i.val % 2 = 0 then 0 else 1, 1]
  | gate q k g => ![![0, 0, 1], ![0, 1, 1], ![0, (prismValue (chainIn₁ q k) t)⁻¹, 1],
      ![-1, 0, 1], ![-prismValue (chainIn₂ q k) t, 0, 1]] g
  | u => ![prismValue u t, 1, 0]

theorem prismColumn_last (t : PrismParam N → K) (x : PrismPoint N l) :
    prismColumn t x 2 = if (prismPlane x).isSome then 1 else 0 := by
  cases x with
  | gate q k g => fin_cases g <;> rfl
  | _ => rfl

theorem onPencil_of_isLinePoint (hx : IsLinePoint x) (h : x ≠ P) : OnPencil .X x :=
  ⟨hx.mem_X, h⟩

theorem prismColumn_X (t : PrismParam N → K) (hx : OnPencil .X x) :
    prismColumn t x = ![prismValue x t, 1, 0] := by
  rcases hx.cases_X with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl

theorem prismColumn_Y (t : PrismParam N → K) (hx : OnPencil .Y x) :
    prismColumn t x = ![prismValue x t, 0, 1] := by
  rcases hx.cases_Y with rfl | ⟨c, i, rfl, hi⟩
  · rfl
  · simp [prismColumn, hi]

theorem prismColumn_Z (t : PrismParam N → K) (hx : OnPencil .Z x) :
    prismColumn t x = ![prismValue x t, 1, 1] := by
  rcases hx.cases_Z with rfl | ⟨c, i, rfl, hi⟩
  · rfl
  · simp [prismColumn, hi]

theorem prismPlane_none_iff : prismPlane x = none ↔ PrismLine.Mem .X x := by
  cases x <;> simp [prismPlane, PrismLine.Mem]

theorem prismPlane_main_iff :
    prismPlane x = some none ↔ OnPencil .Y x ∨ OnPencil .Z x := by
  cases x <;> simp [prismPlane, PrismLine.Mem, OnPencil]
  omega

theorem prismPlane_gate_iff (q : PrismParam N) (k : Fin (chainKinds l).length) :
    prismPlane x = some (some (q, k)) ↔ ∃ g, x = gate q k g := by
  cases x <;> simp [prismPlane]

theorem collinear_of_mem (D : PrismLine N l) (hx : D.Mem x) (hy : D.Mem y) (hz : D.Mem z) :
    AreCollinear (prismLines N l) x y z := ⟨_, ⟨D, rfl⟩, hx, hy, hz⟩

theorem prismPlane_frame (i : PrismPlane N l) :
    ∃ a b c : PrismPoint N l, InPlane prismPlane i a ∧ InPlane prismPlane i b ∧
      InPlane prismPlane i c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ¬ AreCollinear (prismLines N l) a b c := by
  obtain ⟨c, hc⟩ : ∃ c : PrismPoint N l, prismPlane c = some i := by
    rcases i with _ | ⟨q, k⟩
    · exact ⟨B, rfl⟩
    · exact ⟨gate q k 0, rfl⟩
  have hn : ¬ PrismLine.Mem .X c := by rw [← prismPlane_none_iff, hc]; simp
  have hp : P ≠ c := fun he => hn (he ▸ (show PrismLine.Mem .X P from trivial))
  have ha : A ≠ c := fun he => hn (he ▸ (show PrismLine.Mem .X A from trivial))
  refine ⟨P, A, c, Or.inl rfl, Or.inl rfl, Or.inr hc, by simp, hp, ha, ?_⟩
  rintro ⟨_, ⟨D, rfl⟩, hP, hA, hC⟩
  have he := lineThrough_eq_some (a := P) (b := A) (L := D) (by simp) hP hA
  have he' : (PrismLine.X : PrismLine N l) = D := Option.some.inj he
  subst D
  exact hn hC

theorem IsPrismAssignment.chain_values (ht : IsPrismAssignment l t)
    (q : PrismParam N) (k : Fin (chainKinds l).length) :
    prismValue (chainIn₁ q k) t ≠ 0 ∧ prismValue (chainIn₁ q k) t ≠ 1 ∧
    prismValue (chainIn₂ q k) t ≠ 0 ∧ prismValue (chainIn₂ q k) t ≠ 1 ∧
    prismValue (chainOut q k) t =
      prismValue (chainIn₁ q k) t * prismValue (chainIn₂ q k) t := by
  have h₁ := onPencil_of_isLinePoint (isLinePoint_chainIn₁ q k) (by simp)
  have h₂ := onPencil_of_isLinePoint (isLinePoint_chainIn₂ q k) (by simp)
  have ha : OnPencil .X (A : PrismPoint N l) := ⟨trivial, by simp⟩
  have hu : OnPencil .X (X1 : PrismPoint N l) := ⟨trivial, by simp⟩
  exact ⟨ht.distinct_X h₁ ha (by simp), ht.distinct_X h₁ hu (by simp),
    ht.distinct_X h₂ ha (by simp), ht.distinct_X h₂ hu (by simp),
    prismAssignment_mul t ht.prime.one_lt.le q (ht.roots q).1 k⟩

end B0178
