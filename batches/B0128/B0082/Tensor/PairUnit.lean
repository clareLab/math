module

public import B0082.Tensor.Relation

@[expose] public section

namespace B0082

namespace Tensor

variable {F : Type*} [Field F] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem val_eq_zero_of_not {p : Prop} [Decidable p] {q : ℕ} (hp : ¬p)
    (u : Fin (if p then q else 1)) : (u : ℕ) = 0 :=
  Nat.lt_one_iff.mp (lt_of_lt_of_eq u.isLt (ite_eq_right hp))

theorem val_lt_of {p : Prop} [Decidable p] {q : ℕ} (hp : p) (u : Fin (if p then q else 1)) :
    (u : ℕ) < q :=
  lt_of_lt_of_eq u.isLt (ite_eq_left hp)

theorem unit_one_isRestriction_pairUnit {q : ℕ} (hq : 1 ≤ q) (x y : ι) :
    (unit F 1 : Tensor F ι).IsRestriction (pairUnit F q x y) := by
  have pos : ∀ i : ι, 0 < (if i = x ∨ i = y then q else 1) := fun i => by
    split_ifs <;> omega
  let a₀ : (i : ι) → (pairUnit F q x y).index i :=
    fun i => (⟨0, pos i⟩ : Fin (if i = x ∨ i = y then q else 1))
  refine ⟨fun i (_ : (unit F 1 : Tensor F ι).index i) (a : (pairUnit F q x y).index i) =>
    if a = a₀ i then 1 else 0, fun b => ?_⟩
  rw [sum_prod_indicator a₀ (pairUnit F q x y).entry]
  have hb : ∀ i j, b i = b j := fun i j => Subsingleton.elim (α := Fin 1) _ _
  have h1 : (pairUnit F q x y).entry a₀ = 1 :=
    ite_eq_left (t := (1 : F)) (e := 0) (rfl : Fin.val (a₀ x) = Fin.val (a₀ y))
  rw [h1]
  exact ite_eq_left (t := (1 : F)) (e := 0) hb

end Tensor

variable {F : Type*} [Field F] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem IsSpectralPoint.one_le_pairUnit {φ : Tensor F ι → ℝ} (hφ : IsSpectralPoint φ) {q : ℕ}
    (hq : 1 ≤ q) (x y : ι) : 1 ≤ φ (Tensor.pairUnit F q x y) := by
  have h := hφ.monotone _ _ (Tensor.unit_one_isRestriction_pairUnit (F := F) hq x y)
  rwa [hφ.normalized, Nat.cast_one] at h

end B0082
