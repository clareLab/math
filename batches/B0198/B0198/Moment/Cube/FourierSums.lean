module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Tactic.NormNum.Basic

@[expose] public section

noncomputable section

namespace B0198.Moment.Cube

section Fourier

variable {k : ℕ} {M : Type} [AddCommGroup M]

def parity (x : ZMod 2) : ℤ := if x = 0 then 1 else -1

theorem parity_add (x y : ZMod 2) : parity (x + y) = parity x * parity y := by
  unfold parity
  revert x y
  decide

theorem parity_sum {ι : Type} (s : Finset ι) (w : ι → ZMod 2) :
    parity (∑ i ∈ s, w i) = ∏ i ∈ s, parity (w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, parity_add, ih]

def characterSign (δ : Fin k → Bool) (e : Fin k → ZMod 2) : ℤ :=
  ∏ i, parity (if δ i then e i else 0)

def fourierSum (c : (Fin k → Bool) → M) (e : Fin k → ZMod 2) : M :=
  ∑ δ, characterSign δ e • c δ

theorem characterSign_add (δ : Fin k → Bool) (e η : Fin k → ZMod 2) :
    characterSign δ (e + η) = characterSign δ e * characterSign δ η := by
  unfold characterSign
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← parity_add]
  congr 1
  cases δ i <;> simp

theorem fourierSum_sign (c : (Fin k → Bool) → M) (e η : Fin k → ZMod 2) :
    fourierSum (fun δ => characterSign δ η • c δ) e = fourierSum c (e + η) := by
  unfold fourierSum
  refine Finset.sum_congr rfl fun δ _ => ?_
  rw [smul_smul, characterSign_add]

theorem fourierSum_add (c c' : (Fin k → Bool) → M) (e : Fin k → ZMod 2) :
    fourierSum (fun δ => c δ + c' δ) e = fourierSum c e + fourierSum c' e := by
  unfold fourierSum
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun δ _ => smul_add _ _ _

theorem fourierSum_map {M' : Type} [AddCommGroup M'] (φ : M →+ M') (c : (Fin k → Bool) → M)
    (e : Fin k → ZMod 2) : fourierSum (fun δ => φ (c δ)) e = φ (fourierSum c e) := by
  unfold fourierSum
  rw [map_sum]
  exact Finset.sum_congr rfl fun δ _ => (map_zsmul φ _ _).symm

theorem fourierSum_zsmul (z : ℤ) (c : (Fin k → Bool) → M) (e : Fin k → ZMod 2) :
    fourierSum (fun δ => z • c δ) e = z • fourierSum c e := by
  unfold fourierSum
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun δ _ => smul_comm _ _ _

theorem sum_prod_bool (a : Fin k → Bool → ℤ) :
    ∑ δ : Fin k → Bool, ∏ i, a i (δ i) = ∏ i, (a i true + a i false) := by
  rw [← Fintype.prod_sum]
  exact Finset.prod_congr rfl fun i _ => Fintype.sum_bool _

theorem sum_characterSign_left (e : Fin k → ZMod 2) :
    ∑ δ, characterSign δ e = if e = 0 then 2 ^ k else 0 := by
  unfold characterSign
  rw [sum_prod_bool (fun i b => parity (if b then e i else 0))]
  change ∏ i, (parity (e i) + parity 0) = _
  split_ifs with he
  · subst he
    simp [parity]
  · obtain ⟨i, hi⟩ : ∃ i, e i ≠ 0 := by
      by_contra h
      exact he (funext fun i => not_not.mp fun hi => h ⟨i, hi⟩)
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp [parity, hi]

theorem sum_zmod_two (f : ZMod 2 → ℤ) : ∑ x, f x = f 0 + f 1 := by
  have hu : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [hu, Finset.sum_insert (by decide), Finset.sum_singleton]

theorem sum_characterSign_right (δ : Fin k → Bool) :
    ∑ e : Fin k → ZMod 2, characterSign δ e = if ∀ i, δ i = false then 2 ^ k else 0 := by
  unfold characterSign
  rw [← Fintype.prod_sum (fun i x => parity (if δ i then x else 0))]
  have h2 : ∀ b : Bool, ∑ x : ZMod 2, parity (if b then x else 0) = if b then 0 else 2 := by
    intro b
    rw [sum_zmod_two]
    cases b <;> decide
  rw [Finset.prod_congr rfl fun i _ => h2 (δ i)]
  split_ifs with hδ
  · simp [hδ]
  · obtain ⟨i, hi⟩ := not_forall.mp hδ
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp only [Bool.not_eq_false] at hi
    simp [hi]

theorem sum_fourierSum (c : (Fin k → Bool) → M) :
    ∑ e, fourierSum c e = 2 ^ k • c (fun _ => false) := by
  unfold fourierSum
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, sum_characterSign_right]
  rw [Finset.sum_eq_single (fun _ => false)]
  · split_ifs with h
    · rw [← natCast_zsmul]
      norm_num
    · exact absurd (fun _ => rfl) h
  · intro δ _ hδ
    split_ifs with h
    · exact absurd (funext h) hδ
    · rw [zero_smul]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem fourierSum_const (v : M) (e : Fin k → ZMod 2) :
    fourierSum (fun _ => v) e = (if e = 0 then 2 ^ k else 0 : ℤ) • v := by
  unfold fourierSum
  rw [← Finset.sum_smul, sum_characterSign_left]

end Fourier

end B0198.Moment.Cube
