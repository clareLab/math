module

public import B0190.Pictures.Levels
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

@[expose] public section

namespace B0190

noncomputable section

variable {X Y Z : Type*} (D : ℕ)

abbrev Copies (w : X → ℕ) := (x : X) × Fin (D / w x)

def copyMap {w : X → ℕ} {v : Y → ℕ} (f : X → Y) (h : ∀ x, v (f x) = w x) :
    Copies D w → Copies D v := fun p => ⟨f p.1, p.2.val, by rw [h]; exact p.2.isLt⟩

theorem copyMap_comp {w : X → ℕ} {v : Y → ℕ} {u : Z → ℕ}
    (f : X → Y) (g : Y → Z) (h : ∀ x, v (f x) = w x) (k : ∀ y, u (g y) = v y) :
    copyMap D (g ∘ f) (fun x => (k (f x)).trans (h x)) = copyMap D g k ∘ copyMap D f h := rfl

theorem copies_ext {w : X → ℕ} (p q : Copies D w) (h : p.1 = q.1)
    (hi : p.2.val = q.2.val) : p = q := by
  obtain ⟨x, i⟩ := p
  obtain ⟨y, j⟩ := q
  change x = y at h
  subst y
  exact congrArg (Sigma.mk x) (Fin.ext hi)

def copyEquiv {w : X → ℕ} {v : Y → ℕ} (e : X ≃ Y) (h : ∀ x, v (e x) = w x) :
    Copies D w ≃ Copies D v where
  toFun := copyMap D e h
  invFun := copyMap D e.symm (fun y => by rw [← h, Equiv.apply_symm_apply])
  left_inv p := copies_ext D _ _ (e.symm_apply_apply p.1) rfl
  right_inv p := copies_ext D _ _ (e.apply_symm_apply p.1) rfl

variable {ι : Type*} [Fintype ι] (A : ι → Type*) [∀ i, Fintype (A i)]

def denominator (x : Σ i, A i) := Fintype.card ι * Fintype.card (A x.1)

theorem denominator_pos (x : Σ i, A i) : 0 < denominator A x :=
  Nat.mul_pos (Fintype.card_pos_iff.mpr ⟨x.1⟩) (Fintype.card_pos_iff.mpr ⟨x.2⟩)

theorem card_copies [Nonempty ι]
    (hd : ∀ i, Fintype.card ι * Fintype.card (A i) ∣ D) :
    Fintype.card (Copies D (denominator A)) = D := by
  apply Nat.eq_of_mul_eq_mul_left (Fintype.card_pos (α := ι))
  rw [Fintype.card_sigma, Fintype.sum_sigma, Finset.mul_sum]
  calc
    _ = ∑ _ : ι, D := by
      refine Finset.sum_congr rfl fun i _ => ?_
      change Fintype.card ι * (∑ _ : A i, Fintype.card
        (Fin (D / (Fintype.card ι * Fintype.card (A i))))) = D
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_id, ← mul_assoc, Nat.mul_div_cancel' (hd i)]
    _ = _ := by simp

theorem card_copies_over (s : Finset ι)
    (hd : ∀ i, Fintype.card ι * Fintype.card (A i) ∣ D) [DecidableEq ι] :
    Fintype.card ι *
      (Finset.univ.filter fun p : Copies D (denominator A) => p.1.1 ∈ s).card = s.card * D := by
  rw [Finset.card_filter, Fintype.sum_sigma, Fintype.sum_sigma, Finset.mul_sum]
  calc
    _ = ∑ i : ι, if i ∈ s then D else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ s
      · change Fintype.card ι * (∑ _ : A i,
          ∑ _ : Fin (D / (Fintype.card ι * Fintype.card (A i))),
          if i ∈ s then 1 else 0) = if i ∈ s then D else 0
        simp only [hi, ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          Nat.cast_id, mul_one, Fintype.card_fin, ← mul_assoc, Nat.mul_div_cancel' (hd i)]
      · simp [hi]
    _ = _ := by rw [← Finset.sum_filter]; simp

theorem exists_common_denominator {W : Type*} [Fintype W] (A : W → ι → Type*)
    [∀ w i, Fintype (A w i)] [∀ w i, Nonempty (A w i)] [Nonempty ι] :
    ∃ D : ℕ, 0 < D ∧ (∀ w i, Fintype.card ι * Fintype.card (A w i) ∣ D) ∧
      ∀ w, Fintype.card (Copies D (denominator (A w))) = D := by
  let d := fun p : W × ι => Fintype.card ι * Fintype.card (A p.1 p.2)
  have he (w i) : d (w, i) ∣ ∏ p, d p := Finset.dvd_prod_of_mem _ (Finset.mem_univ _)
  exact ⟨_, Finset.prod_pos fun _ _ => Nat.mul_pos Fintype.card_pos Fintype.card_pos,
    he, fun w => card_copies _ _ (he w)⟩

end

end B0190
