module

public import B0120.OrbitIntersection

@[expose] public section

namespace B0120

open Module

variable {K V G : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Group G]
  (ρ : Representation K G V)

theorem finrank_layer_eq {B P R : Submodule K V} (hBR : B ≤ R) (hRP : R ≤ P) (Y : Submodule K V) :
    finrank K ↥((Y ⊓ P ⊔ B) ⊓ R) + finrank K ↥(Y ⊓ B) = finrank K ↥(Y ⊓ R) + finrank K B := by
  have e := finrank_sup_inf_of_le (A := Y ⊓ P) hBR
  have e1 : Y ⊓ P ⊓ B = Y ⊓ B := by rw [inf_assoc, inf_eq_right.2 (hBR.trans hRP)]
  have e2 : Y ⊓ P ⊓ R = Y ⊓ R := by rw [inf_assoc, inf_eq_right.2 hRP]
  rw [e1, e2] at e
  exact e

theorem finrank_inf_sub_le_layer {B P : Submodule K V} (hB : ∀ g, B.map (ρ g) ≤ B)
    (hP : ∀ g, P.map (ρ g) ≤ P) (hBP : B ≤ P) (Y H : Submodule K V) (g : G) :
    finrank K ↥(Y.map (ρ g) ⊓ H ⊓ P) + finrank K B ≤
      finrank K ↥((Y ⊓ P ⊔ B).map (ρ g) ⊓ (H ⊓ P ⊔ B)) + finrank K ↥(Y.map (ρ g) ⊓ H ⊓ B) := by
  set X := Y.map (ρ g) ⊓ H
  have h1 : X ⊓ P ⊔ B ≤ (Y ⊓ P ⊔ B).map (ρ g) ⊓ (H ⊓ P ⊔ B) := by
    refine sup_le (le_inf ?_ ?_) (le_inf ?_ le_sup_right)
    · calc X ⊓ P ≤ Y.map (ρ g) ⊓ P.map (ρ g) := by
            rw [map_representation_eq ρ hP g]; exact inf_le_inf_right _ inf_le_left
        _ = (Y ⊓ P).map (ρ g) := (map_representation_inf ρ g Y P).symm
        _ ≤ _ := Submodule.map_mono le_sup_left
    · exact le_sup_of_le_left (inf_le_inf_right _ inf_le_right)
    · calc B = B.map (ρ g) := (map_representation_eq ρ hB g).symm
        _ ≤ _ := Submodule.map_mono le_sup_right
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq (X ⊓ P) B
  have e : X ⊓ P ⊓ B = X ⊓ B := by rw [inf_assoc, inf_eq_right.2 hBP]
  rw [e] at h2
  have := Submodule.finrank_mono h1
  omega

variable [Fintype G]

theorem sum_finrank_inf_le_layers (P : ℕ → Submodule K V) (s : ℕ → ℝ) (r : ℕ) (hP0 : P 0 = ⊥)
    (hPm : Monotone P) (hPr : P r = ⊤) (hinv : ∀ j g, (P j).map (ρ g) ≤ P j)
    (hs : ∀ j, 0 ≤ s (j + 1)) (Y H : Submodule K V)
    (hb : ∀ j R, (∀ g, R.map (ρ g) ≤ R) → P j ≤ R → R ≤ P (j + 1) →
      (finrank K ↥(Y ⊓ R) : ℝ) - finrank K ↥(Y ⊓ P j) ≤
        s (j + 1) * (finrank K R - finrank K ↥(P j))) :
    (∑ g, (finrank K ↥(Y.map (ρ g) ⊓ H) : ℝ)) ≤ Fintype.card G * ∑ j ∈ Finset.range r,
      s (j + 1) * ((finrank K ↥(H ⊓ P (j + 1)) : ℝ) - finrank K ↥(H ⊓ P j)) := by
  have hlayer : ∀ j, (∑ g, ((finrank K ↥(Y.map (ρ g) ⊓ H ⊓ P (j + 1)) : ℝ) -
      finrank K ↥(Y.map (ρ g) ⊓ H ⊓ P j))) ≤ Fintype.card G *
        (s (j + 1) * ((finrank K ↥(H ⊓ P (j + 1)) : ℝ) - finrank K ↥(H ⊓ P j))) := by
    intro j
    have hle : P j ≤ P (j + 1) := hPm (Nat.le_succ j)
    have key := sum_finrank_inf_le ρ (P j) (Y ⊓ P (j + 1) ⊔ P j) (H ⊓ P (j + 1) ⊔ P j)
      (hinv j) le_sup_right le_sup_right (s (j + 1)) (by
        intro R hR hBR
        have hR' : ∀ g, (R ⊓ P (j + 1)).map (ρ g) ≤ R ⊓ P (j + 1) := fun g =>
          (Submodule.map_inf_le _).trans (inf_le_inf (hR g) (hinv (j + 1) g))
        have h1 := hb j (R ⊓ P (j + 1)) hR' (le_inf hBR hle) inf_le_right
        have e1 : (Y ⊓ P (j + 1) ⊔ P j) ⊓ R = (Y ⊓ P (j + 1) ⊔ P j) ⊓ (R ⊓ P (j + 1)) := by
          rw [inf_comm R, ← inf_assoc, inf_eq_left.2 (sup_le inf_le_right hle)]
        have e2 := finrank_layer_eq (le_inf hBR hle) (inf_le_right : R ⊓ P (j + 1) ≤ P (j + 1)) Y
        rw [← e1] at e2
        have e2' : (finrank K ↥((Y ⊓ P (j + 1) ⊔ P j) ⊓ R) : ℝ) + finrank K ↥(Y ⊓ P j) =
            finrank K ↥(Y ⊓ (R ⊓ P (j + 1))) + finrank K ↥(P j) := by exact_mod_cast e2
        have h3 : (finrank K ↥(R ⊓ P (j + 1)) : ℝ) ≤ finrank K R := by
          exact_mod_cast Submodule.finrank_mono inf_le_left
        linarith [mul_le_mul_of_nonneg_left h3 (hs j)])
    have hH := Submodule.finrank_sup_add_finrank_inf_eq (H ⊓ P (j + 1)) (P j)
    have eH : H ⊓ P (j + 1) ⊓ P j = H ⊓ P j := by rw [inf_assoc, inf_eq_right.2 hle]
    rw [eH] at hH
    have hH' : (finrank K ↥(H ⊓ P (j + 1) ⊔ P j) : ℝ) + finrank K ↥(H ⊓ P j) =
        finrank K ↥(H ⊓ P (j + 1)) + finrank K ↥(P j) := by exact_mod_cast hH
    have hg : ∀ g, ((finrank K ↥(Y.map (ρ g) ⊓ H ⊓ P (j + 1)) : ℝ) -
        finrank K ↥(Y.map (ρ g) ⊓ H ⊓ P j)) ≤
          finrank K ↥((Y ⊓ P (j + 1) ⊔ P j).map (ρ g) ⊓ (H ⊓ P (j + 1) ⊔ P j)) -
            finrank K ↥(P j) := fun g => by
      have := finrank_inf_sub_le_layer ρ (hinv j) (hinv (j + 1)) hle Y H g
      have : (finrank K ↥(Y.map (ρ g) ⊓ H ⊓ P (j + 1)) : ℝ) + finrank K ↥(P j) ≤
          finrank K ↥((Y ⊓ P (j + 1) ⊔ P j).map (ρ g) ⊓ (H ⊓ P (j + 1) ⊔ P j)) +
            finrank K ↥(Y.map (ρ g) ⊓ H ⊓ P j) := by exact_mod_cast this
      linarith
    have hsum := Finset.sum_le_sum fun g (_ : g ∈ Finset.univ) => hg g
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum ⊢
    have e3 : (Fintype.card G : ℝ) * (s (j + 1) * ((finrank K ↥(H ⊓ P (j + 1) ⊔ P j) : ℝ) -
        finrank K ↥(P j))) = Fintype.card G * (s (j + 1) *
          ((finrank K ↥(H ⊓ P (j + 1)) : ℝ) - finrank K ↥(H ⊓ P j))) := by
      congr 2; linarith
    linarith
  have htele : ∀ g, (finrank K ↥(Y.map (ρ g) ⊓ H) : ℝ) = ∑ j ∈ Finset.range r,
      ((finrank K ↥(Y.map (ρ g) ⊓ H ⊓ P (j + 1)) : ℝ) -
        finrank K ↥(Y.map (ρ g) ⊓ H ⊓ P j)) := fun g => by
    rw [Finset.sum_range_sub (fun j => (finrank K ↥(Y.map (ρ g) ⊓ H ⊓ P j) : ℝ))]
    rw [hPr, hP0, inf_top_eq, inf_bot_eq]
    simp
  simp only [htele]
  rw [Finset.sum_comm, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => hlayer j

end B0120
