module

public import B0155.Representation.SeminormalRelations
public import Mathlib.Data.Matrix.Basic

@[expose] public section

namespace B0155

open Matrix Finset Equiv

noncomputable section

variable {n : ℕ}

def seminormalUnit (i : Fin n) : (TableauMatrix n)ˣ :=
  ⟨seminormalMatrix i, seminormalMatrix i, seminormalMatrix_mul_self i,
    seminormalMatrix_mul_self i⟩

theorem exists_seminormalRepresentation (n : ℕ) :
    ∃ ρ : Perm (Fin (n + 1)) →* (TableauMatrix n)ˣ,
      ∀ i, ρ (swap i.castSucc i.succ) = seminormalUnit i :=
  exists_hom_of_coxeter n seminormalUnit
    (fun i => Units.ext (seminormalMatrix_mul_self i))
    (fun _ _ hij => Units.ext (seminormalMatrix_comm hij))
    (fun _ _ hij => Units.ext (seminormalMatrix_braid hij))

def seminormalRepresentation (n : ℕ) : Perm (Fin (n + 1)) →* (TableauMatrix n)ˣ :=
  Classical.choose (exists_seminormalRepresentation n)

def representationMatrix (σ : Perm (Fin (n + 1))) : TableauMatrix n :=
  ((seminormalRepresentation n σ : (TableauMatrix n)ˣ) : TableauMatrix n)

theorem representationMatrix_mul (σ τ : Perm (Fin (n + 1))) :
    representationMatrix (σ * τ) = representationMatrix σ * representationMatrix τ := by
  simp [representationMatrix]

theorem representationMatrix_one : representationMatrix (1 : Perm (Fin (n + 1))) = 1 := by
  simp [representationMatrix]

theorem representationMatrix_swap (i : Fin n) :
    representationMatrix (swap i.castSucc i.succ) = seminormalMatrix i := by
  unfold representationMatrix seminormalRepresentation
  rw [Classical.choose_spec (exists_seminormalRepresentation n) i]
  rfl

def jucysMurphy (p : Fin (n + 1)) : TableauMatrix n :=
  ∑ l : Fin (n + 1), if l.val < p.val then representationMatrix (swap l p) else 0

theorem swap_conj_adjacent (i : Fin n) (l : Fin (n + 1)) (hl : l.val < i.castSucc.val) :
    swap l i.succ = swap i.castSucc i.succ * swap l i.castSucc * swap i.castSucc i.succ := by
  have hla : l ≠ i.castSucc := fin_ne_of_val_ne (by omega)
  have hlb : l ≠ i.succ := fin_ne_of_val_ne (by
    rw [Fin.val_castSucc] at hl; rw [Fin.val_succ]; omega)
  have := swap_apply_apply (swap i.castSucc i.succ) l i.castSucc
  rw [swap_apply_of_ne_of_ne hla hlb, swap_apply_left, swap_inv] at this
  exact this

theorem jucysMurphy_succ (i : Fin n) :
    jucysMurphy i.succ =
      seminormalMatrix i * jucysMurphy i.castSucc * seminormalMatrix i + seminormalMatrix i := by
  unfold jucysMurphy
  rw [Finset.mul_sum, Finset.sum_mul]
  have h : ∀ l : Fin (n + 1),
      (if l.val < i.succ.val then representationMatrix (swap l i.succ) else 0) =
        seminormalMatrix i * (if l.val < i.castSucc.val then
          representationMatrix (swap l i.castSucc) else 0) * seminormalMatrix i +
        (if l = i.castSucc then seminormalMatrix i else 0) := by
    intro l
    by_cases h1 : l = i.castSucc
    · subst h1
      simp [representationMatrix_swap]
    · by_cases h2 : l.val < i.castSucc.val
      · have h3 : l.val < i.succ.val := by
          rw [Fin.val_castSucc] at h2
          rw [Fin.val_succ]
          omega
        rw [ite_eq_left h3, ite_eq_left h2, ite_eq_right h1, add_zero, swap_conj_adjacent i l h2,
          representationMatrix_mul, representationMatrix_mul, representationMatrix_swap]
      · have h3 : ¬ l.val < i.succ.val := by
          intro h3
          apply h1
          apply Fin.ext
          rw [Fin.val_castSucc] at h2 ⊢
          rw [Fin.val_succ] at h3
          omega
        rw [ite_eq_right h3, ite_eq_right h2, ite_eq_right h1]
        simp
  rw [Finset.sum_congr rfl fun l _ => h l, Finset.sum_add_distrib]
  simp

theorem inverseGap_mul_diagonal_content (i : Fin n) :
    inverseGap i.castSucc i.succ * diagonal (fun U => (content U.1 i.succ : ℝ)) =
      inverseGap i.castSucc i.succ * diagonal (fun U => (content U.1 i.castSucc : ℝ)) + 1 := by
  unfold inverseGap
  rw [diagonal_mul_diagonal, diagonal_mul_diagonal, ← diagonal_one, diagonal_add]
  congr 1
  funext U
  have hg := gapAt_ne_zero i U
  have hg' : (gapAt i.castSucc i.succ U : ℝ) ≠ 0 := by exact_mod_cast hg
  field_simp
  unfold gapAt
  push_cast
  ring

theorem jucysMurphy_eq (p : Fin (n + 1)) :
    jucysMurphy p = diagonal fun U => (content U.1 p : ℝ) := by
  suffices H : ∀ M, ∀ p : Fin (n + 1), p.val = M →
      jucysMurphy p = diagonal fun U => (content U.1 p : ℝ) from H _ p rfl
  intro M
  induction M with
  | zero =>
    intro p hp
    have h0 : jucysMurphy p = 0 := Finset.sum_eq_zero fun l _ => by simp [hp]
    rw [h0, ← diagonal_zero]
    congr 1
    funext U
    rw [content_zero (isYamanouchi_tableau U) p hp]
    simp
  | succ M ih =>
    intro p hp
    have hM : M < n := by have := p.isLt; omega
    obtain rfl : p = (⟨M, hM⟩ : Fin n).succ := Fin.ext (by simp [hp])
    set i : Fin n := ⟨M, hM⟩
    have hprev := ih i.castSucc (by simp [i])
    rw [jucysMurphy_succ, hprev]
    unfold seminormalMatrix
    refine jucysMurphy_step_of (offDiagonalPart_mul_inverseGap i) (offDiagonalPart_mul_self i)
      ?_ ?_ (inverseGap_mul_diagonal_content i)
    · refine offDiagonalPart_mul_diagonal i _ _ fun U hU => ?_
      rw [content_swapTableau hU, swap_apply_right]
    · unfold inverseGap
      rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
      congr 1
      funext U
      ring

theorem sum_transpositions_eq :
    (∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
      if a < b then representationMatrix (swap a b) else 0) =
      diagonal fun U => ∑ p, (content U.1 p : ℝ) := by
  rw [Finset.sum_comm]
  have h : ∀ b : Fin (n + 1), (∑ a : Fin (n + 1),
      if a < b then representationMatrix (swap a b) else 0) = jucysMurphy b := by
    intro b
    unfold jucysMurphy
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Fin.lt_def]
  simp only [h, jucysMurphy_eq]
  ext V U
  rw [Matrix.sum_apply]
  simp only [diagonal_apply]
  by_cases h : V = U <;> simp [h]

end

end B0155
