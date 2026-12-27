module

public import B0163.Projective.StableType
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace B0163

open Matrix Statements

open scoped Kronecker

variable {G : Type*} [Group G]

theorem rank_mul_sub_smul_le {m : ℕ} (c : ℂˣ) (A B C A' B' C' : Matrix (Fin m) (Fin m) ℂ) :
    (A' * B' - (c : ℂ) • C').rank ≤
      (A * B - (c : ℂ) • C).rank + (A' - A).rank + (B' - B).rank + (C' - C).rank := by
  have e : A' * B' - (c : ℂ) • C' =
      (A * B - (c : ℂ) • C) + (A' - A) * B' + A * (B' - B) - (c : ℂ) • (C' - C) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, smul_sub]
    abel
  rw [e]
  refine (rank_sub_le _ _).trans ?_
  rw [rank_smul_of_ne_zero _ (Units.ne_zero _)]
  refine Nat.add_le_add_right ((rank_add_le _ _).trans ?_) _
  exact Nat.add_le_add ((rank_add_le _ _).trans (Nat.add_le_add_left
    (Matrix.rank_mul_le_left _ _) _)) (Matrix.rank_mul_le_right _ _)

namespace InvariantBlock

variable {N S : Subgroup G} [N.Normal] {α : NormalisedCocycle G} {D : ℕ}
  (B : InvariantBlock N α S D)

theorem exists_stable_approx [Fintype S] [Fintype N] [Fintype (imageSubgroup N S)] {m : ℕ}
    (L : G → Matrix (Fin D × Fin m) (Fin D × Fin m) ℂ)
    (hL : ∀ g ∈ S, ∀ M, L g * (M ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) =
      (B.θ g M ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) * L g)
    (hLN : ∀ g ∈ S, ∀ n ∈ N, L g * ((B.R n : Matrix (Fin D) (Fin D) ℂ) ⊗ₖ
      (1 : Matrix (Fin m) (Fin m) ℂ)) = ((α.α g n : ℂˣ) : ℂ) • L (g * n))
    (C : ℝ) (hC : 1 ≤ C)
    (hH : ∀ β : NormalisedCocycle (imageSubgroup N S), IsAdmissible (imageSubgroup N S) β C) :
    ∃ (K : ℕ) (U : G → GL (Fin D × Fin K) ℂ) (J : Matrix (Fin D × Fin K) (Fin D × Fin m) ℂ),
      (∀ g ∈ S, ∀ l ∈ S, (U g : Matrix (Fin D × Fin K) (Fin D × Fin K) ℂ) * U l =
        ((α.α g l : ℂˣ) : ℂ) • (U (g * l) : Matrix (Fin D × Fin K) (Fin D × Fin K) ℂ)) ∧
      (Fintype.card S : ℝ) * nullityAddCorank' J +
          ∑ g : S, (((U g : Matrix (Fin D × Fin K) (Fin D × Fin K) ℂ) * J - J * L g).rank : ℝ) ≤
        C * ((∑ g : S, ∑ l : S, ((L g * L l - ((α.α g l : ℂˣ) : ℂ) • L (g * l)).rank : ℝ)) /
            Fintype.card S + 3 / 2 * ∑ g : S, (nullityAddCorank' (L g) : ℝ)) +
          1 / 2 * ∑ g : S, (nullityAddCorank' (L g) : ℝ) := by
  classical
  set β := B.quotientCocycle with hβ
  let bar : S → imageSubgroup N S := fun g => ⟨((g : G) : G ⧸ N), mk_mem_imageSubgroup N S g.2⟩
  let F : imageSubgroup N S → Matrix (Fin m) (Fin m) ℂ := fun a => B.factor L (quotientLift N S a)
  have hF : ∀ g : S, B.factor L g = F (bar g) := fun g => B.factor_eq_lift L hL hLN g.2
  have hFmul : ∀ g l : S, B.factor L ((g : G) * l) = F (bar g * bar l) := by
    intro g l
    rw [B.factor_eq_lift L hL hLN (S.mul_mem g.2 l.2)]
    rfl
  have hβeq : ∀ g l : S, B.stableCocycle g l = β.α (bar g) (bar l) := by
    intro g l
    exact (B.stableCocycle_eq (quotientLift_mem N S (bar g).2) (quotientLift_mem N S (bar l).2)
      (quotientRemainder_mem N S g.2) (quotientRemainder_mem N S l.2))
  choose F' hF' using fun a => exists_units_rank_sub_le (F a)
  obtain ⟨K, τ, J, hτ, hcost⟩ := hH β m F'
  let U : G → GL (Fin D × Fin K) ℂ := fun g =>
    if hg : g ∈ S then unitsKronecker (B.transport g) (τ (bar ⟨g, hg⟩)) else 1
  have hU : ∀ g : S, (U g : Matrix (Fin D × Fin K) (Fin D × Fin K) ℂ) =
      (B.transport g : Matrix (Fin D) (Fin D) ℂ) ⊗ₖ (τ (bar g) : Matrix (Fin K) (Fin K) ℂ) := by
    intro g
    simp only [U, dite_eq_left g.2]
    rfl
  set J' : Matrix (Fin D × Fin K) (Fin D × Fin m) ℂ := (1 : Matrix (Fin D) (Fin D) ℂ) ⊗ₖ J
  refine ⟨K, U, J', ?_, ?_⟩
  · intro g hg l hl
    have h1 := hU ⟨g, hg⟩
    have h2 := hU ⟨l, hl⟩
    have h3 := hU ⟨g * l, S.mul_mem hg hl⟩
    simp only at h1 h2 h3
    rw [h1, h2, h3, ← mul_kronecker_mul, B.transport_mul_transport hg hl, hτ]
    have hbar : bar ⟨g, hg⟩ * bar ⟨l, hl⟩ = bar ⟨g * l, S.mul_mem hg hl⟩ := Subtype.ext rfl
    rw [hbar, smul_kronecker', kronecker_smul', smul_smul, ← hβeq ⟨g, hg⟩ ⟨l, hl⟩,
      ← Units.val_mul, stableCocycle]
    congr 3
    rw [mul_comm, mul_assoc, inv_mul_cancel, mul_one]
  · have hScard := card_stabiliser_eq (N := N) (S := S) B.le
    set h : ℕ := Fintype.card (imageSubgroup N S) with hh
    set ν : ℕ := Fintype.card N with hν
    have hpos : (0 : ℝ) < h := by
      have : 0 < h := Fintype.card_pos
      exact_mod_cast this
    have hνpos : (0 : ℝ) < ν := by
      have : 0 < ν := Fintype.card_pos
      exact_mod_cast this
    have hC0 : (0 : ℝ) ≤ C := by linarith
    let n : imageSubgroup N S → ℕ := fun a => m - (F a).rank
    let r : imageSubgroup N S → ℕ := fun a => ((τ a : Matrix (Fin K) (Fin K) ℂ) * J -
      J * (F' a : Matrix (Fin m) (Fin m) ℂ)).rank
    let de : imageSubgroup N S → imageSubgroup N S → ℕ := fun a b =>
      (F a * F b - ((β.α a b : ℂˣ) : ℂ) • F (a * b)).rank
    have hn : ∀ a, ((F' a : Matrix (Fin m) (Fin m) ℂ) - F a).rank ≤ n a := fun a => by
      have := hF' a
      rwa [Fintype.card_fin] at this
    have conv1 : ∀ φ : imageSubgroup N S → ℝ, ∑ g : S, φ (bar g) = ν * ∑ a, φ a := fun φ =>
      (sum_stabiliser_eq B.le φ).trans (nsmul_eq_mul _ _)
    have c1 : ∀ g : S, ((U g : Matrix (Fin D × Fin K) (Fin D × Fin K) ℂ) * J' - J' * L g).rank ≤
        D * (r (bar g) + n (bar g)) := by
      intro g
      rw [hU g, B.factor_spec L hL g.2, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one,
        Matrix.one_mul, ← kronecker_sub', rank_units_kronecker, Fintype.card_fin, hF g]
      refine Nat.mul_le_mul_left _ ?_
      have e : (τ (bar g) : Matrix (Fin K) (Fin K) ℂ) * J - J * F (bar g) =
          ((τ (bar g) : Matrix (Fin K) (Fin K) ℂ) * J - J * (F' (bar g) : Matrix _ _ ℂ)) +
            J * ((F' (bar g) : Matrix _ _ ℂ) - F (bar g)) := by
        rw [Matrix.mul_sub]
        abel
      rw [e]
      exact (rank_add_le _ _).trans (Nat.add_le_add_left
        ((Matrix.rank_mul_le_right _ _).trans (hn _)) _)
    have c2 : ∀ g l : S, (L g * L l - ((α.α g l : ℂˣ) : ℂ) • L ((g : G) * l)).rank =
        D * de (bar g) (bar l) := by
      intro g l
      rw [B.rank_defect_eq L hL g.2 l.2, hF g, hF l, hFmul g l, hβeq g l]
    have c3 : ∀ g : S, nullityAddCorank' (L g) = D * (2 * n (bar g)) := by
      intro g
      rw [B.nullityAddCorank'_eq L hL g.2, hF g]
    have c4 : nullityAddCorank' J' = D * nullityAddCorank J := by
      rw [nullityAddCorank'_one_kronecker, Fintype.card_fin]
      unfold nullityAddCorank' nullityAddCorank
      rw [Fintype.card_fin, Fintype.card_fin]
    have hsum : ∑ a : imageSubgroup N S, ∑ b : imageSubgroup N S, (n (a * b) : ℝ) =
        h * ∑ a, (n a : ℝ) := by
      have : ∀ a : imageSubgroup N S, ∑ b : imageSubgroup N S, (n (a * b) : ℝ) =
          ∑ b, (n b : ℝ) := fun a =>
        Fintype.sum_equiv (Equiv.mulLeft a) _ _ (fun _ => rfl)
      rw [Finset.sum_congr rfl fun a _ => this a, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
    have c5 : averageDefect β F' ≤ ((∑ a, ∑ b, (de a b : ℝ)) + 3 * h * ∑ a, (n a : ℝ)) /
        (h : ℝ) ^ 2 := by
      unfold averageDefect
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have hab : ∀ a b, (((F' a : Matrix (Fin m) (Fin m) ℂ) * F' b -
          ((β.α a b : ℂˣ) : ℂ) • (F' (a * b) : Matrix (Fin m) (Fin m) ℂ)).rank : ℝ) ≤
          de a b + n a + n b + n (a * b) := by
        intro a b
        have := (rank_mul_sub_smul_le (β.α a b) (F a) (F b) (F (a * b)) (F' a) (F' b)
          (F' (a * b))).trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left (hn a) _)
            (hn b)) (hn (a * b)))
        exact_mod_cast this
      calc ∑ a, ∑ b, (((F' a : Matrix (Fin m) (Fin m) ℂ) * F' b -
            ((β.α a b : ℂˣ) : ℂ) • (F' (a * b) : Matrix (Fin m) (Fin m) ℂ)).rank : ℝ)
          ≤ ∑ a, ∑ b, ((de a b : ℝ) + n a + n b + n (a * b)) :=
            Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hab a b
        _ = (∑ a, ∑ b, (de a b : ℝ)) + 3 * h * ∑ a, (n a : ℝ) := by
            simp only [Finset.sum_add_distrib, hsum, Finset.sum_const, Finset.card_univ,
              nsmul_eq_mul, ← Finset.mul_sum]
            ring
    have key1 : (h : ℝ) * nullityAddCorank J + ∑ a, (r a : ℝ) ≤
        C * ((∑ a, ∑ b, (de a b : ℝ)) / h + 3 * ∑ a, (n a : ℝ)) := by
      have h1 : (nullityAddCorank J : ℝ) + (∑ a, (r a : ℝ)) / h ≤ C * averageDefect β F' :=
        hcost
      calc (h : ℝ) * nullityAddCorank J + ∑ a, (r a : ℝ) =
            h * ((nullityAddCorank J : ℝ) + (∑ a, (r a : ℝ)) / h) := by
            field_simp
        _ ≤ h * (C * (((∑ a, ∑ b, (de a b : ℝ)) + 3 * h * ∑ a, (n a : ℝ)) / (h : ℝ) ^ 2)) := by
            gcongr
            exact h1.trans (mul_le_mul_of_nonneg_left c5 hC0)
        _ = C * ((∑ a, ∑ b, (de a b : ℝ)) / h + 3 * ∑ a, (n a : ℝ)) := by
            field_simp
    have r1 : ∑ g : S, ∑ l : S, ((L g * L l - ((α.α g l : ℂˣ) : ℂ) • L ((g : G) * l)).rank : ℝ) =
        ν * ν * D * ∑ a, ∑ b, (de a b : ℝ) := by
      have inner : ∀ g : S, ∑ l : S, ((L g * L l - ((α.α g l : ℂˣ) : ℂ) • L ((g : G) * l)).rank :
          ℝ) = ν * ∑ b, (D : ℝ) * de (bar g) b := fun g => by
        simp_rw [c2 g]
        push_cast
        exact conv1 (fun b => (D : ℝ) * de (bar g) b)
      rw [Finset.sum_congr rfl fun g _ => inner g,
        conv1 (fun a => (ν : ℝ) * ∑ b, (D : ℝ) * de a b)]
      simp only [← Finset.mul_sum]
      ring
    have r2 : ∑ g : S, (nullityAddCorank' (L g) : ℝ) = ν * (D * (2 * ∑ a, (n a : ℝ))) := by
      simp_rw [c3]
      push_cast
      rw [conv1 (fun a => (D : ℝ) * (2 * n a))]
      simp only [← Finset.mul_sum]
    have r3 : ∑ g : S, (((U g : Matrix (Fin D × Fin K) (Fin D × Fin K) ℂ) * J' - J' * L g).rank :
        ℝ) ≤ ν * (D * ∑ a, (r a : ℝ) + D * ∑ a, (n a : ℝ)) := by
      calc ∑ g : S, (((U g : Matrix (Fin D × Fin K) (Fin D × Fin K) ℂ) * J' - J' * L g).rank : ℝ)
          ≤ ∑ g : S, ((D : ℝ) * (r (bar g) + n (bar g))) :=
            Finset.sum_le_sum fun g _ => by exact_mod_cast c1 g
        _ = ν * (D * ∑ a, (r a : ℝ) + D * ∑ a, (n a : ℝ)) := by
            rw [conv1 (fun a => (D : ℝ) * (r a + n a))]
            simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [r1, r2, hScard, c4]
    push_cast
    have hfin : (h : ℝ) * ν * (D * nullityAddCorank J) + ν * (D * ∑ a, (r a : ℝ) +
        D * ∑ a, (n a : ℝ)) ≤ ν * D * (C * ((∑ a, ∑ b, (de a b : ℝ)) / h +
          3 * ∑ a, (n a : ℝ))) + ν * D * ∑ a, (n a : ℝ) := by
      have hνD : (0 : ℝ) ≤ ν * D := by positivity
      nlinarith [mul_le_mul_of_nonneg_left key1 hνD]
    refine (add_le_add le_rfl r3).trans (hfin.trans (le_of_eq ?_))
    field_simp

end InvariantBlock

end B0163
