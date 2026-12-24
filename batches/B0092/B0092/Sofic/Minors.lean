module

public import B0092.Sofic.Weights
public import B0092.Sofic.Amplify
public import B0034.Matrix.Converse
public import Mathlib.Algebra.Field.ULift

@[expose] public section

namespace B0092

open Finset Matrix B0034 B0034.Statements B0092.Statements

universe u v w

section Matrices

variable {K : Type*} [Field K] {n : ℕ}

theorem isMonomial_one : IsMonomial (1 : Matrix (Fin n) (Fin n) K) := by
  rw [← monomialMatrix_one]
  exact isMonomial_monomialMatrix _ _ fun _ => one_ne_zero

theorem monomialMatrix_eq_one_iff {τ : Equiv.Perm (Fin n)} {c : Fin n → K}
    (hc : ∀ j, c j ≠ 0) (h : monomialMatrix τ c = 1) : τ = 1 ∧ ∀ j, c j = 1 := by
  rw [← monomialMatrix_one] at h
  have hcol : ∀ l, τ l = (1 : Equiv.Perm (Fin n)) l ∧ c l = 1 := fun l =>
    (monomialMatrix_col_eq_iff (ρ := 1) (b := fun _ => (1 : K)) (hc l)).mp fun i => by rw [h]
  exact ⟨Equiv.ext fun l => (hcol l).1, fun l => (hcol l).2⟩

theorem rank_monomialMatrix_sub_le [DecidableEq K] (σ ρ : Equiv.Perm (Fin n)) :
    (monomialMatrix σ (fun _ => (1 : K)) - monomialMatrix ρ fun _ => 1).rank ≤
      (univ.filter fun j => σ j ≠ ρ j).card := by
  refine (rank_sub_le_card_differingColumns _ _).trans_eq ?_
  congr 1
  ext l
  rw [mem_differingColumns_monomialMatrix (a := fun _ => (1 : K)) (l := l) one_ne_zero,
    mem_filter]
  simp

theorem card_moved_le_three_mul_rank [DecidableEq K] (σ : Equiv.Perm (Fin n)) :
    (univ.filter fun j => σ j ≠ j).card ≤
      3 * (monomialMatrix σ (fun _ => (1 : K)) - 1).rank := by
  have h := card_differingColumns_le_three_mul_rank σ 1 (fun _ => (1 : K)) (fun _ => 1)
    fun _ => one_ne_zero
  have heq : (differingColumns (monomialMatrix σ fun _ => (1 : K))
      (monomialMatrix 1 fun _ => (1 : K))).card = (univ.filter fun j => σ j ≠ j).card := by
    congr 1
    ext l
    rw [mem_differingColumns_monomialMatrix (a := fun _ => (1 : K)) (l := l) one_ne_zero,
      mem_filter]
    simp
  rw [heq, monomialMatrix_one] at h
  exact h

theorem minorCount_le_of_isMonomial {A : Matrix (Fin n) (Fin n) K} (hA : IsMonomial A) :
    minorCount A ≤ 2 ^ n := by
  have h := minorCount_le_of_rank_sub_le A A hA (b := 0) (by rw [sub_self, Matrix.rank_zero])
  simpa using h

theorem logb_minorCount_le_of_isMonomial {A : Matrix (Fin n) (Fin n) K} (hA : IsMonomial A) :
    Real.logb 2 (minorCount A) ≤ n := by
  have h : (minorCount A : ℝ) ≤ 2 ^ n := by exact_mod_cast minorCount_le_of_isMonomial hA
  have h2 := Real.logb_le_logb_of_le one_lt_two (minorCount_pos A) h
  rwa [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at h2

end Matrices

theorem exists_perm_matrix_models {G : Type*} [Group G] (hs : IsSofic G) (k : Type*) [Field k]
    (F : Finset G) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (σ : G → Equiv.Perm (Fin n)), 0 < n ∧ σ 1 = 1 ∧
      (∀ g ∈ F, ∀ h ∈ F, ((monomialMatrix (σ (g * h)) (fun _ => (1 : k)) -
        monomialMatrix (σ g) (fun _ => 1) * monomialMatrix (σ h) (fun _ => 1)).rank : ℝ) ≤
          ε * n) ∧
      ∀ g ∈ F, g ≠ 1 → (n : ℝ) / 4 ≤ (monomialMatrix (σ g) (fun _ => (1 : k)) - 1).rank := by
  classical
  obtain ⟨m, σ, hm, hσ1, hdef, hfix⟩ := hs F (min ε (1 / 4)) (lt_min hε (by norm_num))
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨m, σ, hm, hσ1, fun g hg h hh => ?_, fun g hg hg1 => ?_⟩
  · have e1 : monomialMatrix (σ g) (fun _ => (1 : k)) * monomialMatrix (σ h) (fun _ => 1) =
        monomialMatrix (σ g * σ h) fun _ => 1 := by
      rw [monomialMatrix_mul]
      simp
    rw [e1]
    have h1 := rank_monomialMatrix_sub_le (K := k) (σ (g * h)) (σ g * σ h)
    have h3 : ((univ.filter fun j => σ (g * h) j ≠ (σ g * σ h) j).card : ℝ) ≤
        min ε (1 / 4) * m := hdef g hg h hh
    calc _ ≤ ((univ.filter fun j => σ (g * h) j ≠ (σ g * σ h) j).card : ℝ) := by
          exact_mod_cast h1
      _ ≤ min ε (1 / 4) * m := h3
      _ ≤ ε * m := mul_le_mul_of_nonneg_right (min_le_left _ _) hm'.le
  · have h1 := card_moved_le_three_mul_rank (K := k) (σ g)
    have hsplit : (univ.filter fun x => σ g x = x).card +
        (univ.filter fun j => σ g j ≠ j).card = m := by
      have := card_filter_add_card_filter_not (s := (univ : Finset (Fin m)))
        (fun x => σ g x = x)
      rwa [card_univ, Fintype.card_fin] at this
    have h2 := hfix g hg hg1
    have h3 : min ε (1 / 4) * m ≤ 1 / 4 * m :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) hm'.le
    have hs' : ((univ.filter fun x => σ g x = x).card : ℝ) +
        (univ.filter fun j => σ g j ≠ j).card = m := by exact_mod_cast hsplit
    have h1' : ((univ.filter fun j => σ g j ≠ j).card : ℝ) ≤
        3 * (monomialMatrix (σ g) (fun _ => (1 : k)) - 1).rank := by exact_mod_cast h1
    linarith

theorem isSofic_of_rank_models {G : Type u} [Group G] (c : G → ℝ) (hc : ∀ g, g ≠ 1 → 0 < c g)
    (h : ∀ (F : Finset G) (ε : ℝ), 0 < ε → ∃ (k : Type w) (_ : Field k) (n : ℕ)
      (A : G → Matrix (Fin n) (Fin n) k), 0 < n ∧ A 1 = 1 ∧
      (∀ g ∈ F, ∀ h ∈ F, ((A (g * h) - A g * A h).rank : ℝ) ≤ ε * n) ∧
      (∀ g ∈ F, g ≠ 1 → c g * n ≤ (A g - 1).rank) ∧
      ∀ g ∈ F, Real.logb 2 (minorCount (A g)) ≤ (1 + ε) * n) : IsSofic G := by
  classical
  refine isSofic_of_models fun F₀ => ?_
  set cs : ℝ := (1 + ∑ g ∈ F₀.erase 1, (c g)⁻¹)⁻¹ with hcs
  have hsum : 0 ≤ ∑ g ∈ F₀.erase 1, (c g)⁻¹ :=
    sum_nonneg fun g hg => inv_nonneg.mpr (hc g (ne_of_mem_erase hg)).le
  have hcs0 : 0 < cs := inv_pos.mpr (by linarith)
  have hcsle : ∀ g ∈ F₀, g ≠ 1 → cs ≤ c g := by
    intro g hg hg1
    have hcg := hc g hg1
    have h1 : (c g)⁻¹ ≤ 1 + ∑ g ∈ F₀.erase 1, (c g)⁻¹ := by
      have := single_le_sum (f := fun g => (c g)⁻¹)
        (fun g' hg' => inv_nonneg.mpr (hc g' (ne_of_mem_erase hg')).le)
        (mem_erase.mpr ⟨hg1, hg⟩)
      linarith
    calc cs = (1 + ∑ g ∈ F₀.erase 1, (c g)⁻¹)⁻¹ := rfl
      _ ≤ ((c g)⁻¹)⁻¹ := inv_anti₀ (inv_pos.mpr hcg) h1
      _ = c g := inv_inv _
  refine ⟨cs / 2, by positivity, fun α hα => ?_⟩
  set ε : ℝ := min (cs / 6244) (α / 28101) with hε
  have hε0 : 0 < ε := lt_min (by positivity) (by positivity)
  have hε1 : 6244 * ε ≤ cs := by
    have := min_le_left (cs / 6244) (α / 28101)
    linarith
  have hε2 : 28101 * ε ≤ α := by
    have := min_le_right (cs / 6244) (α / 28101)
    linarith
  set S₀ : Finset G := F₀ ∪ F₀.image (·⁻¹) ∪ {1} with hS₀
  set F' : Finset G := S₀.biUnion fun a => S₀.image fun b => a * b with hF'
  have hmulF' : ∀ a ∈ S₀, ∀ b ∈ S₀, a * b ∈ F' := fun a ha b hb =>
    mem_biUnion.mpr ⟨a, ha, mem_image.mpr ⟨b, hb, rfl⟩⟩
  have h1S : (1 : G) ∈ S₀ := by simp [hS₀]
  have hF₀S : ∀ g ∈ F₀, g ∈ S₀ := fun g hg => by simp [hS₀, hg]
  have hinvS : ∀ a ∈ S₀, a⁻¹ ∈ S₀ := by
    intro a ha
    simp only [hS₀, mem_union, mem_image, mem_singleton] at ha ⊢
    rcases ha with (ha | ⟨b, hb, rfl⟩) | rfl
    · exact Or.inl (Or.inr ⟨a, ha, rfl⟩)
    · exact Or.inl (Or.inl (by rwa [inv_inv]))
    · exact Or.inr inv_one
  have hF'F₀ : ∀ g ∈ F₀, g ∈ F' := fun g hg => by
    simpa using hmulF' g (hF₀S g hg) 1 h1S
  have hF'mul : ∀ g ∈ F₀, ∀ h ∈ F₀, g * h ∈ F' := fun g hg h hh =>
    hmulF' g (hF₀S g hg) h (hF₀S h hh)
  have hinvF' : ∀ x ∈ F', x⁻¹ ∈ F' := by
    intro x hx
    obtain ⟨a, ha, hab⟩ := mem_biUnion.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hab
    rw [_root_.mul_inv_rev]
    exact hmulF' _ (hinvS b hb) _ (hinvS a ha)
  obtain ⟨k, _, n, A, hn, hA1, hdef, hsep, hlog⟩ := h F' ε hε0
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hrank : ∀ x ∈ F', (1 - ε) * n ≤ (A x).rank := by
    intro x hx
    have h1 := hdef x hx x⁻¹ (hinvF' x hx)
    rw [mul_inv_cancel, hA1] at h1
    have h2 : (1 : Matrix (Fin n) (Fin n) k).rank ≤
        (1 - A x * A x⁻¹).rank + (A x * A x⁻¹).rank := by
      have := B0034.rank_add_le (1 - A x * A x⁻¹) (A x * A x⁻¹)
      rwa [sub_add_cancel] at this
    rw [Matrix.rank_one, Fintype.card_fin] at h2
    have h3 := Matrix.rank_mul_le_left (A x) (A x⁻¹)
    have h4 : (n : ℝ) ≤ (1 - A x * A x⁻¹).rank + (A x).rank := by
      exact_mod_cast h2.trans (by omega)
    linarith
  have hP : ∀ x : G, ∃ P : Matrix (Fin n) (Fin n) k, IsMonomial P ∧ (x = 1 → P = 1) ∧
      (x ∈ F' → ((A x - P).rank : ℝ) ≤ 3122 * ε * n) := by
    intro x
    by_cases hx1 : x = 1
    · refine ⟨1, isMonomial_one, fun _ => rfl, fun _ => ?_⟩
      rw [hx1, hA1, sub_self, Matrix.rank_zero, Nat.cast_zero]
      positivity
    · by_cases hxF : x ∈ F'
      · obtain ⟨P, hPm, hPb⟩ := exists_monomial_rank_sub_le (A x)
        refine ⟨P, hPm, fun h => absurd h hx1, fun _ => hPb.trans ?_⟩
        have h1 := hlog x hxF
        have h2 := hrank x hxF
        linarith
      · exact ⟨1, isMonomial_one, fun _ => rfl, fun h => absurd h hxF⟩
  choose P hPm hP1 hPb using hP
  have hform := fun x => exists_monomialMatrix (hPm x)
  choose τ cw hcw hPeq using hform
  obtain ⟨hτ1, hc1⟩ := monomialMatrix_eq_one_iff (hcw 1) ((hPeq 1).symm.trans (hP1 1 rfl))
  obtain ⟨X, _, _, φ, hX, hφ1, hdefφ, hsepφ⟩ := exists_perm_model hn F₀ τ cw hcw hτ1 hc1
  have hXpos : (0 : ℝ) < Fintype.card X := by exact_mod_cast hX
  refine ⟨X, inferInstance, inferInstance, φ, hX, hφ1, fun g hg h hh => ?_,
    fun g hg hg1 => ?_⟩
  · refine (hdefφ g hg h hh).trans ?_
    have hgF := hF'F₀ g hg
    have hhF := hF'F₀ h hh
    have hghF := hF'mul g hg h hh
    have hham := card_differingColumns_le_three_mul_rank (τ (g * h)) (τ g * τ h) (cw (g * h))
      (fun l => cw g (τ h l) * cw h l) (hcw _)
    rw [← monomialMatrix_mul (τ g) (τ h) (cw g) (cw h), ← hPeq (g * h), ← hPeq g,
      ← hPeq h] at hham
    rw [← hPeq (g * h), ← hPeq g, ← hPeq h]
    have hr : (P (g * h) - P g * P h).rank ≤ (A (g * h) - P (g * h)).rank +
        (A (g * h) - A g * A h).rank + ((A g - P g).rank + (A h - P h).rank) := by
      have e1 : P (g * h) - P g * P h = -(A (g * h) - P (g * h)) + (A (g * h) - A g * A h) +
          ((A g - P g) * A h + P g * (A h - P h)) := by noncomm_ring
      rw [e1]
      refine (B0034.rank_add_le _ _).trans (add_le_add ((B0034.rank_add_le _ _).trans
        (add_le_add (B0034.rank_neg _).le le_rfl)) ((B0034.rank_add_le _ _).trans
          (add_le_add (Matrix.rank_mul_le_left _ _) (Matrix.rank_mul_le_right _ _))))
    have hrc : ((P (g * h) - P g * P h).rank : ℝ) ≤ (A (g * h) - P (g * h)).rank +
        (A (g * h) - A g * A h).rank + ((A g - P g).rank + (A h - P h).rank) := by
      exact_mod_cast hr
    have hb1 := hPb (g * h) hghF
    have hb2 := hPb g hgF
    have hb3 := hPb h hhF
    have hb4 := hdef g hgF h hhF
    have hhamR : ((differingColumns (P (g * h)) (P g * P h)).card : ℝ) ≤
        3 * (P (g * h) - P g * P h).rank := by exact_mod_cast hham
    have hεn := mul_le_mul_of_nonneg_right hε2 hn'.le
    have hdα : ((differingColumns (P (g * h)) (P g * P h)).card : ℝ) ≤ α * n := by linarith
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hn').mpr hdα) hXpos.le
  · refine le_trans ?_ (hsepφ g hg)
    rw [← hPeq g]
    have hgF := hF'F₀ g hg
    have h1 := rank_sub_le_card_differingColumns (P g) 1
    have h2 : (A g - 1).rank ≤ (A g - P g).rank + (P g - 1).rank := by
      have := B0034.rank_add_le (A g - P g) (P g - 1)
      rwa [sub_add_sub_cancel] at this
    have h3 := hsep g hgF hg1
    have h4 := hPb g hgF
    have h5 := mul_le_mul_of_nonneg_right (hcsle g hg hg1) hn'.le
    have h6 := mul_le_mul_of_nonneg_right hε1 hn'.le
    have h1' : ((P g - 1).rank : ℝ) ≤ (differingColumns (P g) 1).card := by
      exact_mod_cast h1
    have h2' : ((A g - 1).rank : ℝ) ≤ (A g - P g).rank + (P g - 1).rank := by
      exact_mod_cast h2
    have hd : cs / 2 * n ≤ (differingColumns (P g) 1).card := by
      linarith
    exact mul_le_mul_of_nonneg_right ((le_div_iff₀ hn').mpr hd) hXpos.le

theorem sofic_iff_few_minors (G : Type u) [Group G] :
    (IsSofic G ↔ ∀ (k : Type v) [Field k] (F : Finset G) (ε : ℝ), 0 < ε →
      ∃ (n : ℕ) (A : G → Matrix (Fin n) (Fin n) k), 0 < n ∧ A 1 = 1 ∧
        (∀ g ∈ F, ∀ h ∈ F, ((A (g * h) - A g * A h).rank : ℝ) ≤ ε * n) ∧
        (∀ g ∈ F, g ≠ 1 → (n : ℝ) / 4 ≤ (A g - 1).rank) ∧
        ∀ g ∈ F, Real.logb 2 (minorCount (A g)) ≤ (1 + ε) * n) ∧
    (IsSofic G ↔ ∃ c : G → ℝ, (∀ g, g ≠ 1 → 0 < c g) ∧ ∀ (F : Finset G) (ε : ℝ), 0 < ε →
      ∃ (k : Type v) (_ : Field k) (n : ℕ) (A : G → Matrix (Fin n) (Fin n) k), 0 < n ∧ A 1 = 1 ∧
        (∀ g ∈ F, ∀ h ∈ F, ((A (g * h) - A g * A h).rank : ℝ) ≤ ε * n) ∧
        (∀ g ∈ F, g ≠ 1 → c g * n ≤ (A g - 1).rank) ∧
        ∀ g ∈ F, Real.logb 2 (minorCount (A g)) ≤ (1 + ε) * n) := by
  have h12 : IsSofic G → ∀ (k : Type v) [Field k] (F : Finset G) (ε : ℝ), 0 < ε →
      ∃ (n : ℕ) (A : G → Matrix (Fin n) (Fin n) k), 0 < n ∧ A 1 = 1 ∧
        (∀ g ∈ F, ∀ h ∈ F, ((A (g * h) - A g * A h).rank : ℝ) ≤ ε * n) ∧
        (∀ g ∈ F, g ≠ 1 → (n : ℝ) / 4 ≤ (A g - 1).rank) ∧
        ∀ g ∈ F, Real.logb 2 (minorCount (A g)) ≤ (1 + ε) * n := by
    intro hs k _ F ε hε
    obtain ⟨n, σ, hn, hσ1, hdef, hsep⟩ := exists_perm_matrix_models hs k F hε
    refine ⟨n, fun g => monomialMatrix (σ g) fun _ => 1, hn, ?_, hdef, hsep, fun g _ => ?_⟩
    · show monomialMatrix (σ 1) (fun _ => (1 : k)) = 1
      rw [hσ1, monomialMatrix_one]
    · refine (logb_minorCount_le_of_isMonomial
        (isMonomial_monomialMatrix _ _ fun _ => one_ne_zero)).trans ?_
      have : (0 : ℝ) ≤ ε * n := by positivity
      linarith
  have h23 : (∀ (k : Type v) [Field k] (F : Finset G) (ε : ℝ), 0 < ε →
      ∃ (n : ℕ) (A : G → Matrix (Fin n) (Fin n) k), 0 < n ∧ A 1 = 1 ∧
        (∀ g ∈ F, ∀ h ∈ F, ((A (g * h) - A g * A h).rank : ℝ) ≤ ε * n) ∧
        (∀ g ∈ F, g ≠ 1 → (n : ℝ) / 4 ≤ (A g - 1).rank) ∧
        ∀ g ∈ F, Real.logb 2 (minorCount (A g)) ≤ (1 + ε) * n) →
      ∃ c : G → ℝ, (∀ g, g ≠ 1 → 0 < c g) ∧ ∀ (F : Finset G) (ε : ℝ), 0 < ε →
        ∃ (k : Type v) (_ : Field k) (n : ℕ) (A : G → Matrix (Fin n) (Fin n) k), 0 < n ∧
          A 1 = 1 ∧ (∀ g ∈ F, ∀ h ∈ F, ((A (g * h) - A g * A h).rank : ℝ) ≤ ε * n) ∧
          (∀ g ∈ F, g ≠ 1 → c g * n ≤ (A g - 1).rank) ∧
          ∀ g ∈ F, Real.logb 2 (minorCount (A g)) ≤ (1 + ε) * n := by
    intro h2
    refine ⟨fun _ => 1 / 4, fun _ _ => by norm_num, fun F ε hε => ?_⟩
    obtain ⟨n, A, hn, hA1, hdef, hsep, hlog⟩ := h2 (ULift.{v} ℚ) F ε hε
    refine ⟨ULift.{v} ℚ, inferInstance, n, A, hn, hA1, hdef, fun g hg hg1 => ?_, hlog⟩
    show (1 / 4 : ℝ) * n ≤ (A g - 1).rank
    have := hsep g hg hg1
    linarith
  have h31 : (∃ c : G → ℝ, (∀ g, g ≠ 1 → 0 < c g) ∧ ∀ (F : Finset G) (ε : ℝ), 0 < ε →
        ∃ (k : Type v) (_ : Field k) (n : ℕ) (A : G → Matrix (Fin n) (Fin n) k), 0 < n ∧
          A 1 = 1 ∧ (∀ g ∈ F, ∀ h ∈ F, ((A (g * h) - A g * A h).rank : ℝ) ≤ ε * n) ∧
          (∀ g ∈ F, g ≠ 1 → c g * n ≤ (A g - 1).rank) ∧
          ∀ g ∈ F, Real.logb 2 (minorCount (A g)) ≤ (1 + ε) * n) → IsSofic G := by
    rintro ⟨c, hc, h⟩
    exact isSofic_of_rank_models c hc h
  exact ⟨⟨h12, fun h => h31 (h23 h)⟩, ⟨fun h => h23 (h12 h), h31⟩⟩

end B0092
