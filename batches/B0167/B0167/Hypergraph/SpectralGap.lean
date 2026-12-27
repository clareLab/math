module

public import B0167.Hypergraph.TranspositionLaplacian

@[expose] public section

namespace B0167

open Finset Matrix B0118

noncomputable section

variable {n : ℕ}

def liftPerm (F : Equiv.Perm (Fin n) → ℝ) (c : Fin n → Fin n) : ℂ :=
  if hc : Function.Bijective c then (F (Equiv.ofBijective c hc) : ℂ) else 0

theorem liftPerm_coe (F : Equiv.Perm (Fin n) → ℝ) (σ : Equiv.Perm (Fin n)) :
    liftPerm F σ = (F σ : ℂ) := by
  rw [liftPerm, dite_eq_left σ.bijective]
  congr 2
  ext x
  rfl

theorem swapEnergy_liftPerm (F : Equiv.Perm (Fin n) → ℝ) (i j : Fin n) :
    swapEnergy n (liftPerm F) i j = transpositionEnergy F i j := by
  unfold swapEnergy
  rw [sum_eq_sum_perm]
  · rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have e : (⇑σ ∘ ⇑(Equiv.swap i j) : Fin n → Fin n) = ⇑(σ * Equiv.swap i j) := rfl
    rw [e, liftPerm_coe, liftPerm_coe, Complex.star_def, Complex.conj_ofReal,
      ← Complex.ofReal_sub, ← Complex.ofReal_mul, Complex.ofReal_re]
  · intro c hc
    rw [liftPerm, dite_eq_right hc, star_zero, zero_mul]

theorem isSymm_laplacian {w : Matrix (Fin n) (Fin n) ℝ} (hw : w.IsSymm) :
    (laplacian w).IsSymm :=
  (isSymm_diagonal _).sub hw

def completeWeight (n : ℕ) (a : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun x y => if x = y then 0 else a

theorem isWeight_completeWeight {a : ℝ} (ha : 0 ≤ a) : IsWeight (completeWeight n a) := by
  refine ⟨Matrix.IsSymm.ext fun x y => ?_, fun i => by simp [completeWeight], fun i j => ?_⟩
  · simp only [completeWeight]
    by_cases h : x = y
    · rw [ite_eq_left h.symm, ite_eq_left h]
    · rw [ite_eq_right fun h' => h h'.symm, ite_eq_right h]
  · simp only [completeWeight]
    split_ifs
    · exact le_rfl
    · exact ha

theorem sum_sum_completeWeight_mul (a : ℝ) (d : Fin n → Fin n → ℝ) (hd : ∀ x, d x x = 0) :
    ∑ x, ∑ y, completeWeight n a x y * d x y = a * ∑ x, ∑ y, d x y := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [completeWeight]
  by_cases h : x = y
  · subst h
    rw [ite_eq_left rfl, hd, zero_mul, mul_zero]
  · rw [ite_eq_right h]

theorem posSemidef_laplacian_sub (hn : 2 ≤ n) {w : Finset (Fin n) → ℝ} (hw : ∀ B, 0 ≤ w B) :
    (laplacian (hyperedgeWeight w) -
      laplacian (completeWeight n (spectralGap (hyperedgeWalk w) / n))).PosSemidef := by
  set γ := spectralGap (hyperedgeWalk w)
  have hc := isWeight_hyperedgeWeight hw
  have hsymm : (completeWeight n (γ / n)).IsSymm := by
    refine Matrix.IsSymm.ext fun x y => ?_
    simp only [completeWeight]
    by_cases h : x = y
    · rw [ite_eq_left h.symm, ite_eq_left h]
    · rw [ite_eq_right fun h' => h h'.symm, ite_eq_right h]
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_iff_isSymm.2 ((isSymm_laplacian hc.1).sub (isSymm_laplacian hsymm))) fun x => ?_
  rw [star_trivial, sub_mulVec, dotProduct_sub, dotProduct_laplacian_mulVec _ hc.1,
    dotProduct_laplacian_mulVec _ hsymm, sub_nonneg]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn0' : (n : ℝ) ≠ 0 := hn0.ne'
  set m : ℝ := (∑ i, x i) / n with hm
  set y : Fin n → ℝ := fun i => x i + -m with hy
  have hsum : ∑ i, y i = 0 := by
    simp only [hy, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rw [hm, mul_neg, mul_div_cancel₀ _ hn0', add_neg_cancel]
  have e1 : dirichletEnergy (hyperedgeWeight w) x = y ⬝ᵥ hyperedgeWalk w *ᵥ y := by
    rw [← dirichletEnergy_hyperedgeWeight_eq]
    unfold dirichletEnergy
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [hy]
    ring
  have e2 : dirichletEnergy (completeWeight n (γ / n)) x = γ * (y ⬝ᵥ y) := by
    have h := sum_sum_completeWeight_mul (n := n) (γ / n) (fun i j => (x i - x j) ^ 2)
      (fun i => by simp)
    have hp : ∑ i, ∑ j, (x i - x j) ^ 2 = pairSum univ y := by
      rw [hy, pairSum_add_const univ x (-m)]
      rfl
    unfold dirichletEnergy
    rw [h, hp, pairSum_eq, Finset.card_univ, Fintype.card_fin, hsum]
    simp only [dotProduct, ← sq]
    field_simp
    ring
  rw [e1, e2]
  by_cases hy0 : y = 0
  · rw [hy0]
    simp
  · have h := spectralGap_le (hyperedgeWalk w) ⟨hy0, hsum⟩
    rw [rayleighQuotient, le_div_iff₀ (dotProduct_self_pos hy0)] at h
    exact h

theorem dotProduct_transpositionLaplacian_pos {F : Equiv.Perm (Fin n) → ℝ} (hF : IsCentred F) :
    0 < F ⬝ᵥ transpositionLaplacian F := by
  have hnn : 0 ≤ F ⬝ᵥ transpositionLaplacian F := by
    rw [← blockEnergy_univ]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      transpositionEnergy_nonneg F i j
  refine lt_of_le_of_ne hnn fun h0 => hF.1 ?_
  have hsum : ∑ i, ∑ j, transpositionEnergy F i j = 0 := (blockEnergy_univ F).trans h0.symm
  have hd : ∀ i j, transpositionEnergy F i j = 0 := by
    intro i j
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      transpositionEnergy_nonneg F i j).1 hsum i (mem_univ i)
    exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ => transpositionEnergy_nonneg F i j).1 h1 j
      (mem_univ j)
  have hinv : ∀ i j σ, F (σ * Equiv.swap i j) = F σ := by
    intro i j σ
    have h2 := two_mul_transpositionEnergy F i j
    rw [hd, mul_zero] at h2
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun σ _ => sq_nonneg
      (F σ - F (σ * Equiv.swap i j))).1 h2.symm σ (mem_univ σ)
    have h4 : F σ - F (σ * Equiv.swap i j) = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h3
    linarith
  have hall : ∀ τ σ : Equiv.Perm (Fin n), F (σ * τ) = F σ := by
    intro τ
    refine Equiv.Perm.swap_induction_on τ ?_ ?_
    · intro σ
      rw [mul_one]
    · intro f x y _ ih σ
      rw [← mul_assoc, ih (σ * Equiv.swap x y), hinv]
  have hconst : ∀ σ, F σ = F 1 := fun σ => by
    have := hall σ 1
    rwa [one_mul] at this
  have h1 : F 1 = 0 := by
    have hs := hF.2
    rw [Finset.sum_congr rfl fun σ _ => hconst σ, Finset.sum_const, nsmul_eq_mul] at hs
    have hc : ((Finset.univ : Finset (Equiv.Perm (Fin n))).card : ℝ) ≠ 0 := by
      exact_mod_cast (Finset.card_pos.2 ⟨1, mem_univ _⟩).ne'
    exact (mul_eq_zero.1 hs).resolve_left hc
  funext σ
  rw [hconst σ, h1]
  rfl

theorem spectralGap_hyperedgeWalk_le (hn : 2 ≤ n) {w : Finset (Fin n) → ℝ} (hw : ∀ B, 0 ≤ w B) :
    spectralGap (hyperedgeWalk w) ≤ 146 * spectralGap (hyperedgeShuffle w) := by
  have hTn : ∃ g : Fin n → ℝ, IsCentred g :=
    exists_isCentred_of_ne (i := (⟨0, by omega⟩ : Fin n)) (j := ⟨1, by omega⟩)
      (fun h => by simp [Fin.ext_iff] at h)
  have hTp : ∃ F : Equiv.Perm (Fin n) → ℝ, IsCentred F := by
    refine exists_isCentred_of_ne (i := (1 : Equiv.Perm (Fin n)))
      (j := Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩) fun h => ?_
    have h1 := congrArg (fun π : Equiv.Perm (Fin n) => π (⟨0, by omega⟩ : Fin n)) h
    simp [Equiv.swap_apply_left, Fin.ext_iff] at h1
  obtain ⟨F, hF, hFeig⟩ :=
    exists_eigenvector_spectralGap (isSymm_hyperedgeShuffle w) (sum_hyperedgeShuffle_row w) hTp
  set Γ := spectralGap (hyperedgeShuffle w)
  set γ := spectralGap (hyperedgeWalk w)
  have hγ0 : 0 ≤ γ := le_spectralGap _ hTn fun g hg =>
    div_nonneg (dotProduct_hyperedgeWalk_mulVec_nonneg hw g) (dotProduct_self_pos hg.1).le
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hcomp := sum_mul_swapEnergy_le (kronReductionInequality n) (by omega : 1 ≤ n)
    (isWeight_completeWeight (n := n) (div_nonneg hγ0 hn0.le)) (isWeight_hyperedgeWeight hw)
    (posSemidef_laplacian_sub hn hw) (liftPerm F)
  simp only [swapEnergy_liftPerm] at hcomp
  rw [sum_sum_completeWeight_mul _ _ (transpositionEnergy_self F),
    sum_sum_hyperedgeWeight_mul _ _ (transpositionEnergy_self F)] at hcomp
  change γ / n * blockEnergy F univ ≤ 146 * ∑ B, w B / B.card * blockEnergy F B at hcomp
  rw [blockEnergy_univ] at hcomp
  set X := F ⬝ᵥ transpositionLaplacian F
  set Y := ∑ B, w B / B.card * blockEnergy F B
  have hX := dotProduct_transpositionLaplacian_pos hF
  have hshuffle : (fun σ => ∑ B, w B * (F σ - shuffleAverage B F σ)) = fun σ => Γ * F σ := by
    funext σ
    rw [← hyperedgeShuffle_mulVec, hFeig]
    rfl
  have hmain : Y * n ≤ Γ * X := by
    calc Y * n = ∑ B, w B / B.card * blockEnergy F B * n := by rw [Finset.sum_mul]
      _ ≤ ∑ B, w B * (F ⬝ᵥ transpositionLaplacian (fun σ => F σ - shuffleAverage B F σ)) :=
          Finset.sum_le_sum fun B _ => weighted_blockEnergy_le F B (hw B)
      _ = F ⬝ᵥ transpositionLaplacian (fun σ => ∑ B, w B * (F σ - shuffleAverage B F σ)) := by
          rw [transpositionLaplacian_sum univ w (fun B σ => F σ - shuffleAverage B F σ)]
          simp only [dotProduct, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun B _ => Finset.sum_congr rfl fun σ _ => by ring
      _ = Γ * X := by
          rw [hshuffle, transpositionLaplacian_smul]
          simp only [X, dotProduct, Finset.mul_sum]
          exact Finset.sum_congr rfl fun σ _ => by ring
  have h1 : γ * X ≤ 146 * (Y * n) := by
    calc γ * X = n * (γ / n * X) := by rw [← mul_assoc, mul_div_cancel₀ γ hn0.ne']
      _ ≤ n * (146 * Y) := mul_le_mul_of_nonneg_left hcomp hn0.le
      _ = 146 * (Y * n) := by ring
  have h2 : γ * X ≤ (146 * Γ) * X := by linarith
  exact le_of_mul_le_mul_right h2 hX

theorem hypergraph_shuffle_gap : Statements.HypergraphShuffleGap := by
  intro n hn w hw
  refine ⟨?_, spectralGap_hyperedgeShuffle_le hn w⟩
  have h := spectralGap_hyperedgeWalk_le hn hw
  linarith

end

end B0167
