module

public import B0098.Classification.Necessity
public import B0098.Classification.Reindexing
public import B0098.Parties.Complement

@[expose] public section

namespace B0098

open Matrix Statements Filter Topology B0031 B0031.Statements B0036.Statements
open scoped ComplexOrder MatrixOrder

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ]

noncomputable def pureEmbeddedState (n : ℕ) (a b c d : Λ) (x : Cfg (copyLabels Λ n)) : ℂ :=
  embeddedState n a b c cutAB (Function.update x d 0) (x d)

omit [Fintype Λ] in
theorem update_join {n : ℕ} {R : Finset Λ} {d : Λ} (hd : d ∉ R)
    (u : CfgIn (copyLabels Λ n) R) (v : CfgOut (copyLabels Λ n) R) :
    Function.update (join (copyLabels Λ n) R u v) d 0 =
      join (copyLabels Λ n) R u (Function.update v ⟨d, hd⟩ 0) := by
  funext i
  by_cases hi : i = d
  · subst hi
    simp only [Function.update_self, B0098.Statements.join, dite_eq_right hd]
  · rw [Function.update_of_ne hi]
    unfold B0098.Statements.join
    split_ifs with hR
    · rfl
    · rw [Function.update_of_ne (fun e => hi (congrArg Subtype.val e))]

theorem marginal_pureEmbeddedState {n : ℕ} {R : Finset Λ} {a b c d : Λ} (hda : d ≠ a)
    (hdb : d ≠ b) (hdc : d ≠ c) (hd : d ∉ R) :
    marginal (copyLabels Λ n) R (vecMulVec (pureEmbeddedState n a b c d)
        (star (pureEmbeddedState n a b c d))) =
      marginal (copyLabels Λ n) R (Matrix.of (embeddedState n a b c cutAB) *
        (Matrix.of (embeddedState n a b c cutAB))ᴴ) := by
  have hjd : ∀ (u₀ : CfgIn (copyLabels Λ n) R) (v : CfgOut (copyLabels Λ n) R),
      join (copyLabels Λ n) R u₀ v d = v ⟨d, hd⟩ := fun u₀ v => by
    simp only [B0098.Statements.join, dite_eq_right hd]
  ext u u'
  simp only [B0098.Statements.marginal, vecMulVec_apply, Matrix.mul_apply,
    conjTranspose_apply, of_apply, Pi.star_apply,
    pureEmbeddedState]
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_of_injective (fun v => (Function.update v ⟨d, hd⟩ 0, v ⟨d, hd⟩)) ?_ _ _
    (fun vw hvw => ?_) (fun v => ?_)
  · intro v v' h
    simp only [Prod.mk.injEq] at h
    funext i
    by_cases hi : i = ⟨d, hd⟩
    · subst hi
      exact h.2
    · have h1 := congrFun h.1 i
      rwa [Function.update_of_ne hi, Function.update_of_ne hi] at h1
  · obtain ⟨v, w⟩ := vw
    have hv : v ⟨d, hd⟩ ≠ 0 := by
      intro h0
      refine hvw ⟨Function.update v ⟨d, hd⟩ w, ?_⟩
      refine Prod.ext (funext fun i => ?_) (Function.update_self _ _ _)
      by_cases hi : i = ⟨d, hd⟩
      · subst hi
        simp only [Function.update_self]
        exact h0.symm
      · simp only [Function.update_of_ne hi]
    have hz : embeddedState n a b c cutAB (join (copyLabels Λ n) R u v) w = 0 :=
      embeddedState_eq_zero cutAB hda hdb hdc (by rw [hjd]; exact hv)
    simp only [hz, zero_mul]
  · rw [update_join hd u v, update_join hd u' v, hjd u v, hjd u' v]

def unswapEquiv (n : ℕ) : (Fin n → Config Λ) ≃ Cfg (copyLabels Λ n) where
  toFun z i k := z k i
  invFun x := swapCopies n x
  left_inv _ := rfl
  right_inv _ := rfl

theorem embeddedPow_eq_pureEmbeddedState {n : ℕ} {a b c d : Λ} (hda : d ≠ a) (hdb : d ≠ b)
    (hdc : d ≠ c) (z : Fin n → Config Λ) :
    embeddedPow a b c d n z = pureEmbeddedState n a b c d (unswapEquiv n z) := by
  unfold embeddedPow pureEmbeddedState embeddedState
  refine Finset.prod_congr rfl fun k _ => ?_
  have hu : ∀ i, Function.update (unswapEquiv n z) d 0 i k = if i = d then 0 else z k i := by
    intro i
    by_cases hi : i = d
    · subst hi
      simp
    · rw [Function.update_of_ne hi, ite_eq_right hi]
      rfl
  unfold embedded
  by_cases h : ∀ i, i ≠ a → i ≠ b → i ≠ c → i ≠ d → z k i = 0
  · have h' : ∀ i, i ≠ a → i ≠ b → i ≠ c → Function.update (unswapEquiv n z) d 0 i k = 0 := by
      intro i ha hb hc
      rw [hu]
      split_ifs with hi
      · rfl
      · exact h i ha hb hc hi
    rw [ite_eq_left h, ite_eq_left h', hu, hu, hu, ite_eq_right (Ne.symm hda),
      ite_eq_right (Ne.symm hdb),
      ite_eq_right (Ne.symm hdc)]
    rfl
  · have h' : ¬ ∀ i, i ≠ a → i ≠ b → i ≠ c →
        Function.update (unswapEquiv n z) d 0 i k = 0 := fun hall => h fun i ha hb hc hd => by
      have := hall i ha hb hc
      rwa [hu, ite_eq_right hd] at this
    rw [ite_eq_right h, ite_eq_right h']

theorem marginalOn_unswap {n : ℕ} (R : Finset Λ)
    (σ : Matrix (Cfg (copyLabels Λ n)) (Cfg (copyLabels Λ n)) ℂ) :
    marginalOn R (σ.submatrix (unswapEquiv n) (unswapEquiv n)) =
      (marginal (copyLabels Λ n) R σ).submatrix (fun w i k => w k i) (fun w i k => w k i) := by
  have hb := (marginal_swapCopies Λ R n (σ.submatrix (unswapEquiv n) (unswapEquiv n))).1
  change marginal (copyLabels Λ n) R σ = _ at hb
  rw [hb]
  rfl

theorem posSemidef_smul_one_sub_marginalOn_unswap {n : ℕ} {R : Finset Λ} {l : ℝ}
    {σ : Matrix (Cfg (copyLabels Λ n)) (Cfg (copyLabels Λ n)) ℂ}
    (h : (l • (1 : Matrix (CfgIn (copyLabels Λ n) R) (CfgIn (copyLabels Λ n) R) ℂ) -
      marginal (copyLabels Λ n) R σ).PosSemidef) :
    (l • (1 : Matrix (Fin n → {i // i ∈ R} → Fin 2) (Fin n → {i // i ∈ R} → Fin 2) ℂ) -
      marginalOn R (σ.submatrix (unswapEquiv n) (unswapEquiv n))).PosSemidef := by
  have hinj : Function.Injective (fun (w : Fin n → {i // i ∈ R} → Fin 2) (i : {i // i ∈ R})
      (k : Fin n) => w k i) := fun w w' hw => funext fun k => funext fun i =>
    congrFun (congrFun hw i) k
  have h2 := h.submatrix (fun (w : Fin n → {i // i ∈ R} → Fin 2) (i : {i // i ∈ R})
      (k : Fin n) => w k i)
  rw [smul_one_sub_submatrix_of_injective hinj] at h2
  rw [marginalOn_unswap]
  exact h2

theorem not_simultaneousSmoothingPure_of_crossing {F : Finset (Finset Λ)} {S T : Finset Λ}
    (hS : S ∈ F) (hT : T ∈ F) (hST : Crossing S T) : ¬ SimultaneousSmoothingPure Λ F := by
  intro hsm
  obtain ⟨⟨a, haST⟩, ⟨b, hbST⟩, ⟨c, hcTS⟩, ⟨d, hd⟩⟩ := hST
  simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union, Finset.mem_univ, true_and,
    not_or] at haST hbST hcTS hd
  obtain ⟨haS, haT⟩ := haST
  obtain ⟨hbS, hbT⟩ := hbST
  obtain ⟨hcT, hcS⟩ := hcTS
  obtain ⟨hdS, hdT⟩ := hd
  have hab : a ≠ b := fun h => hbT (h ▸ haT)
  have hac : a ≠ c := fun h => hcS (h ▸ haS)
  have hda : d ≠ a := fun h => hdS (h ▸ haS)
  have hdb : d ≠ b := fun h => hdS (h ▸ hbS)
  have hdc : d ≠ c := fun h => hdT (h ▸ hcT)
  obtain ⟨g, hg, hsm⟩ := hsm
  obtain ⟨ε, hgε, hε⟩ : ∃ ε, g ε < 1 / 2 ∧ ε ∈ Set.Ioi (0 : ℝ) :=
    ((hg.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and
      self_mem_nhdsWithin).exists
  have hε0 : 0 < ε := hε
  obtain ⟨N₁, hN₁⟩ := exists_nat_exp_le (α := 2 * (1 / 1000) ^ 2 / Real.log 3 ^ 2)
    (δ := ε ^ 2 / 2) (by positivity) (by positivity)
  obtain ⟨N₂, hN₂⟩ := exists_nat_exp_le (α := 1 / 2000000) (δ := 3 / 4) (by norm_num)
    (by norm_num)
  obtain ⟨n, hn1, hn2⟩ : ∃ n, N₁ ≤ n ∧ N₂ ≤ n := ⟨max N₁ N₂, le_max_left _ _, le_max_right _ _⟩
  have hη : 2 * Real.exp (-(2 * n * (1 / 1000) ^ 2 / Real.log 3 ^ 2)) ≤ ε ^ 2 := by
    have h := hN₁ n hn1
    rw [show -(2 * (n : ℝ) * (1 / 1000) ^ 2 / Real.log 3 ^ 2) =
      -(2 * (1 / 1000) ^ 2 / Real.log 3 ^ 2 * n) by ring]
    linarith
  have hexp : Real.exp (-(n : ℝ) / 2000000) ≤ 3 / 4 := by
    rw [show -(n : ℝ) / 2000000 = -(1 / 2000000 * n) by ring]
    exact hN₂ n hn2
  have hmS := marginal_pureEmbeddedState (n := n) (R := S) hda hdb hdc hdS
  have hmT := marginal_pureEmbeddedState (n := n) (R := T) hda hdb hdc hdT
  have hE := marginal_embeddedState_eq_mul (n := n) cutAB haS hbS hab hcS
    (pairMarginal_cutAB_rhoPow n)
  have htrE : (Matrix.of (embeddedState n a b c cutAB) *
      (Matrix.of (embeddedState n a b c cutAB))ᴴ).trace.re = 1 := by
    rw [← trace_marginal (copyLabels Λ n) S, hE,
      trace_mul_diagonal_mul_conjTranspose (isometry_extension_mul haS hbS hab), sum_prod_weight]
  have hψ1 : (star (pureEmbeddedState n a b c d) ⬝ᵥ pureEmbeddedState n a b c d).re = 1 := by
    rw [← trace_vecMulVec_star, ← trace_marginal (copyLabels Λ n) S, hmS, trace_marginal]
    exact htrE
  obtain ⟨σ, hσ, hP, hS'⟩ := hsm (copyLabels Λ n) _ hψ1.le ε hε0
  have hσS := posSemidef_smul_one_sub_marginal (n := n) cutAB haS hbS hab hcS
    (pairMarginal_cutAB_rhoPow n) hε0 hη hσ.1 (by rw [← hmS]; exact hS' S hS)
  have hσT : (Real.exp (-(n * rate)) •
      (1 : Matrix (CfgIn (copyLabels Λ n) T) (CfgIn (copyLabels Λ n) T) ℂ) -
        marginal (copyLabels Λ n) T σ).PosSemidef := by
    have h := hS' T hT
    rw [hmT, ← embeddedState_cutAC a b c] at h
    exact posSemidef_smul_one_sub_marginal (n := n) cutAC haT hcT hac hbT
      (pairMarginal_cutAC_rhoPow n) hε0 hη hσ.1 h
  have hPSD := hσ.1.submatrix (unswapEquiv (Λ := Λ) n)
  have htr' : ((σ.submatrix (unswapEquiv n) (unswapEquiv n)).trace).re ≤ 1 := by
    rw [trace_submatrix_equiv]
    exact hσ.2
  obtain ⟨-, -, hle⟩ := B0036.crossing_marginals Λ a b c d S T haS haT hbS hbT hcT hcS hdS hdT n
    _
    hPSD htr' (Or.inr ⟨posSemidef_smul_one_sub_marginalOn_unswap hσS,
      posSemidef_smul_one_sub_marginalOn_unswap hσT⟩)
  have hΦ : embeddedPow a b c d n = fun z => pureEmbeddedState n a b c d (unswapEquiv n z) :=
    funext fun z => embeddedPow_eq_pureEmbeddedState hda hdb hdc z
  rw [hΦ, star_comp_dotProduct_submatrix_mulVec (unswapEquiv n)] at hle
  have hF2 := (fidelity_sq_le_of_unit hψ1 hσ.1).trans hle
  have hPge : 1 / 2 ≤ purifiedDistance (vecMulVec (pureEmbeddedState n a b c d)
      (star (pureEmbeddedState n a b c d))) σ := by
    unfold purifiedDistance
    have hsq : 1 / 4 ≤ 1 - fidelity (vecMulVec (pureEmbeddedState n a b c d)
        (star (pureEmbeddedState n a b c d))) σ ^ 2 := by
      linarith
    calc (1 / 2 : ℝ) = Real.sqrt (1 / 4) := by
          rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      _ ≤ _ := Real.sqrt_le_sqrt hsq
  linarith

theorem crossFree_iff_pure_smoothing : CrossFreeIffPureSmoothing := by
  intro Λ _ _ F
  refine ⟨fun hsm S hS T hT hST => not_simultaneousSmoothingPure_of_crossing hS hT hST hsm,
    simultaneousSmoothingPure_of_noCrossing⟩

theorem not_crossing_of_card_le_three {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (h : Fintype.card Λ ≤ 3) (S T : Finset Λ) : ¬ Crossing S T := by
  rintro ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩⟩
  simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union, Finset.mem_univ, true_and,
    not_or] at ha hb hc hd
  have h1 : 1 < S.card := Finset.one_lt_card.mpr ⟨a, ha.1, b, hb.1, fun e => hb.2 (e ▸ ha.2)⟩
  have h2 : 1 < Sᶜ.card := Finset.one_lt_card.mpr ⟨c, Finset.mem_compl.mpr hc.2, d,
    Finset.mem_compl.mpr hd.1, fun e => hd.2 (e ▸ hc.1)⟩
  rw [Finset.card_compl] at h2
  have h3 := Finset.card_le_univ S
  omega

theorem three_party_pure : ThreePartyPure := by
  refine ⟨fun Λ _ _ h S T => not_crossing_of_card_le_three h S T,
    simultaneousSmoothingPure_of_noCrossing fun S _ T _ =>
      not_crossing_of_card_le_three (by simp) S T, fun h => ?_⟩
  have hlam := (laminar_iff_smoothing (Fin 3) _).mp h
  rcases hlam {0, 1} (by simp) {1, 2} (by simp) with h1 | h1 | h1
  · have h0 := h1 (by simp : (0 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)))
    simp at h0
  · have h2 := h1 (by simp : (2 : Fin 3) ∈ ({1, 2} : Finset (Fin 3)))
    simp at h2
  · exact Finset.disjoint_left.mp h1 (by simp : (1 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)))
      (by simp)

end B0098
