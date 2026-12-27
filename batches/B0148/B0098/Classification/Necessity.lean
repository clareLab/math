module

public import B0098.Classification.Decomposition
public import B0098.Matrix.Lift
public import B0098.Parties.Filtering
public import B0036.Main

@[expose] public section

namespace B0098

open Matrix Statements Filter Topology B0031 B0031.Statements B0036.Statements
open scoped ComplexOrder MatrixOrder

theorem exists_nat_exp_le {α δ : ℝ} (hα : 0 < α) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Real.exp (-(α * n)) ≤ δ := by
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.log (1 / δ) / α)
  refine ⟨N, fun n hn => ?_⟩
  have h1 : Real.log (1 / δ) < α * n := by
    have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
    rw [div_lt_iff₀ hα] at hN
    nlinarith
  rw [one_div, Real.log_inv] at h1
  calc Real.exp (-(α * n)) ≤ Real.exp (Real.log δ) := Real.exp_le_exp.mpr (by linarith)
    _ = δ := Real.exp_log hδ

theorem smul_one_sub_submatrix_of_injective {α β : Type} [DecidableEq α] [DecidableEq β] {f : β → α}
    (hf : Function.Injective f) (c : ℝ) (M : Matrix α α ℂ) :
    (c • (1 : Matrix α α ℂ) - M).submatrix f f = c • (1 : Matrix β β ℂ) - M.submatrix f f := by
  ext i j
  simp [Matrix.one_apply, hf.eq_iff]

theorem star_comp_dotProduct_submatrix_mulVec {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β)
    (ψ : β → ℂ) (M : Matrix β β ℂ) :
    star (fun i => ψ (e i)) ⬝ᵥ (M.submatrix e e *ᵥ fun i => ψ (e i)) = star ψ ⬝ᵥ (M *ᵥ ψ) := by
  simp only [dotProduct, mulVec, submatrix_apply, Pi.star_apply]
  calc ∑ i, star (ψ (e i)) * ∑ j, M (e i) (e j) * ψ (e j) =
        ∑ i, star (ψ (e i)) * ∑ j, M (e i) j * ψ j :=
        Finset.sum_congr rfl fun i _ => by rw [Equiv.sum_comp e (fun j => M (e i) j * ψ j)]
    _ = ∑ i, star (ψ i) * ∑ j, M i j * ψ j :=
        Equiv.sum_comp e (fun i => star (ψ i) * ∑ j, M i j * ψ j)

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ]

def liftSet (S : Finset Λ) : Finset (Option Λ) := S.map Function.Embedding.some

omit [Fintype Λ] [DecidableEq Λ] in
theorem some_mem_liftSet {S : Finset Λ} {i : Λ} : some i ∈ liftSet S ↔ i ∈ S := by
  simp [liftSet]

omit [Fintype Λ] [DecidableEq Λ] in
theorem none_notMem_liftSet (S : Finset Λ) : none ∉ liftSet S := by
  simp [liftSet]

variable (Λ) (n : ℕ)

def copiesEquiv : (Fin n → Config (Option Λ)) ≃ Cfg (copyLabels Λ n) × (Fin n → Fin 2) where
  toFun z := (fun i k => z k (some i), fun k => z k none)
  invFun p := fun k o => o.elim (p.2 k) (fun i => p.1 i k)
  left_inv z := funext fun k => funext fun o => by cases o <;> rfl
  right_inv p := rfl

variable {Λ} {n}

def outsideCopiesEquiv (S : Finset Λ) :
    (Fin n → {o // o ∉ liftSet S} → Fin 2) ≃ CfgOut (copyLabels Λ n) S × (Fin n → Fin 2) where
  toFun v := (fun i k => v k ⟨some i.1, fun h => i.2 (some_mem_liftSet.mp h)⟩,
    fun k => v k ⟨none, none_notMem_liftSet S⟩)
  invFun p := fun k o => match o with
    | ⟨none, _⟩ => p.2 k
    | ⟨some i, h⟩ => p.1 ⟨i, fun hi => h (some_mem_liftSet.mpr hi)⟩ k
  left_inv v := by
    funext k o
    rcases o with ⟨_ | i, h⟩ <;> rfl
  right_inv p := rfl

def insideCopies (S : Finset Λ) (u : Fin n → {o // o ∈ liftSet S} → Fin 2) :
    CfgIn (copyLabels Λ n) S :=
  fun i k => u k ⟨some i.1, some_mem_liftSet.mpr i.2⟩

omit [Fintype Λ] [DecidableEq Λ] in
theorem insideCopies_injective (S : Finset Λ) :
    Function.Injective (insideCopies (n := n) S) := by
  intro u u' h
  funext k o
  obtain ⟨o, ho⟩ := o
  cases o with
  | none => exact absurd ho (none_notMem_liftSet S)
  | some i => exact congrFun (congrFun h ⟨i, some_mem_liftSet.mp ho⟩) k

theorem marginalOn_submatrix_copiesEquiv (S : Finset Λ)
    (σ : Matrix (Cfg (copyLabels Λ n) × (Fin n → Fin 2))
      (Cfg (copyLabels Λ n) × (Fin n → Fin 2)) ℂ) :
    marginalOn (liftSet S) (σ.submatrix (copiesEquiv Λ n) (copiesEquiv Λ n)) =
      (marginal (copyLabels Λ n) S (fun x x' => ∑ w, σ (x, w) (x', w))).submatrix
        (insideCopies S) (insideCopies S) := by
  ext u u'
  have hglue : ∀ (u : Fin n → {o // o ∈ liftSet S} → Fin 2)
      (p : CfgOut (copyLabels Λ n) S × (Fin n → Fin 2)),
      copiesEquiv Λ n (fun k => glue (liftSet S) (u k) ((outsideCopiesEquiv S).symm p k)) =
        (join (copyLabels Λ n) S (insideCopies S u) p.1, p.2) := by
    intro u p
    refine Prod.ext (funext fun i => funext fun k => ?_) (funext fun k => ?_)
    · show glue (liftSet S) (u k) ((outsideCopiesEquiv S).symm p k) (some i) =
        join (copyLabels Λ n) S (insideCopies S u) p.1 i k
      by_cases hi : i ∈ S
      · rw [glue, dite_eq_left (some_mem_liftSet.mpr hi), B0098.Statements.join,
          dite_eq_left hi]
        rfl
      · rw [glue, dite_eq_right (fun h => hi (some_mem_liftSet.mp h)),
          B0098.Statements.join, dite_eq_right hi]
        rfl
    · show glue (liftSet S) (u k) ((outsideCopiesEquiv S).symm p k) none = p.2 k
      rw [glue, dite_eq_right (none_notMem_liftSet S)]
      rfl
  simp only [marginalOn, submatrix_apply, B0098.Statements.marginal]
  rw [← (outsideCopiesEquiv S).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
  rw [hglue u (v, w), hglue u' (v, w)]

theorem embeddedPow_eq (a b c : Λ) (z : Fin n → Config (Option Λ)) :
    embeddedPow (some a) (some b) (some c) none n z =
      embeddedState n a b c cutAB (copiesEquiv Λ n z).1 (copiesEquiv Λ n z).2 := by
  unfold embeddedPow embeddedState
  refine Finset.prod_congr rfl fun k _ => ?_
  unfold embedded
  by_cases h : ∀ i : Λ, i ≠ a → i ≠ b → i ≠ c → z k (some i) = 0
  · have h' : ∀ o : Option Λ, o ≠ some a → o ≠ some b → o ≠ some c → o ≠ none → z k o = 0 := by
      intro o ha hb hc hd
      cases o with
      | none => exact absurd rfl hd
      | some i =>
        exact h i (fun e => ha (congrArg some e)) (fun e => hb (congrArg some e))
          (fun e => hc (congrArg some e))
    rw [ite_eq_left h', ite_eq_left (show ∀ i : Λ, i ≠ a → i ≠ b → i ≠ c →
      (copiesEquiv Λ n z).1 i k = 0 from h)]
    rfl
  · have h' : ¬ ∀ o : Option Λ, o ≠ some a → o ≠ some b → o ≠ some c → o ≠ none →
        z k o = 0 := fun hall => h fun i ha hb hc =>
      hall (some i) (fun e => ha (Option.some_injective _ e))
        (fun e => hb (Option.some_injective _ e)) (fun e => hc (Option.some_injective _ e))
        (Option.some_ne_none i)
    rw [ite_eq_right h', ite_eq_right (show ¬ ∀ i : Λ, i ≠ a → i ≠ b → i ≠ c →
      (copiesEquiv Λ n z).1 i k = 0 from h)]

theorem embeddedState_cutAC (a b c : Λ) :
    embeddedState n a c b cutAC = embeddedState n a b c cutAB := by
  funext x w
  unfold embeddedState
  refine Finset.prod_congr rfl fun k _ => ?_
  by_cases h : ∀ i, i ≠ a → i ≠ b → i ≠ c → x i k = 0
  · rw [ite_eq_left (fun i h1 h2 h3 => h i h1 h3 h2), ite_eq_left h]
    rfl
  · rw [ite_eq_right (fun h' => h fun i h1 h2 h3 => h' i h1 h3 h2), ite_eq_right h]

theorem posSemidef_smul_one_sub_marginal {R : Finset Λ} {r₁ r₂ s : Λ} (e : Pair → Pair → Word)
    (h₁ : r₁ ∈ R) (h₂ : r₂ ∈ R) (hne : r₁ ≠ r₂) (hs : s ∉ R)
    (he : pairMarginal e (rhoPow n) = ∑ J : Fin n → Fin 4,
      ((∏ i, (if J i = 0 then (1 / 2 : ℝ) else 1 / 6) : ℝ) : ℂ) • vecMulVec (uJ J) (star (uJ J)))
    {ε : ℝ} (hε : 0 < ε)
    (hη : 2 * Real.exp (-(2 * n * (1 / 1000) ^ 2 / Real.log 3 ^ 2)) ≤ ε ^ 2)
    {σ : Matrix (Cfg (copyLabels Λ n)) (Cfg (copyLabels Λ n)) ℂ} (hσ : σ.PosSemidef)
    (h : smoothMinEntropy ε (marginal (copyLabels Λ n) R (Matrix.of (embeddedState n r₁ r₂ s e) *
      (Matrix.of (embeddedState n r₁ r₂ s e))ᴴ)) ≤ minEntropy (marginal (copyLabels Λ n) R σ)) :
    (Real.exp (-(n * rate)) • (1 : Matrix (CfgIn (copyLabels Λ n) R) (CfgIn (copyLabels Λ n) R) ℂ) -
      marginal (copyLabels Λ n) R σ).PosSemidef := by
  rw [marginal_embeddedState_eq_mul e h₁ h₂ hne hs he] at h
  refine posSemidef_smul_one_sub_of_smoothMinEntropy_le _ (isometry_extension_mul h₁ h₂ hne)
    (fun J => ∏ i, (if J i = 0 then (1 / 2 : ℝ) else 1 / 6))
    (fun J => Finset.prod_nonneg fun i _ => by split_ifs <;> norm_num)
    (sum_prod_weight n).le (Real.exp_pos _).le hε ?_ (posSemidef_marginal _ R hσ) h
  have hw := typical_weight n (1 / 1000) (by norm_num)
  have hr : Real.exp (-(n * rate)) =
      Real.exp (-(n * (Real.log 2 + Real.log 3 / 2 - 1 / 1000))) := by
    rw [rate]
  rw [hr]
  linarith

theorem laminar_of_simultaneousSmoothing {F : Finset (Finset Λ)}
    (hsm : SimultaneousSmoothing Λ F) : Laminar F := by
  by_contra hF
  simp only [Laminar, not_forall] at hF
  obtain ⟨S, hS, T, hT, hST⟩ := hF
  obtain ⟨a, haS, haT⟩ := Finset.not_disjoint_iff.mp fun h => hST (Or.inr (Or.inr h))
  obtain ⟨b, hbS, hbT⟩ := Finset.not_subset.mp fun h => hST (Or.inl h)
  obtain ⟨c, hcT, hcS⟩ := Finset.not_subset.mp fun h => hST (Or.inr (Or.inl h))
  have hab : a ≠ b := fun h => hbT (h ▸ haT)
  have hac : a ≠ c := fun h => hcS (h ▸ haS)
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
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Cfg (copyLabels Λ n) × (Fin n → Fin 2) → ℂ,
      ψ = fun p => Matrix.of (embeddedState n a b c cutAB) p.1 p.2 := ⟨_, rfl⟩
  have hτ := posSemidef_self_mul_conjTranspose (Matrix.of (embeddedState n a b c cutAB))
  have hmS := marginal_embeddedState_eq_mul (n := n) cutAB haS hbS hab hcS
    (pairMarginal_cutAB_rhoPow n)
  have htr : (Matrix.of (embeddedState n a b c cutAB) *
      (Matrix.of (embeddedState n a b c cutAB))ᴴ).trace.re = 1 := by
    rw [← trace_marginal (copyLabels Λ n) S, hmS,
      trace_mul_diagonal_mul_conjTranspose (isometry_extension_mul haS hbS hab), sum_prod_weight]
  obtain ⟨σ, hσ, hP, hS'⟩ := hsm (copyLabels Λ n) _ ⟨hτ, htr.le⟩ ε hε0
  have hσS := posSemidef_smul_one_sub_marginal (n := n) cutAB haS hbS hab hcS
    (pairMarginal_cutAB_rhoPow n) hε0 hη hσ.1 (hS' S hS)
  have hσT : (Real.exp (-(n * rate)) •
      (1 : Matrix (CfgIn (copyLabels Λ n) T) (CfgIn (copyLabels Λ n) T) ℂ) -
        marginal (copyLabels Λ n) T σ).PosSemidef := by
    have h := hS' T hT
    rw [← embeddedState_cutAC a b c] at h
    exact posSemidef_smul_one_sub_marginal (n := n) cutAC haT hcT hac hbT
      (pairMarginal_cutAC_rhoPow n) hε0 hη hσ.1 h
  obtain ⟨σ', hσ'1, hσ'2, hσ'3⟩ := exists_lift (Matrix.of (embeddedState n a b c cutAB)) hσ.1
    (0 : Fin n → Fin 2)
  rw [← hψ] at hσ'3
  have hPSD := hσ'1.submatrix (copiesEquiv Λ n)
  have htr' : ((σ'.submatrix (copiesEquiv Λ n) (copiesEquiv Λ n)).trace).re ≤ 1 := by
    rw [trace_submatrix_equiv]
    have h : σ'.trace = σ.trace := by
      rw [Matrix.trace, Fintype.sum_prod_type, Matrix.trace]
      exact Finset.sum_congr rfl fun x _ => congrFun (congrFun hσ'2 x) x
    rw [h]
    exact hσ.2
  have hmarg : ∀ R : Finset Λ, (Real.exp (-(n * rate)) •
      (1 : Matrix (CfgIn (copyLabels Λ n) R) (CfgIn (copyLabels Λ n) R) ℂ) -
        marginal (copyLabels Λ n) R σ).PosSemidef →
      (Real.exp (-(n * rate)) •
        (1 : Matrix (Fin n → {o // o ∈ liftSet R} → Fin 2)
          (Fin n → {o // o ∈ liftSet R} → Fin 2) ℂ) -
          marginalOn (liftSet R)
            (σ'.submatrix (copiesEquiv Λ n) (copiesEquiv Λ n))).PosSemidef := by
    intro R hR
    rw [marginalOn_submatrix_copiesEquiv, hσ'2]
    have h := hR.submatrix (insideCopies (n := n) R)
    rwa [smul_one_sub_submatrix_of_injective (insideCopies_injective R)] at h
  obtain ⟨-, -, hle⟩ := B0036.crossing_marginals (Option Λ) (some a) (some b) (some c) none
    (liftSet S) (liftSet T) (some_mem_liftSet.mpr haS) (some_mem_liftSet.mpr haT)
    (some_mem_liftSet.mpr hbS) (fun h => hbT (some_mem_liftSet.mp h)) (some_mem_liftSet.mpr hcT)
    (fun h => hcS (some_mem_liftSet.mp h)) (none_notMem_liftSet S) (none_notMem_liftSet T) n _
    hPSD htr' (Or.inr ⟨hmarg S hσS, hmarg T hσT⟩)
  have hΦ : embeddedPow (some a) (some b) (some c) none n = fun z => ψ (copiesEquiv Λ n z) := by
    rw [hψ]
    funext z
    exact embeddedPow_eq a b c z
  rw [hΦ, star_comp_dotProduct_submatrix_mulVec (copiesEquiv Λ n) ψ σ'] at hle
  have hF2 := hσ'3.trans hle
  have hfid : fidelity (Matrix.of (embeddedState n a b c cutAB) *
      (Matrix.of (embeddedState n a b c cutAB))ᴴ) σ =
      traceNorm (hτ.1.cfc Real.sqrt * hσ.1.1.cfc Real.sqrt) := by
    rw [fidelity_eq hτ hσ.1, htr, sub_self, zero_mul, Real.sqrt_zero, add_zero]
  have hPge : 1 / 2 ≤ purifiedDistance (Matrix.of (embeddedState n a b c cutAB) *
      (Matrix.of (embeddedState n a b c cutAB))ᴴ) σ := by
    unfold purifiedDistance
    rw [hfid]
    have hsq : 1 / 4 ≤ 1 - traceNorm (hτ.1.cfc Real.sqrt * hσ.1.1.cfc Real.sqrt) ^ 2 := by
      linarith
    calc (1 / 2 : ℝ) = Real.sqrt (1 / 4) := by
          rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      _ ≤ _ := Real.sqrt_le_sqrt hsq
  linarith

theorem laminar_iff_smoothing : LaminarIffSmoothing := fun _ _ _ _ =>
  ⟨laminar_of_simultaneousSmoothing, simultaneousSmoothing_of_laminar⟩

end B0098
