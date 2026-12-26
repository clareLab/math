module

public import B0139.Coupling.Local
public import B0139.Coupling.Tables
public import B0139.Entropy.Mixture

@[expose] public section

namespace B0139

open Finset Real Statements

variable {n q : ℕ}

def coordValue (σ : Equiv.Perm (Fin n)) (i : Fin n) (ω : (Fin n → Fin q) × (Fin n → Fin q)) :
    Fin q × Fin q :=
  (ω.1 i, ω.2 (σ i))

def blockValue (σ : Equiv.Perm (Fin n)) (K : Finset (Fin n))
    (ω : (Fin n → Fin q) × (Fin n → Fin q)) : K → Fin q × Fin q :=
  fun i => coordValue σ i ω

theorem exists_perm_law' (r : Fin q → Fin q → ℝ) :
    ∃ ν : Equiv.Perm (Fin q) → ℝ, (∀ τ, 0 ≤ ν τ) ∧ ∑ τ, ν τ = 1 ∧ ((∀ u v, 0 ≤ r u v) →
      ∀ u v, r u v / max (∑ v', r u v') (∑ u', r u' v) ≤
        ∑ τ ∈ univ.filter (fun τ : Equiv.Perm (Fin q) => τ u = v), ν τ) := by
  by_cases hr : ∀ u v, 0 ≤ r u v
  · obtain ⟨ν, h1, h2, h3⟩ := exists_perm_law r hr
    exact ⟨ν, h1, h2, fun _ => h3⟩
  · obtain ⟨ν, h1, h2, -⟩ := exists_perm_law (fun _ _ => (0 : ℝ)) fun _ _ => le_rfl
    exact ⟨ν, h1, h2, fun h => absurd h hr⟩

variable (P : (Fin n → Fin q) × (Fin n → Fin q) → ℝ) (σ : Equiv.Perm (Fin n))
  (K : Finset (Fin n))

noncomputable def pairWeight (t : ↥Kᶜ → Fin q × Fin q) (i : Fin n) (u v : Fin q) : ℝ :=
  law P (fun ω => (blockValue σ Kᶜ ω, coordValue σ i ω)) (t, (u, v))

noncomputable def tableLaw (t : ↥Kᶜ → Fin q × Fin q) (i : Fin n) : Equiv.Perm (Fin q) → ℝ :=
  (exists_perm_law' (pairWeight P σ K t i)).choose

noncomputable def matchWeight (t : ↥Kᶜ → Fin q × Fin q) (i : Fin n) (u v : Fin q) : ℝ :=
  ∑ τ ∈ univ.filter (fun τ : Equiv.Perm (Fin q) => τ u = v), tableLaw P σ K t i τ

noncomputable def condWeight (t : ↥Kᶜ → Fin q × Fin q) (w : K → Fin q × Fin q) : ℝ :=
  ∏ i : K, matchWeight P σ K t i (w i).1 (w i).2

noncomputable def halfMatchWeight (w : K → Fin q × Fin q) : ℝ :=
  ∑ t, law P (blockValue σ Kᶜ) t * condWeight P σ K t w

theorem tableLaw_nonneg (t : ↥Kᶜ → Fin q × Fin q) (i : Fin n) (τ : Equiv.Perm (Fin q)) :
    0 ≤ tableLaw P σ K t i τ :=
  (exists_perm_law' (pairWeight P σ K t i)).choose_spec.1 τ

theorem sum_tableLaw (t : ↥Kᶜ → Fin q × Fin q) (i : Fin n) : ∑ τ, tableLaw P σ K t i τ = 1 :=
  (exists_perm_law' (pairWeight P σ K t i)).choose_spec.2.1

theorem matchWeight_nonneg (t : ↥Kᶜ → Fin q × Fin q) (i : Fin n) (u v : Fin q) :
    0 ≤ matchWeight P σ K t i u v :=
  sum_nonneg fun τ _ => tableLaw_nonneg P σ K t i τ

theorem condWeight_nonneg (t : ↥Kᶜ → Fin q × Fin q) (w : K → Fin q × Fin q) :
    0 ≤ condWeight P σ K t w :=
  prod_nonneg fun i _ => matchWeight_nonneg P σ K t i _ _

theorem div_max_le_matchWeight (hP : ∀ ω, 0 ≤ P ω) (t : ↥Kᶜ → Fin q × Fin q) (i : Fin n)
    (u v : Fin q) :
    pairWeight P σ K t i u v / max (∑ v', pairWeight P σ K t i u v')
      (∑ u', pairWeight P σ K t i u' v) ≤ matchWeight P σ K t i u v :=
  (exists_perm_law' (pairWeight P σ K t i)).choose_spec.2.2
    (fun _ _ => law_nonneg hP _ _) u v

theorem matchWeight_lower (hP : ∀ ω, 0 ≤ P ω) (i : Fin n) (ω : (Fin n → Fin q) × (Fin n → Fin q))
    (h0 : 0 < P ω) :
    law P (fun ω => (blockValue σ Kᶜ ω, coordValue σ i ω))
        (blockValue σ Kᶜ ω, coordValue σ i ω) ^ 2 /
      (law P (fun ω => (blockValue σ Kᶜ ω, ω.1 i)) (blockValue σ Kᶜ ω, ω.1 i) *
        law P (fun ω => (blockValue σ Kᶜ ω, ω.2 (σ i))) (blockValue σ Kᶜ ω, ω.2 (σ i))) ≤
      matchWeight P σ K (blockValue σ Kᶜ ω) i (ω.1 i) (ω.2 (σ i)) := by
  have h1 := div_max_le_matchWeight P σ K hP (blockValue σ Kᶜ ω) i (ω.1 i) (ω.2 (σ i))
  have e1 : ∑ v', pairWeight P σ K (blockValue σ Kᶜ ω) i (ω.1 i) v' =
      law P (fun ω => (blockValue σ Kᶜ ω, ω.1 i)) (blockValue σ Kᶜ ω, ω.1 i) :=
    sum_law_pair_snd P (blockValue σ Kᶜ) (fun ω => ω.1 i) (fun ω => ω.2 (σ i)) _ _
  have e2 : ∑ u', pairWeight P σ K (blockValue σ Kᶜ ω) i u' (ω.2 (σ i)) =
      law P (fun ω => (blockValue σ Kᶜ ω, ω.2 (σ i))) (blockValue σ Kᶜ ω, ω.2 (σ i)) :=
    sum_law_pair_fst P (blockValue σ Kᶜ) (fun ω => ω.1 i) (fun ω => ω.2 (σ i)) _ _
  rw [e1, e2] at h1
  have hA := law_pos hP (fun ω => (blockValue σ Kᶜ ω, coordValue σ i ω)) h0
  have hB : law P (fun ω => (blockValue σ Kᶜ ω, coordValue σ i ω))
      (blockValue σ Kᶜ ω, coordValue σ i ω) ≤
        law P (fun ω => (blockValue σ Kᶜ ω, ω.1 i)) (blockValue σ Kᶜ ω, ω.1 i) :=
    law_le_law hP (fun ω ω' h => by
      simp only [Prod.mk.injEq, coordValue] at h ⊢
      exact ⟨h.1, h.2.1⟩) ω
  have hC : law P (fun ω => (blockValue σ Kᶜ ω, coordValue σ i ω))
      (blockValue σ Kᶜ ω, coordValue σ i ω) ≤
        law P (fun ω => (blockValue σ Kᶜ ω, ω.2 (σ i))) (blockValue σ Kᶜ ω, ω.2 (σ i)) :=
    law_le_law hP (fun ω ω' h => by
      simp only [Prod.mk.injEq, coordValue] at h ⊢
      exact ⟨h.1, h.2.2⟩) ω
  exact le_trans (sq_div_mul_le_div_max hA hB hC) h1

theorem matchWeight_pos (hP : ∀ ω, 0 ≤ P ω) (i : Fin n) (ω : (Fin n → Fin q) × (Fin n → Fin q))
    (h0 : 0 < P ω) : 0 < matchWeight P σ K (blockValue σ Kᶜ ω) i (ω.1 i) (ω.2 (σ i)) := by
  refine lt_of_lt_of_le ?_ (matchWeight_lower P σ K hP i ω h0)
  have hA := law_pos hP (fun ω => (blockValue σ Kᶜ ω, coordValue σ i ω)) h0
  have hB := law_pos hP (fun ω => (blockValue σ Kᶜ ω, ω.1 i)) h0
  have hC := law_pos hP (fun ω => (blockValue σ Kᶜ ω, ω.2 (σ i))) h0
  exact div_pos (pow_pos hA 2) (mul_pos hB hC)

theorem condWeight_pos (hP : ∀ ω, 0 ≤ P ω) (ω : (Fin n → Fin q) × (Fin n → Fin q))
    (h0 : 0 < P ω) : 0 < condWeight P σ K (blockValue σ Kᶜ ω) (blockValue σ K ω) :=
  prod_pos fun i _ => matchWeight_pos P σ K hP i ω h0

theorem halfMatchWeight_pos (hP : ∀ ω, 0 ≤ P ω) (ω : (Fin n → Fin q) × (Fin n → Fin q))
    (h0 : 0 < P ω) : 0 < halfMatchWeight P σ K (blockValue σ K ω) :=
  lt_of_lt_of_le (mul_pos (law_pos hP _ h0) (condWeight_pos P σ K hP ω h0))
    (single_le_sum (f := fun t => law P (blockValue σ Kᶜ) t * condWeight P σ K t
      (blockValue σ K ω)) (fun _ _ => mul_nonneg (law_nonneg hP _ _)
        (condWeight_nonneg P σ K _ _)) (mem_univ (blockValue σ Kᶜ ω)))

theorem entropyNats_eq_blockEntropy {β : Type*} [Fintype β] [DecidableEq β]
    (f : (Fin n → Fin q) × (Fin n → Fin q) → β) (I J : Finset (Fin n))
    (h : ∀ ω ω', f ω = f ω' ↔ (∀ i ∈ I, ω.1 i = ω'.1 i) ∧ ∀ j ∈ J, ω.2 (σ j) = ω'.2 (σ j)) :
    entropyNats P f = blockEntropy P σ (I.disjSum J) := by
  unfold blockEntropy setEntropy
  refine entropyNats_congr P fun ω ω' => ?_
  rw [h, restrict_eq_iff, restrict_coupledFamily_iff]

theorem blockValue_eq_iff (L : Finset (Fin n)) (ω ω' : (Fin n → Fin q) × (Fin n → Fin q)) :
    blockValue σ L ω = blockValue σ L ω' ↔
      (∀ i ∈ L, ω.1 i = ω'.1 i) ∧ ∀ j ∈ L, ω.2 (σ j) = ω'.2 (σ j) := by
  rw [funext_iff]
  simp only [blockValue, coordValue, Prod.mk.injEq, Subtype.forall]
  constructor
  · intro h
    exact ⟨fun i hi => (h i hi).1, fun j hj => (h j hj).2⟩
  · intro h i hi
    exact ⟨h.1 i hi, h.2 i hi⟩

theorem sum_neg_log_condWeight_le (hU : IsUniformCoupling q n P) (hq : 1 ≤ q) :
    ∑ ω, P ω * -log (condWeight P σ K (blockValue σ Kᶜ ω) (blockValue σ K ω)) ≤
      ∑ i ∈ K, coordinateTerm P σ Kᶜ i := by
  have hP := isLaw_of_isUniformCoupling hU hq
  set A : Fin n → (Fin n → Fin q) × (Fin n → Fin q) → ℝ := fun i ω =>
    law P (fun ω => (blockValue σ Kᶜ ω, coordValue σ i ω)) (blockValue σ Kᶜ ω, coordValue σ i ω)
  set B : Fin n → (Fin n → Fin q) × (Fin n → Fin q) → ℝ := fun i ω =>
    law P (fun ω => (blockValue σ Kᶜ ω, ω.1 i)) (blockValue σ Kᶜ ω, ω.1 i)
  set C : Fin n → (Fin n → Fin q) × (Fin n → Fin q) → ℝ := fun i ω =>
    law P (fun ω => (blockValue σ Kᶜ ω, ω.2 (σ i))) (blockValue σ Kᶜ ω, ω.2 (σ i))
  have hpt : ∀ ω, P ω * -log (condWeight P σ K (blockValue σ Kᶜ ω) (blockValue σ K ω)) ≤
      ∑ i ∈ K, (2 * (P ω * -log (A i ω)) - P ω * -log (B i ω) - P ω * -log (C i ω)) := by
    intro ω
    rcases (hP.1 ω).eq_or_lt with h0 | h0
    · rw [← h0]
      simp
    · have hprod : condWeight P σ K (blockValue σ Kᶜ ω) (blockValue σ K ω) =
          ∏ i ∈ K, matchWeight P σ K (blockValue σ Kᶜ ω) i (ω.1 i) (ω.2 (σ i)) := by
        unfold condWeight
        rw [← prod_coe_sort K]
        rfl
      rw [hprod, log_prod (fun i _ => (matchWeight_pos P σ K hP.1 i ω h0).ne'), ← sum_neg_distrib,
        mul_sum]
      refine sum_le_sum fun i _ => ?_
      have hA : 0 < A i ω := law_pos hP.1 _ h0
      have hB : 0 < B i ω := law_pos hP.1 _ h0
      have hC : 0 < C i ω := law_pos hP.1 _ h0
      have hl := matchWeight_lower P σ K hP.1 i ω h0
      have hlog : log (A i ω ^ 2 / (B i ω * C i ω)) ≤
          log (matchWeight P σ K (blockValue σ Kᶜ ω) i (ω.1 i) (ω.2 (σ i))) :=
        log_le_log (div_pos (pow_pos hA 2) (mul_pos hB hC)) hl
      rw [log_div (pow_pos hA 2).ne' (mul_pos hB hC).ne', log_mul hB.ne' hC.ne', log_pow] at hlog
      push_cast at hlog
      nlinarith [mul_le_mul_of_nonneg_left hlog h0.le]
  refine le_trans (sum_le_sum fun ω _ => hpt ω) ?_
  rw [sum_comm]
  refine le_of_eq (sum_congr rfl fun i _ => ?_)
  rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum]
  have eA : ∑ ω, P ω * -log (A i ω) =
      blockEntropy P σ ((insert i Kᶜ).disjSum (insert i Kᶜ)) := by
    rw [← entropyNats_eq_sum P (fun ω => (blockValue σ Kᶜ ω, coordValue σ i ω))]
    refine entropyNats_eq_blockEntropy P σ _ _ _ fun ω ω' => ?_
    rw [Prod.mk.injEq, blockValue_eq_iff]
    simp only [coordValue, Prod.mk.injEq, forall_mem_insert]
    tauto
  have eB : ∑ ω, P ω * -log (B i ω) = blockEntropy P σ ((insert i Kᶜ).disjSum Kᶜ) := by
    rw [← entropyNats_eq_sum P (fun ω => (blockValue σ Kᶜ ω, ω.1 i))]
    refine entropyNats_eq_blockEntropy P σ _ _ _ fun ω ω' => ?_
    rw [Prod.mk.injEq, blockValue_eq_iff]
    simp only [forall_mem_insert]
    tauto
  have eC : ∑ ω, P ω * -log (C i ω) = blockEntropy P σ (Kᶜ.disjSum (insert i Kᶜ)) := by
    rw [← entropyNats_eq_sum P (fun ω => (blockValue σ Kᶜ ω, ω.2 (σ i)))]
    refine entropyNats_eq_blockEntropy P σ _ _ _ fun ω ω' => ?_
    rw [Prod.mk.injEq, blockValue_eq_iff]
    simp only [forall_mem_insert]
    tauto
  rw [eA, eB, eC]
  rfl

theorem sum_neg_log_halfMatchWeight_le (hU : IsUniformCoupling q n P) (hq : 1 ≤ q) :
    ∑ ω, P ω * -log (halfMatchWeight P σ K (blockValue σ K ω)) ≤
      blockEntropy P σ (Kᶜ.disjSum Kᶜ) + blockEntropy P σ (K.disjSum K) -
        blockEntropy P σ (univ.disjSum univ) + ∑ i ∈ K, coordinateTerm P σ Kᶜ i := by
  have hP := isLaw_of_isUniformCoupling hU hq
  have hm := mixture_le hP (blockValue σ Kᶜ) (blockValue σ K) (condWeight P σ K)
    (condWeight_nonneg P σ K) (fun ω h0 => condWeight_pos P σ K hP.1 ω h0)
  have e1 : entropyNats P (blockValue σ Kᶜ) = blockEntropy P σ (Kᶜ.disjSum Kᶜ) :=
    entropyNats_eq_blockEntropy P σ _ _ _ fun ω ω' => blockValue_eq_iff σ Kᶜ ω ω'
  have e2 : entropyNats P (blockValue σ K) = blockEntropy P σ (K.disjSum K) :=
    entropyNats_eq_blockEntropy P σ _ _ _ fun ω ω' => blockValue_eq_iff σ K ω ω'
  have e3 : entropyNats P (fun ω => (blockValue σ Kᶜ ω, blockValue σ K ω)) =
      blockEntropy P σ (univ.disjSum univ) := by
    refine entropyNats_eq_blockEntropy P σ _ _ _ fun ω ω' => ?_
    rw [Prod.mk.injEq, blockValue_eq_iff, blockValue_eq_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      refine ⟨fun i _ => ?_, fun j _ => ?_⟩
      · by_cases hi : i ∈ K
        · exact h3 i hi
        · exact h1 i (mem_compl.mpr hi)
      · by_cases hj : j ∈ K
        · exact h4 j hj
        · exact h2 j (mem_compl.mpr hj)
    · rintro ⟨h1, h2⟩
      exact ⟨⟨fun i _ => h1 i (mem_univ i), fun j _ => h2 j (mem_univ j)⟩,
        fun i _ => h1 i (mem_univ i), fun j _ => h2 j (mem_univ j)⟩
  rw [e1, e2, e3] at hm
  have hl := sum_neg_log_condWeight_le P σ K hU hq
  exact le_trans hm (by linarith)

end B0139
