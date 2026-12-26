module

public import B0139.Commutant.Descent
public import B0139.Commutant.Pivot
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

namespace B0139

open Module Finset Matrix

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {h N w : ℕ}

def IsAdmissible (N w : ℕ) (Ns : Finset ℕ) (T : Finset (Fin N)) : Prop :=
  T.card = w ∧ ∀ n ∈ Ns, w * n ≤ N * lowerCount T n

def flagFrames (U : Fin h → V ≃ₗᵢ[ℂ] V) (N : ℕ) (Ns : Finset ℕ) : Set (Fin N → V) :=
  {Φ | Orthonormal ℂ Φ ∧ ∀ n ∈ Ns, ∀ i k : Fin N, i.val < n → n ≤ k.val → ∀ j,
    inner ℂ (Φ k) (U j (Φ i)) = 0 ∧ inner ℂ (Φ i) (U j (Φ k)) = 0}

open scoped Classical in
noncomputable def admissibleMinorSum (Ns : Finset ℕ) (c : Fin w → V) (Φ : Fin N → V) : ℝ :=
  ∑ T, if IsAdmissible N w Ns T then minorWeight (coordinateMatrix Φ c) T else 0

noncomputable def frameBasis {Φ : Fin N → V} (hΦ : Orthonormal ℂ Φ) (hN : finrank ℂ V = N) :
    OrthonormalBasis (Fin N) ℂ V :=
  OrthonormalBasis.mk hΦ (by
    have hspan : Submodule.span ℂ (Set.range Φ) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_span_eq_card hΦ.linearIndependent, Fintype.card_fin, hN]
    rw [hspan])

theorem frameBasis_apply {Φ : Fin N → V} (hΦ : Orthonormal ℂ Φ) (hN : finrank ℂ V = N)
    (i : Fin N) : frameBasis hΦ hN i = Φ i := by
  simp [frameBasis]

def lowerAnnihilator (Φ : Fin N → V) (n : ℕ) : Submodule ℂ V where
  carrier := {v | ∀ k : Fin N, k.val < n → inner ℂ (Φ k) v = 0}
  add_mem' {u v} hu hv k hk := by
    simp only [Set.mem_ofPred_eq] at hu hv ⊢
    rw [inner_add_right, hu k hk, hv k hk, add_zero]
  zero_mem' k _ := inner_zero_right _
  smul_mem' c v hv k hk := by
    simp only [Set.mem_ofPred_eq] at hv ⊢
    rw [inner_smul_right, hv k hk, mul_zero]

omit [FiniteDimensional ℂ V] in
theorem mem_lowerAnnihilator {Φ : Fin N → V} {n : ℕ} {v : V} :
    v ∈ lowerAnnihilator Φ n ↔ ∀ k : Fin N, k.val < n → inner ℂ (Φ k) v = 0 := Iff.rfl

theorem card_lt_subtype {N n : ℕ} (hn : n ≤ N) :
    Fintype.card {k : Fin N // k.val < n} = n := by
  rw [Fintype.card_congr (show {k : Fin N // k.val < n} ≃ Fin n from
    { toFun := fun k => ⟨k.1.val, k.2⟩
      invFun := fun a => ⟨⟨a.val, lt_of_lt_of_le a.2 hn⟩, a.2⟩
      left_inv := fun k => rfl
      right_inv := fun a => rfl }), Fintype.card_fin]

theorem finrank_lowerAnnihilator_le {Φ : Fin N → V} (hΦ : Orthonormal ℂ Φ)
    (hN : finrank ℂ V = N) {n : ℕ} (hn : n ≤ N) :
    finrank ℂ ↥(lowerAnnihilator Φ n) + n ≤ N := by
  set L := Submodule.span ℂ (Set.range fun k : {k : Fin N // k.val < n} => Φ k)
  have hli : LinearIndependent ℂ (fun k : {k : Fin N // k.val < n} => Φ k) :=
    hΦ.linearIndependent.comp _ Subtype.val_injective
  have hL : finrank ℂ L = n := by
    rw [finrank_span_eq_card hli, card_lt_subtype hn]
  have hinf : lowerAnnihilator Φ n ⊓ L = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    obtain ⟨hv1, hv2⟩ := Submodule.mem_inf.1 hv
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hv2
    rw [Submodule.mem_bot]
    have h0 : inner ℂ (∑ k, a k • Φ k) (∑ k, a k • Φ k) = (0 : ℂ) := by
      rw [sum_inner]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [inner_smul_left, hv1 k.1 k.2, mul_zero]
    exact inner_self_eq_zero.1 h0
  have h := Submodule.finrank_sup_add_finrank_inf_eq (lowerAnnihilator Φ n) L
  rw [hinf, finrank_bot, add_zero, hL] at h
  have hle := Submodule.finrank_le (lowerAnnihilator Φ n ⊔ L)
  rw [hN] at hle
  omega

theorem lowerAnnihilator_invariant (U : Fin h → V ≃ₗᵢ[ℂ] V) {Ns : Finset ℕ} {Φ : Fin N → V}
    (hΦ : Φ ∈ flagFrames U N Ns) (hN : finrank ℂ V = N) {n : ℕ} (hn : n ∈ Ns) :
    IsInvariantUnder U (lowerAnnihilator Φ n) := by
  intro j v hv k hk
  set b := frameBasis hΦ.1 hN
  have hexp : v = ∑ i, inner ℂ (Φ i) v • Φ i := by
    conv_lhs => rw [← b.sum_repr' v]
    simp [b, frameBasis_apply]
  rw [hexp, map_sum, inner_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_smul, inner_smul_right]
  by_cases hi : i.val < n
  · rw [hv i hi, zero_mul]
  · rw [((hΦ.2 n hn k i hk (by omega) j).2), mul_zero]

omit [FiniteDimensional ℂ V] in
theorem coordinateMatrix_mulVec {Φ : Fin N → V} {c : Fin w → V} (x : Fin w → ℂ) (k : Fin N) :
    (coordinateMatrix Φ c *ᵥ x) k = inner ℂ (Φ k) (∑ a, x a • c a) := by
  simp only [Matrix.mulVec, dotProduct, coordinateMatrix, Matrix.of_apply, inner_sum,
    inner_smul_right]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

theorem rank_coordinateMatrix {Φ : Fin N → V} (hΦ : Orthonormal ℂ Φ) (hN : finrank ℂ V = N)
    {c : Fin w → V} (hc : Orthonormal ℂ c) : (coordinateMatrix Φ c).rank = w := by
  have hinj : Function.Injective (coordinateMatrix Φ c).mulVecLin := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx
    have hv : ∑ a, x a • c a = 0 := by
      refine eq_of_inner_basis (frameBasis hΦ hN) fun k => ?_
      rw [frameBasis_apply, ← coordinateMatrix_mulVec, hx, inner_zero_right]
      rfl
    rw [Submodule.mem_bot]
    funext a
    exact Fintype.linearIndependent_iff.1 hc.linearIndependent x hv a
  rw [Matrix.rank, LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]

theorem admissibleMinorSum_pos (U : Fin h → V ≃ₗᵢ[ℂ] V) (hN : finrank ℂ V = N)
    {W : Submodule ℂ V} {c : Fin w → V} (hc : Orthonormal ℂ c) (hcW : ∀ a, c a ∈ W)
    (hss : ∀ Y, IsInvariantUnder U Y → N * finrank ℂ ↥(W ⊓ Y) ≤ w * finrank ℂ Y)
    {Ns : Finset ℕ} (hNs : ∀ n ∈ Ns, n ≤ N) {Φ : Fin N → V} (hΦ : Φ ∈ flagFrames U N Ns) :
    0 < admissibleMinorSum Ns c Φ := by
  classical
  set M := coordinateMatrix Φ c
  have hcard : (pivotRows M).card = w := by
    rw [pivotRows_card, rank_coordinateMatrix hΦ.1 hN hc]
  have hpos : 0 < minorWeight M (pivotRows M) := by
    unfold minorWeight
    rw [dite_eq_left hcard]
    have := det_pivot_ne_zero M hcard
    positivity
  have hadm : IsAdmissible N w Ns (pivotRows M) := by
    refine ⟨hcard, fun n hn => ?_⟩
    have hnN := hNs n hn
    rw [← (rowSpan_pivot M n).2]
    set Mn := M.submatrix (fun k : {k : Fin N // k.val < n} => k.val) id
    have hrank : Mn.rank = finrank ℂ ↥(rowSpan M n) := by
      rw [Matrix.rank_eq_finrank_span_row, rowSpan]
      have e : Set.range Mn.row = (fun k => M k) '' {k : Fin N | k.val < n} := by
        ext v
        constructor
        · rintro ⟨k, rfl⟩
          exact ⟨k.1, k.2, rfl⟩
        · rintro ⟨k, hk, rfl⟩
          exact ⟨⟨k, hk⟩, rfl⟩
      rw [e]
    have hrn := LinearMap.finrank_range_add_finrank_ker Mn.mulVecLin
    rw [Module.finrank_fin_fun, ← Matrix.rank] at hrn
    set f := Fintype.linearCombination ℂ c
    have hf : Function.Injective f := by
      intro x y hxy
      have := Fintype.linearIndependent_iff.1 hc.linearIndependent (x - y)
      funext a
      have h0 : ∑ a, (x - y) a • c a = 0 := by
        simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
        rw [← Fintype.linearCombination_apply, ← Fintype.linearCombination_apply]
        exact sub_eq_zero.2 hxy
      exact sub_eq_zero.1 (this h0 a)
    have hmap : (LinearMap.ker Mn.mulVecLin).map f ≤ W ⊓ lowerAnnihilator Φ n := by
      rintro _ ⟨x, hx, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx
      refine Submodule.mem_inf.2 ⟨?_, fun k hk => ?_⟩
      · rw [Fintype.linearCombination_apply]
        exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (hcW a)
      · have := congrFun hx ⟨k, hk⟩
        rw [Fintype.linearCombination_apply, ← coordinateMatrix_mulVec]
        exact this
    have hker : finrank ℂ ↥(LinearMap.ker Mn.mulVecLin) ≤
        finrank ℂ ↥(W ⊓ lowerAnnihilator Φ n) := by
      rw [LinearEquiv.finrank_eq
        (Submodule.equivMapOfInjective f hf (LinearMap.ker Mn.mulVecLin))]
      exact Submodule.finrank_mono hmap
    have hY := hss _ (lowerAnnihilator_invariant U hΦ hN hn)
    have hfr := finrank_lowerAnnihilator_le hΦ.1 hN hnN
    rw [← hrank]
    have h1 : N * finrank ℂ ↥(LinearMap.ker Mn.mulVecLin) ≤ w * (N - n) := by
      calc N * finrank ℂ ↥(LinearMap.ker Mn.mulVecLin)
          ≤ N * finrank ℂ ↥(W ⊓ lowerAnnihilator Φ n) := Nat.mul_le_mul_left _ hker
        _ ≤ w * finrank ℂ ↥(lowerAnnihilator Φ n) := hY
        _ ≤ w * (N - n) := Nat.mul_le_mul_left _ (by omega)
    have h2 : N * Mn.rank + N * finrank ℂ ↥(LinearMap.ker Mn.mulVecLin) = N * w := by
      rw [← Nat.mul_add, hrn]
    have h3 : w * (N - n) + w * n = N * w := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hnN, Nat.mul_comm]
    omega
  have hle : minorWeight M (pivotRows M) ≤ admissibleMinorSum Ns c Φ := by
    have := Finset.single_le_sum (f := fun T => if IsAdmissible N w Ns T then
      minorWeight (coordinateMatrix Φ c) T else 0)
      (fun T _ => by
        split_ifs
        · exact minorWeight_nonneg _ _
        · exact le_refl 0) (Finset.mem_univ (pivotRows M))
    simp only [ite_eq_left hadm] at this
    refine this.trans_eq ?_
    unfold admissibleMinorSum
    exact Finset.sum_congr rfl fun T _ => by split_ifs <;> rfl
  linarith

theorem isCompact_flagFrames (U : Fin h → V ≃ₗᵢ[ℂ] V) (N : ℕ) (Ns : Finset ℕ) :
    IsCompact (flagFrames U N Ns) := by
  apply Metric.isCompact_of_isClosed_isBounded
  · have h1 : IsClosed {Φ : Fin N → V | Orthonormal ℂ Φ} := by
      have e : {Φ : Fin N → V | Orthonormal ℂ Φ} = ⋂ i, ⋂ k,
          {Φ : Fin N → V | inner ℂ (Φ i) (Φ k) = if i = k then (1 : ℂ) else 0} := by
        ext Φ
        simp only [Set.mem_ofPred_eq, Set.mem_iInter, orthonormal_iff_ite]
      rw [e]
      exact isClosed_iInter fun i => isClosed_iInter fun k =>
        isClosed_eq ((continuous_apply i).inner (continuous_apply k)) continuous_const
    have h2 : IsClosed {Φ : Fin N → V | ∀ n ∈ Ns, ∀ i k : Fin N, i.val < n → n ≤ k.val → ∀ j,
        inner ℂ (Φ k) (U j (Φ i)) = 0 ∧ inner ℂ (Φ i) (U j (Φ k)) = 0} := by
      simp only [Set.ofPred_forall]
      refine isClosed_iInter fun n => isClosed_iInter fun _ => isClosed_iInter fun i =>
        isClosed_iInter fun k => isClosed_iInter fun _ => isClosed_iInter fun _ =>
          isClosed_iInter fun j => ?_
      have c1 : Continuous fun Φ : Fin N → V => inner ℂ (Φ k) (U j (Φ i)) :=
        (continuous_apply k).inner ((U j).continuous.comp (continuous_apply i))
      have c2 : Continuous fun Φ : Fin N → V => inner ℂ (Φ i) (U j (Φ k)) :=
        (continuous_apply i).inner ((U j).continuous.comp (continuous_apply k))
      exact (isClosed_eq c1 continuous_const).inter (isClosed_eq c2 continuous_const)
    exact h1.inter h2
  · refine (Metric.isBounded_closedBall (x := (0 : Fin N → V)) (r := 1)).subset fun Φ hΦ => ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => (hΦ.1.1 i).le

omit [FiniteDimensional ℂ V] in
theorem continuous_admissibleMinorSum (Ns : Finset ℕ) (c : Fin w → V) :
    Continuous fun Φ : Fin N → V => admissibleMinorSum Ns c Φ := by
  classical
  unfold admissibleMinorSum
  refine continuous_finsetSum _ fun T _ => ?_
  split_ifs
  · unfold minorWeight
    split_ifs with hT
    · have hm : Continuous fun Φ : Fin N → V =>
          (coordinateMatrix Φ c).submatrix (T.orderEmbOfFin hT) id :=
        continuous_pi fun k => continuous_pi fun a =>
          (continuous_apply (T.orderEmbOfFin hT k)).inner continuous_const
      exact (continuous_norm.comp hm.matrix_det).pow 2
    · exact continuous_const
  · exact continuous_const

theorem exists_admissibleMinorSum_lower_bound (U : Fin h → V ≃ₗᵢ[ℂ] V) (hN : finrank ℂ V = N)
    {W : Submodule ℂ V} {c : Fin w → V} (hc : Orthonormal ℂ c) (hcW : ∀ a, c a ∈ W)
    (hss : ∀ Y, IsInvariantUnder U Y → N * finrank ℂ ↥(W ⊓ Y) ≤ w * finrank ℂ Y) :
    ∃ m : ℝ, 0 < m ∧ ∀ Ns ∈ (range (N + 1)).powerset, ∀ Φ ∈ flagFrames U N Ns,
      m ≤ admissibleMinorSum Ns c Φ := by
  have key : ∀ Ns ∈ (range (N + 1)).powerset, ∃ m : ℝ, 0 < m ∧ ∀ Φ ∈ flagFrames U N Ns,
      m ≤ admissibleMinorSum Ns c Φ := by
    intro Ns hNs
    have hNs' : ∀ n ∈ Ns, n ≤ N := fun n hn => by
      have := Finset.mem_powerset.1 hNs hn
      rw [Finset.mem_range] at this
      omega
    by_cases hne : (flagFrames U N Ns).Nonempty
    · obtain ⟨Φ0, hΦ0, hmin⟩ := (isCompact_flagFrames U N Ns).exists_isMinOn hne
        (continuous_admissibleMinorSum Ns c).continuousOn
      exact ⟨_, admissibleMinorSum_pos U hN hc hcW hss hNs' hΦ0, fun Φ hΦ => hmin hΦ⟩
    · exact ⟨1, one_pos, fun Φ hΦ => absurd ⟨Φ, hΦ⟩ hne⟩
  choose! mf hmf using key
  have hP : ((range (N + 1)).powerset).Nonempty := ⟨∅, Finset.empty_mem_powerset _⟩
  refine ⟨(range (N + 1)).powerset.inf' hP mf,
    (Finset.lt_inf'_iff hP).2 fun Ns hNs => (hmf Ns hNs).1, fun Ns hNs Φ hΦ => ?_⟩
  exact (Finset.inf'_le mf hNs).trans ((hmf Ns hNs).2 Φ hΦ)

end B0139
