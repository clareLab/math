module

public import B0195.Obstruction.Main

@[expose] public section

namespace B0195

open Finset B0135 MeasureTheory Filter MulAction
open scoped Pointwise

theorem quotient_out_smul {H : Type*} [Group H] (N : Subgroup H) (h : H) (x : H ⧸ N) :
    ∃ n ∈ N, (h • x).out = h * x.out * n := by
  refine ⟨(h * x.out)⁻¹ * (h • x).out, ?_, by group⟩
  rw [← QuotientGroup.eq, QuotientGroup.out_eq']
  conv_rhs => rw [← QuotientGroup.out_eq' x]
  rfl

theorem measure_singleton_eq_of_transitive {H L : Type*} [Group H] [MulAction H L] [Fintype L]
    [MeasurableSpace L] [MeasurableSingletonClass L] [IsPretransitive H L] (ν : Measure L)
    [IsProbabilityMeasure ν] (hν : ∀ h : H, ν.map (h • ·) = ν) (ℓ : L) :
    ν {ℓ} = (Fintype.card L : ENNReal)⁻¹ := by
  classical
  have hmeas : ∀ h : H, Measurable (h • · : L → L) := fun _ => Measurable.of_discrete
  have hall : ∀ ℓ ℓ' : L, ν {ℓ} = ν {ℓ'} := by
    intro ℓ ℓ'
    obtain ⟨h, rfl⟩ := exists_smul_eq H ℓ ℓ'
    have := congrArg (fun m : Measure L => m {h • ℓ}) (hν h)
    rw [Measure.map_apply (hmeas _) (measurableSet_singleton _)] at this
    have e : (fun x : L => h • x) ⁻¹' {h • ℓ} = {ℓ} := by
      ext x
      simp
    rw [e] at this
    exact this
  have hsum : ∑ x : L, ν {x} = 1 := by
    rw [sum_measure_singleton, coe_univ, measure_univ]
  have hcard : (Fintype.card L : ENNReal) * ν {ℓ} = 1 := by
    rw [← hsum, Finset.sum_congr rfl fun x _ => (hall ℓ x).symm, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
  exact ENNReal.eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact hcard)

theorem measure_eq_card_div_of_transitive {H L : Type*} [Group H] [MulAction H L] [Fintype L]
    [MeasurableSpace L] [MeasurableSingletonClass L] [IsPretransitive H L] (ν : Measure L)
    [IsProbabilityMeasure ν] (hν : ∀ h : H, ν.map (h • ·) = ν) (Q : Set L) :
    (ν Q).toReal = (Q.ncard : ℝ) / Fintype.card L := by
  classical
  have hQ : Q = ↑(Q.toFinset) := by simp
  rw [hQ, ← sum_measure_singleton, ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
  simp_rw [measure_singleton_eq_of_transitive ν hν, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  rw [Finset.sum_const, nsmul_eq_mul, Set.ncard_coe_finset, div_eq_mul_inv]

section ExactName

variable {G : Type*} [Group G] (H : Subgroup G) (N : Subgroup G) [N.Normal] [N.FiniteIndex]

theorem ncard_eq_sum_orbits [Fintype (orbitRel.Quotient H (G ⧸ N))] (P : G ⧸ N → Prop) :
    ({v | P v}.ncard : ℝ) = ∑ o, ({x | P (orbitPoint H N o x)}.ncard : ℝ) := by
  have := finite_quotient_subgroupOf H N
  have e : {v | P v}.ncard =
      {p : orbitRel.Quotient H (G ⧸ N) × (H ⧸ N.subgroupOf H) |
        p.2 ∈ {x | P (orbitPoint H N p.1 x)}}.ncard := by
    rw [← Set.ncard_image_of_injective _ (orbitEquiv H N).injective]
    congr 1
    ext v
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · intro hv
      refine ⟨(orbitEquiv H N).symm v, ?_, by simp⟩
      show P (orbitEquiv H N ((orbitEquiv H N).symm v))
      rw [Equiv.apply_symm_apply]
      exact hv
    · rintro ⟨p, hp, rfl⟩
      exact hp
  rw [e.trans (ncard_setOf_prod (fun o => {x | P (orbitPoint H N o x)})), Nat.cast_sum]

noncomputable def exactName {L : Type*} [MulAction H L] (a : L) : G ⧸ N → L :=
  fun v => ((orbitEquiv H N).symm v).2.out • a

omit [N.FiniteIndex] in
theorem exactName_orbitPoint {L : Type*} [MulAction H L] (a : L)
    (o : orbitRel.Quotient H (G ⧸ N)) (x : H ⧸ N.subgroupOf H) :
    exactName H N a (orbitPoint H N o x) = x.out • a := by
  have : (orbitEquiv H N).symm (orbitPoint H N o x) = (o, x) :=
    (orbitEquiv H N).symm_apply_eq.2 rfl
  simp only [exactName, this]

omit [N.FiniteIndex] in
theorem exactName_smul {L : Type*} [MulAction H L]
    (hL : ∀ h ∈ N.subgroupOf H, ∀ ℓ : L, h • ℓ = ℓ) (a : L) (h : H) (v : G ⧸ N) :
    exactName H N a (h • v) = h • exactName H N a v := by
  obtain ⟨⟨o, x⟩, rfl⟩ := (orbitEquiv H N).surjective v
  rw [orbitEquiv_apply, ← orbitPoint_smul, exactName_orbitPoint, exactName_orbitPoint]
  obtain ⟨n, hn, hx⟩ := quotient_out_smul _ h x
  rw [hx, mul_smul, mul_smul, hL n hn]

theorem ncard_exactName_mem {L : Type*} [MulAction H L] [Fintype L] [IsPretransitive H L]
    (hL : ∀ h ∈ N.subgroupOf H, ∀ ℓ : L, h • ℓ = ℓ) (a : L) (Q : Set L) :
    ({v | exactName H N a v ∈ Q}.ncard : ℝ) =
      Nat.card (G ⧸ N) * Q.ncard / Fintype.card L := by
  classical
  have := finite_quotient_subgroupOf H N
  have := finite_orbits H N
  cases nonempty_fintype (orbitRel.Quotient H (G ⧸ N))
  cases nonempty_fintype (H ⧸ N.subgroupOf H)
  set f : H ⧸ N.subgroupOf H → L := fun x => x.out • a with hf
  have hfeq : ∀ (h : H) x, f (h • x) = h • f x := by
    intro h x
    obtain ⟨n, hn, hx⟩ := quotient_out_smul _ h x
    simp only [hf, hx, mul_smul, hL n hn]
  have hfib : ∀ ℓ : L, {x | f x = ℓ}.ncard = {x | f x = a}.ncard := by
    intro ℓ
    obtain ⟨h, rfl⟩ := exists_smul_eq H a ℓ
    have : {x | f x = h • a} = h • {x | f x = a} := by
      ext x
      rw [Set.mem_smul_set_iff_inv_smul_mem]
      simp only [Set.mem_ofPred_eq, hfeq, inv_smul_eq_iff]
    rw [this, Set.ncard_smul_set]
  have hQ : ∀ Q : Set L, {x | f x ∈ Q}.ncard = Q.ncard * {x | f x = a}.ncard := by
    intro Q
    have h1 : {x | f x ∈ Q} = (univ.filter fun x => f x ∈ Q : Finset _) := by ext; simp
    rw [h1, Set.ncard_coe_finset, Finset.card_eq_sum_card_fiberwise (t := Q.toFinset)
      (fun x hx => by simpa using hx), Set.ncard_eq_toFinset_card' Q, ← smul_eq_mul,
      ← Finset.sum_const]
    refine Finset.sum_congr rfl fun ℓ hℓ => ?_
    rw [← hfib ℓ, ← Set.ncard_coe_finset]
    congr 1
    ext x
    simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨-, h⟩
      exact h
    · intro h
      exact ⟨h ▸ (Set.mem_toFinset.1 hℓ), h⟩
  have hD : Nat.card (H ⧸ N.subgroupOf H) = Fintype.card L * {x | f x = a}.ncard := by
    have := hQ Set.univ
    simp only [Set.mem_univ, Set.ofPred_true, Set.ncard_univ] at this
    rw [this, Nat.card_eq_fintype_card]
  have hL0 : (0 : ℝ) < Fintype.card L := by
    have : Nonempty L := ⟨a⟩
    exact_mod_cast Fintype.card_pos
  rw [ncard_eq_sum_orbits H N]
  simp_rw [exactName_orbitPoint]
  rw [card_quotient_eq_mul H N, hD]
  have hQ' : ({x : H ⧸ N.subgroupOf H | x.out • a ∈ Q}.ncard : ℝ) =
      Q.ncard * {x | f x = a}.ncard := by exact_mod_cast hQ Q
  simp only [hQ', Finset.sum_const, card_univ, nsmul_eq_mul, Nat.cast_mul,
    Nat.card_eq_fintype_card]
  field_simp

end ExactName

section Nonneg

variable {G : Type*} [Group G] {H : Subgroup G}

theorem exactName_code_term {N : Subgroup G} [N.Normal] [N.FiniteIndex] {L : Type*}
    [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L] [MulAction H L]
    [IsPretransitive H L] (hL : ∀ h ∈ N.subgroupOf H, ∀ ℓ : L, h • ℓ = ℓ) (ν : Measure L)
    [IsProbabilityMeasure ν] (hν : ∀ h : H, ν.map (h • ·) = ν) (α : FinitePartition L) (a : L)
    (W : Finset H) (c : W → α.ι) :
    |({v : G ⧸ N | partCode α.cell W (exactName H N a v) = c}.ncard : ℝ) / Nat.card (G ⧸ N) -
      (ν (partCode α.cell W ⁻¹' {c})).toReal| = 0 := by
  have hN : (0 : ℝ) < Nat.card (G ⧸ N) := by exact_mod_cast Nat.card_pos
  have hL0 : (0 : ℝ) < Fintype.card L := by
    have : Nonempty L := ⟨a⟩
    exact_mod_cast Fintype.card_pos
  have e := ncard_exactName_mem H N hL a (partCode α.cell W ⁻¹' {c})
  have e2 := measure_eq_card_div_of_transitive ν hν (partCode α.cell W ⁻¹' {c})
  rw [abs_eq_zero, sub_eq_zero, e2]
  rw [show {v : G ⧸ N | partCode α.cell W (exactName H N a v) = c} =
    {v | exactName H N a v ∈ partCode α.cell W ⁻¹' {c}} from rfl, e]
  field_simp

theorem partitionHom_nonempty {N : Subgroup G} [N.Normal] [N.FiniteIndex] {L : Type*}
    [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L] [MulAction H L]
    [IsPretransitive H L] (hL : ∀ h ∈ N.subgroupOf H, ∀ ℓ : L, h • ℓ = ℓ) (ν : Measure L)
    [IsProbabilityMeasure ν] (hν : ∀ h : H, ν.map (h • ·) = ν) (α : FinitePartition L)
    (F : Finset H) {δ : ℝ} (hδ : 0 < δ) :
    (partitionHom ν α F δ (G ⧸ N)).Nonempty := by
  obtain ⟨a⟩ := MeasureTheory.nonempty_of_isProbabilityMeasure ν
  have hN : (0 : ℝ) < Nat.card (G ⧸ N) := by exact_mod_cast Nat.card_pos
  refine ⟨fun v => ⟨partCode α.cell _ (exactName H N a v), _, rfl⟩, ?_, ?_⟩
  · intro s hs
    refine lt_of_eq_of_lt (Finset.sum_eq_zero fun b _ => ?_) (by positivity)
    rw [Nat.cast_eq_zero, Set.ncard_eq_zero]
    refine Set.eq_empty_of_forall_notMem fun w hw => hw ?_
    show (α.cell ((1 : H)⁻¹ • exactName H N a (s⁻¹ • w)) = b) =
      (α.cell (s⁻¹ • exactName H N a w) = b)
    rw [inv_one, one_smul, exactName_smul H N hL]
  · refine lt_of_eq_of_lt (finsum_eq_zero_of_forall_eq_zero fun c => ?_) hδ
    simp only [Subtype.ext_iff]
    exact exactName_code_term hL ν hν α a _ c.1

theorem partitionEntropy_nonneg_of_transitive {c : ℕ → Subgroup G} (hc : IsResidualChain c)
    {L : Type*} [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L] [MulAction H L]
    [IsPretransitive H L] (ν : Measure L) [IsProbabilityMeasure ν]
    (hν : ∀ h : H, ν.map (h • ·) = ν) {k : ℕ}
    (hk : ∀ h ∈ (c k).subgroupOf H, ∀ ℓ : L, h • ℓ = ℓ) :
    0 ≤ partitionEntropy (Γ := H) (fun j => G ⧸ c j) ν := by
  let ξ : FinitePartition L := ⟨Unit, fun _ => (), fun _ => MeasurableSet.of_discrete⟩
  refine le_trans ?_ (le_iSup _ ξ)
  refine le_iInf fun α => le_iInf fun f => le_iInf fun _ => ?_
  refine le_iInf fun F => le_iInf fun δ => le_iInf fun hδ => ?_
  refine le_limsup_of_frequently_le (Eventually.frequently ?_) (by isBoundedDefault)
  filter_upwards [eventually_ge_atTop k] with j hj
  have := hc.1 j
  have := hc.2.1 j
  have hLj : ∀ h ∈ (c j).subgroupOf H, ∀ ℓ : L, h • ℓ = ℓ := fun h hh =>
    hk h (Subgroup.mem_subgroupOf.2 (hc.2.2.1 hj (Subgroup.mem_subgroupOf.1 hh)))
  obtain ⟨θ, hθ⟩ := partitionHom_nonempty hLj ν hν α F hδ
  refine EReal.div_nonneg ?_ (natCast_nonneg_ereal _)
  unfold logCard
  split_ifs with h0
  · rw [Set.ncard_eq_zero] at h0
    exact absurd h0 (Set.Nonempty.ne_empty ⟨_, θ, hθ, rfl⟩)
  · rw [EReal.coe_nonneg]
    exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 h0)

end Nonneg

end B0195
