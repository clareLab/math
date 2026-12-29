module

public import B0182.HostKra.Isomorphism
public import Mathlib.GroupTheory.QuotientGroup.Basic

@[expose] public section

namespace B0182

open MeasureTheory Filter

variable {Γ X : Type*} [AddCommGroup Γ] [AddAction Γ X] (K : AddSubgroup Γ)

def fixedBySubgroup (K : AddSubgroup Γ) : Set X := {x | ∀ δ ∈ K, δ +ᵥ x = x}

theorem mem_fixedBySubgroup_vadd {x : X} (hx : x ∈ fixedBySubgroup K) (γ : Γ) :
    γ +ᵥ x ∈ fixedBySubgroup K := by
  intro δ hδ
  rw [vadd_vadd, add_comm, ← vadd_vadd, hx δ hδ]

noncomputable def quotientVAdd (g : Γ ⧸ K) (x : X) : X :=
  open Classical in
  if x ∈ fixedBySubgroup K then g.out +ᵥ x else x

theorem quotientVAdd_mk (γ : Γ) {x : X} (hx : x ∈ fixedBySubgroup K) :
    quotientVAdd K (QuotientAddGroup.mk' K γ) x = γ +ᵥ x := by
  rw [quotientVAdd, ite_eq_left hx]
  let a := (QuotientAddGroup.mk' K γ).out
  have he : QuotientAddGroup.mk' K a = QuotientAddGroup.mk' K γ :=
    QuotientAddGroup.out_eq' _
  have h : a - γ ∈ K := by
    have := congrArg (fun b => b - QuotientAddGroup.mk' K γ) he
    change QuotientAddGroup.mk' K a - QuotientAddGroup.mk' K γ = _ - _ at this
    rw [← map_sub, sub_self] at this
    exact (QuotientAddGroup.eq_zero_iff _).mp this
  calc a +ᵥ x = (γ + (a - γ)) +ᵥ x := by rw [add_sub_cancel]
    _ = γ +ᵥ x := by rw [add_vadd, hx _ h]

@[instance_reducible]
noncomputable def quotientAddAction : AddAction (Γ ⧸ K) X where
  vadd g x := quotientVAdd K g x
  zero_vadd x := by
    change quotientVAdd K 0 x = x
    by_cases h : x ∈ fixedBySubgroup K
    · rw [← map_zero (QuotientAddGroup.mk' K), quotientVAdd_mk K 0 h, zero_vadd]
    · simp [quotientVAdd, h]
  add_vadd a b x := by
    change quotientVAdd K (a + b) x = quotientVAdd K a (quotientVAdd K b x)
    by_cases h : x ∈ fixedBySubgroup K
    · obtain ⟨γ, rfl⟩ := QuotientAddGroup.mk'_surjective K a
      obtain ⟨δ, rfl⟩ := QuotientAddGroup.mk'_surjective K b
      rw [← map_add, quotientVAdd_mk K _ h, quotientVAdd_mk K δ h,
        quotientVAdd_mk K _ (mem_fixedBySubgroup_vadd K h δ), add_vadd]
    · simp [quotientVAdd, h]

variable [MeasurableSpace X] {μ : Measure X} [Countable Γ]
  (hK : ∀ δ ∈ K, ∀ᵐ x ∂μ, δ +ᵥ x = x)

include hK in
theorem ae_mem_fixedBySubgroup : ∀ᵐ x ∂μ, x ∈ fixedBySubgroup K := by
  have h : ∀ᵐ x ∂μ, ∀ δ : K, (δ.val : Γ) +ᵥ x = x :=
    ae_all_iff.2 fun δ => hK δ δ.property
  exact h.mono fun _ hx δ hδ => hx ⟨δ, hδ⟩

include hK in
theorem ae_quotientVAdd_mk (γ : Γ) :
    quotientVAdd K (QuotientAddGroup.mk' K γ) =ᵐ[μ] (γ +ᵥ ·) :=
  (ae_mem_fixedBySubgroup K hK).mono fun _ hx => quotientVAdd_mk K γ hx

include hK in
theorem isSystem_quotientAddAction (hs : Statements.IsSystem Γ μ) :
    @Statements.IsSystem X _ (Γ ⧸ K) _ (quotientAddAction K) μ := by
  let : AddAction (Γ ⧸ K) X := quotientAddAction K
  have := hs.standardBorelSpace
  have := hs.measurableConstVAdd
  have hm : MeasurableSet (fixedBySubgroup K : Set X) := by
    have he : (fixedBySubgroup K : Set X) = ⋂ δ : K, {x | δ.val +ᵥ x = x} := by
      ext x
      simp only [fixedBySubgroup, Set.mem_ofPred, Set.mem_iInter, Subtype.forall]
    rw [he]
    exact MeasurableSet.iInter fun δ => measurableSet_eq_fun
      (measurable_const_vadd δ.val) measurable_id
  have hq : MeasurableConstVAdd (Γ ⧸ K) X :=
    ⟨fun g => Measurable.ite hm (measurable_const_vadd g.out) measurable_id⟩
  refine ⟨hs.standardBorelSpace, hs.isProbabilityMeasure, hq, ⟨fun g s hs' => ?_⟩⟩
  obtain ⟨γ, rfl⟩ := QuotientAddGroup.mk'_surjective K g
  exact (measure_congr ((ae_quotientVAdd_mk K hK γ).preimage s)).trans
    (hs.vaddInvariantMeasure.measure_preimage_vadd γ hs')

include hK in
theorem isErgodicAction_quotientAddAction (he : Statements.IsErgodicAction Γ μ) :
    @Statements.IsErgodicAction X _ (Γ ⧸ K) _ (quotientAddAction K) μ := by
  intro s hs hi
  exact he s hs fun γ =>
    ((ae_quotientVAdd_mk K hK γ).preimage s).symm.trans (hi (QuotientAddGroup.mk' K γ))

include hK in
theorem isAbramov_of_quotientAddAction {k : ℕ}
    (h : @Statements.IsAbramov X _ (Γ ⧸ K) _ (quotientAddAction K) μ k) :
    Statements.IsAbramov Γ μ k := by
  intro f hf ε hε
  obtain ⟨n, a, P, hP, ha⟩ := h f hf ε hε
  refine ⟨n, a, P, fun i => ⟨(hP i).1, fun γ => ?_⟩, ha⟩
  filter_upwards [(hP i).2 (fun j => QuotientAddGroup.mk' K (γ j)),
    ae_mem_fixedBySubgroup K hK] with x hx hfix
  refine Eq.trans (Finset.sum_congr rfl fun S _ => ?_) hx
  rw [← map_sum]
  exact congrArg (fun y => ((-1 : ℤ) ^ (k + 1 - S.card)) • P i y)
    (quotientVAdd_mk K _ hfix).symm

end B0182
