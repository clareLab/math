module

public import B0135.Coinduction.Orbits
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Logic.Equiv.Fintype

@[expose] public section

namespace B0135

open MulAction Finset

section General

variable (Γ V : Type*) [Group Γ] [MulAction Γ V]

def equivariantPerms : Subgroup (Equiv.Perm V) where
  carrier := {σ | ∀ (g : Γ) (v : V), σ (g • v) = g • σ v}
  mul_mem' {σ τ} hσ hτ g v := by
    change σ (τ (g • v)) = g • σ (τ v)
    rw [hτ g v, hσ g (τ v)]
  one_mem' _ _ := rfl
  inv_mem' {σ} hσ g v := by
    apply σ.injective
    change σ (σ⁻¹ (g • v)) = σ (g • σ⁻¹ v)
    rw [hσ g (σ⁻¹ v), ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply,
      ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]

variable {Γ V}

theorem mem_equivariantPerms {σ : Equiv.Perm V} :
    σ ∈ equivariantPerms Γ V ↔ ∀ (g : Γ) (v : V), σ (g • v) = g • σ v :=
  Iff.rfl

theorem equivariantPerms_smul_apply {ι : Type*} (σ : equivariantPerms Γ V) (t : ι → V) (i : ι) :
    (σ • t) i = (σ : Equiv.Perm V) (t i) :=
  rfl

variable (Γ) in
def DistinctOrbits {ι : Type*} (t : ι → V) : Prop :=
  ∀ i i', i ≠ i' → ∀ g : Γ, g • t i ≠ t i'

theorem distinctOrbits_perm_iff {ι : Type*} {σ : Equiv.Perm V} (hσ : σ ∈ equivariantPerms Γ V)
    (t : ι → V) : DistinctOrbits Γ (fun i => σ (t i)) ↔ DistinctOrbits Γ t := by
  constructor
  · intro h i i' hii g hg
    apply h i i' hii g
    rw [← hσ g, hg]
  · intro h i i' hii g hg
    apply h i i' hii g
    apply σ.injective
    rw [hσ g, hg]

theorem sum_smul_mul_card {R T : Type*} [Group R] [Fintype R] [MulAction R T] (D : Finset T)
    (hD : ∀ (σ : R), ∀ t ∈ D, σ • t ∈ D) (htr : ∀ t ∈ D, ∀ t' ∈ D, ∃ σ : R, σ • t = t')
    (g : T → ℝ) {t₀ : T} (ht₀ : t₀ ∈ D) :
    (∑ σ : R, g (σ • t₀)) * D.card = Fintype.card R * ∑ s ∈ D, g s := by
  have hconst : ∀ t ∈ D, ∑ σ : R, g (σ • t) = ∑ σ : R, g (σ • t₀) := by
    intro t ht
    obtain ⟨τ, rfl⟩ := htr t₀ ht₀ t ht
    exact Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun σ => by
      simp only [Equiv.coe_mulRight, mul_smul]
  have h1 : ∑ t ∈ D, ∑ σ : R, g (σ • t) = D.card * ∑ σ : R, g (σ • t₀) := by
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  have h2 : ∑ t ∈ D, ∑ σ : R, g (σ • t) = Fintype.card R * ∑ s ∈ D, g s := by
    rw [Finset.sum_comm]
    have key : ∀ σ : R, ∑ t ∈ D, g (σ • t) = ∑ s ∈ D, g s := fun σ =>
      Finset.sum_nbij' (σ • ·) (σ⁻¹ • ·) (fun t ht => hD σ t ht) (fun t ht => hD σ⁻¹ t ht)
        (fun t _ => inv_smul_smul σ t) (fun t _ => smul_inv_smul σ t) (fun _ _ => rfl)
    rw [Finset.sum_congr rfl fun σ _ => key σ, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
  linear_combination h2 - h1

end General

section Quotient

variable {G : Type*} [Group G] (H : Subgroup G) (N : Subgroup G) [N.Normal]

theorem smul_orbitEquiv (h : H) (p : orbitRel.Quotient H (G ⧸ N) × (H ⧸ N.subgroupOf H)) :
    h • orbitEquiv H N p = orbitEquiv H N (p.1, h • p.2) :=
  (orbitPoint_smul H N p.1 h p.2).symm

theorem exists_smul_orbitEquiv_iff (O O' : orbitRel.Quotient H (G ⧸ N))
    (x x' : H ⧸ N.subgroupOf H) :
    (∃ h : H, h • orbitEquiv H N (O, x) = orbitEquiv H N (O', x')) ↔ O = O' := by
  constructor
  · rintro ⟨h, hh⟩
    rw [smul_orbitEquiv] at hh
    exact congrArg Prod.fst ((orbitEquiv H N).injective hh)
  · rintro rfl
    induction x using QuotientGroup.induction_on with
    | H k =>
    induction x' using QuotientGroup.induction_on with
    | H k' =>
    refine ⟨k' * k⁻¹, ?_⟩
    rw [smul_orbitEquiv, MulAction.Quotient.smul_mk, smul_eq_mul, inv_mul_cancel_right]

theorem quotient_smul_mul (h : H) (y z : H ⧸ N.subgroupOf H) : h • (y * z) = (h • y) * z := by
  induction y using QuotientGroup.induction_on with
  | H a =>
  induction z using QuotientGroup.induction_on with
  | H b =>
  rw [← QuotientGroup.mk_mul, MulAction.Quotient.smul_mk, MulAction.Quotient.smul_mk,
    ← QuotientGroup.mk_mul]
  simp only [smul_eq_mul, mul_assoc]

theorem orbit_injective_of_distinctOrbits {ι : Type*} (t : ι → G ⧸ N)
    (ht : DistinctOrbits H t) : Function.Injective fun i => ((orbitEquiv H N).symm (t i)).1 := by
  intro i i' hii
  by_contra hne
  have hex := (exists_smul_orbitEquiv_iff H N _ _ ((orbitEquiv H N).symm (t i)).2
    ((orbitEquiv H N).symm (t i')).2).2 hii
  obtain ⟨h, hh⟩ := hex
  rw [Prod.mk.eta, Prod.mk.eta, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hh
  exact ht i i' hne h hh

theorem exists_equivariantPerm {ι : Type*} [Finite ι] (t t' : ι → G ⧸ N)
    (ht : DistinctOrbits H t) (ht' : DistinctOrbits H t') [N.FiniteIndex] :
    ∃ σ ∈ equivariantPerms H (G ⧸ N), ∀ i, σ (t i) = t' i := by
  classical
  have := finite_orbits H N
  let : Fintype (orbitRel.Quotient H (G ⧸ N)) := Fintype.ofFinite _
  set O : ι → orbitRel.Quotient H (G ⧸ N) := fun i => ((orbitEquiv H N).symm (t i)).1
    with hO_def
  set O' : ι → orbitRel.Quotient H (G ⧸ N) := fun i => ((orbitEquiv H N).symm (t' i)).1
    with hO'_def
  set x : ι → H ⧸ N.subgroupOf H := fun i => ((orbitEquiv H N).symm (t i)).2 with hx_def
  set x' : ι → H ⧸ N.subgroupOf H := fun i => ((orbitEquiv H N).symm (t' i)).2
    with hx'_def
  have hO : Function.Injective O := orbit_injective_of_distinctOrbits H N t ht
  have hO' : Function.Injective O' := orbit_injective_of_distinctOrbits H N t' ht'
  set π : Equiv.Perm (orbitRel.Quotient H (G ⧸ N)) :=
    Equiv.extendSubtype ((Equiv.ofInjective O hO).symm.trans (Equiv.ofInjective O' hO'))
  have hπ : ∀ i, π (O i) = O' i := by
    intro i
    simp only [π]
    rw [Equiv.extendSubtype_apply_of_mem _ _ ⟨i, rfl⟩]
    simp only [Equiv.trans_apply]
    rw [Equiv.ofInjective_symm_apply hO i, Equiv.ofInjective_apply]
  set cc : orbitRel.Quotient H (G ⧸ N) → H ⧸ N.subgroupOf H := fun a =>
    if ha : ∃ i, O i = a then (x ha.choose)⁻¹ * x' ha.choose else 1
  have hcc : ∀ i, cc (O i) = (x i)⁻¹ * x' i := by
    intro i
    have hex : ∃ i', O i' = O i := ⟨i, rfl⟩
    simp only [cc, dite_eq_left hex]
    rw [hO hex.choose_spec]
  set σ : Equiv.Perm (G ⧸ N) :=
    ((orbitEquiv H N).symm.trans (Equiv.prodShear π fun a => Equiv.mulRight (cc a))).trans
      (orbitEquiv H N)
  have hσ : ∀ v, σ v = orbitEquiv H N (π ((orbitEquiv H N).symm v).1,
      ((orbitEquiv H N).symm v).2 * cc ((orbitEquiv H N).symm v).1) := fun v => rfl
  refine ⟨σ, mem_equivariantPerms.2 fun h v => ?_, ?_⟩
  · obtain ⟨p, rfl⟩ := (orbitEquiv H N).surjective v
    rw [hσ, hσ, smul_orbitEquiv, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
      smul_orbitEquiv, quotient_smul_mul]
  · intro i
    rw [hσ]
    change orbitEquiv H N (π (O i), x i * cc (O i)) = t' i
    rw [hπ, hcc, mul_inv_cancel_left]
    exact (orbitEquiv H N).apply_symm_apply (t' i)

end Quotient

end B0135
