module

public import B0135.Entropy.Basic
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

namespace B0135

open MulAction

variable {G : Type*} [Group G] (H : Subgroup G) (N : Subgroup G) [hN : N.Normal]

theorem smul_eq_self_iff_mem (h : H) (v : G ⧸ N) : h • v = v ↔ h ∈ N.subgroupOf H := by
  induction v using QuotientGroup.induction_on with
  | H a =>
    rw [Subgroup.smul_def, MulAction.Quotient.smul_mk, smul_eq_mul, QuotientGroup.eq,
      show ((h : G) * a)⁻¹ * a = a⁻¹ * ((h : G)⁻¹ * a) by group, hN.mem_comm_iff,
      mul_inv_cancel_right, inv_mem_iff, Subgroup.mem_subgroupOf]

noncomputable def orbitPoint (o : orbitRel.Quotient H (G ⧸ N)) (x : H ⧸ N.subgroupOf H) :
    G ⧸ N :=
  Quotient.liftOn' x (fun h => h • o.out) fun h h' hh => by
    rw [QuotientGroup.leftRel_apply] at hh
    have key := (smul_eq_self_iff_mem H N (h⁻¹ * h') o.out).2 hh
    rw [mul_smul] at key
    calc h • o.out = h • (h⁻¹ • h' • o.out) := by rw [key]
      _ = h' • o.out := smul_inv_smul h _

theorem orbitPoint_mk (o : orbitRel.Quotient H (G ⧸ N)) (h : H) :
    orbitPoint H N o (h : H ⧸ N.subgroupOf H) = h • o.out :=
  rfl

theorem orbitPoint_smul (o : orbitRel.Quotient H (G ⧸ N)) (h : H) (x : H ⧸ N.subgroupOf H) :
    orbitPoint H N o (h • x) = h • orbitPoint H N o x := by
  induction x using QuotientGroup.induction_on with
  | H k => rw [MulAction.Quotient.smul_mk, orbitPoint_mk, orbitPoint_mk, smul_eq_mul, mul_smul]

theorem orbitPoint_bijective :
    Function.Bijective fun p : orbitRel.Quotient H (G ⧸ N) × (H ⧸ N.subgroupOf H) =>
      orbitPoint H N p.1 p.2 := by
  constructor
  · rintro ⟨o, x⟩ ⟨o', x'⟩ hxx
    induction x using QuotientGroup.induction_on with
    | H h =>
    induction x' using QuotientGroup.induction_on with
    | H h' =>
    simp only [orbitPoint_mk] at hxx
    have ho : o = o' := by
      rw [← Quotient.out_eq o, ← Quotient.out_eq o']
      apply Quotient.sound
      change o.out ∈ orbit H o'.out
      rw [mem_orbit_iff]
      exact ⟨h⁻¹ * h', by rw [mul_smul, ← hxx, inv_smul_smul]⟩
    subst ho
    refine Prod.ext rfl ?_
    show (h : H ⧸ N.subgroupOf H) = h'
    rw [QuotientGroup.eq, ← smul_eq_self_iff_mem H N _ o.out, mul_smul, ← hxx, inv_smul_smul]
  · intro v
    have hv : (Quotient.mk (orbitRel H (G ⧸ N)) v).out ∈ orbit H v :=
      Quotient.mk_out (s := orbitRel H (G ⧸ N)) v
    obtain ⟨g, hg⟩ := mem_orbit_iff.1 hv
    refine ⟨(Quotient.mk (orbitRel H (G ⧸ N)) v, ((g⁻¹ : H) : H ⧸ N.subgroupOf H)), ?_⟩
    show orbitPoint H N _ ((g⁻¹ : H) : H ⧸ N.subgroupOf H) = v
    rw [orbitPoint_mk, ← hg, inv_smul_smul]

noncomputable def orbitEquiv :
    orbitRel.Quotient H (G ⧸ N) × (H ⧸ N.subgroupOf H) ≃ G ⧸ N :=
  Equiv.ofBijective _ (orbitPoint_bijective H N)

theorem orbitEquiv_apply (p : orbitRel.Quotient H (G ⧸ N) × (H ⧸ N.subgroupOf H)) :
    orbitEquiv H N p = orbitPoint H N p.1 p.2 :=
  rfl

theorem nameOn_orbitPoint {A : Type*} (φ : G ⧸ N → A) (o : orbitRel.Quotient H (G ⧸ N))
    (x : H ⧸ N.subgroupOf H) :
    nameOn (Γ := H) φ (orbitPoint H N o x) = nameOn (fun y => φ (orbitPoint H N o y)) x := by
  funext h
  simp only [nameOn, orbitPoint_smul]

theorem card_quotient_eq_mul [N.FiniteIndex] :
    Nat.card (G ⧸ N) =
      Nat.card (orbitRel.Quotient H (G ⧸ N)) * Nat.card (H ⧸ N.subgroupOf H) := by
  rw [← Nat.card_prod]
  exact (Nat.card_congr (orbitEquiv H N)).symm

theorem ncard_setOf_prod {α β : Type*} [Fintype α] [Finite β] (S : α → Set β) :
    {p : α × β | p.2 ∈ S p.1}.ncard = ∑ a, (S a).ncard := by
  rw [← Nat.card_coe_set_eq]
  let e : {p : α × β | p.2 ∈ S p.1} ≃ Σ a, S a :=
    { toFun := fun p => ⟨p.1.1, p.1.2, p.2⟩
      invFun := fun q => ⟨(q.1, q.2.1), q.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_sigma]
  simp only [Nat.card_coe_set_eq]

omit hN in
theorem finite_orbits [N.FiniteIndex] : Finite (orbitRel.Quotient H (G ⧸ N)) :=
  Quotient.finite _

theorem finite_quotient_subgroupOf [N.FiniteIndex] : Finite (H ⧸ N.subgroupOf H) :=
  Finite.of_injective (fun x => orbitEquiv H N (Quotient.mk _ ((1 : G) : G ⧸ N), x))
    (fun _ _ h => congrArg Prod.snd ((orbitEquiv H N).injective h))

end B0135
