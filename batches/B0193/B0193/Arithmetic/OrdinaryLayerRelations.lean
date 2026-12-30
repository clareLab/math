module

public import B0193.Arithmetic.InertiaSection
public import B0193.Algebra.SubgroupDescent
public import B0193.Algebra.GroupSeparation
public import B0193.Algebra.KernelConjugation
public import B0193.Algebra.ProcyclicLayerRelations
import Mathlib.Topology.Separation.Connected
import Mathlib.Algebra.Group.Torsion

public section

namespace B0193

theorem ordinary_layer_relations : Statements.OrdinaryLayerRelations := by
  intro p hp K Ω ι _ _ _ _ _ _ π hπ sp P o G I hP hI ht g hgi hg Y j y
  let C := Multiplicative (PadicInt p)
  let : T2Space C := inferInstanceAs (T2Space (PadicInt p))
  let H := π.ker
  let S := ordinaryRelations K Ω
  let U := unramifiedKernel K Ω p H
  let N := U.map H.subtype
  have hc : IsClosed (H : Set G) := (isClosed_singleton (x := (1 : C))).preimage hπ
  obtain ⟨h₁, h₂, h₃, μ, cμ, _⟩ := unramified_module p K Ω H hc
  let : CompactSpace Y := h₁
  let : T2Space Y := h₂
  let : TotallyDisconnectedSpace Y := h₃
  let : Module (PadicInt p) Y := μ
  let : ContinuousSMul (PadicInt p) Y := cμ
  obtain ⟨hn, hN, q, cq, sq, hq, ⟨e, ce, _, he⟩, _⟩ :=
    unramified_extension p K Ω C π hπ sp
  have : N.Normal := hn
  have : IsClosed (N : Set G) := hN
  let D := G ⧸ N
  let : TotallySeparatedSpace D := group_separation N hN
  let f := QuotientGroup.mk' N
  have proj (a : G) : q (f a) = π a := DFunLike.congr_fun hq a
  let E : Multiplicative Y →* D := q.ker.subtype.comp e.toMonoidHom
  have hE (x : H) : E (.ofAdd (j x)) = f x.val := he x
  have ie : Function.Injective E := Subtype.val_injective.comp e.injective
  have re : E.range = q.ker := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      exact (e x).property
    · intro a ha
      exact ⟨e.symm ⟨a, ha⟩, congrArg Subtype.val (e.apply_symm_apply ⟨a, ha⟩)⟩
  obtain ⟨ρ, ⟨cρ, hρ⟩, _⟩ := kernel_conjugation p D C Y q cq sq e ce
  let c := ρ (.ofAdd 1)
  have cc : Continuous c := cρ.comp (continuous_const.prodMk continuous_id)
  have act (x : Y) : f (g o) * E (.ofAdd x) = E (.ofAdd (c x)) * f (g o) := by
    have hu := hρ (f (g o)) x
    rw [proj, hg] at hu
    exact (eq_mul_inv_iff_mul_eq.mp hu).symm
  obtain ⟨_, sec⟩ := inertia_section p K Ω C π hπ sp
  have lift (i : ι) : ∃ r : C →* D, Continuous r ∧
      (∀ a : C, q (r a) = a) ∧ (∀ x ∈ I i, r (π x) = f x) ∧
      ∀ a : C, r a ∈ f '' S := by
    let : (P i).IsMaximal := hP i
    obtain ⟨b, ⟨cb, hb, _, _⟩, _⟩ := sec (P i)
    have hm (a : C) : a ∈ (I i).map π := by rw [hI]; exact Subgroup.mem_top _
    let v := (MonoidHom.id C).codRestrict ((I i).map π) hm
    let r := b.comp v
    have h (x : G) (hx : x ∈ I i) : r (π x) = f x := hb ⟨x, hx⟩
    refine ⟨r, cb.comp (continuous_id.subtype_mk _), ?_, h, ?_⟩
    · intro a
      obtain ⟨x, hx, rfl⟩ := hm a
      rw [h x hx, proj]
    · intro a
      obtain ⟨x, hx, rfl⟩ := hm a
      exact ⟨x, Or.inl ((absolute_inertia K Ω (P i)).2.2.2 hx), (h x hx).symm⟩
  choose r cr sr hr hS using lift
  have rg (i : ι) : r i (.ofAdd 1) = f (g i) := by
    simpa only [hg] using hr i (g i) (hgi i)
  have hy (i : ι) : r i (.ofAdd 1) = E (.ofAdd (y i)) * r o (.ofAdd 1) := by
    rw [rg, rg]
    unfold y
    rw [hE]
    change f (g i) = f (g i * (g o)⁻¹) * f (g o)
    rw [map_mul, map_inv, inv_mul_cancel_right]
  have hT (w : D) (hw : w ∈ f '' S) : ∃ t : D, ∃ i a, t * w * t⁻¹ = r i a := by
    obtain ⟨x, hx, rfl⟩ := hw
    by_cases h : π x = 1
    · have hmem : (⟨x, h⟩ : H) ∈ U := Subgroup.mem_iInf.mpr fun i => i.property.2.2.1 hx
      have hfx : f x = 1 := (QuotientGroup.eq_one_iff _).mpr ⟨⟨x, h⟩, hmem, rfl⟩
      exact ⟨1, o, 1, by rw [hfx, map_one, inv_one, one_mul, one_mul]⟩
    · have hf : x ∈ finiteInertia K Ω := hx.resolve_right fun hu =>
        h ((real_splitting K Ω x hu).2 C π)
      obtain ⟨t, i, hi⟩ := ht x hf h
      refine ⟨f t, i, π (t * x * t⁻¹), ?_⟩
      rw [hr i _ hi, map_mul, map_mul, map_inv]
  refine ⟨μ, cμ, c, cc, ?_, ?_⟩
  · intro x
    apply Multiplicative.ofAdd.injective
    apply ie
    rw [← mul_right_cancel_iff (a := f (g o)), ← act, hE, hE]
    change _ = f (g o * x.val * (g o)⁻¹) * f (g o)
    rw [map_mul, map_mul, map_inv, inv_mul_cancel_right]
  · intro k hk L x
    have hl := procyclic_layer_relations p D Y ι q E r o (f '' S) c y cq
      (continuous_subtype_val.comp ce) ie re cr sr cc (by rw [rg]; exact act)
      hy hS hT k hk (j x)
    rw [hE] at hl
    have hle : H ≤ (procyclicLayer q k).comap f := by
      intro a ha
      exact ⟨0, by rw [proj, show π a = 1 from ha, toAdd_one, mul_zero]⟩
    have hf : f.ker ≤ N := le_of_eq (QuotientGroup.ker_mk' N)
    have hd := subgroup_descent p S f QuotientGroup.continuous_mk
      (QuotientGroup.mk'_surjective N) H (procyclicLayer q k) (procyclic_layer_closed q k cq)
      hle hf x.val
    have heq : (procyclicLayer q k).comap f = L := by
      change procyclicLayer (q.comp f) k = procyclicLayer π k
      rw [show q.comp f = π from hq]
    dsimp only at hd
    rw [heq] at hd
    exact hd.trans hl

end B0193
