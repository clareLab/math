module

public import B0192.Tree.StabilizerPresentation
public import B0192.Tree.PushoutSection
public import B0192.GraphRing.ConjugateSubgroups

public section

namespace B0192.TreeAction

open MulAction

universe u

variable {P G : Type u} {I : Type*} [Group P] [Group G] (T : TreeAction P) (q : P →* G)

theorem closure_fixedPoints_of_normalClosure (w : I → P) (v : I → T.V)
    (hn : q.ker = Subgroup.normalClosure (Set.range w))
    (hw : ∀ i, w i • v i = v i) :
    Subgroup.closure {g : q.ker | ∃ x : T.V, g.val • x = x} = ⊤ := by
  let U := Subgroup.closure {g : q.ker | ∃ x : T.V, g.val • x = x}
  have h : q.ker ≤ U.map q.ker.subtype := by
    conv => lhs; rw [hn, Subgroup.normalClosure]
    rw [Subgroup.closure_le]
    intro x hx
    obtain ⟨_, ⟨i, rfl⟩, hc⟩ := Group.mem_conjugatesOfSet_iff.mp hx
    obtain ⟨a, rfl⟩ := isConj_iff.mp hc
    have hm : w i ∈ q.ker := by
      rw [hn]
      exact Subgroup.subset_normalClosure ⟨i, rfl⟩
    refine ⟨⟨_, Subgroup.Normal.conj_mem _ hm a⟩, Subgroup.subset_closure ?_, rfl⟩
    exact ⟨a • v i, by
      change (a * w i * a⁻¹) • (a • v i) = _
      rw [mul_smul, inv_smul_smul, mul_smul, hw]⟩
  refine eq_top_iff.mpr fun g _ => ?_
  obtain ⟨k, hk, he⟩ := h g.2
  exact (show k = g from Subtype.ext he) ▸ hk

theorem exists_kernel_transversal (hq : Function.Surjective q)
    (R : Set T.V) (hc : ∀ x : T.V, ∃ k : q.ker, ∃ r ∈ R, x = k.val • r)
    (v : T.V) :
    let D := (stabilizer P v).map q
    ∃ (u : G → D) (c : G → P), (∀ g (d : D), u (g * d.val) = u g * d) ∧
      (∀ g (d : D), c (g * d.val) = c g) ∧ (∀ g, q (c g) = g * (u g).val⁻¹) ∧
      (∀ g, c g • v ∈ R) ∧ ∀ g h, c g • v = c h • v → c g = c h := by
  intro D
  obtain ⟨u, hu⟩ := exists_equivariant_coordinate D.subtype D.subtype_injective
  have hex (g : G) : ∃ t : P, q t = g ∧ t • v ∈ R := by
    obtain ⟨a, rfl⟩ := hq g
    obtain ⟨k, r, hr, he⟩ := hc (a • v)
    refine ⟨k.val⁻¹ * a, ?_, ?_⟩
    · rw [map_mul, map_inv, MonoidHom.mem_ker.mp k.2, inv_one, one_mul]
    rwa [mul_smul, he, inv_smul_smul]
  choose t ht hr using hex
  let c (g : G) := t (g * (u g).val⁻¹)
  have he (g : G) : q (c g) = g * (u g).val⁻¹ := ht _
  have hc' (g : G) (d : D) : c (g * d.val) = c g := by
    have hu' : u (g * d.val) = u g * d := hu _ _
    unfold c
    rw [hu', Subgroup.coe_mul, mul_inv_rev, ← mul_assoc, mul_inv_cancel_right]
  refine ⟨u, c, hu, hc', he, fun g => hr _, fun g h hh => ?_⟩
  have hm : (c g)⁻¹ * c h ∈ stabilizer P v := by
    rw [mem_stabilizer_iff, mul_smul, ← hh, inv_smul_smul]
  let d : D := ⟨_, ⟨_, hm, rfl⟩⟩
  have hd : h = g * ((u g)⁻¹ * d * u h).val := by
    change h = g * ((u g).val⁻¹ * q ((c g)⁻¹ * c h) * (u h).val)
    rw [map_mul, map_inv, he, he]
    group
  exact (hc' g ((u g)⁻¹ * d * u h)).symm.trans (congrArg c hd.symm)

end B0192.TreeAction
