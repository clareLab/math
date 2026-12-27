module

public import B0163.Subspace.Equivariant
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

namespace B0163

open Module

variable {k V W : Type*} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

theorem finrank_graph [FiniteDimensional k V] (X : V →ₗ[k] W) :
    finrank k X.graph = finrank k V := by
  rw [LinearMap.graph_eq_range_prod]
  exact LinearMap.finrank_range_of_inj fun a b h => congrArg Prod.fst h

theorem graph_inf_graph (X Y : V →ₗ[k] W) :
    X.graph ⊓ Y.graph = (LinearMap.ker (X - Y)).map (LinearMap.id.prod X) := by
  ext x
  constructor
  · intro hx
    obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hx
    rw [LinearMap.mem_graph_iff] at h1 h2
    refine ⟨x.1, ?_, ?_⟩
    · rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, ← h1, ← h2, sub_self]
    · exact Prod.ext rfl h1.symm
  · rintro ⟨c, hc, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at hc
    exact Submodule.mem_inf.2 ⟨(LinearMap.mem_graph_iff _ _).2 rfl,
      (LinearMap.mem_graph_iff _ _).2 hc⟩

theorem finrank_graph_inf_graph [FiniteDimensional k V] (X Y : V →ₗ[k] W) :
    finrank k ↥(X.graph ⊓ Y.graph) = finrank k (LinearMap.ker (X - Y)) := by
  rw [graph_inf_graph]
  exact (Submodule.equivMapOfInjective _ (fun a b h => congrArg Prod.fst h) _).finrank_eq.symm

theorem finrank_range_sub_add_finrank_graph_inf [FiniteDimensional k V] (X Y : V →ₗ[k] W) :
    finrank k (LinearMap.range (X - Y)) + finrank k ↥(X.graph ⊓ Y.graph) = finrank k V := by
  rw [finrank_graph_inf_graph]
  exact LinearMap.finrank_range_add_finrank_ker _

theorem graph_map_prodMap (X : V →ₗ[k] W) (P : V ≃ₗ[k] V) (Q : W ≃ₗ[k] W) :
    X.graph.map ((P : V →ₗ[k] V).prodMap (Q : W →ₗ[k] W)) =
      ((Q : W →ₗ[k] W) ∘ₗ X ∘ₗ (P.symm : V →ₗ[k] V)).graph := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_graph_iff] at hy
    rw [LinearMap.mem_graph_iff]
    simp [hy]
  · intro hx
    rw [LinearMap.mem_graph_iff] at hx
    refine ⟨(P.symm x.1, X (P.symm x.1)), (LinearMap.mem_graph_iff _ _).2 rfl, ?_⟩
    refine Prod.ext ?_ ?_
    · simp
    · simp [hx]

theorem finrank_range_commutator_add_le [FiniteDimensional k V] (X Y : V →ₗ[k] V)
    (L Lp : Submodule k (V × V)) (hL : L ≤ Lp) (hY : L.map (Y.prodMap Y) ≤ Lp) :
    finrank k (LinearMap.range (Y ∘ₗ X - X ∘ₗ Y)) + 2 * finrank k ↥(X.graph ⊓ L) ≤
      finrank k V + finrank k Lp := by
  set E := (X.graph ⊓ L).map (LinearMap.fst k V V) with hE
  set F := (Lp ⊔ X.graph).comap (LinearMap.inr k V V) with hF
  have hfst : Set.InjOn (LinearMap.fst k V V) (X.graph : Set (V × V)) := by
    intro a ha b hb hab
    rw [SetLike.mem_coe, LinearMap.mem_graph_iff] at ha hb
    have h1 : a.1 = b.1 := hab
    exact Prod.ext h1 (by rw [ha, hb, h1])
  have hEr : finrank k E = finrank k ↥(X.graph ⊓ L) := by
    have hinj : Function.Injective ((LinearMap.fst k V V) ∘ₗ (X.graph ⊓ L).subtype) := by
      intro a b hab
      exact Subtype.ext (hfst (Submodule.mem_inf.1 a.2).1 (Submodule.mem_inf.1 b.2).1 hab)
    have e : E = LinearMap.range ((LinearMap.fst k V V) ∘ₗ (X.graph ⊓ L).subtype) := by
      rw [LinearMap.range_comp, Submodule.range_subtype]
    rw [e]
    exact LinearMap.finrank_range_of_inj hinj
  have hEF : E.map (Y ∘ₗ X - X ∘ₗ Y) ≤ F := by
    rintro _ ⟨v, ⟨x, hx, rfl⟩, rfl⟩
    obtain ⟨hxg, hxL⟩ := Submodule.mem_inf.1 hx
    rw [LinearMap.mem_graph_iff] at hxg
    show (0, (Y ∘ₗ X - X ∘ₗ Y) x.1) ∈ Lp ⊔ X.graph
    have h1 : (Y x.1, Y x.2) ∈ Lp := hY ⟨x, hxL, rfl⟩
    have h2 : (Y x.1, X (Y x.1)) ∈ X.graph := (LinearMap.mem_graph_iff _ _).2 rfl
    have e : ((0 : V), (Y ∘ₗ X - X ∘ₗ Y) x.1) = (Y x.1, Y x.2) - (Y x.1, X (Y x.1)) := by
      simp [hxg]
    rw [e]
    exact Submodule.sub_mem _ (Submodule.mem_sup_left h1) (Submodule.mem_sup_right h2)
  have hFr : finrank k F + finrank k ↥(X.graph ⊓ L) ≤ finrank k Lp := by
    have hinr : Function.Injective (LinearMap.inr k V V) := LinearMap.inr_injective
    have h1 : finrank k ↥(F.map (LinearMap.inr k V V)) = finrank k F :=
      (Submodule.equivMapOfInjective _ hinr _).finrank_eq.symm
    have h2 : F.map (LinearMap.inr k V V) ⊓ X.graph = ⊥ := by
      rw [eq_bot_iff]
      rintro _ ⟨⟨z, _, rfl⟩, hz⟩
      rw [SetLike.mem_coe, LinearMap.mem_graph_iff] at hz
      have hz' : z = 0 := by simpa using hz
      simp [hz']
    have h3 : F.map (LinearMap.inr k V V) ⊔ X.graph ≤ Lp ⊔ X.graph :=
      sup_le (Submodule.map_comap_le _ _) le_sup_right
    have h4 := Submodule.finrank_sup_add_finrank_inf_eq (F.map (LinearMap.inr k V V)) X.graph
    rw [h2, finrank_bot] at h4
    have h5 := Submodule.finrank_mono h3
    have h6 := Submodule.finrank_sup_add_finrank_inf_eq Lp X.graph
    have h7 : finrank k ↥(X.graph ⊓ L) ≤ finrank k ↥(Lp ⊓ X.graph) :=
      Submodule.finrank_mono (by rw [inf_comm]; exact inf_le_inf_right _ hL)
    omega
  have h := finrank_range_add_finrank_le (Y ∘ₗ X - X ∘ₗ Y) E F hEF
  omega

end B0163
