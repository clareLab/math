module

public import B0188.ProP.FreeExtension
public import B0183.ProP.BasisEvaluation
public import Mathlib.Algebra.Group.End
public import Mathlib.Data.Set.Countable
public import Mathlib.GroupTheory.Schreier

@[expose] public section

open B0176 B0183

noncomputable section

namespace B0188

open Filter Topology

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {S : Finset G}

omit [CompactSpace G] in
theorem hom_eq_of_open_kernel {H : Type v} [Group H]
    (hd : Dense (Subgroup.closure (S : Set G) : Set G))
    {f g : G →* H} (hf : IsOpen (f.ker : Set G)) (hg : IsOpen (g.ker : Set G))
    (he : ∀ x ∈ S, f x = g x) : f = g := by
  have hc : Subgroup.closure (S : Set G) ≤ f.eqLocus g :=
    (Subgroup.closure_le _).mpr fun x hx => he x hx
  refine MonoidHom.ext fun x => ?_
  have hn : {y | x⁻¹ * y ∈ f.ker ∧ x⁻¹ * y ∈ g.ker} ∈ 𝓝 x :=
    (continuous_const.mul continuous_id).continuousAt
      ((hf.inter hg).mem_nhds (by simp))
  obtain ⟨y, ⟨hy, hy'⟩, h⟩ := mem_closure_iff_nhds.mp (hd x) _ hn
  have hxy : f x = f y := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one] at hy
    exact hy
  have hyx : g y = g x := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one] at hy'
    exact hy'.symm
  exact hxy.trans ((show f y = g y from hc h).trans hyx)

theorem exists_perm_quotient (U : OpenNormalSubgroup G) (n : ℕ)
    (hn : U.toSubgroup.index = n) :
    ∃ f : G →* Equiv.Perm (Fin n), f.ker = U.toSubgroup := by
  subst n
  let C := GroupQuotient U
  let e : C ≃ Fin U.toSubgroup.index := Finite.equivFin C
  let ρ : C →* Equiv.Perm C :=
    { toFun := Equiv.mulLeft
      map_one' := by ext; simp
      map_mul' := by intros; ext; simp }
  let f := e.permCongrHom.toMonoidHom.comp (ρ.comp (QuotientGroup.mk' U.toSubgroup))
  refine ⟨f, Subgroup.ext fun x => ?_⟩
  let q := QuotientGroup.mk' U.toSubgroup
  rw [MonoidHom.mem_ker, ← QuotientGroup.eq_one_iff]
  change e.permCongrHom (ρ (q x)) = 1 ↔ q x = 1
  constructor
  · intro h
    have hh := e.permCongrHom.injective (h.trans (map_one e.permCongrHom).symm)
    have h1 := DFunLike.congr_fun hh (1 : C)
    change q x * 1 = 1 at h1
    exact (mul_one _).symm.trans h1
  · intro h
    rw [h, map_one, map_one]

theorem finite_openNormalSubgroups_of_index (hf : TopologicallyGeneratedByFiniteSet G)
    (n : ℕ) : Finite {U : OpenNormalSubgroup G // U.toSubgroup.index = n} := by
  obtain ⟨S, hd⟩ := hf
  let T := {U : OpenNormalSubgroup G // U.toSubgroup.index = n}
  choose f h using fun U : T => exists_perm_quotient U.val n U.property
  let φ : T → S → Equiv.Perm (Fin n) := fun U x => f U x
  have ho : ∀ U, IsOpen ((f U).ker : Set G) := fun U => by rw [h]; exact U.val.isOpen
  apply Finite.of_injective φ
  intro U V he
  have heq : f U = f V := hom_eq_of_open_kernel hd (ho U) (ho V)
    (fun x hx => congrFun he ⟨x, hx⟩)
  apply Subtype.ext
  exact SetLike.ext fun x => show x ∈ U.val.toSubgroup ↔ x ∈ V.val.toSubgroup by
    rw [← h U, ← h V, heq]

theorem countablyBased_of_finite_generation (hf : TopologicallyGeneratedByFiniteSet G) :
    CountablyBased G := by
  let V := fun n => {U : OpenNormalSubgroup G // U.toSubgroup.index = n}
  have : ∀ n, Finite (V n) := finite_openNormalSubgroups_of_index hf
  let F : (Σ n, V n) → OpenNormalSubgroup G := fun z => z.2.val
  have : Countable (OpenNormalSubgroup G) := by
    apply Set.countable_univ_iff.mp
    apply (Set.countable_range F).mono
    intro U _
    exact ⟨Sigma.mk (β := V) U.toSubgroup.index ⟨U, rfl⟩, rfl⟩
  have : Nonempty (OpenNormalSubgroup G) :=
    ⟨{ toOpenSubgroup := ⟨⊤, isOpen_univ⟩
       isNormal' := (inferInstance : (⊤ : Subgroup G).Normal) }⟩
  obtain ⟨f, hf⟩ := exists_surjective_nat (OpenNormalSubgroup G)
  refine ⟨f, fun U => ?_⟩
  obtain ⟨i, rfl⟩ := hf U
  exact ⟨i, le_rfl⟩

theorem IsProPGroup.separatingChain_of_finite_generation [T2Space G] {p : ℕ}
    (hG : IsProPGroup p G) (hf : TopologicallyGeneratedByFiniteSet G) :
    Nonempty (SeparatingChain G) :=
  hG.exists_separatingChain (countablyBased_of_finite_generation hf)

theorem TopologicallyGeneratedByFiniteSet.open_subgroup
    (hf : TopologicallyGeneratedByFiniteSet G) (H : Subgroup G) (ho : IsOpen (H : Set G)) :
    TopologicallyGeneratedByFiniteSet H := by
  classical
  obtain ⟨S, hS⟩ := hf
  let D := Subgroup.closure (S : Set G)
  let L := H.comap D.subtype
  have : Group.FG D := (Group.fg_iff_subgroup_fg D).mpr
    ((Subgroup.fg_iff D).mpr ⟨S, rfl, S.finite_toSet⟩)
  have : Finite (G ⧸ H) := H.quotient_finite_of_isOpen ho
  have : H.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have : Group.FG L := inferInstance
  obtain ⟨T, ht, hfin⟩ := Group.fg_iff.mp this
  let f : L →* H :=
    { toFun := fun x => ⟨x.val.val, x.property⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  refine ⟨(hfin.image f).toFinset, ?_⟩
  rw [Set.Finite.coe_toFinset, ← MonoidHom.map_closure, ht]
  refine (hS.preimage ho.isOpenMap_subtype_val).mono ?_
  intro x hx
  exact ⟨⟨⟨x.val, hx⟩, x.property⟩, Subgroup.mem_top _, rfl⟩

end B0188
