module

public import B0060.BI.Main
public import B0127.Ultraproduct.Corner
public import B0127.Ultraproduct.Tensor

@[expose] public section

namespace B0127

open B0127.Statements B0060.Statements B0060
  B0060.BI B0060.Statements.BI Filter
open scoped ComplexOrder

universe u v

noncomputable def UltraproductHom.ofStarAlgHom {𝒜 : Type u} [CStarAlgebra 𝒜] {n : ℕ}
    (hn : 0 < n) (ρ : 𝒜 →⋆ₐ[ℂ] Mat n) : UltraproductHom.{u, v} 𝒜 where
  ι := PUnit.{v + 1}
  U := pure PUnit.unit
  d _ := n
  f a _ := ρ a
  pos _ := hn
  bdd a := ⟨‖ρ a‖, fun _ => le_rfl⟩
  map_one := isNullAlong_of_eq_zero fun _ => by simp
  map_add _ _ := isNullAlong_of_eq_zero fun _ => by simp
  map_smul _ _ := isNullAlong_of_eq_zero fun _ => by simp
  map_mul _ _ := isNullAlong_of_eq_zero fun _ => by simp
  map_star a := isNullAlong_of_eq_zero fun _ => sub_eq_zero.mpr (StarHomClass.map_star ρ a)

theorem qaModel_pointAlg : qaModel PointAlg.{u} := finDimModel.qaModel pointAlg_mem.1

theorem qaModel.exists_commCopies {ℬ 𝒟 : Type u} [CStarAlgebra ℬ] [CStarAlgebra 𝒟]
    (hℬ : qaModel ℬ) (h𝒟 : qaModel 𝒟) :
    ∃ (𝒞 : Type u) (_ : CStarAlgebra 𝒞) (ι : ℬ →⋆ₐ[ℂ] 𝒞) (ι' : 𝒟 →⋆ₐ[ℂ] 𝒞),
      qaModel 𝒞 ∧ ∀ b d, Commute (ι b) (ι' d) := by
  obtain ⟨-, φ, -⟩ := qaModel_iff.mp hℬ
  obtain ⟨-, ψ, -⟩ := qaModel_iff.mp h𝒟
  exact exists_commCopies_of_ultraproductHom φ ψ

theorem qaModel.exists_commCopies_m₂ {ℬ : Type u} [CStarAlgebra ℬ] (hℬ : qaModel ℬ) :
    ∃ (𝒞 : Type u) (_ : CStarAlgebra 𝒞) (ι : ℬ →⋆ₐ[ℂ] 𝒞) (μ : M₂ →⋆ₐ[ℂ] 𝒞),
      qaModel 𝒞 ∧ ∀ b m, Commute (ι b) (μ m) := by
  obtain ⟨-, φ, -⟩ := qaModel_iff.mp hℬ
  exact exists_commCopies_of_ultraproductHom φ
    (UltraproductHom.ofStarAlgHom.{0, u} (n := 2) two_pos (StarAlgHom.id ℂ M₂))

theorem qaModel.exists_commCopies_three {ℬ 𝒜 : Type u} [CStarAlgebra ℬ] [CStarAlgebra 𝒜]
    (hℬ : qaModel ℬ) (h𝒜 : qaModel 𝒜) :
    ∃ (𝒞 : Type u) (_ : CStarAlgebra 𝒞) (ν : ℬ →⋆ₐ[ℂ] 𝒞) (ι : 𝒜 →⋆ₐ[ℂ] 𝒞)
      (μ : M₂ →⋆ₐ[ℂ] 𝒞), qaModel 𝒞 ∧ (∀ b a, Commute (ν b) (ι a)) ∧
        (∀ b m, Commute (ν b) (μ m)) ∧ ∀ a m, Commute (ι a) (μ m) := by
  obtain ⟨𝒞₁, _, ν₁, ι₁, h₁, hc₁⟩ := qaModel.exists_commCopies hℬ h𝒜
  obtain ⟨𝒞, _, κ, μ, h, hc⟩ := qaModel.exists_commCopies_m₂ h₁
  exact ⟨𝒞, inferInstance, κ.comp ν₁, κ.comp ι₁, μ, h, fun b a => (hc₁ b a).map κ,
    fun b m => hc (ν₁ b) m, fun a m => hc (ι₁ a) m⟩

variable {I : ConstraintSystem}

theorem solution_of_cornerEndo_qa {𝒜 : Type u} [CStarAlgebra 𝒜] (h𝒜 : qaModel 𝒜)
    {Q₀ : 𝒜} {g : Base I → Base I → 𝒜} (hg : CornerEndo I Q₀ g) (hP : g .s (.const .col) ≠ 0) :
    SolvableIn qaModel.{u} I := by
  have hPp : IsStarProjection (g .s (.const .col)) := hg.proj _ _
  have hmem : ∀ z (a : z.Val), g .s (.const .col) * g (.var z) (.const (.val z a)) *
      g .s (.const .col) = g (.var z) (.const (.val z a)) := fun z a => by
    rw [hg.col_mul_val z a, hg.val_mul_col z a]
  let q : (z : Var I) → z.Val → Corner (g .s (.const .col)) hPp := fun z a =>
    Corner.mk (g (.var z) (.const (.val z a))) (hmem z a)
  have hq : ∀ z a, IsStarProjection (q z a) := fun z a => by
    rw [Corner.isStarProjection_iff]
    exact hg.proj _ _
  have hs : ∀ z, ∑ a, q z a = 1 := fun z => by
    apply Corner.ext
    rw [Corner.val_sum, Corner.val_one]
    exact (cornerEndo_switch hg z).2.symm
  refine ⟨Corner (g .s (.const .col)) hPp, inferInstance, qaModel.corner h𝒜 hPp hP,
    fun x a => q (.var x) a, solution_of_rows (fun x a => q (.var x) a) (fun γ t => q (.row γ) t)
      (fun x => hq (.var x)) (fun x => hs (.var x)) (fun γ => hq (.row γ)) (fun γ => hs (.row γ))
      fun γ i t b hb => ?_⟩
  apply Corner.ext
  rw [Corner.val_mul, Corner.val_zero]
  exact hg.G_zero γ i t b hb

theorem classify_qa (hI : ¬ SolvableIn qaModel.{u} I)
    (e : Const I ≃ Fin (Nat.card (Const I))) (J : Type) [Fintype J] [DecidableEq J]
    {𝒜 : Type u} [CStarAlgebra 𝒜] (h𝒜 : qaModel 𝒜) (h : (J → Elt I) → Elt I → 𝒜)
    (hh : IsQHom false ((B I e).pow J) (B I e) h) : IsClassical h := by
  classical
  have hid : ∀ ι w c, blockEndo h ι w c = if w = c then Qι h ι else 0 := by
    intro ι w c
    have hspec := blockEndo_spec e hh ι
    have h0 : blockEndo h ι .s (.const .col) = 0 := by
      by_contra hne
      exact hI (solution_of_cornerEndo_qa h𝒜 hspec hne)
    exact cornerEndo_id hspec h0 w c
  have hS : ∀ (a : J → Base I) (c : Base I), h (fun ι => .base (a ι)) (.base c) =
      ∑ ι ∈ Finset.univ.filter (fun ι => a ι = c), Qι h ι := by
    intro a c
    rw [h_base_eq_sum e hh a c, Finset.sum_filter]
    exact Finset.sum_congr rfl fun ι _ => hid ι (a ι) c
  have hcomm : ∀ U V : Finset J, Commute (∑ ι ∈ U, Qι h ι) (∑ ι ∈ V, Qι h ι) := by
    intro U V
    unfold Commute SemiconjBy
    rw [sum_mul_sum_of_orth _ (Qι_idem e hh) (Qι_orth e hh),
      sum_mul_sum_of_orth _ (Qι_idem e hh) (Qι_orth e hh), Finset.inter_comm]
  have hform : ∀ w w', h w w' = (List.ofFn fun j : Fin 4 =>
      ∑ ι ∈ Finset.univ.filter (fun ι => coord I j (w ι) = coord I j w'), Qι h ι).prod := by
    intro w w'
    rw [coord_prod e hh w w']
    congr 1
    exact List.ofFn_inj.mpr (funext fun j => hS _ _)
  intro w a w' b
  rw [hform w a, hform w' b]
  refine Commute.list_prod_left _ _ fun x hx => Commute.list_prod_right _ _ fun y hy => ?_
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
  obtain ⟨j', rfl⟩ := List.mem_ofFn.mp hy
  exact hcomm _ _

theorem hasGadget_of_not_solvable_qa (hI : ¬ SolvableIn qaModel.{u} I)
    (e : Const I ≃ Fin (Nat.card (Const I))) (orac : Bool) :
    HasGadget qaModel.{u} orac (B I e) := by
  classical
  refine hasGadget_of_classical qaModel qaModel_pointAlg fun 𝒜 _ h𝒜 p hp => ?_
  exact classify_qa hI e _ h𝒜 p ⟨hp.1, hp.2.1, hp.2.2.1, fun h => absurd h Bool.false_ne_true⟩

theorem exists_nonclassical_of_solvable_qa (hI : SolvableIn qaModel.{u} I)
    (e : Const I ≃ Fin (Nat.card (Const I))) :
    ∃ (𝒜 : Type u) (_ : CStarAlgebra 𝒜), qaModel 𝒜 ∧
      ∃ p : (B I e).Dom → (B I e).Dom → 𝒜, IsQHom true (B I e) (B I e) p ∧ ¬ IsClassical p := by
  obtain ⟨𝒜, _, h𝒜, p, hp⟩ := hI
  obtain ⟨𝒞, _, ι, μ, h𝒞, -⟩ := qaModel.exists_commCopies_m₂ h𝒜
  have := h𝒞.1
  exact ⟨𝒞, inferInstance, h𝒞, solEndo p ι μ, solEndo_isQHom hp e, solEndo_not_classical⟩

theorem not_hasGadget_of_solvable_qa (hI : SolvableIn qaModel.{u} I)
    (e : Const I ≃ Fin (Nat.card (Const I))) (orac : Bool) :
    ¬ HasGadget qaModel.{u} orac (B I e) := by
  classical
  rintro ⟨G, x, y, hG⟩
  obtain ⟨𝒜, _, h𝒜, p, hp⟩ := hI
  obtain ⟨ℬ, _, hℬ, π, hπ, hπx, hπy⟩ := hG.1 (.base (.var .u)) (.base (.var .v))
  obtain ⟨𝒞, _, ν, ι, μ, h𝒞, hνι, hνμ, -⟩ := qaModel.exists_commCopies_three hℬ h𝒜
  have := h𝒞.1
  have hΦ := IsQHom.comp (hπ.map ν) ((solEndo_isQHom (ι := ι) (μ := μ) hp e).of_orac orac)
    fun g b b' a => solEndo_commute ν hνι hνμ (π g b) b' a
  have hcomm := hG.2 𝒞 h𝒞 _ hΦ (.base (.const (.val .u false))) (.base (.const (.val .v false)))
  have hsum : ∀ g, ∑ c, ν (π g c) = 1 := fun g => by rw [← map_sum, hπ.sum_eq_one, map_one]
  have hx := sum_mul_of_eq_one (fun c => (hπ.proj x c).map ν) (hsum x)
    (a₀ := .base (.var .u)) (by rw [hπx, map_one])
    fun c => solEndo p ι μ c (.base (.const (.val .u false)))
  have hy := sum_mul_of_eq_one (fun c => (hπ.proj y c).map ν) (hsum y)
    (a₀ := .base (.var .v)) (by rw [hπy, map_one])
    fun c => solEndo p ι μ c (.base (.const (.val .v false)))
  have hcomm' : Commute (solEndo p ι μ (.base (.var .u)) (.base (.const (.val .u false))))
      (solEndo p ι μ (.base (.var .v)) (.base (.const (.val .v false)))) := by
    rw [← hx, ← hy]
    exact hcomm
  exact solEndo_u_v hcomm'

theorem gadgetCharFor_qa (I : ConstraintSystem) (e : Const I ≃ Fin (Nat.card (Const I))) :
    GadgetCharFor qaModel.{u} I e := by
  classical
  refine ⟨⟨fun hs => exists_nonclassical_of_solvable_qa hs e, fun h => ?_⟩,
    ⟨fun hs => not_hasGadget_of_solvable_qa hs e true, fun hng => ?_⟩,
    ⟨fun hs => not_hasGadget_of_solvable_qa hs e false, fun hng => ?_⟩,
    fun hI J _ _ 𝒜 _ h𝒜 p hp => classify_qa hI e J h𝒜 p hp⟩
  · by_contra hI
    obtain ⟨𝒜, _, h𝒜, p, hp, hnc⟩ := h
    apply hnc
    have ht := IsQHom.transport (X := (B I e).pow Unit) (X' := B I e)
      (Equiv.funUnique Unit (Elt I))
      (fun R t => ⟨fun h => h (), fun h _ => h⟩) hp
    have hcl := classify_qa hI e Unit h𝒜 _
      ⟨ht.1, ht.2.1, ht.2.2.1, fun h => absurd h Bool.false_ne_true⟩
    intro x a y b
    exact hcl (fun _ => x) a (fun _ => y) b
  · by_contra hI
    exact hng (hasGadget_of_not_solvable_qa hI e true)
  · by_contra hI
    exact hng (hasGadget_of_not_solvable_qa hI e false)

end B0127
