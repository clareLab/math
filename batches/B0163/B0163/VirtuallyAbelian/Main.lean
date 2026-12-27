module

public import B0163.VirtuallyAbelian.Induced
public import B0163.Abelian.Core
public import B0163.Abelian.Quotient
public import B0163.Abelian.Countable
public import B0163.Statements.Main
public import Mathlib.GroupTheory.Index

@[expose] public section

namespace B0163

open Module Matrix

universe u v

variable {k : Type*} [Field k] {d : ℕ}

noncomputable def linearEquivToGL : ((Fin d → k) ≃ₗ[k] (Fin d → k)) →* GL (Fin d) k where
  toFun e := ⟨LinearMap.toMatrix' (e : (Fin d → k) →ₗ[k] (Fin d → k)),
    LinearMap.toMatrix' (e.symm : (Fin d → k) →ₗ[k] (Fin d → k)),
    by
      rw [← LinearMap.toMatrix'_mul, ← LinearMap.toMatrix'_id]
      congr 1
      exact LinearMap.ext fun x => e.apply_symm_apply x,
    by
      rw [← LinearMap.toMatrix'_mul, ← LinearMap.toMatrix'_id]
      congr 1
      exact LinearMap.ext fun x => e.symm_apply_apply x⟩
  map_one' := Units.ext (by
    show LinearMap.toMatrix' ((1 : (Fin d → k) ≃ₗ[k] (Fin d → k)) :
      (Fin d → k) →ₗ[k] (Fin d → k)) = 1
    rw [← LinearMap.toMatrix'_id]
    rfl)
  map_mul' e e' := Units.ext (by
    show LinearMap.toMatrix' ((e * e' : (Fin d → k) ≃ₗ[k] (Fin d → k)) :
      (Fin d → k) →ₗ[k] (Fin d → k)) = LinearMap.toMatrix' (e : (Fin d → k) →ₗ[k] (Fin d → k)) *
        LinearMap.toMatrix' (e' : (Fin d → k) →ₗ[k] (Fin d → k))
    rw [← LinearMap.toMatrix'_mul]
    rfl)

theorem rank_sub_linearEquivToGL (A : Matrix (Fin d) (Fin d) k)
    (e : (Fin d → k) ≃ₗ[k] (Fin d → k)) :
    (A - (linearEquivToGL e : Matrix (Fin d) (Fin d) k)).rank =
      finrank k (LinearMap.range ((e : (Fin d → k) →ₗ[k] (Fin d → k)) - A.mulVecLin)) := by
  have h : (A - (linearEquivToGL e : Matrix (Fin d) (Fin d) k)).mulVecLin =
      -((e : (Fin d → k) →ₗ[k] (Fin d → k)) - A.mulVecLin) := by
    refine LinearMap.ext fun x => ?_
    simp [linearEquivToGL, LinearMap.toMatrix'_mulVec]
  rw [Matrix.rank, h, LinearMap.range_neg]

theorem exists_hom_of_abelian_subgroup [IsAlgClosed k] {Γ : Type*} [Group Γ] (H : Subgroup Γ)
    (hcomm : ∀ x ∈ H, ∀ y ∈ H, x * y = y * x) (hidx : H.index ≠ 0) (C r : ℕ)
    (f : Γ → GL (Fin d) k)
    (hf : ∀ x y, ((f (x * y) : Matrix (Fin d) (Fin d) k) - f x * f y).rank ≤ r)
    (σ : H →* GL (Fin d) k)
    (hσ : ∀ s : H, ((f s : Matrix (Fin d) (Fin d) k) - σ s).rank ≤ C * r) :
    ∃ ρ : Γ →* GL (Fin d) k,
      ∀ x, ((f x : Matrix (Fin d) (Fin d) k) - ρ x).rank ≤ (9 * C + 20) * H.index * r := by
  classical
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have hmul : ∀ x y, f (x * y) = f x * f y := fun x y =>
      Units.ext (sub_eq_zero.1 (eq_zero_of_rank_eq_zero _ (Nat.le_zero.1 (hf x y))))
    refine ⟨MonoidHom.mk' f hmul, fun x => ?_⟩
    show ((f x : Matrix (Fin d) (Fin d) k) - f x).rank ≤ _
    rw [sub_self, Matrix.rank_zero]
    exact Nat.zero_le _
  · have : H.FiniteIndex := ⟨hidx⟩
    have : Fintype (Γ ⧸ H) := Fintype.ofFinite _
    have hcard : Fintype.card (Γ ⧸ H) = H.index := by
      rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]
    obtain ⟨ρ, hρ⟩ := exists_hom_of_intertwiner (inducedRepresentation H σ)
      (Fintype.card (Γ ⧸ H)) (Fintype.card (Γ ⧸ H) * (C * r + 2 * r))
      (fun L₀ L h1 h2 h3 => exists_invariant_extension H σ hcomm L₀ L h1 h2 h3)
      (fun g => (f g : Matrix (Fin d) (Fin d) k).mulVecLin) (cosetIntertwiner H f)
      (cosetIntertwiner_injective H f) (fun g => finrank_range_induced_sub_le H σ f hf hσ g)
    refine ⟨linearEquivToGL.comp ρ, fun x => ?_⟩
    rw [MonoidHom.comp_apply, rank_sub_linearEquivToGL]
    refine (hρ x).trans ?_
    rw [hcard]
    have h1 : H.index ≤ H.index * r := Nat.le_mul_of_pos_right _ hr
    nlinarith

theorem linearRankStable_of_abelian_subgroup [IsAlgClosed k] {Γ : Type*} [Group Γ]
    (H : Subgroup Γ) (hcomm : ∀ x ∈ H, ∀ y ∈ H, x * y = y * x) (hidx : H.index ≠ 0) (C : ℕ)
    (hH : Statements.LinearRankStable k H C) :
    Statements.LinearRankStable k Γ ((9 * C + 20) * H.index) := by
  intro d r f hf
  obtain ⟨σ, hσ⟩ := hH d r (fun s => f s) (fun x y => hf _ _)
  exact exists_hom_of_abelian_subgroup H hcomm hidx C r f hf σ hσ

theorem linearRankStable_of_addLinearRankStable {G : Type*} [CommGroup G] {C : ℕ}
    (h : Statements.AddLinearRankStable k (Additive G) C) : Statements.LinearRankStable k G C := by
  intro d r f hf
  obtain ⟨ρ', hρ'⟩ := h d r (fun x => f (Additive.toMul x)) (fun x y => hf _ _)
  exact ⟨{ toFun := fun s => ρ' (Multiplicative.ofAdd (Additive.ofMul s))
           map_one' := ρ'.map_one
           map_mul' := fun a b => ρ'.map_mul _ _ }, fun s => hρ' (Additive.ofMul s)⟩

theorem virtually_abelian_uniform_rank_stable :
    Statements.VirtuallyAbelianUniformRankStable.{u, v} := by
  refine ⟨fun k _ _ Γ _ H hcomm hidx C hH =>
    linearRankStable_of_abelian_subgroup H hcomm hidx C hH, ?_, ?_⟩
  · intro k _ _ Γ _ H hcomm hfg hidx
    let _ : CommGroup H :=
      { (inferInstance : Group H) with mul_comm := fun a b => Subtype.ext (hcomm _ a.2 _ b.2) }
    have : AddGroup.FG (Additive H) := GroupFG.iff_add_fg.1 ((Group.fg_iff_subgroup_fg H).2 hfg)
    have h1 := linearRankStable_of_abelian_subgroup H hcomm hidx 148616
      (linearRankStable_of_addLinearRankStable
        (fg_abelian_exists_hom_rank_sub_le_all_char k (Additive H)))
    norm_num at h1
    refine ⟨h1, fun hT => ?_⟩
    have hT' : (Nat.card (AddCommGroup.torsion (Additive H)) : k) ≠ 0 := by
      rcases hT with _ | hT
      · exact natCast_card_torsion_ne_zero k (Additive H)
      · have e : AddCommGroup.torsion (Additive H) ≃ {x : H // IsOfFinOrder x} :=
          Equiv.subtypeEquiv Additive.toMul fun x => by
            rw [AddCommGroup.mem_torsion]
            exact isOfFinAddOrder_ofMul_iff (x := Additive.toMul x)
        rwa [Nat.card_congr e]
    have h2 := linearRankStable_of_abelian_subgroup H hcomm hidx 49538
      (linearRankStable_of_addLinearRankStable
        (fg_abelian_exists_hom_rank_sub_le k (Additive H) hT'))
    norm_num at h2
    exact h2
  · intro k _ _ Γ _ H hcomm hcount hidx hK
    let _ : CommGroup H :=
      { (inferInstance : Group H) with mul_comm := fun a b => Subtype.ext (hcomm _ a.2 _ b.2) }
    have : Countable (Additive H) := hcount
    have h1 := linearRankStable_of_abelian_subgroup H hcomm hidx 148616
      (linearRankStable_of_addLinearRankStable
        (countable_abelian_exists_hom_of_finset hK (Additive H) 148616 fun s =>
          fg_abelian_exists_hom_rank_sub_le_all_char k
            (AddSubgroup.closure (s : Set (Additive H)))))
    norm_num at h1
    refine ⟨h1, fun _ => ?_⟩
    have h2 := linearRankStable_of_abelian_subgroup H hcomm hidx 49538
      (linearRankStable_of_addLinearRankStable
        (countable_abelian_exists_hom_of_finset hK (Additive H) 49538 fun s =>
          fg_abelian_exists_hom_rank_sub_le k (AddSubgroup.closure (s : Set (Additive H)))
            (natCast_card_torsion_ne_zero k (AddSubgroup.closure (s : Set (Additive H))))))
    norm_num at h2
    exact h2

end B0163
