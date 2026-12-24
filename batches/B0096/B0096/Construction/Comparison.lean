module

public import B0096.Construction.Homology
public import B0096.Construction.Twisting
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section

namespace B0096

noncomputable section

open Finsupp PrecubicalSet Pointwise

section Kernel

variable {k : Type*} [Field k]

theorem finrank_ker_lmapDomain_sub_one_le {X : Type*} [Fintype X] (τ : Equiv.Perm X) (N : ℕ)
    (hN : ∀ x (m : ℕ), 0 < m → m < N → (τ ^ m) x ≠ x) :
    N * Module.finrank k (LinearMap.ker (lmapDomain k k τ - 1)) ≤ Fintype.card X := by
  classical
  have hinv : ∀ v ∈ LinearMap.ker (lmapDomain k k τ - 1), ∀ x, v (τ x) = v x := by
    intro v hv x
    rw [LinearMap.mem_ker, LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero] at hv
    have := congrArg (fun w : X →₀ k => w (τ x)) hv
    simp only [lmapDomain_apply] at this
    rw [mapDomain_apply_of_injective τ.injective] at this
    exact this.symm
  have hz : ∀ v ∈ LinearMap.ker (lmapDomain k k τ - 1), ∀ (m : ℤ) x, v ((τ ^ m) x) = v x := by
    intro v hv m
    induction m using Int.induction_on with
    | zero => intro x; rfl
    | succ m ih =>
      intro x
      rw [zpow_add_one, Equiv.Perm.mul_apply, ih, hinv v hv]
    | pred m ih =>
      intro x
      rw [zpow_sub_one, Equiv.Perm.mul_apply, ih]
      have := hinv v hv (τ⁻¹ x)
      rw [show τ (τ⁻¹ x) = x from Equiv.apply_symm_apply τ x] at this
      exact this.symm
  let H := Subgroup.zpowers τ
  have := Fintype.ofFinite (MulAction.orbitRel.Quotient H X)
  let ψ : LinearMap.ker (lmapDomain k k τ - 1) →ₗ[k] (MulAction.orbitRel.Quotient H X → k) :=
    (LinearMap.pi fun o => Finsupp.lapply o.out).comp (LinearMap.ker _).subtype
  have hψ : Function.Injective ψ := by
    intro v w hvw
    apply Subtype.ext
    ext x
    obtain ⟨h, hh⟩ := MulAction.mem_orbit_iff.1
      (MulAction.orbitRel_apply.1 (Quotient.mk_out (s := MulAction.orbitRel H X) x))
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 h.2
    have h1 : v.1 ((Quotient.mk (MulAction.orbitRel H X) x).out) =
        w.1 ((Quotient.mk (MulAction.orbitRel H X) x).out) := congrFun hvw (Quotient.mk _ x)
    rw [← hh] at h1
    change v.1 ((h : Equiv.Perm X) x) = w.1 ((h : Equiv.Perm X) x) at h1
    rwa [← hm, hz v.1 v.2, hz w.1 w.2] at h1
  have h1 := LinearMap.finrank_le_finrank_of_injective hψ
  rw [Module.finrank_fintype_fun_eq_card] at h1
  have h2 : N * Fintype.card (MulAction.orbitRel.Quotient H X) ≤ Fintype.card X := by
    rw [← Finset.card_univ (α := X), Finset.card_eq_sum_card_fiberwise
      (f := fun x => (Quotient.mk (MulAction.orbitRel H X) x)) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _), mul_comm, ← smul_eq_mul, ← Finset.card_univ,
      ← Finset.sum_const]
    refine Finset.sum_le_sum fun o _ => ?_
    have hinj : Set.InjOn (fun m : ℕ => (τ ^ m) o.out) (Finset.range N : Set ℕ) := by
      intro a ha b hb hab
      simp only [Finset.coe_range, Set.mem_Iio] at ha hb
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · refine hN ((τ ^ a) o.out) (b - a) (by omega) (by omega) ?_
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel h.le]
        exact hab.symm
      · refine hN ((τ ^ b) o.out) (a - b) (by omega) (by omega) ?_
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel h.le]
        exact hab
    have := Finset.card_image_of_injOn hinj
    rw [Finset.card_range] at this
    rw [← this]
    refine Finset.card_le_card fun y hy => ?_
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hy
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    conv_rhs => rw [← Quotient.out_eq o]
    exact Quotient.sound (MulAction.orbitRel_apply.2 (MulAction.mem_orbit_iff.2
      ⟨⟨τ ^ m, Subgroup.npow_mem_zpowers τ m⟩, rfl⟩))
  calc N * Module.finrank k (LinearMap.ker (lmapDomain k k τ - 1))
      ≤ N * Fintype.card (MulAction.orbitRel.Quotient H X) := Nat.mul_le_mul_left N h1
    _ ≤ Fintype.card X := h2

theorem finrank_ker_list_prod_le {M : Type*} [AddCommGroup M] [Module k M] [FiniteDimensional k M]
    (l : List (Module.End k M)) :
    Module.finrank k (LinearMap.ker l.prod) ≤
      (l.map fun f => Module.finrank k (LinearMap.ker f)).sum := by
  induction l with
  | nil =>
    rw [List.prod_nil, Module.End.one_eq_id, LinearMap.ker_id, finrank_bot]
    exact Nat.zero_le _
  | cons f l ih =>
    rw [List.prod_cons, List.map_cons, List.sum_cons, Module.End.mul_eq_comp]
    exact (finrank_ker_comp_le f l.prod).trans (Nat.add_le_add_left ih _)

end Kernel

section Equivariance

variable {k : Type*} [Field k] {H : Type*} [Group H] (Λ : Subgroup H) {X : Type*} [MulAction H X]

theorem isEquivariant_list_prod (l : List (Module.End k (X →₀ k)))
    (hl : ∀ f ∈ l, IsEquivariant (H := H) f) : IsEquivariant (H := H) l.prod := by
  induction l with
  | nil =>
    rw [List.prod_nil, Module.End.one_eq_id]
    exact isEquivariant_id
  | cons f l ih =>
    rw [List.prod_cons, Module.End.mul_eq_comp]
    exact isEquivariant_comp (hl f (List.mem_cons_self ..))
      (ih fun g hg => hl g (List.mem_cons_of_mem _ hg))

theorem descend_list_prod (l : List (Module.End k (X →₀ k)))
    (hl : ∀ f ∈ l, IsEquivariant (H := H) f) :
    descend Λ l.prod = (l.map (descend Λ)).prod := by
  induction l with
  | nil =>
    rw [List.prod_nil, List.map_nil, List.prod_nil, Module.End.one_eq_id, Module.End.one_eq_id,
      descend_id]
  | cons f l ih =>
    rw [List.prod_cons, List.map_cons, List.prod_cons, Module.End.mul_eq_comp,
      Module.End.mul_eq_comp, descend_comp Λ (hl f (List.mem_cons_self ..)),
      ih fun g hg => hl g (List.mem_cons_of_mem _ hg)]

theorem isEquivariant_sub_one {f : Module.End k (X →₀ k)} (hf : IsEquivariant (H := H) f) :
    IsEquivariant (H := H) (f - 1) := by
  rw [Module.End.one_eq_id]
  exact isEquivariant_sub hf isEquivariant_id

theorem descend_sub_one (f : Module.End k (X →₀ k)) : descend Λ (f - 1) = descend Λ f - 1 := by
  rw [Module.End.one_eq_id, Module.End.one_eq_id, descend_sub, descend_id]

end Equivariance

variable {r : ℕ} {V : Type} [DecidableEq V] [MulAction (FreeGroup (Fin r)) V]
  {L : AbstractSimplicialComplex V}

local notation "𝒴" => salvettiComplex (subdivisionGraph L) (subdivisionGraph_adj_iff L)

variable (k : Type) [Field k] (hL : IsInvariant (FreeGroup (Fin r)) L)
  (Γ' : Subgroup (FreeGroup (Fin r)))

theorem shiftCube_smul {n : ℕ} (j : Fin n) (g : SemidirectGroup hL Γ') (y : (𝒴).cube n) :
    shiftCube (subdivisionGraph L) (subdivisionGraph_adj_iff L) j (g • y) =
      g • shiftCube (subdivisionGraph L) (subdivisionGraph_adj_iff L) j y := by
  apply Subtype.ext
  refine Prod.ext ?_ rfl
  change g.left * artinAction L hL g.right y.1.1 *
      PresentedGroup.of (faceSmul hL g.right (y.1.2 j)) =
    g.left * artinAction L hL g.right (y.1.1 * PresentedGroup.of (y.1.2 j))
  rw [map_mul, artinAction_of, mul_assoc]
  rfl

theorem isEquivariant_shiftMap {n : ℕ} (j : Fin n) :
    IsEquivariant (H := SemidirectGroup hL Γ')
      (shiftMap (subdivisionGraph L) (subdivisionGraph_adj_iff L) k j) :=
  isEquivariant_of_single fun g y => by
    rw [shiftMap, lmapDomain_apply, lmapDomain_apply, mapDomain_single, mapDomain_single,
      actionMap_single, shiftCube_smul]

theorem isEquivariant_faceBoundary (n : ℕ) :
    IsEquivariant (H := SemidirectGroup hL Γ') (faceBoundary k 𝒴 false n) :=
  isEquivariant_of_single fun g y => by
    rw [faceBoundary_single, faceBoundary_single, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, actionMap_single, salvetti_face_smul']

theorem isEquivariant_twistMap (n : ℕ) :
    IsEquivariant (H := SemidirectGroup hL Γ')
      (twistMap (subdivisionGraph L) (subdivisionGraph_adj_iff L) k n) := by
  refine isEquivariant_list_prod _ fun f hf => ?_
  obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hf
  exact isEquivariant_sub_one (isEquivariant_shiftMap k hL Γ' j)

def shiftPerm {n : ℕ} (j : Fin n) : Equiv.Perm ((𝒴).cube n) where
  toFun := shiftCube (subdivisionGraph L) (subdivisionGraph_adj_iff L) j
  invFun x := rightMulCube (subdivisionGraph L) (subdivisionGraph_adj_iff L)
    (PresentedGroup.of (x.1.2 j))⁻¹ x
  left_inv _ := Subtype.ext (Prod.ext (mul_inv_cancel_right _ _) rfl)
  right_inv _ := Subtype.ext (Prod.ext (inv_mul_cancel_right _ _) rfl)

omit [DecidableEq V] in
theorem shiftPerm_pow {n : ℕ} (j : Fin n) (m : ℕ) (x : (𝒴).cube n) :
    (shiftPerm j ^ m) x = rightMulCube (subdivisionGraph L) (subdivisionGraph_adj_iff L)
      (PresentedGroup.of (x.1.2 j) ^ m) x := by
  induction m with
  | zero => exact (rightMulCube_one _ _ x).symm
  | succ m ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    apply Subtype.ext
    refine Prod.ext ?_ rfl
    change x.1.1 * PresentedGroup.of (x.1.2 j) ^ m * PresentedGroup.of (x.1.2 j) =
      x.1.1 * PresentedGroup.of (x.1.2 j) ^ (m + 1)
    rw [pow_succ, mul_assoc]

variable {Γ'} (Λ : Subgroup (SemidirectGroup hL Γ'))

def orbitShift {n : ℕ} (j : Fin n) :
    Equiv.Perm (MulAction.orbitRel.Quotient Λ ((𝒴).cube n)) :=
  Quotient.congr (shiftPerm j) fun a b =>
    ⟨fun ⟨g, hg⟩ => ⟨g, by
      rw [← hg]
      exact (shiftCube_smul hL Γ' j (g : SemidirectGroup hL Γ') b).symm⟩,
    fun ⟨g, hg⟩ => ⟨g, (shiftPerm j).injective (by
      change shiftCube _ _ j ((g : SemidirectGroup hL Γ') • b) = shiftCube _ _ j a
      rw [shiftCube_smul]
      exact hg)⟩⟩

theorem orbitShift_mk {n : ℕ} (j : Fin n) (x : (𝒴).cube n) :
    orbitShift hL Λ j (Quotient.mk _ x) = Quotient.mk _ (shiftPerm j x) :=
  Quotient.congr_mk _ _ x

theorem orbitShift_pow_mk {n : ℕ} (j : Fin n) (m : ℕ) (x : (𝒴).cube n) :
    (orbitShift hL Λ j ^ m) (Quotient.mk _ x) = Quotient.mk _ ((shiftPerm j ^ m) x) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, orbitShift_mk, pow_succ',
      Equiv.Perm.mul_apply]

theorem descend_shiftMap {n : ℕ} (j : Fin n) :
    descend Λ (shiftMap (subdivisionGraph L) (subdivisionGraph_adj_iff L) k j) =
      lmapDomain k k (orbitShift hL Λ j) :=
  linearMap_ext_single fun o => by
    rw [descend_single, shiftMap, lmapDomain_apply, lmapDomain_apply, mapDomain_single,
      mapDomain_single, orbitProjection_single]
    conv_rhs => rw [← Quotient.out_eq o, orbitShift_mk]
    rfl

variable [hf : Fact (∀ (g : FreeGroup (Fin r)) (v : V), g • v = v → g = 1)]

theorem inl_pow_mem {n : ℕ} [Λ.Normal] (j : Fin n) (m : ℕ)
    (o : MulAction.orbitRel.Quotient Λ ((𝒴).cube n)) (h : (orbitShift hL Λ j ^ m) o = o) :
    (SemidirectProduct.inl (PresentedGroup.of (o.out.1.2 j) ^ m) : SemidirectGroup hL Γ') ∈ Λ := by
  have h1 : Quotient.mk (MulAction.orbitRel Λ ((𝒴).cube n)) ((shiftPerm j ^ m) o.out) =
      Quotient.mk _ o.out := by
    rw [← orbitShift_pow_mk, Quotient.out_eq]
    exact h
  rw [shiftPerm_pow] at h1
  set x := o.out
  obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 (Quotient.exact h1))
  have hl := congrArg (fun y : (𝒴).cube n => y.1.2 j) hg
  change faceSmul hL (g : SemidirectGroup hL Γ').right (x.1.2 j) = x.1.2 j at hl
  have hr : (g : SemidirectGroup hL Γ').right = 1 := Subtype.ext
    ((faceSmul_injective hL hf.out (x.1.2 j)).eq_iff.1 (hl.trans (faceSmul_one hL _).symm))
  have ha := congrArg (fun y : (𝒴).cube n => y.1.1) hg
  change (g : SemidirectGroup hL Γ').left * artinAction L hL (g : SemidirectGroup hL Γ').right
    x.1.1 = x.1.1 * PresentedGroup.of (x.1.2 j) ^ m at ha
  rw [hr] at ha
  simp only [OneMemClass.coe_one, map_one, MulAut.one_apply] at ha
  have hg' : (g : SemidirectGroup hL Γ') =
      SemidirectProduct.inl (x.1.1 * PresentedGroup.of (x.1.2 j) ^ m * x.1.1⁻¹) :=
    SemidirectProduct.ext (by rw [SemidirectProduct.left_inl]; exact eq_mul_inv_of_mul_eq ha)
      (by rw [SemidirectProduct.right_inl, hr])
  have := (inferInstance : Λ.Normal).conj_mem _ g.2 (SemidirectProduct.inl x.1.1)⁻¹
  rw [hg', inv_inv, ← map_inv, ← map_mul, ← map_mul] at this
  convert this using 2
  group

theorem finrank_ker_descend_twistMap_le {n : ℕ} [Λ.Normal]
    [Finite (MulAction.orbitRel.Quotient Λ ((𝒴).cube n))] (N : ℕ)
    (hN : ∀ (s : L.faces) (m : ℕ), 0 < m → m < N →
      (SemidirectProduct.inl (PresentedGroup.of s ^ m) : SemidirectGroup hL Γ') ∉ Λ) :
    N * Module.finrank k (LinearMap.ker (descend Λ
      (twistMap (subdivisionGraph L) (subdivisionGraph_adj_iff L) k n))) ≤
      n * Nat.card (MulAction.orbitRel.Quotient Λ ((𝒴).cube n)) := by
  have := Fintype.ofFinite (MulAction.orbitRel.Quotient Λ ((𝒴).cube n))
  have e : descend Λ (twistMap (subdivisionGraph L) (subdivisionGraph_adj_iff L) k n) =
      (List.ofFn fun j : Fin n => lmapDomain k k (orbitShift hL Λ j) - 1).prod := by
    rw [twistMap, descend_list_prod Λ _ fun f hf => by
      obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hf
      exact isEquivariant_sub_one (isEquivariant_shiftMap k hL Γ' j), List.map_ofFn]
    congr 1
    refine List.ofFn_inj.2 (funext fun j => ?_)
    change descend Λ (shiftMap _ _ k j - 1) = _
    rw [descend_sub_one, descend_shiftMap]
  rw [e]
  refine (Nat.mul_le_mul_left N (finrank_ker_list_prod_le _)).trans ?_
  have hsum : ((List.ofFn fun j : Fin n => lmapDomain k k (orbitShift hL Λ j) - 1).map
      fun f => Module.finrank k (LinearMap.ker f)).sum =
      ∑ j : Fin n, Module.finrank k (LinearMap.ker (lmapDomain k k (orbitShift hL Λ j) - 1)) := by
    rw [List.map_ofFn, List.sum_ofFn]
    rfl
  rw [hsum, Finset.mul_sum]
  calc ∑ j : Fin n, N * Module.finrank k (LinearMap.ker (lmapDomain k k (orbitShift hL Λ j) - 1))
      ≤ ∑ _j : Fin n, Fintype.card (MulAction.orbitRel.Quotient Λ ((𝒴).cube n)) :=
        Finset.sum_le_sum fun j _ => finrank_ker_lmapDomain_sub_one_le _ N
          fun o m hm hmN h => hN _ m hm hmN (inl_pow_mem hL Λ j m o h)
    _ = n * Nat.card (MulAction.orbitRel.Quotient Λ ((𝒴).cube n)) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        Nat.card_eq_fintype_card]

end

end B0096
