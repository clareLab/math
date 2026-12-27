module

public import B0163.Abelian.Main
public import B0163.Subspace.ProjectiveAction
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.Order.ModularLattice
public import Mathlib.RingTheory.Finiteness.Cardinality

@[expose] public section

namespace B0163

open Matrix Module

universe u v

variable {k : Type*} [Field k] {d : ℕ}

def unitLinearEquiv (A : GL (Fin d) k) : (Fin d → k) ≃ₗ[k] (Fin d → k) :=
  LinearEquiv.ofLinearMap (Matrix.toLin' (A : Matrix (Fin d) (Fin d) k))
    (Matrix.toLin' ((A⁻¹ : GL (Fin d) k) : Matrix (Fin d) (Fin d) k))
    (by rw [← Matrix.toLin'_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.toLin'_one])
    (by rw [← Matrix.toLin'_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.toLin'_one])

theorem unitLinearEquiv_apply (A : GL (Fin d) k) (x : Fin d → k) :
    unitLinearEquiv A x = (A : Matrix (Fin d) (Fin d) k) *ᵥ x := rfl

theorem matrix_eq_of_mulVec {A B : Matrix (Fin d) (Fin d) k} (h : ∀ x, A *ᵥ x = B *ᵥ x) :
    A = B :=
  Matrix.toLin'.injective (LinearMap.ext fun x => by rw [Matrix.toLin'_apply,
    Matrix.toLin'_apply, h])

theorem rank_le_of_mulVec_mem (M : Matrix (Fin d) (Fin d) k) (D K : Submodule k (Fin d → k))
    (h : ∀ x ∈ D, M *ᵥ x ∈ K) : M.rank ≤ finrank k K + (d - finrank k D) := by
  obtain ⟨E, hE⟩ := Submodule.exists_isCompl D
  have hdim := Submodule.finrank_add_eq_of_isCompl hE
  rw [finrank_fin_fun] at hdim
  have hrange : LinearMap.range M.mulVecLin ≤ K ⊔ E.map M.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    have hx : x ∈ D ⊔ E := by
      rw [hE.sup_eq_top]
      exact Submodule.mem_top
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
    rw [map_add]
    exact Submodule.add_mem_sup (h a ha) (Submodule.mem_map_of_mem hb)
  have h1 := Submodule.finrank_mono hrange
  have h2 := Submodule.finrank_add_le_finrank_add_finrank K (E.map M.mulVecLin)
  have h3 := Submodule.finrank_map_le M.mulVecLin E
  unfold Matrix.rank
  omega

theorem exists_hom_trivial_on {G : Type*} [CommGroup G] (N : Subgroup G)
    (σ : G →* GL (Fin d) k) (β : ℕ)
    (hσ : ∀ t ∈ N, ((σ t : Matrix (Fin d) (Fin d) k) - 1).rank ≤ β) :
    ∃ ρ : G →* GL (Fin d) k, (∀ t ∈ N, ρ t = 1) ∧
      ∀ g, ((ρ g : Matrix (Fin d) (Fin d) k) - σ g).rank ≤ 2 * β := by
  classical
  set V := Fin d → k
  let τ : G × N → (V × V) ≃ₗ[k] (V × V) := fun g =>
    (unitLinearEquiv (σ (g.1 * g.2))).prodCongr (unitLinearEquiv (σ g.1))
  have hτ : ∀ g x, τ g x = ((σ (g.1 * g.2) : Matrix (Fin d) (Fin d) k) *ᵥ x.1,
      (σ g.1 : Matrix (Fin d) (Fin d) k) *ᵥ x.2) := fun g x => rfl
  have hprop : ∀ g h, ∃ c : k, c ≠ 0 ∧ ∀ x, τ (g * h) x = c • τ g (τ h x) := by
    intro g h
    refine ⟨1, one_ne_zero, fun x => ?_⟩
    rw [one_smul, hτ, hτ, hτ]
    refine Prod.ext ?_ ?_
    · show (σ ((g * h).1 * (g * h).2) : Matrix (Fin d) (Fin d) k) *ᵥ x.1 = _
      rw [mulVec_mulVec, ← Units.val_mul, ← map_mul, show (g * h).1 * ((g * h).2 : G) =
        g.1 * g.2 * (h.1 * h.2) by
          simp only [Prod.fst_mul, Prod.snd_mul, Subgroup.coe_mul]
          exact mul_mul_mul_comm _ _ _ _]
    · show (σ (g.1 * h.1) : Matrix (Fin d) (Fin d) k) *ᵥ x.2 =
        (σ g.1 : Matrix (Fin d) (Fin d) k) *ᵥ ((σ h.1 : Matrix (Fin d) (Fin d) k) *ᵥ x.2)
      rw [mulVec_mulVec, ← Units.val_mul, ← map_mul]
  let δ : V →ₗ[k] V × V := LinearMap.prod LinearMap.id LinearMap.id
  have hδ : Function.Injective δ := fun x y h => congrArg Prod.fst h
  set Δ := LinearMap.range δ with hΔ
  have hΔd : finrank k Δ = d := by
    rw [LinearMap.finrank_range_of_inj hδ, finrank_fin_fun]
  have hW : ∀ g, finrank k Δ - finrank k ↥(Δ ⊓ Δ.map (τ g : (V × V) →ₗ[k] (V × V))) ≤ β := by
    intro g
    set Kt := LinearMap.ker (((σ g.2 : Matrix (Fin d) (Fin d) k) - 1).mulVecLin)
    have hKt : d - β ≤ finrank k Kt := by
      have h1 : finrank k (LinearMap.range ((σ g.2 : Matrix (Fin d) (Fin d) k) - 1).mulVecLin) +
          finrank k Kt = d :=
        (LinearMap.finrank_range_add_finrank_ker _).trans (finrank_fin_fun k)
      have h2 := hσ g.2 g.2.2
      unfold Matrix.rank at h2
      omega
    have hle : Kt.map δ ≤ Δ ⊓ Δ.map (τ g : (V × V) →ₗ[k] (V × V)) := by
      rintro _ ⟨w, hw, rfl⟩
      have hw' : (σ g.2 : Matrix (Fin d) (Fin d) k) *ᵥ w = w := by
        have := LinearMap.mem_ker.1 hw
        rw [Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at this
        exact this
      refine ⟨⟨w, rfl⟩, ?_⟩
      refine ⟨δ ((((σ g.1)⁻¹ : GL (Fin d) k) : Matrix (Fin d) (Fin d) k) *ᵥ w), ⟨_, rfl⟩, ?_⟩
      show τ g (δ _) = δ w
      rw [hτ]
      refine Prod.ext ?_ ?_
      · show (σ (g.1 * g.2) : Matrix (Fin d) (Fin d) k) *ᵥ
          ((((σ g.1)⁻¹ : GL (Fin d) k) : Matrix (Fin d) (Fin d) k) *ᵥ w) = w
        rw [mul_comm g.1 (g.2 : G), map_mul, Units.val_mul, mulVec_mulVec, Matrix.mul_assoc,
          ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one, hw']
      · show (σ g.1 : Matrix (Fin d) (Fin d) k) *ᵥ
          ((((σ g.1)⁻¹ : GL (Fin d) k) : Matrix (Fin d) (Fin d) k) *ᵥ w) = w
        rw [mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec]
    have h1 := Submodule.finrank_mono hle
    have h3 : finrank k Kt = finrank k ↥(Kt.map δ) :=
      LinearEquiv.finrank_eq (Submodule.equivMapOfInjective δ hδ Kt)
    have h4 : finrank k Δ = d := hΔd
    omega
  obtain ⟨L, hL, hd⟩ := almost_invariant_subspace k (V × V) (G × N) τ hprop Δ β hW
  have hLinv : ∀ g, ∀ x ∈ L, τ g x ∈ L := fun g x hx => by
    rw [← hL g]
    exact Submodule.mem_map_of_mem hx
  set D := L.map (LinearMap.fst k V V) with hD
  set K₁ := L.comap (LinearMap.inl k V V) with hK₁
  have hσL : ∀ (u : G) (x : V × V), x ∈ L →
      ((σ u : Matrix (Fin d) (Fin d) k) *ᵥ x.1, (σ u : Matrix (Fin d) (Fin d) k) *ᵥ x.2) ∈ L := by
    intro u x hx
    have := hLinv (u, 1) x hx
    rw [hτ] at this
    simpa using this
  have hNL : ∀ t ∈ N, ∀ x : V × V, x ∈ L →
      ((σ t : Matrix (Fin d) (Fin d) k) *ᵥ x.1, x.2) ∈ L := by
    intro t ht x hx
    have := hLinv (1, ⟨t, ht⟩) x hx
    rw [hτ] at this
    simpa using this
  have hDinv : ∀ u, ∀ x ∈ D, (σ u : Matrix (Fin d) (Fin d) k) *ᵥ x ∈ D := by
    rintro u _ ⟨y, hy, rfl⟩
    exact ⟨_, hσL u y hy, rfl⟩
  have hKinv : ∀ u, ∀ x ∈ K₁, (σ u : Matrix (Fin d) (Fin d) k) *ᵥ x ∈ K₁ := by
    intro u x hx
    have := hσL u (x, 0) hx
    have h' : ((σ u : Matrix (Fin d) (Fin d) k) *ᵥ x, (0 : V)) ∈ L := by simpa using this
    exact h'
  have hKD : K₁ ≤ D := fun x hx => ⟨(x, 0), hx, rfl⟩
  have hND : ∀ t ∈ N, ∀ x ∈ D, (σ t : Matrix (Fin d) (Fin d) k) *ᵥ x - x ∈ K₁ := by
    rintro t ht _ ⟨y, hy, rfl⟩
    have h1 := hNL t ht y hy
    have h2 := L.sub_mem h1 hy
    show (_, (0 : V)) ∈ L
    convert h2 using 1
    exact Prod.ext rfl (sub_self _).symm
  have hdim : finrank k K₁ + (d - finrank k D) ≤ 2 * β := by
    have hE : finrank k ↥(Δ ⊓ L) ≤ finrank k D := by
      let f : ↥(Δ ⊓ L) →ₗ[k] D :=
        ((LinearMap.fst k V V).comp (Δ ⊓ L).subtype).codRestrict D
          fun x => ⟨x.1, x.2.2, rfl⟩
      refine LinearMap.finrank_le_finrank_of_injective (f := f) fun x y hxy => ?_
      have h1 : (x : V × V).1 = (y : V × V).1 := congrArg Subtype.val hxy
      obtain ⟨a, ha⟩ := x.2.1
      obtain ⟨b, hb⟩ := y.2.1
      refine Subtype.ext ?_
      rw [← ha, ← hb] at h1 ⊢
      exact congrArg δ h1
    have hKE : finrank k K₁ + finrank k ↥(Δ ⊓ L) ≤ finrank k L := by
      have hA := LinearEquiv.finrank_eq
        (Submodule.equivMapOfInjective (LinearMap.inl k V V) LinearMap.inl_injective K₁)
      have hdisj : K₁.map (LinearMap.inl k V V) ⊓ (Δ ⊓ L) = ⊥ := by
        rw [eq_bot_iff]
        rintro x ⟨⟨a, -, rfl⟩, ⟨b, hb⟩, -⟩
        have h1 : b = a := congrArg Prod.fst hb
        have h2 : b = 0 := congrArg Prod.snd hb
        rw [Submodule.mem_bot, ← h1, h2, map_zero]
      have hsup : K₁.map (LinearMap.inl k V V) ⊔ (Δ ⊓ L) ≤ L :=
        sup_le (fun x ⟨a, ha, hax⟩ => hax ▸ ha) inf_le_right
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq (K₁.map (LinearMap.inl k V V)) (Δ ⊓ L)
      rw [hdisj, finrank_bot] at h1
      have h2 := Submodule.finrank_mono hsup
      omega
    have hΔL : finrank k ↥(Δ ⊓ L) ≤ d := (Submodule.finrank_mono inf_le_left).trans hΔd.le
    rw [hΔd] at hd
    omega
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl K₁
  obtain ⟨E', hE'⟩ := Submodule.exists_isCompl D
  set B := C ⊓ D with hB
  have hDK : D ⊓ (K₁ ⊔ E') = K₁ := by
    rw [inf_comm, sup_inf_assoc_of_le E' hKD, inf_comm, hE'.inf_eq_bot, sup_bot_eq]
  have hcompl : IsCompl B (K₁ ⊔ E') := by
    constructor
    · rw [disjoint_iff, eq_bot_iff]
      intro x hx
      obtain ⟨hxB, hxKE⟩ := Submodule.mem_inf.1 hx
      obtain ⟨hxC, hxD⟩ := Submodule.mem_inf.1 hxB
      have h1 : x ∈ D ⊓ (K₁ ⊔ E') := Submodule.mem_inf.2 ⟨hxD, hxKE⟩
      rw [hDK] at h1
      rw [Submodule.mem_bot]
      exact Submodule.disjoint_def.1 hC.disjoint x h1 hxC
    · rw [codisjoint_iff, ← sup_assoc, hB, sup_comm (C ⊓ D) K₁,
        ← sup_inf_assoc_of_le C hKD, hC.sup_eq_top, top_inf_eq, hE'.sup_eq_top]
  set P := B.projection (K₁ ⊔ E') hcompl with hP
  have hPB : ∀ x, P x ∈ B := fun x => Submodule.projection_apply_mem hcompl x
  have hPleft : ∀ x ∈ B, P x = x := fun x hx =>
    Submodule.projection_apply_left hcompl ⟨x, hx⟩
  have hPright : ∀ x ∈ K₁, P x = 0 := fun x hx =>
    Submodule.projection_apply_right hcompl ⟨x, Submodule.mem_sup_left hx⟩
  have hPD : ∀ x ∈ D, x - P x ∈ K₁ := by
    intro x hx
    have h1 : x - P x ∈ D ⊓ (K₁ ⊔ E') := ⟨D.sub_mem hx (Submodule.mem_inf.1 (hPB x)).2,
      Submodule.sub_projection_mem hcompl x⟩
    rwa [hDK] at h1
  have hBD : ∀ x, P x ∈ D := fun x => (Submodule.mem_inf.1 (hPB x)).2
  set Pm := LinearMap.toMatrix' P with hPm
  have hPmv : ∀ x, Pm *ᵥ x = P x := fun x => by
    rw [← Matrix.toLin'_apply, hPm, Matrix.toLin'_toMatrix']
  have hPP : ∀ x, P (P x) = P x := fun x => hPleft _ (hPB x)
  have hkey : ∀ u x, P ((σ u : Matrix (Fin d) (Fin d) k) *ᵥ P x) -
      (σ u : Matrix (Fin d) (Fin d) k) *ᵥ P x ∈ K₁ := by
    intro u x
    have := hPD _ (hDinv u _ (hBD x))
    rw [← K₁.neg_mem_iff, neg_sub]
    exact this
  have hF2 : ∀ u v x, P ((σ u : Matrix (Fin d) (Fin d) k) *ᵥ
      P ((σ v : Matrix (Fin d) (Fin d) k) *ᵥ P x)) =
      P ((σ u : Matrix (Fin d) (Fin d) k) *ᵥ ((σ v : Matrix (Fin d) (Fin d) k) *ᵥ P x)) := by
    intro u v x
    have h1 := hKinv u _ (hkey v x)
    rw [Matrix.mulVec_sub] at h1
    have h2 := hPright _ h1
    rw [map_sub, sub_eq_zero] at h2
    exact h2
  let R : G → Matrix (Fin d) (Fin d) k := fun u =>
    Pm * (σ u : Matrix (Fin d) (Fin d) k) * Pm + (1 - Pm)
  have hRv : ∀ u x, R u *ᵥ x = P ((σ u : Matrix (Fin d) (Fin d) k) *ᵥ P x) + (x - P x) := by
    intro u x
    simp only [R, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
      hPmv]
  let ρm : G →* Matrix (Fin d) (Fin d) k :=
    { toFun := R
      map_one' := matrix_eq_of_mulVec fun x => by
        rw [hRv, map_one, Units.val_one, Matrix.one_mulVec, Matrix.one_mulVec, hPP, add_sub_cancel]
      map_mul' := fun u v => matrix_eq_of_mulVec fun x => by
        have hPy : P (P ((σ v : Matrix (Fin d) (Fin d) k) *ᵥ P x) + (x - P x)) =
            P ((σ v : Matrix (Fin d) (Fin d) k) *ᵥ P x) := by
          rw [map_add, map_sub, hPP, hPP, sub_self, add_zero]
        rw [← Matrix.mulVec_mulVec, hRv (u * v), hRv u, hRv v, hPy, hF2, map_mul, Units.val_mul,
          ← Matrix.mulVec_mulVec]
        abel }
  refine ⟨ρm.toHomUnits, fun t ht => Units.ext (matrix_eq_of_mulVec fun x => ?_), fun u => ?_⟩
  · show R t *ᵥ x = (1 : Matrix (Fin d) (Fin d) k) *ᵥ x
    rw [hRv, Matrix.one_mulVec]
    have h1 := hND t ht _ (hBD x)
    have h2 := hPright _ h1
    rw [map_sub, hPP, sub_eq_zero] at h2
    rw [h2, add_sub_cancel]
  · show (R u - (σ u : Matrix (Fin d) (Fin d) k)).rank ≤ 2 * β
    refine (rank_le_of_mulVec_mem _ D K₁ fun x hx => ?_).trans hdim
    rw [Matrix.sub_mulVec, hRv]
    have h1 := hPD x hx
    have h2 := hkey u x
    have h3 := hKinv u _ h1
    have e : P ((σ u : Matrix (Fin d) (Fin d) k) *ᵥ P x) + (x - P x) -
        (σ u : Matrix (Fin d) (Fin d) k) *ᵥ x =
        (P ((σ u : Matrix (Fin d) (Fin d) k) *ᵥ P x) - (σ u : Matrix (Fin d) (Fin d) k) *ᵥ P x) +
          (x - P x) - (σ u : Matrix (Fin d) (Fin d) k) *ᵥ (x - P x) := by
      rw [Matrix.mulVec_sub]
      abel
    rw [e]
    exact K₁.sub_mem (K₁.add_mem h2 h1) h3

theorem fg_abelian_exists_hom_rank_sub_le_all_char (k : Type*) [Field k] [IsAlgClosed k]
    (Γ : Type*) [AddCommGroup Γ] [AddGroup.FG Γ] (d r : ℕ) (f : Γ → GL (Fin d) k)
    (hf : ∀ x y, ((f (x + y) : Matrix (Fin d) (Fin d) k) - f x * f y).rank ≤ r) :
    ∃ ρ : Multiplicative Γ →* GL (Fin d) k,
      ∀ x, ((f x : Matrix (Fin d) (Fin d) k) - ρ (Multiplicative.ofAdd x)).rank ≤ 148616 * r := by
  classical
  have : Module.Finite ℤ Γ := Module.Finite.iff_addGroup_fg.2 inferInstance
  obtain ⟨s, q, hq⟩ := Module.Finite.exists_fin' ℤ Γ
  have hcore := exists_hom_near_on_finset_of_equiv (d := d) (k := k)
    (AddEquiv.prodUnique (M := Fin s → ℤ) (N := Unit)).symm 24769
    (fun H g hg0 hg S => exists_hom_near_on_finset (by simp) g hg0 H hg S)
  obtain ⟨σ, hσ⟩ := exists_hom_of_normalised 24769 (by norm_num) hcore r (fun u => f (q u))
    (fun x y => by rw [map_add]; exact hf _ _)
  let φ : Multiplicative (Fin s → ℤ) →* Multiplicative Γ :=
    AddMonoidHom.toMultiplicative q.toAddMonoidHom
  have hN : ∀ t ∈ φ.ker, ((σ t : Matrix (Fin d) (Fin d) k) - 1).rank ≤ 2 * 24769 * r + r := by
    intro t ht
    have h0 : q (Multiplicative.toAdd t) = 0 := by
      have := (MonoidHom.mem_ker).1 ht
      exact congrArg Multiplicative.toAdd this
    have h1 := hσ (Multiplicative.toAdd t)
    rw [h0, ofAdd_toAdd] at h1
    have h2 := rank_sub_one_le_of_defect f hf
    rw [rank_sub_comm] at h1
    exact (rank_sub_le_sub_add_sub _ (f 0 : Matrix (Fin d) (Fin d) k) _).trans (by omega)
  obtain ⟨ρ', hρ'N, hρ'⟩ := exists_hom_trivial_on φ.ker σ _ hN
  let φinv : Multiplicative Γ → Multiplicative (Fin s → ℤ) := fun z =>
    Multiplicative.ofAdd (Function.surjInv hq (Multiplicative.toAdd z))
  have hφ : Function.RightInverse φinv φ := fun z => by
    show Multiplicative.ofAdd (q (Function.surjInv hq (Multiplicative.toAdd z))) = z
    rw [Function.surjInv_eq hq, ofAdd_toAdd]
  let ρ := φ.liftOfRightInverse φinv hφ ⟨ρ', fun t ht => (MonoidHom.mem_ker).2 (hρ'N t ht)⟩
  refine ⟨ρ, fun x => ?_⟩
  set u := Function.surjInv hq x
  have hx : q u = x := Function.surjInv_eq hq x
  have hρx : ρ (Multiplicative.ofAdd x) = ρ' (Multiplicative.ofAdd u) := by
    have := MonoidHom.liftOfRightInverse_comp_apply φ φinv hφ
      ⟨ρ', fun t ht => (MonoidHom.mem_ker).2 (hρ'N t ht)⟩ (Multiplicative.ofAdd u)
    rw [← this]
    show ρ (Multiplicative.ofAdd x) = ρ (Multiplicative.ofAdd (q u))
    rw [hx]
  rw [hρx, ← hx]
  have h1 := hσ u
  have h2 := hρ' (Multiplicative.ofAdd u)
  rw [rank_sub_comm] at h2
  exact (rank_sub_le_sub_add_sub _ (σ (Multiplicative.ofAdd u) : Matrix (Fin d) (Fin d) k)
    _).trans (by omega)

end B0163
