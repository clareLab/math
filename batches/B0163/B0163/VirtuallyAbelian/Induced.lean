module

public import B0163.VirtuallyAbelian.Approx
public import B0163.Subspace.CommutingFamily
public import B0163.Rank.Basic
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Dimension.Finite

@[expose] public section

namespace B0163

open Module Matrix

variable {k : Type*} [Field k]

theorem exists_common_eigenvector_of_commute [IsAlgClosed k] {ι V : Type*} [AddCommGroup V]
    [Module k V] [FiniteDimensional k V] (T : ι → Module.End k V)
    (hT : ∀ i j, Commute (T i) (T j)) (W : Submodule k V) (hW : ∀ i, ∀ x ∈ W, T i x ∈ W)
    (hne : W ≠ ⊥) : ∃ w ∈ W, w ≠ 0 ∧ ∀ i, ∃ c : k, T i w = c • w := by
  classical
  obtain ⟨b, hbT, hspan, hli⟩ := exists_linearIndependent k (Set.range T)
  have hfin : b.Finite := hli.setFinite
  have : Fintype b := hfin.fintype
  have hidx : ∀ x : b, ∃ i, T i = x := fun x => hbT x.2
  choose idx hidx using hidx
  obtain ⟨w, hw, hw0, hws⟩ := exists_common_eigenvector T hT (Finset.univ.image idx) W hW hne
  refine ⟨w, hw, hw0, fun i => ?_⟩
  have hmem : T i ∈ Submodule.span k b := by
    rw [hspan]
    exact Submodule.subset_span ⟨i, rfl⟩
  have key : ∀ A ∈ Submodule.span k b, ∃ c : k, A w = c • w := by
    intro A hA
    induction hA using Submodule.span_induction with
    | mem A hA =>
      have h := hws (idx ⟨A, hA⟩) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      rwa [hidx] at h
    | zero => exact ⟨0, by simp⟩
    | add A B _ _ hA hB =>
      obtain ⟨c, hc⟩ := hA
      obtain ⟨c', hc'⟩ := hB
      exact ⟨c + c', by rw [LinearMap.add_apply, hc, hc', add_smul]⟩
    | smul a A _ hA =>
      obtain ⟨c, hc⟩ := hA
      exact ⟨a * c, by rw [LinearMap.smul_apply, hc, smul_smul]⟩
  exact key _ hmem

theorem finrank_range_sum_le {X Y ι : Type*} [AddCommGroup X] [Module k X] [AddCommGroup Y]
    [Module k Y] [FiniteDimensional k Y] (s : Finset ι) (φ : ι → X →ₗ[k] Y) :
    finrank k (LinearMap.range (∑ i ∈ s, φ i)) ≤ ∑ i ∈ s, finrank k (LinearMap.range (φ i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    have h0 : LinearMap.range (0 : X →ₗ[k] Y) = ⊥ := LinearMap.range_zero
    rw [h0, finrank_bot]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (finrank_range_add_le _ _).trans (by omega)

theorem finrank_range_pi_le {X Y ι : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup X]
    [Module k X] [AddCommGroup Y] [Module k Y] [FiniteDimensional k Y] (φ : ι → X →ₗ[k] Y) :
    finrank k (LinearMap.range (LinearMap.pi φ)) ≤ ∑ i, finrank k (LinearMap.range (φ i)) := by
  have h : LinearMap.pi φ = ∑ i, LinearMap.single k (fun _ : ι => Y) i ∘ₗ φ i := by
    refine LinearMap.ext fun x => funext fun j => ?_
    simp [Pi.single_apply]
  rw [h]
  exact (finrank_range_sum_le _ _).trans
    (Finset.sum_le_sum fun i _ => finrank_range_comp_le_left _ _)

variable {Γ : Type*} [Group Γ] (H : Subgroup Γ)

theorem out_inv_mul_mem (g : Γ) (q : Γ ⧸ H) : (g • q).out⁻¹ * (g * q.out) ∈ H := by
  rw [← QuotientGroup.eq, QuotientGroup.out_eq', ← smul_eq_mul,
    MulAction.Quotient.mk_smul_out]

noncomputable def cosetCocycle (g : Γ) (q : Γ ⧸ H) : H :=
  ⟨(g • q).out⁻¹ * (g * q.out), out_inv_mul_mem H g q⟩

theorem cosetCocycle_mul (g h : Γ) (q : Γ ⧸ H) :
    cosetCocycle H (g * h) q = cosetCocycle H g (h • q) * cosetCocycle H h q := by
  apply Subtype.ext
  simp only [cosetCocycle, Subgroup.coe_mul, mul_smul]
  group

theorem cosetCocycle_one (q : Γ ⧸ H) : cosetCocycle H 1 q = 1 := by
  apply Subtype.ext
  simp [cosetCocycle]

variable {d : ℕ} (σ : H →* GL (Fin d) k)

noncomputable def inducedMap (g : Γ) :
    ((Γ ⧸ H) → Fin d → k) →ₗ[k] ((Γ ⧸ H) → Fin d → k) :=
  LinearMap.pi fun q => (σ (cosetCocycle H g (g⁻¹ • q)) : Matrix (Fin d) (Fin d) k).mulVecLin ∘ₗ
    LinearMap.proj (g⁻¹ • q)

theorem inducedMap_apply (g : Γ) (v : (Γ ⧸ H) → Fin d → k) (q : Γ ⧸ H) :
    inducedMap H σ g v q =
      (σ (cosetCocycle H g (g⁻¹ • q)) : Matrix (Fin d) (Fin d) k) *ᵥ v (g⁻¹ • q) :=
  rfl

theorem inducedMap_mul (g h : Γ) :
    inducedMap H σ (g * h) = inducedMap H σ g ∘ₗ inducedMap H σ h := by
  refine LinearMap.ext fun v => funext fun q => ?_
  rw [LinearMap.comp_apply, inducedMap_apply, inducedMap_apply, inducedMap_apply, mulVec_mulVec,
    ← Units.val_mul, ← map_mul]
  have e : (g * h)⁻¹ • q = h⁻¹ • g⁻¹ • q := by rw [_root_.mul_inv_rev, mul_smul]
  rw [e, cosetCocycle_mul, smul_inv_smul]

theorem inducedMap_one : inducedMap H σ 1 = LinearMap.id := by
  refine LinearMap.ext fun v => funext fun q => ?_
  rw [inducedMap_apply, inv_one, one_smul, cosetCocycle_one, map_one, Units.val_one,
    one_mulVec]
  rfl

noncomputable def inducedRepresentation :
    Γ →* (((Γ ⧸ H) → Fin d → k) ≃ₗ[k] ((Γ ⧸ H) → Fin d → k)) where
  toFun g := LinearEquiv.ofLinearMap (inducedMap H σ g) (inducedMap H σ g⁻¹)
    (by rw [← inducedMap_mul, mul_inv_cancel, inducedMap_one])
    (by rw [← inducedMap_mul, inv_mul_cancel, inducedMap_one])
  map_one' := LinearEquiv.ext fun v => by
    show inducedMap H σ 1 v = v
    rw [inducedMap_one]
    rfl
  map_mul' g h := LinearEquiv.ext fun v => by
    show inducedMap H σ (g * h) v = inducedMap H σ g (inducedMap H σ h v)
    rw [inducedMap_mul]
    rfl

theorem inducedRepresentation_apply (g : Γ) (v : (Γ ⧸ H) → Fin d → k) :
    inducedRepresentation H σ g v = inducedMap H σ g v :=
  rfl

theorem rank_block_le (f : Γ → GL (Fin d) k) {r C : ℕ}
    (hf : ∀ x y, ((f (x * y) : Matrix (Fin d) (Fin d) k) - f x * f y).rank ≤ r)
    (τ : GL (Fin d) k) (s t t' g : Γ) (hs : t' * s = g * t)
    (hτ : ((f s : Matrix (Fin d) (Fin d) k) - τ).rank ≤ C * r) :
    ((τ : Matrix (Fin d) (Fin d) k) * ((f t)⁻¹ : GL (Fin d) k) -
      ((f t')⁻¹ : GL (Fin d) k) * f g).rank ≤ C * r + 2 * r := by
  set A : Matrix (Fin d) (Fin d) k := (f t' : Matrix (Fin d) (Fin d) k) with hA
  set S : Matrix (Fin d) (Fin d) k := (τ : Matrix (Fin d) (Fin d) k) - f s with hS
  set P : Matrix (Fin d) (Fin d) k := A * f s - f (t' * s) with hP
  set Q : Matrix (Fin d) (Fin d) k := (f (t' * s) : Matrix (Fin d) (Fin d) k) - f g * f t
    with hQ
  have e : A * ((τ : Matrix (Fin d) (Fin d) k) * ((f t)⁻¹ : GL (Fin d) k) -
      ((f t')⁻¹ : GL (Fin d) k) * f g) * f t = A * S + (P + Q) := by
    simp only [hA, hS, hP, hQ, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, Units.inv_mul,
      Matrix.mul_one, Units.mul_inv_cancel_left]
    abel
  rw [← rank_mul_units _ (f t), ← rank_units_mul (f t'), ← Matrix.mul_assoc, ← hA, e]
  have h1 := rank_add_le (A * S) (P + Q)
  have h2 := rank_add_le P Q
  have h3 : (A * S).rank ≤ C * r := by
    rw [hA, rank_units_mul, hS, rank_sub_comm]
    exact hτ
  have h4 : P.rank ≤ r := by
    rw [hP, rank_sub_comm]
    exact hf t' s
  have h5 : Q.rank ≤ r := by
    rw [hQ, hs]
    exact hf g t
  omega

variable [Fintype (Γ ⧸ H)]

noncomputable def cosetIntertwiner (f : Γ → GL (Fin d) k) :
    (Fin d → k) →ₗ[k] ((Γ ⧸ H) → Fin d → k) :=
  LinearMap.pi fun q => (((f q.out)⁻¹ : GL (Fin d) k) : Matrix (Fin d) (Fin d) k).mulVecLin

omit [Fintype (Γ ⧸ H)] in
theorem cosetIntertwiner_apply (f : Γ → GL (Fin d) k) (x : Fin d → k) (q : Γ ⧸ H) :
    cosetIntertwiner H f x q = (((f q.out)⁻¹ : GL (Fin d) k) : Matrix (Fin d) (Fin d) k) *ᵥ x :=
  rfl

omit [Fintype (Γ ⧸ H)] in
theorem cosetIntertwiner_injective (f : Γ → GL (Fin d) k) :
    Function.Injective (cosetIntertwiner H f) := by
  intro x y h
  have h1 := congrFun h (QuotientGroup.mk 1)
  change (((f (QuotientGroup.mk 1 : Γ ⧸ H).out)⁻¹ : GL (Fin d) k) :
    Matrix (Fin d) (Fin d) k) *ᵥ x = (((f (QuotientGroup.mk 1 : Γ ⧸ H).out)⁻¹ : GL (Fin d) k) :
    Matrix (Fin d) (Fin d) k) *ᵥ y at h1
  have h2 := congrArg (fun z => (f (QuotientGroup.mk 1 : Γ ⧸ H).out :
    Matrix (Fin d) (Fin d) k) *ᵥ z) h1
  simp only [mulVec_mulVec, Units.mul_inv, one_mulVec] at h2
  exact h2

theorem finrank_range_induced_sub_le (f : Γ → GL (Fin d) k) {r C : ℕ}
    (hf : ∀ x y, ((f (x * y) : Matrix (Fin d) (Fin d) k) - f x * f y).rank ≤ r)
    (hσ : ∀ s : H, ((f s : Matrix (Fin d) (Fin d) k) - σ s).rank ≤ C * r) (g : Γ) :
    finrank k (LinearMap.range ((inducedRepresentation H σ g :
      ((Γ ⧸ H) → Fin d → k) →ₗ[k] ((Γ ⧸ H) → Fin d → k)) ∘ₗ cosetIntertwiner H f -
        cosetIntertwiner H f ∘ₗ (f g : Matrix (Fin d) (Fin d) k).mulVecLin)) ≤
      Fintype.card (Γ ⧸ H) * (C * r + 2 * r) := by
  classical
  let B : Γ ⧸ H → Matrix (Fin d) (Fin d) k := fun q =>
    (σ (cosetCocycle H g (g⁻¹ • q)) : Matrix (Fin d) (Fin d) k) *
      ((f (g⁻¹ • q).out)⁻¹ : GL (Fin d) k) - ((f q.out)⁻¹ : GL (Fin d) k) * f g
  have hB : (inducedRepresentation H σ g : ((Γ ⧸ H) → Fin d → k) →ₗ[k] ((Γ ⧸ H) → Fin d → k)) ∘ₗ
      cosetIntertwiner H f - cosetIntertwiner H f ∘ₗ (f g : Matrix (Fin d) (Fin d) k).mulVecLin =
      LinearMap.pi fun q => (B q).mulVecLin := by
    refine LinearMap.ext fun x => funext fun q => ?_
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      inducedRepresentation_apply, Pi.sub_apply, LinearMap.pi_apply, Matrix.mulVecLin_apply,
      inducedMap_apply, cosetIntertwiner_apply, B, sub_mulVec, mulVec_mulVec]
  rw [hB]
  refine (finrank_range_pi_le _).trans ?_
  have hq : ∀ q : Γ ⧸ H, finrank k (LinearMap.range (B q).mulVecLin) ≤ C * r + 2 * r := by
    intro q
    refine rank_block_le f hf _ _ _ _ g ?_ (hσ _)
    simp only [cosetCocycle, smul_inv_smul, mul_inv_cancel_left]
  calc ∑ q, finrank k (LinearMap.range (B q).mulVecLin) ≤ ∑ _q : Γ ⧸ H, (C * r + 2 * r) :=
        Finset.sum_le_sum fun q _ => hq q
    _ = Fintype.card (Γ ⧸ H) * (C * r + 2 * r) := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

omit [Fintype (Γ ⧸ H)] in
theorem inducedRepresentation_commute (hcomm : ∀ x ∈ H, ∀ y ∈ H, x * y = y * x) (h₁ h₂ : H) :
    inducedRepresentation H σ h₁ * inducedRepresentation H σ h₂ =
      inducedRepresentation H σ h₂ * inducedRepresentation H σ h₁ := by
  rw [← map_mul, ← map_mul, hcomm _ h₁.2 _ h₂.2]

theorem exists_invariant_extension [IsAlgClosed k] (hcomm : ∀ x ∈ H, ∀ y ∈ H, x * y = y * x)
    (L₀ L : Submodule k ((Γ ⧸ H) → Fin d → k))
    (hL₀ : ∀ g, ∀ x ∈ L₀, inducedRepresentation H σ g x ∈ L₀)
    (hL : ∀ g, ∀ x ∈ L, inducedRepresentation H σ g x ∈ L) (hlt : L₀ < L) :
    ∃ M : Submodule k ((Γ ⧸ H) → Fin d → k),
      (∀ g, ∀ x ∈ M, inducedRepresentation H σ g x ∈ M) ∧ L₀ < M ∧ M ≤ L ∧
        finrank k M ≤ finrank k L₀ + Fintype.card (Γ ⧸ H) := by
  classical
  set π := inducedRepresentation H σ with hπ
  let T : H → Module.End k (((Γ ⧸ H) → Fin d → k) ⧸ L₀) := fun h =>
    L₀.mapQ L₀ (π h : ((Γ ⧸ H) → Fin d → k) →ₗ[k] ((Γ ⧸ H) → Fin d → k)) fun x hx => hL₀ h x hx
  have hT : ∀ i j, Commute (T i) (T j) := by
    intro i j
    show T i * T j = T j * T i
    refine Submodule.linearMap_qext L₀ (LinearMap.ext fun x => ?_)
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, mul_apply_eq_comp, T,
      Submodule.mapQ_apply, LinearEquiv.coe_coe]
    rw [← mul_apply_eq_comp, inducedRepresentation_commute H σ hcomm i j, mul_apply_eq_comp]
  set W := L.map L₀.mkQ with hWdef
  have hW : ∀ i, ∀ x ∈ W, T i x ∈ W := by
    rintro i _ ⟨y, hy, rfl⟩
    exact ⟨π i y, hL i y hy, rfl⟩
  obtain ⟨y, hyL, hyL₀⟩ := IsConcreteLE.exists_of_lt hlt
  have hne : W ≠ ⊥ := by
    intro h
    have : L₀.mkQ y ∈ W := Submodule.mem_map_of_mem hyL
    rw [h, Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at this
    exact hyL₀ this
  obtain ⟨w, ⟨v, hvL, rfl⟩, hw0, hwe⟩ := exists_common_eigenvector_of_commute T hT W hW hne
  have hvL₀ : v ∉ L₀ := fun h => hw0 (by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact h)
  have heig : ∀ h : H, ∃ c : k, π h v - c • v ∈ L₀ := by
    intro h
    obtain ⟨c, hc⟩ := hwe h
    refine ⟨c, ?_⟩
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul]
    rw [sub_eq_zero]
    exact hc
  set S := Submodule.span k (Set.range fun g : Γ => π g v) with hS
  set S' := Submodule.span k (Set.range fun q : Γ ⧸ H => π q.out v) with hS'
  refine ⟨L₀ ⊔ S, ?_, ?_, ?_, ?_⟩
  · intro g x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
    rw [map_add]
    refine Submodule.add_mem_sup (hL₀ g y hy) ?_
    have hle : S ≤ S.comap (π g : ((Γ ⧸ H) → Fin d → k) →ₗ[k] ((Γ ⧸ H) → Fin d → k)) := by
      rw [hS, Submodule.span_le]
      rintro _ ⟨g', rfl⟩
      show π g (π g' v) ∈ S
      rw [← mul_apply_eq_comp, ← map_mul]
      exact Submodule.subset_span ⟨g * g', rfl⟩
    exact hle hz
  · refine lt_of_le_of_ne le_sup_left fun h => hvL₀ ?_
    rw [h]
    refine Submodule.mem_sup_right (Submodule.subset_span ⟨1, ?_⟩)
    show π 1 v = v
    rw [map_one]
    rfl
  · refine sup_le hlt.le ?_
    rw [hS, Submodule.span_le]
    rintro _ ⟨g, rfl⟩
    exact hL g v hvL
  · have hle : L₀ ⊔ S ≤ L₀ ⊔ S' := by
      refine sup_le le_sup_left ?_
      rw [hS, Submodule.span_le]
      rintro _ ⟨g, rfl⟩
      set q : Γ ⧸ H := QuotientGroup.mk g
      have hmem : q.out⁻¹ * g ∈ H := by
        rw [← QuotientGroup.eq, QuotientGroup.out_eq']
      obtain ⟨c, hc⟩ := heig ⟨q.out⁻¹ * g, hmem⟩
      have e : π g v = c • π q.out v + π q.out (π (q.out⁻¹ * g) v - c • v) := by
        rw [map_sub, map_smul, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left]
        abel
      show π g v ∈ L₀ ⊔ S'
      rw [e, add_comm]
      refine Submodule.add_mem_sup (hL₀ _ _ hc) (S'.smul_mem c (Submodule.subset_span ⟨q, rfl⟩))
    have h1 := Submodule.finrank_mono hle
    have h2 := Submodule.finrank_add_le_finrank_add_finrank L₀ S'
    have h3 : finrank k S' ≤ Fintype.card (Γ ⧸ H) := finrank_range_le_card _
    omega

end B0163
