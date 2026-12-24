module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RepresentationTheory.Intertwining
public import Mathlib.GroupTheory.Coset.Card
public import B0100.Statements.Main
public import B0100.Basic
public import Mathlib.Tactic.Group

@[expose] public section

namespace B0100

open Matrix

variable {G : Type} [Group G]

section Kernels

variable {X Y : Type} [MulAction G X] [MulAction G Y] [Fintype X] [Fintype Y]
  [DecidableEq X] [DecidableEq Y]

noncomputable def functionEquiv (X : Type) [Fintype X] : MonoidAlgebra ℤ X ≃ₗ[ℤ] (X → ℤ) :=
  (MonoidAlgebra.coeffLinearEquiv ℤ).trans (Finsupp.linearEquivFunOnFinite ℤ ℤ X)

omit [DecidableEq X] in
theorem functionEquiv_apply (v : MonoidAlgebra ℤ X) (x : X) :
    functionEquiv X v x = v.coeff x := rfl

omit [DecidableEq X] in
theorem functionEquiv_ofMulAction (g : G) (v : MonoidAlgebra ℤ X) :
    functionEquiv X (Representation.ofMulAction ℤ G X g v) =
      fun x => functionEquiv X v (g⁻¹ • x) := by
  ext x
  simp [functionEquiv_apply, Representation.coeff_ofMulAction]

omit [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem mulVec_comp_smul (k : Matrix Y X ℤ) (hk : ∀ (g : G) y x, k (g • y) (g • x) = k y x)
    (g : G) (f : X → ℤ) :
    k *ᵥ (fun x => f (g⁻¹ • x)) = fun y => (k *ᵥ f) (g⁻¹ • y) := by
  ext y
  simp only [mulVec, dotProduct]
  rw [← Equiv.sum_comp (MulAction.toPerm g)]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [MulAction.toPerm_apply, inv_smul_smul]
  rw [← hk g⁻¹ y (g • x), inv_smul_smul]

theorem nonempty_equiv_of_matrix (k : Matrix Y X ℤ) (k' : Matrix X Y ℤ)
    (hk : ∀ (g : G) y x, k (g • y) (g • x) = k y x) (hkk : k' * k = 1) (hkk' : k * k' = 1) :
    Nonempty ((Representation.ofMulAction ℤ G X).Equiv (Representation.ofMulAction ℤ G Y)) := by
  let L : (X → ℤ) ≃ₗ[ℤ] (Y → ℤ) := LinearEquiv.ofLinearMap (Matrix.toLin' k) (Matrix.toLin' k')
    (by rw [← Matrix.toLin'_mul, hkk', Matrix.toLin'_one])
    (by rw [← Matrix.toLin'_mul, hkk, Matrix.toLin'_one])
  let e := (functionEquiv X).trans (L.trans (functionEquiv Y).symm)
  refine ⟨Representation.Equiv.mk e fun g => ?_⟩
  have he : ∀ w, functionEquiv Y (e w) = k *ᵥ functionEquiv X w := by
    intro w
    simp only [e, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
    rfl
  apply LinearMap.ext
  intro v
  apply (functionEquiv Y).injective
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply]
  rw [he, functionEquiv_ofMulAction, functionEquiv_ofMulAction, he]
  exact mulVec_comp_smul k hk g _

omit [Fintype Y] [DecidableEq Y] in
theorem toMatrix'_smul (Ψ : (X → ℤ) →ₗ[ℤ] (Y → ℤ))
    (hΨ : ∀ (g : G) f, Ψ (fun x => f (g⁻¹ • x)) = fun y => Ψ f (g⁻¹ • y)) (g : G) (y : Y)
    (x : X) : LinearMap.toMatrix' Ψ (g • y) (g • x) = LinearMap.toMatrix' Ψ y x := by
  rw [LinearMap.toMatrix'_apply, LinearMap.toMatrix'_apply]
  have : (Pi.single (g • x) (1 : ℤ) : X → ℤ) =
      fun x' => (Pi.single x (1 : ℤ) : X → ℤ) (g⁻¹ • x') := by
    ext x'
    simp only [Pi.single_apply, inv_smul_eq_iff]
  rw [this, hΨ g]
  simp only [inv_smul_smul]

theorem exists_matrix_of_equiv
    (φ : (Representation.ofMulAction ℤ G X).Equiv (Representation.ofMulAction ℤ G Y)) :
    ∃ (k : Matrix Y X ℤ) (k' : Matrix X Y ℤ), (∀ (g : G) y x, k (g • y) (g • x) = k y x) ∧
      (∀ (g : G) x y, k' (g • x) (g • y) = k' x y) ∧ k' * k = 1 ∧ k * k' = 1 := by
  let E := φ.toLinearEquiv
  have hE : ∀ (g : G) v, E (Representation.ofMulAction ℤ G X g v) =
      Representation.ofMulAction ℤ G Y g (E v) := fun g v =>
    LinearMap.congr_fun (φ.toIntertwiningMap.isIntertwining' g) v
  let Φ : (X → ℤ) ≃ₗ[ℤ] (Y → ℤ) := (functionEquiv X).symm.trans (E.trans (functionEquiv Y))
  have hΦ : ∀ (g : G) f, Φ (fun x => f (g⁻¹ • x)) = fun y => Φ f (g⁻¹ • y) := by
    intro g f
    have h1 : (functionEquiv X).symm (fun x => f (g⁻¹ • x)) =
        Representation.ofMulAction ℤ G X g ((functionEquiv X).symm f) := by
      apply (functionEquiv X).injective
      rw [functionEquiv_ofMulAction, LinearEquiv.apply_symm_apply,
        LinearEquiv.apply_symm_apply]
    simp only [Φ, LinearEquiv.trans_apply, h1, hE, functionEquiv_ofMulAction]
  have hΦ' : ∀ (g : G) f, Φ.symm (fun y => f (g⁻¹ • y)) = fun x => Φ.symm f (g⁻¹ • x) := by
    intro g f
    apply Φ.injective
    rw [hΦ, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  refine ⟨LinearMap.toMatrix' Φ.toLinearMap, LinearMap.toMatrix' Φ.symm.toLinearMap,
    toMatrix'_smul _ hΦ, toMatrix'_smul _ hΦ', ?_, ?_⟩
  · rw [← LinearMap.toMatrix'_comp]
    convert LinearMap.toMatrix'_id
    ext f
    simp
  · rw [← LinearMap.toMatrix'_comp]
    convert LinearMap.toMatrix'_id
    ext f
    simp

theorem integrallyEquivalent_iff_matrix (H₁ H₂ : Subgroup G) [Fintype (G ⧸ H₁)]
    [Fintype (G ⧸ H₂)] [DecidableEq (G ⧸ H₁)] [DecidableEq (G ⧸ H₂)] :
    IntegrallyEquivalent H₁ H₂ ↔ ∃ (k : Matrix (G ⧸ H₂) (G ⧸ H₁) ℤ)
      (k' : Matrix (G ⧸ H₁) (G ⧸ H₂) ℤ), (∀ (g : G) y x, k (g • y) (g • x) = k y x) ∧
        (∀ (g : G) x y, k' (g • x) (g • y) = k' x y) ∧ k' * k = 1 ∧ k * k' = 1 := by
  constructor
  · rintro ⟨φ⟩
    exact exists_matrix_of_equiv φ
  · rintro ⟨k, k', hk, -, h1, h2⟩
    exact nonempty_equiv_of_matrix k k' hk h1 h2

omit [Fintype X] [DecidableEq X] [DecidableEq Y] in
theorem mul_smul_invariant {Z : Type} [MulAction G Z] [Fintype Z] (k : Matrix Y X ℤ)
    (k' : Matrix Z Y ℤ) (hk : ∀ (g : G) y x, k (g • y) (g • x) = k y x)
    (hk' : ∀ (g : G) z y, k' (g • z) (g • y) = k' z y) (g : G) (z : Z) (x : X) :
    (k' * k) (g • z) (g • x) = (k' * k) z x := by
  simp only [Matrix.mul_apply]
  rw [← Equiv.sum_comp (MulAction.toPerm g)]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [MulAction.toPerm_apply, hk, hk']

end Kernels

section Cosets

theorem eq_one_of_column (A : Subgroup G) [Fintype (G ⧸ A)] [DecidableEq (G ⧸ A)]
    (K : Matrix (G ⧸ A) (G ⧸ A) ℤ) (hK : ∀ (g : G) y x, K (g • y) (g • x) = K y x)
    (h : ∀ y, K y ((1 : G) : G ⧸ A) = if y = ((1 : G) : G ⧸ A) then 1 else 0) : K = 1 := by
  ext y x
  induction x using QuotientGroup.induction_on with
  | H c =>
  have e1 := hK c⁻¹ y (c : G ⧸ A)
  rw [smul_coe, inv_mul_cancel, h] at e1
  rw [← e1, Matrix.one_apply]
  congr 1
  apply propext
  constructor
  · intro hy
    rw [← smul_inv_smul c y, hy, smul_coe, mul_one]
  · intro hy
    rw [hy, smul_coe, inv_mul_cancel]

variable [Fintype G]

def BiInvariant (B A : Subgroup G) (F : G → ℤ) : Prop :=
  ∀ b ∈ B, ∀ a ∈ A, ∀ g, F (b * g * a) = F g

noncomputable def convolution (F₁ F₂ : G → ℤ) (s : G) : ℤ := ∑ t, F₁ t * F₂ (t⁻¹ * s)

open Classical in
noncomputable def indicator (H : Subgroup G) (s : G) : ℤ := if s ∈ H then 1 else 0

noncomputable def cosetKernel (B A : Subgroup G) (F : G → ℤ) : Matrix (G ⧸ B) (G ⧸ A) ℤ :=
  fun y x => F (y.out⁻¹ * x.out)

variable {B A : Subgroup G} {F F' : G → ℤ}

omit [Fintype G] in
theorem cosetKernel_mk (hF : BiInvariant B A F) (g g' : G) :
    cosetKernel B A F (g : G ⧸ B) (g' : G ⧸ A) = F (g⁻¹ * g') := by
  obtain ⟨b, hb⟩ := QuotientGroup.mk_out_eq_mul B g
  obtain ⟨a, ha⟩ := QuotientGroup.mk_out_eq_mul A g'
  simp only [cosetKernel, hb, ha, mul_inv_rev, mul_assoc]
  have := hF (b : G)⁻¹ (B.inv_mem b.2) a a.2 (g⁻¹ * g')
  simpa [mul_assoc] using this

omit [Fintype G] in
theorem cosetKernel_smul (hF : BiInvariant B A F) (s : G) (y : G ⧸ B) (x : G ⧸ A) :
    cosetKernel B A F (s • y) (s • x) = cosetKernel B A F y x := by
  induction y using QuotientGroup.induction_on with
  | H g =>
  induction x using QuotientGroup.induction_on with
  | H g' =>
  rw [smul_coe, smul_coe, cosetKernel_mk hF,
    cosetKernel_mk hF]
  congr 1
  group

open Classical in
theorem sum_quotient (C : Subgroup G) [Fintype (G ⧸ C)] (φ : G ⧸ C → ℤ) :
    ∑ s : G, φ s = Nat.card C * ∑ y, φ y := by
  rw [Finset.sum_comp, Finset.mul_sum]
  have himg : Finset.univ.image (fun s : G => (s : G ⧸ C)) = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro y
    induction y using QuotientGroup.induction_on with
    | H g => exact Finset.mem_image.mpr ⟨g, Finset.mem_univ _, rfl⟩
  rw [himg]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [nsmul_eq_mul]
  congr 1
  induction y using QuotientGroup.induction_on with
  | H g =>
  have e : {s : G // (s : G ⧸ C) = g} ≃ C :=
    { toFun := fun s => ⟨g⁻¹ * s, QuotientGroup.eq.mp s.2.symm⟩
      invFun := fun c => ⟨g * c, by
        rw [QuotientGroup.eq]
        simp⟩
      left_inv := fun s => by simp
      right_inv := fun c => by simp }
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_congr e]

theorem cosetKernel_mul [Fintype (G ⧸ B)] (hF : BiInvariant B A F) (hF' : BiInvariant A B F')
    (a c : G) : (Nat.card B : ℤ) * (cosetKernel A B F' * cosetKernel B A F) a c =
      convolution F' F (a⁻¹ * c) := by
  rw [Matrix.mul_apply, ← sum_quotient B (fun y => cosetKernel A B F' (a : G ⧸ A) y *
    cosetKernel B A F y (c : G ⧸ A))]
  simp only [cosetKernel_mk hF, cosetKernel_mk hF', convolution]
  rw [← Equiv.sum_comp (Equiv.mulLeft a)]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp [mul_assoc]

omit [Fintype G] in
theorem indicator_eq (H : Subgroup G) [DecidableEq (G ⧸ H)] (a c : G) :
    indicator H (a⁻¹ * c) = (1 : Matrix (G ⧸ H) (G ⧸ H) ℤ) a c := by
  rw [indicator, Matrix.one_apply]
  congr 1
  exact propext QuotientGroup.eq.symm

theorem cosetKernel_mul_eq_one [Fintype (G ⧸ B)] [DecidableEq (G ⧸ A)]
    (hF : BiInvariant B A F) (hF' : BiInvariant A B F')
    (h : ∀ s, convolution F' F s = Nat.card B * indicator A s) :
    cosetKernel A B F' * cosetKernel B A F = 1 := by
  ext x z
  induction x using QuotientGroup.induction_on with
  | H a =>
  induction z using QuotientGroup.induction_on with
  | H c =>
  have e := cosetKernel_mul hF hF' a c
  rw [h, indicator_eq] at e
  exact mul_left_cancel₀ (by exact_mod_cast Nat.card_pos.ne') e

omit [Fintype G] in
theorem biInvariant_of_kernel (k : Matrix (G ⧸ B) (G ⧸ A) ℤ)
    (hk : ∀ (g : G) y x, k (g • y) (g • x) = k y x) :
    BiInvariant B A (fun g => k ((1 : G) : G ⧸ B) (g : G ⧸ A)) := by
  intro b hb a ha g
  have e1 : ((b * g * a : G) : G ⧸ A) = b • (g : G ⧸ A) := by
    rw [smul_coe, QuotientGroup.eq]
    simpa [mul_assoc] using ha
  have e2 : ((1 : G) : G ⧸ B) = b • ((1 : G) : G ⧸ B) := by
    rw [smul_coe, QuotientGroup.eq]
    simpa using hb
  simp only
  rw [e1, e2, hk, ← e2]

omit [Fintype G] in
theorem kernel_eq_cosetKernel (k : Matrix (G ⧸ B) (G ⧸ A) ℤ)
    (hk : ∀ (g : G) y x, k (g • y) (g • x) = k y x) :
    k = cosetKernel B A (fun g => k ((1 : G) : G ⧸ B) (g : G ⧸ A)) := by
  ext y x
  induction y using QuotientGroup.induction_on with
  | H g =>
  induction x using QuotientGroup.induction_on with
  | H g' =>
  rw [cosetKernel_mk (biInvariant_of_kernel k hk), ← hk g⁻¹, smul_coe,
    smul_coe, inv_mul_cancel]

theorem convolution_of_kernel [Fintype (G ⧸ B)] [DecidableEq (G ⧸ A)]
    (k : Matrix (G ⧸ B) (G ⧸ A) ℤ) (k' : Matrix (G ⧸ A) (G ⧸ B) ℤ)
    (hk : ∀ (g : G) y x, k (g • y) (g • x) = k y x)
    (hk' : ∀ (g : G) x y, k' (g • x) (g • y) = k' x y) (h : k' * k = 1) (s : G) :
    convolution (fun g : G => k' ((1 : G) : G ⧸ A) (g : G ⧸ B))
      (fun g : G => k ((1 : G) : G ⧸ B) (g : G ⧸ A)) s = Nat.card B * indicator A s := by
  have e := cosetKernel_mul (biInvariant_of_kernel k hk) (biInvariant_of_kernel k' hk') 1 s
  rw [← kernel_eq_cosetKernel k hk, ← kernel_eq_cosetKernel k' hk', h, ← indicator_eq, inv_one,
    one_mul] at e
  exact e.symm

theorem integrallyEquivalent_iff_convolution (H₁ H₂ : Subgroup G) :
    IntegrallyEquivalent H₁ H₂ ↔ ∃ F F' : G → ℤ, BiInvariant H₂ H₁ F ∧ BiInvariant H₁ H₂ F' ∧
      (∀ s, convolution F' F s = Nat.card H₂ * indicator H₁ s) ∧
      (∀ s, convolution F F' s = Nat.card H₁ * indicator H₂ s) := by
  classical
  rw [integrallyEquivalent_iff_matrix]
  constructor
  · rintro ⟨k, k', hk, hk', h1, h2⟩
    exact ⟨_, _, biInvariant_of_kernel k hk, biInvariant_of_kernel k' hk',
      convolution_of_kernel k k' hk hk' h1, convolution_of_kernel k' k hk' hk h2⟩
  · rintro ⟨F, F', hF, hF', h1, h2⟩
    exact ⟨cosetKernel H₂ H₁ F, cosetKernel H₁ H₂ F', cosetKernel_smul hF,
      cosetKernel_smul hF', cosetKernel_mul_eq_one hF hF' h1, cosetKernel_mul_eq_one hF' hF h2⟩

end Cosets

end B0100
