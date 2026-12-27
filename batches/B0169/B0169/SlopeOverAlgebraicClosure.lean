module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.Algebra.CharP.Reduced
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.FieldTheory.Finite.Basic
public import B0169.BilinearSlope
public import B0169.BilinearRestriction
public import B0169.QuadricBaseChange
public import B0169.SlopeRounding
public import B0169.MaximalRankCompression
public import B0169.AdaptedBasis

@[expose] public section

namespace B0169

open Module Submodule Matrix
open scoped TensorProduct

def SlopeOverAlgebraicClosure : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : Type) [AddCommGroup W] [Module (ZMod p) W]
    [FiniteDimensional (ZMod p) W] (B : Submodule (ZMod p) (W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p)),
    HasSlopeGT B 1280 →
      HasSlopeGT (Submodule.span (AlgebraicClosure (ZMod p))
        ((fun γ : LinearMap.BilinForm (ZMod p) W =>
          LinearMap.BilinForm.baseChange (AlgebraicClosure (ZMod p)) γ) '' (B : Set _))) 160

section Descent

variable {F : Type*} [Field F] {K L : Type*} [Field K] [Field L] [Algebra F K] [Algebra F L]
  {k n : ℕ}

theorem linearIndependent_of_map (ψ : L →+* K) {m : ℕ} {v : Fin m → Fin m → L}
    (hv : LinearIndependent K fun i => fun j => ψ (v i j)) : LinearIndependent L v := by
  rw [Fintype.linearIndependent_iff] at hv ⊢
  intro c hc i
  have h1 : ∑ i, ψ (c i) • (fun j => ψ (v i j)) = 0 := by
    funext j
    have := congrFun hc j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢
    have h2 := congrArg ψ this
    simpa [map_sum, map_mul] using h2
  have := hv _ h1 i
  exact (map_eq_zero ψ).1 this

noncomputable def descendBasis (ψ : L →+* K) {m : ℕ} (b : Basis (Fin m) K (Fin m → K))
    (v : Fin m → Fin m → L) (hv : ∀ i j, ψ (v i j) = b i j) : Basis (Fin m) L (Fin m → L) :=
  basisOfLinearIndependentOfCardEqFinrank' v
    (linearIndependent_of_map ψ (by
      have e : (fun i => fun j => ψ (v i j)) = ⇑b := funext fun i => funext fun j => hv i j
      rw [e]
      exact b.linearIndependent))
    (by rw [Fintype.card_fin, Module.finrank_fin_fun])

theorem coe_descendBasis (ψ : L →+* K) {m : ℕ} (b : Basis (Fin m) K (Fin m → K))
    (v : Fin m → Fin m → L) (hv : ∀ i j, ψ (v i j) = b i j) : ⇑(descendBasis ψ b v hv) = v := by
  unfold descendBasis
  rw [coe_basisOfLinearIndependentOfCardEqFinrank']

theorem dotProduct_specialise_ringHom (ψ : L →+* K)
    (hψ : ∀ t : F, ψ (algebraMap F L t) = algebraMap F K t)
    (T : Fin k → Matrix (Fin n) (Fin n) F) (c : Fin k → L) (u w : Fin n → L) :
    (fun j => ψ (u j)) ⬝ᵥ (specialise T (fun l => ψ (c l)) *ᵥ fun j => ψ (w j)) =
      ψ (u ⬝ᵥ (specialise T c *ᵥ w)) := by
  rw [specialise_map ψ hψ T c]
  simp only [dotProduct, mulVec, Matrix.map_apply, map_sum, map_mul]

theorem exists_isFeasible_of_ringHom (ψ : L →+* K)
    (hψ : ∀ t : F, ψ (algebraMap F L t) = algebraMap F K t)
    (T : Fin k → Matrix (Fin n) (Fin n) F) {κ c₀ : ℝ} (Φ : WeightedBases k n K)
    (hΦ : IsFeasible T κ c₀ Φ) (he : ∀ i j, ∃ a, ψ a = Φ.e i j)
    (hr : ∀ a j, ∃ x, ψ x = Φ.r a j) (hq : ∀ b j, ∃ x, ψ x = Φ.q b j) :
    ∃ Φ' : WeightedBases k n L, IsFeasible T κ c₀ Φ' := by
  choose ve hve using he
  choose vr hvr using hr
  choose vq hvq using hq
  refine ⟨⟨descendBasis ψ Φ.e ve hve, descendBasis ψ Φ.r vr hvr, descendBasis ψ Φ.q vq hvq,
    Φ.x, Φ.y, Φ.z⟩, ?_, hΦ.2.1, hΦ.2.2⟩
  intro i a b hlt
  show (descendBasis ψ Φ.r vr hvr a) ⬝ᵥ
    (specialise T (descendBasis ψ Φ.e ve hve i) *ᵥ descendBasis ψ Φ.q vq hvq b) = 0
  rw [coe_descendBasis, coe_descendBasis, coe_descendBasis]
  apply ψ.injective
  rw [map_zero, ← dotProduct_specialise_ringHom ψ hψ]
  have e1 : (fun j => ψ (vr a j)) = Φ.r a := funext (hvr a)
  have e2 : (fun l => ψ (ve i l)) = Φ.e i := funext (hve i)
  have e3 : (fun j => ψ (vq b j)) = Φ.q b := funext (hvq b)
  rw [e1, e2, e3]
  exact hΦ.1 i a b hlt

end Descent

theorem exists_finite_intermediateField (p : ℕ) [Fact p.Prime]
    (S : Finset (AlgebraicClosure (ZMod p))) :
    ∃ L : IntermediateField (ZMod p) (AlgebraicClosure (ZMod p)), Finite L ∧ ∀ x ∈ S, x ∈ L := by
  refine ⟨IntermediateField.adjoin (ZMod p) (S : Set (AlgebraicClosure (ZMod p))), ?_,
    fun x hx => IntermediateField.subset_adjoin _ _ hx⟩
  have : FiniteDimensional (ZMod p)
      (IntermediateField.adjoin (ZMod p) (S : Set (AlgebraicClosure (ZMod p)))) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  exact Finite.of_equiv _ (Module.finBasis (ZMod p) _).equivFun.toEquiv.symm

theorem exists_frobenius (p : ℕ) [Fact p.Prime] (L : Type*) [Field L] [Algebra (ZMod p) L]
    [Finite L] :
    ∃ σ : L ≃+* L, (∀ t : ZMod p, σ (algebraMap (ZMod p) L t) = algebraMap (ZMod p) L t) ∧
      ∀ a : L, σ a = a → ∃ t : ZMod p, algebraMap (ZMod p) L t = a := by
  classical
  have : CharP L p := charP_of_injective_algebraMap (algebraMap (ZMod p) L).injective p
  have hinj := frobenius_inj L p
  have hsurj : Function.Surjective (frobenius L p) := Finite.surjective_of_injective hinj
  have hp := (Fact.out : p.Prime)
  have hbij : Function.Bijective (frobenius L p) := ⟨hinj, hsurj⟩
  refine ⟨RingEquiv.ofBijective (frobenius L p) hbij, fun t => ?_, fun a ha => ?_⟩
  · rw [RingEquiv.ofBijective_apply, frobenius_def, ← map_pow, ZMod.pow_card]
  · rw [RingEquiv.ofBijective_apply, frobenius_def] at ha
    by_contra hne
    push Not at hne
    set f : Polynomial L := Polynomial.X * (Polynomial.X ^ (p - 1) - Polynomial.C 1)
    have hf : f ≠ 0 := mul_ne_zero Polynomial.X_ne_zero
      (Polynomial.X_pow_sub_C_ne_zero (by have := hp.two_le; omega) 1)
    have hdeg : f.natDegree ≤ p := by
      refine (Polynomial.natDegree_mul_le).trans ?_
      rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow_sub_C]
      have := hp.two_le
      omega
    have hroot : ∀ x : L, x ^ p = x → x ∈ f.roots := by
      intro x hx
      rw [Polynomial.mem_roots hf, Polynomial.IsRoot, Polynomial.eval_mul,
        Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
      have e : x ^ p = x * x ^ (p - 1) := by
        rw [← pow_succ']
        congr 1
        have := hp.two_le
        omega
      rw [mul_sub, mul_one, ← e, hx, sub_self]
    set Z := insert a (Finset.univ.image (algebraMap (ZMod p) L))
    have hZ : Z.val ⊆ f.roots := by
      intro x hx
      rw [Finset.mem_val, Finset.mem_insert, Finset.mem_image] at hx
      rcases hx with rfl | ⟨t, _, rfl⟩
      · exact hroot x ha
      · exact hroot _ (by rw [← map_pow, ZMod.pow_card])
    have hcard := Polynomial.card_le_degree_of_subset_roots hZ
    have hnot : a ∉ Finset.univ.image (algebraMap (ZMod p) L) := by
      intro h
      obtain ⟨t, _, ht⟩ := Finset.mem_image.1 h
      exact hne t ht
    rw [Finset.card_insert_of_notMem hnot,
      Finset.card_image_of_injective _ (algebraMap (ZMod p) L).injective, Finset.card_univ,
      ZMod.card] at hcard
    omega

theorem exists_rank_gt_of_slope (p : ℕ) [Fact p.Prime] {k n : ℕ}
    (T : Fin k → Matrix (Fin n) (Fin n) (ZMod p)) (C : ℕ) (hC : 0 < C)
    (hT : ∀ D : Submodule (ZMod p) (Fin k → ZMod p), D ≠ ⊥ →
      ∃ c ∈ D, 8 * C * finrank (ZMod p) D < (specialise T c).rank)
    (D : Submodule (AlgebraicClosure (ZMod p)) (Fin k → AlgebraicClosure (ZMod p)))
    (hD : D ≠ ⊥) : ∃ c ∈ D, C * finrank (AlgebraicClosure (ZMod p)) D < (specialise T c).rank := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨Φ, hΦ⟩ := exists_isFeasible_of_rank_le T C hC D hD hcon
  let S : Finset (AlgebraicClosure (ZMod p)) :=
    (Finset.univ.image fun ij : Fin k × Fin k => Φ.e ij.1 ij.2) ∪
      (Finset.univ.image fun ij : Fin n × Fin n => Φ.r ij.1 ij.2) ∪
        (Finset.univ.image fun ij : Fin n × Fin n => Φ.q ij.1 ij.2)
  obtain ⟨L, hLfin, hSL⟩ := exists_finite_intermediateField p S
  have hmem : ∀ x ∈ S, ∃ a : L, (L.val : L →+* AlgebraicClosure (ZMod p)) a = x :=
    fun x hx => ⟨⟨x, hSL x hx⟩, rfl⟩
  obtain ⟨Φ', hΦ'⟩ := exists_isFeasible_of_ringHom (F := ZMod p)
    (L.val : L →+* AlgebraicClosure (ZMod p)) (fun t => L.val.commutes t) T Φ hΦ
    (fun i j => hmem _ (by simp [S]))
    (fun a j => hmem _ (by simp [S]))
    (fun b j => hmem _ (by simp [S]))
  obtain ⟨σ, hσ, hfix⟩ := exists_frobenius p L
  have hκ : (0 : ℝ) < 1 / (4 * C) := by positivity
  obtain ⟨Ψ, hΨ, hΨσ⟩ := exists_isFeasible_sameFlags_conj σ hσ T hκ _ hΦ'
  exact false_of_isFeasible T C hC hT σ hfix Ψ hΨ hΨσ

theorem specialise_self {F : Type*} [Field F] {k n : ℕ} (T : Fin k → Matrix (Fin n) (Fin n) F)
    (c : Fin k → F) : specialise T c = ∑ l, c l • T l := by
  ext i j
  simp [specialise, Matrix.sum_apply]

section Translation

variable {F : Type*} [Field F] {W : Type*} [AddCommGroup W] [Module F W]
  {B : Submodule F (W →ₗ[F] W →ₗ[F] F)} {k n : ℕ}

theorem matrixSlope_of_hasSlopeGT {L : ℕ} (hB : HasSlopeGT B L)
    {β : Fin k → (W →ₗ[F] W →ₗ[F] F)} (hβ : LinearIndependent F β) (hβB : ∀ l, β l ∈ B)
    (w : Basis (Fin n) F W) (D' : Submodule F (Fin k → F)) (hD' : D' ≠ ⊥) :
    ∃ c ∈ D', L * finrank F D' < (specialise (fun l => bilinearMatrix w w (β l)) c).rank := by
  classical
  have hΓF := linearIndependent_iff_injective_fintypeLinearCombination.1 hβ
  have hDB : D'.map (Fintype.linearCombination F β) ≤ B := by
    rintro _ ⟨c, _, rfl⟩
    rw [Fintype.linearCombination_apply]
    exact B.sum_mem fun l _ => B.smul_mem _ (hβB l)
  have hfin : finrank F (D'.map (Fintype.linearCombination F β)) = finrank F D' :=
    (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hΓF D')).symm
  have hD0 : D'.map (Fintype.linearCombination F β) ≠ ⊥ := by
    intro h
    apply hD'
    have h1 : finrank F (D'.map (Fintype.linearCombination F β)) = 0 := by
      rw [h]
      exact finrank_bot F _
    exact Submodule.finrank_eq_zero.1 (by omega)
  obtain ⟨γ, hγ, hrk⟩ := hB _ hDB hD0
  obtain ⟨c, hc, rfl⟩ := Submodule.mem_map.1 hγ
  refine ⟨c, hc, ?_⟩
  rw [hfin] at hrk
  rw [specialise_self, ← bilinearMatrix_sum, rank_bilinearMatrix,
    ← Fintype.linearCombination_apply]
  exact hrk

variable (K : Type*) [Field K] [Algebra F K]

noncomputable def baseChangeForms (β : Fin k → LinearMap.BilinForm F W) :
    Fin k → LinearMap.BilinForm K (K ⊗[F] W) :=
  fun l => LinearMap.BilinForm.baseChange K (β l)

variable {K}

theorem baseChange_apply_baseChange (w : Basis (Fin n) F W) (γ : LinearMap.BilinForm F W)
    (i j : Fin n) :
    LinearMap.BilinForm.baseChange K γ (w.baseChange K i) (w.baseChange K j) =
      algebraMap F K (γ (w i) (w j)) := by
  simp [Basis.baseChange_apply, Algebra.smul_def]

theorem linearCombination_baseChangeForms_apply (β : Fin k → LinearMap.BilinForm F W)
    (w : Basis (Fin n) F W) (c : Fin k → K) (i j : Fin n) :
    (Fintype.linearCombination K (baseChangeForms K β)) c (w.baseChange K i)
        (w.baseChange K j) =
      ∑ l, c l * algebraMap F K (β l (w i) (w j)) := by
  rw [Fintype.linearCombination_apply]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun l _ => by rw [baseChangeForms, baseChange_apply_baseChange]

theorem baseChange_mem_range (β : Fin k → LinearMap.BilinForm F W) (w : Basis (Fin n) F W)
    {γ : LinearMap.BilinForm F W} (c : Fin k → F) (hγ : γ = ∑ l, c l • β l) :
    LinearMap.BilinForm.baseChange K γ ∈
      LinearMap.range (Fintype.linearCombination K (baseChangeForms K β)) := by
  refine ⟨fun l => algebraMap F K (c l), ?_⟩
  refine LinearMap.BilinForm.ext_basis (w.baseChange K) fun i j => ?_
  rw [linearCombination_baseChangeForms_apply, baseChange_apply_baseChange]
  have hγij := congrArg (fun δ : LinearMap.BilinForm F W => δ (w i) (w j)) hγ
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at hγij
  rw [hγij, map_sum]
  exact Finset.sum_congr rfl fun l _ => by rw [map_mul]

theorem bilinearMatrix_linearCombination_baseChangeForms (β : Fin k → LinearMap.BilinForm F W)
    (w : Basis (Fin n) F W) (c : Fin k → K) :
    bilinearMatrix (w.baseChange K) (w.baseChange K)
        (Fintype.linearCombination K (baseChangeForms K β) c) =
      specialise (fun l => bilinearMatrix w w (β l)) c := by
  ext i j
  rw [show bilinearMatrix (w.baseChange K) (w.baseChange K)
      (Fintype.linearCombination K (baseChangeForms K β) c) i j =
    (Fintype.linearCombination K (baseChangeForms K β) c) (w.baseChange K i)
      (w.baseChange K j) from rfl, linearCombination_baseChangeForms_apply]
  simp [specialise, Matrix.sum_apply, bilinearMatrix]

theorem hasSlopeGT_span_baseChange {L : ℕ} {β : Fin k → (W →ₗ[F] W →ₗ[F] F)}
    (hβ : LinearIndependent F β) (hspan : ∀ γ ∈ B, ∃ c : Fin k → F, γ = ∑ l, c l • β l)
    (w : Basis (Fin n) F W)
    (hK : ∀ D' : Submodule K (Fin k → K), D' ≠ ⊥ → ∃ c ∈ D', L * finrank K D' <
      (specialise (fun l => bilinearMatrix w w (β l)) c).rank) :
    HasSlopeGT (Submodule.span K ((fun γ : LinearMap.BilinForm F W =>
      LinearMap.BilinForm.baseChange K γ) '' (B : Set _))) L := by
  classical
  intro D hDspan hD0
  have hΓK := linearIndependent_iff_injective_fintypeLinearCombination.1
    (linearIndependent_baseChange (K := K) hβ)
  have hDle : D ≤ LinearMap.range (Fintype.linearCombination K (baseChangeForms K β)) := by
    refine hDspan.trans (Submodule.span_le.2 ?_)
    rintro _ ⟨γ, hγ, rfl⟩
    obtain ⟨c, hc⟩ := hspan γ hγ
    exact baseChange_mem_range β w c hc
  have hmap : (D.comap (Fintype.linearCombination K (baseChangeForms K β))).map
      (Fintype.linearCombination K (baseChangeForms K β)) = D := by
    refine le_antisymm (Submodule.map_comap_le _ _) fun x hx => ?_
    obtain ⟨c, rfl⟩ := hDle hx
    exact ⟨c, hx, rfl⟩
  have hfin : finrank K (D.comap (Fintype.linearCombination K (baseChangeForms K β))) =
      finrank K D := by
    conv_rhs => rw [← hmap]
    exact LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hΓK _)
  have hD'0 : D.comap (Fintype.linearCombination K (baseChangeForms K β)) ≠ ⊥ := by
    intro h
    apply hD0
    rw [← hmap, h, Submodule.map_bot]
  obtain ⟨c, hc, hrk⟩ := hK _ hD'0
  refine ⟨_, hc, ?_⟩
  rw [← rank_bilinearMatrix (w.baseChange K) (w.baseChange K),
    bilinearMatrix_linearCombination_baseChangeForms, ← hfin]
  exact hrk

end Translation

theorem slopeOverAlgebraicClosure : SlopeOverAlgebraicClosure := by
  intro p _ W _ _ _ B hB
  obtain ⟨b, _, _, β, hβB, hβ, hspan, -⟩ :=
    exists_adapted_family (M := W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p) ⊥ ⊥ B bot_le bot_le
  refine hasSlopeGT_span_baseChange hβ hspan (Module.finBasis (ZMod p) W)
    fun D' hD' => exists_rank_gt_of_slope p _ 160 (by norm_num) (fun D hD => ?_) D' hD'
  obtain ⟨c, hc, h⟩ := matrixSlope_of_hasSlopeGT hB hβ hβB (Module.finBasis (ZMod p) W) D hD
  exact ⟨c, hc, by omega⟩

end B0169
