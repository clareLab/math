module

public import B0160.Image.Basic
public import Mathlib.Algebra.Module.Projective
public import Mathlib.Data.Set.Prod
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.LocalRing.Module

@[expose] public section

namespace B0160

open Matrix Function Statements
open scoped Kronecker

variable (S : Type*) {S' : Type*} [CommRing S] [CommRing S'] [Algebra S S'] {D : Type*}
  [Fintype D]

noncomputable def imageFinrank (P : Matrix D D S') : ℕ :=
  Module.finrank S (LinearMap.range (P.mulVecLin.restrictScalars S))

variable {S}

theorem natCard_range_piMap {R : Type*} [CommRing R] {α β : Type*} [Fintype β]
    (T : Matrix α β R) (w : ℕ) :
    Nat.card (Set.range fun t : Fin w → β → R => fun i => T *ᵥ t i) =
      Nat.card (Set.range T.mulVec) ^ w := by
  rw [show (fun t : Fin w → β → R => fun i => T *ᵥ t i) = Pi.map fun _ => T.mulVec from rfl,
    Set.range_piMap, Nat.card_congr (Equiv.Set.univPi _), Nat.card_pi]
  simp

theorem kronecker_map_mulVec_apply {α β : Type*} [Fintype β] (P : Matrix D D S')
    (Δ : Matrix α β S) (u : D × β → S') (d : D) (a : α) :
    ((P ⊗ₖ Δ.map (algebraMap S S')) *ᵥ u) (d, a) =
      ∑ b, algebraMap S S' (Δ a b) * (P *ᵥ fun e => u (e, b)) d := by
  simp only [Matrix.mulVec, dotProduct, Matrix.kronecker_apply, Matrix.map_apply,
    Fintype.sum_prod_type, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun e _ => by ring

variable [IsLocalRing S] [Module.Free S S'] [Module.Finite S S']

theorem free_range_of_idempotent {P : Matrix D D S'} (hP : P * P = P) :
    Module.Free S (LinearMap.range (P.mulVecLin.restrictScalars S)) := by
  set f := P.mulVecLin.restrictScalars S
  have hs : f.rangeRestrict ∘ₗ (LinearMap.range f).subtype = LinearMap.id := by
    refine LinearMap.ext fun y => ?_
    obtain ⟨y, hy⟩ := y
    obtain ⟨v, rfl⟩ := LinearMap.mem_range.1 hy
    apply Subtype.ext
    simp [f, Matrix.mulVec_mulVec, hP]
  have : Module.Projective S (LinearMap.range f) := Module.Projective.of_split _ _ hs
  exact Module.free_of_flat_of_isLocalRing

theorem natCard_range_of_idempotent {P : Matrix D D S'} (hP : P * P = P) :
    Nat.card (LinearMap.range (P.mulVecLin.restrictScalars S)) =
      Nat.card S ^ imageFinrank S P := by
  have := free_range_of_idempotent (S := S) hP
  rw [Nat.card_congr (Module.finBasis S _).equivFun.toEquiv, Nat.card_fun,
    Nat.card_eq_fintype_card (α := Fin _), Fintype.card_fin]
  rfl

theorem natCard_range_kronecker {α β : Type*} [Fintype α] [Fintype β] {P : Matrix D D S'}
    (hP : P * P = P) (Δ : Matrix α β S) :
    Nat.card (Set.range (P ⊗ₖ Δ.map (algebraMap S S')).mulVec) =
      Nat.card (Set.range Δ.mulVec) ^ imageFinrank S P := by
  have := free_range_of_idempotent (S := S) hP
  set M := LinearMap.range (P.mulVecLin.restrictScalars S)
  set e := (Module.finBasis S M).equivFun
  set π := (P.mulVecLin.restrictScalars S).rangeRestrict
  let σ : (D × β → S') → Fin (imageFinrank S P) → β → S :=
    fun u i b => e (π fun d => u (d, b)) i
  let ι : (Fin (imageFinrank S P) → α → S) → D × α → S' :=
    fun y p => (e.symm (fun i => y i p.2) : D → S') p.1
  have hσ : Surjective σ := by
    intro t
    choose v hv using fun b => LinearMap.surjective_rangeRestrict
      (P.mulVecLin.restrictScalars S) (e.symm fun i => t i b)
    refine ⟨fun p => v p.2 p.1, funext fun i => funext fun b => ?_⟩
    change e (π (v b)) i = t i b
    rw [hv b, e.apply_symm_apply]
  have hι : Injective ι := by
    intro y y' h
    have h' : ∀ a, e.symm (fun i => y i a) = e.symm (fun i => y' i a) := fun a =>
      Subtype.ext (funext fun d => congrFun h (d, a))
    funext i a
    exact congrFun (e.symm.injective (h' a)) i
  have hmul : (P ⊗ₖ Δ.map (algebraMap S S')).mulVec =
      ι ∘ (fun t : Fin (imageFinrank S P) → β → S => fun i => Δ *ᵥ t i) ∘ σ := by
    funext u p
    obtain ⟨d, a⟩ := p
    rw [kronecker_map_mulVec_apply]
    have h1 : e.symm (fun i => (Δ *ᵥ σ u i) a) = ∑ b, Δ a b • π fun d => u (d, b) := by
      rw [LinearEquiv.symm_apply_eq, map_sum]
      funext i
      simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, σ, Matrix.mulVec,
        dotProduct]
    simp only [Function.comp_apply, ι, h1, Submodule.coe_sum, Submodule.coe_smul,
      Finset.sum_apply, Algebra.smul_def]
    rfl
  rw [hmul, natCard_range_comp _ hι hσ]
  exact natCard_range_piMap Δ _

theorem logImage_kronecker {α β : Type*} [Fintype α] [Fintype β] {P : Matrix D D S'}
    (hP : P * P = P) (Δ : Matrix α β S) :
    logImage (P ⊗ₖ Δ.map (algebraMap S S')) = imageFinrank S P * logImage Δ := by
  rw [logImage_eq, logImage_eq, natCard_range_kronecker hP, Nat.cast_pow, Real.log_pow]

variable [DecidableEq D]

theorem natCard_eq_pow_imageFinrank_one :
    Nat.card (D → S') = Nat.card S ^ imageFinrank S (1 : Matrix D D S') := by
  rw [← natCard_range_of_idempotent (mul_one 1)]
  have htop : LinearMap.range ((1 : Matrix D D S').mulVecLin.restrictScalars S) = ⊤ :=
    LinearMap.range_eq_top.2 fun x => ⟨x, by simp⟩
  rw [htop]
  exact (Nat.card_congr Submodule.topEquiv.toEquiv).symm

theorem imageFinrank_one_pos [Nonempty D] [Nontrivial S'] [Finite S'] :
    0 < imageFinrank S (1 : Matrix D D S') := by
  have h1 : 1 < Nat.card (D → S') := Finite.one_lt_card
  rw [natCard_eq_pow_imageFinrank_one (S := S)] at h1
  refine Nat.pos_of_ne_zero fun h => ?_
  rw [h, pow_zero] at h1
  exact lt_irrefl 1 h1

theorem sum_imageFinrank_le [Finite S] [Finite S'] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : ι → Matrix D D S') (hR : ∀ i j, R i * R j = if i = j then R i else 0) :
    ∑ i, imageFinrank S (R i) ≤ imageFinrank S (1 : Matrix D D S') := by
  have hRR : ∀ i, R i * R i = R i := fun i => by rw [hR, ite_eq_left rfl]
  let ψ : (∀ i, LinearMap.range ((R i).mulVecLin.restrictScalars S)) → D → S' :=
    fun y => ∑ i, (y i : D → S')
  have hproj : ∀ j i (x : LinearMap.range ((R i).mulVecLin.restrictScalars S)),
      R j *ᵥ (x : D → S') = if j = i then (x : D → S') else 0 := by
    intro j i x
    obtain ⟨x, hx⟩ := x
    obtain ⟨v, rfl⟩ := LinearMap.mem_range.1 hx
    change R j *ᵥ (R i *ᵥ v) = if j = i then R i *ᵥ v else 0
    rw [Matrix.mulVec_mulVec, hR]
    split_ifs with h
    · rw [h]
    · exact Matrix.zero_mulVec v
  have hψ : Injective ψ := by
    intro y y' h
    funext j
    apply Subtype.ext
    have h1 := congrArg (fun x => R j *ᵥ x) h
    simp only [ψ, Matrix.mulVec_sum, hproj, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h1
    exact h1
  have h1 : Nat.card (∀ i, LinearMap.range ((R i).mulVecLin.restrictScalars S)) ≤
      Nat.card (D → S') := Nat.card_le_card_of_injective ψ hψ
  rw [Nat.card_pi, natCard_eq_pow_imageFinrank_one (S := S),
    Finset.prod_congr rfl fun i _ => natCard_range_of_idempotent (S := S) (hRR i),
    Finset.prod_pow_eq_pow_sum] at h1
  exact (Nat.pow_le_pow_iff_right Finite.one_lt_card).1 h1

end B0160
