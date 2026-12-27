module

public import B0165.Geometry.AffineFlats
public import B0165.Spectral.Biadjacency
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

@[expose] public section

namespace B0165

open Finset Classical

noncomputable section

variable {k : ℕ}

def linearEquivGL (k : ℕ) : GL (Fin (k + k)) (ZMod 2) ≃ AffineLinear k :=
  (Matrix.GeneralLinearGroup.toLin.trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod 2) (AffineSpace k))).toEquiv

instance (k : ℕ) : Fintype (AffineLinear k) := Fintype.ofEquiv _ (linearEquivGL k)

abbrev AffineMaps (k : ℕ) : Type := AffineLinear k × AffineSpace k

def affineApply (y : AffineMaps k) (v : AffineSpace k) : AffineSpace k := y.1 v + y.2

def ImageIncidence (x : AffineSpace k) (y : AffineMaps k) : Prop :=
  ∃ τ : Fin k → TriplePoint, affineApply y (basePoint τ) = x

theorem card_affineSpace : Fintype.card (AffineSpace k) = 4 ^ k := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, ← two_mul, pow_mul]
  norm_num

theorem card_configuration : Fintype.card (Fin k → TriplePoint) = 3 ^ k := by
  rw [Fintype.card_fun, card_triplePoint, Fintype.card_fin]

theorem affineApply_injective (y : AffineMaps k) : Function.Injective (affineApply y) := by
  intro v w h
  unfold affineApply at h
  exact y.1.injective (add_right_cancel h)

theorem degree_affineMap (y : AffineMaps k) :
    (univ.filter fun x => ImageIncidence x y).card = 3 ^ k := by
  rw [← card_configuration]
  have h : (univ.filter fun x => ImageIncidence x y) =
      univ.image fun τ => affineApply y (basePoint τ) := by
    ext x
    rw [mem_filter, mem_image]
    simp [ImageIncidence]
  rw [h, card_image_of_injective _ fun a b hab => basePoint_injective (affineApply_injective y hab),
    card_univ]

theorem degree_affinePoint (x : AffineSpace k) :
    (univ.filter fun y => ImageIncidence x y).card = Fintype.card (AffineLinear k) * 3 ^ k := by
  rw [← card_configuration, ← Fintype.card_prod]
  have h : (univ.filter fun y => ImageIncidence x y) =
      univ.image fun p : AffineLinear k × (Fin k → TriplePoint) =>
        ((p.1, x - p.1 (basePoint p.2)) : AffineMaps k) := by
    ext ⟨f, t⟩
    rw [mem_filter, mem_image]
    simp only [mem_univ, true_and, ImageIncidence, affineApply,
      Prod.mk.injEq, Prod.exists]
    constructor
    · rintro ⟨τ, hτ⟩
      exact ⟨f, τ, rfl, by rw [← hτ]; abel⟩
    · rintro ⟨f', τ, rfl, rfl⟩
      exact ⟨τ, by abel⟩
  rw [h, card_image_of_injective, card_univ]
  rintro ⟨f, τ⟩ ⟨f', τ'⟩ he
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, he⟩ := he
  have : f (basePoint τ) = f (basePoint τ') := by
    have := congrArg (fun v => x - v) he
    simpa using this
  rw [basePoint_injective (f.injective this)]

theorem isBiregular_imageIncidence :
    IsBiregular (ImageIncidence (k := k)) (Fintype.card (AffineLinear k) * 3 ^ k) (3 ^ k) :=
  ⟨degree_affinePoint, degree_affineMap⟩

theorem edgeCount_imageIncidence :
    (edgeCount (ImageIncidence (k := k)) : ℝ) =
      Fintype.card (AffineLinear k) * 4 ^ k * 3 ^ k := by
  rw [edgeCount_of_isBiregular' isBiregular_imageIncidence, Fintype.card_prod, card_affineSpace]
  push_cast
  ring

def codegree (x x' : AffineSpace k) : ℕ :=
  (univ.filter fun y => ImageIncidence x y ∧ ImageIncidence x' y).card

theorem codegree_eq_of_ne {x₁ x₁' x₂ x₂' : AffineSpace k} (h₁ : x₁ ≠ x₁') (h₂ : x₂ ≠ x₂') :
    codegree x₁ x₁' = codegree x₂ x₂' := by
  obtain ⟨f₀, hf₀⟩ := exists_linearEquiv_apply_eq (sub_ne_zero.2 h₁.symm)
    (sub_ne_zero.2 h₂.symm)
  set s := x₂ - f₀ x₁ with hs
  have hφ : ∀ (x : AffineSpace k) (y : AffineMaps k), ImageIncidence x y ↔
      ImageIncidence (f₀ x + s) ((y.1.trans f₀, f₀ y.2 + s) : AffineMaps k) := by
    intro x y
    unfold ImageIncidence affineApply
    refine exists_congr fun τ => ?_
    simp only [LinearEquiv.trans_apply]
    constructor
    · intro h
      rw [← h, map_add]
      abel
    · intro h
      apply f₀.injective
      rw [map_add]
      have := congrArg (· - s) h
      simp only [← add_assoc, add_sub_cancel_right] at this
      exact this
  have hx₂ : f₀ x₁ + s = x₂ := by rw [hs]; abel
  have hx₂' : f₀ x₁' + s = x₂' := by
    have : x₁' = x₁ + (x₁' - x₁) := by abel
    rw [this, map_add, hf₀, hs]
    abel
  unfold codegree
  refine card_nbij' (fun y => ((y.1.trans f₀, f₀ y.2 + s) : AffineMaps k))
    (fun y => ((y.1.trans f₀.symm, f₀.symm (y.2 - s)) : AffineMaps k)) ?_ ?_ ?_ ?_
  · intro y hy
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hy ⊢
    rw [← hx₂, ← hx₂', ← hφ, ← hφ]
    exact hy
  · intro y hy
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hy ⊢
    rw [hφ x₁, hφ x₁', hx₂, hx₂']
    convert hy using 2 <;> ext <;> simp
  · intro y _
    ext <;> simp
  · intro y _
    ext <;> simp

theorem sum_codegree (x : AffineSpace k) :
    ∑ x', codegree x x' = Fintype.card (AffineLinear k) * 3 ^ k * 3 ^ k := by
  unfold codegree
  have h : ∀ x', (univ.filter fun y => ImageIncidence x y ∧ ImageIncidence x' y).card =
      ∑ y ∈ univ.filter fun y => ImageIncidence x y, if ImageIncidence x' y then 1 else 0 := by
    intro x'
    rw [sum_boole, filter_filter]
    rfl
  simp only [h]
  rw [sum_comm]
  have h2 : ∀ y ∈ univ.filter fun y => ImageIncidence x y,
      (∑ x' : AffineSpace k, if ImageIncidence x' y then 1 else 0) = 3 ^ k := by
    intro y _
    rw [sum_boole]
    exact_mod_cast degree_affineMap y
  rw [sum_congr rfl h2, sum_const, degree_affinePoint, smul_eq_mul]

theorem codegree_self (x : AffineSpace k) :
    codegree x x = Fintype.card (AffineLinear k) * 3 ^ k := by
  unfold codegree
  simp only [and_self]
  exact degree_affinePoint x

end

end B0165
