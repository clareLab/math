module

public import B0184.Continuity.Tower

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

variable {Ω A B U : Type} [Fintype Ω] [Fintype A] {μ : Ω → ℝ}

def levels (d : ℕ) (τ : ℝ) := 1 + ⌈(d : ℝ) / τ⌉₊

def quantize (d : ℕ) (τ x : ℝ) : Fin (levels d τ) :=
  ⟨min ⌊x * ((d : ℝ) / τ)⌋₊ ⌈(d : ℝ) / τ⌉₊, by unfold levels; omega⟩

theorem quantize_eq {d : ℕ} {τ x : ℝ} (ht : 0 < τ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (quantize d τ x).val = ⌊x * ((d : ℝ) / τ)⌋₊ := by
  apply min_eq_left
  exact Nat.cast_le.mp ((Nat.floor_le (mul_nonneg hx.1 (by positivity))).trans
    ((mul_le_of_le_one_left (by positivity) hx.2).trans (Nat.le_ceil _)))

theorem quantize_diameter {d : ℕ} {τ x y : ℝ} (hd : 0 < d) (ht : 0 < τ)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (h : quantize d τ x = quantize d τ y) : |x - y| ≤ τ / d := by
  have he := congrArg Fin.val h
  rw [quantize_eq ht hx, quantize_eq ht hy] at he
  let a := (d : ℝ) / τ
  have ha : 0 < a := by unfold a; positivity
  have hl := Nat.floor_le (mul_nonneg hx.1 ha.le)
  have hl' := Nat.floor_le (mul_nonneg hy.1 ha.le)
  have hu := Nat.lt_floor_add_one (x * a)
  have hu' := Nat.lt_floor_add_one (y * a)
  change ⌊x * a⌋₊ = ⌊y * a⌋₊ at he
  rw [he] at hl hu
  rw [show τ / d = 1 / a by unfold a; field_simp, le_div_iff₀ ha, ← abs_of_pos ha,
    ← abs_mul, abs_le]
  constructor <;> linarith

def quantized (μ : Ω → ℝ) (X : Ω → A) (F : Ω → U) (τ : ℝ) (i : Ω) :
    A → Fin (levels (Fintype.card A) τ) :=
  fun a => quantize _ τ (posterior μ X F i a)

theorem quantized_isFnOf (X : Ω → A) (F : Ω → U) (τ : ℝ) :
    IsFnOf μ (quantized μ X F τ) F := by
  intro i j _ _ h
  funext x
  simp only [quantized, posterior, h]

theorem quantized_loss (hμ : IsLaw μ) (X : Ω → A) (F : Ω → U) {τ : ℝ} (ht : 0 < τ) :
    condEntropy μ X (quantized μ X F τ) ≤ condEntropy μ X F +
      entropyModulus (Fintype.card A) τ := by
  refine condEntropy_close hμ X (quantized_isFnOf X F τ) ht le_rfl ?_
  intro i j hi hj e x
  have hp : ∀ i, 0 < μ i → posterior μ X F i x ∈ Set.Icc (0 : ℝ) 1 := by
    intro k hk
    have hh := isLaw_given hμ (law_pos hμ.1 F hk)
    exact ⟨law_nonneg hh.1 X _, law_le_one hh X _⟩
  exact quantize_diameter (Fintype.card_pos_iff.mpr ⟨X i⟩) ht (hp i hi) (hp j hj)
    (congrFun e x)

theorem quantized_card (A : Type) [Fintype A] (τ : ℝ) :
    Fintype.card (A → Fin (levels (Fintype.card A) τ)) =
      (1 + ⌈(Fintype.card A : ℝ) / τ⌉₊) ^ Fintype.card A := by
  rw [Fintype.card_fun, Fintype.card_fin]
  rfl

end B0184
