module

public import B0139.Polarization.Capacity

@[expose] public section

namespace B0139

open Finset Real Matrix B0061

section MAP

theorem log_two_mul_le_of_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Real.log 2 * a ≤ negMulLog a + negMulLog b - negMulLog (a + b) := by
  rcases ha.eq_or_lt with h0 | h0
  · subst h0
    simp
  have hb0 : 0 < b := h0.trans_le hab
  have h1 : Real.log 2 + Real.log a ≤ Real.log (a + b) := by
    rw [← Real.log_mul (by norm_num) h0.ne']
    exact Real.log_le_log (by positivity) (by linarith)
  have h2 : Real.log b ≤ Real.log (a + b) := Real.log_le_log hb0 (by linarith)
  simp only [negMulLog]
  nlinarith [mul_le_mul_of_nonneg_left h1 h0.le, mul_le_mul_of_nonneg_left h2 hb0.le]

theorem log_two_mul_min_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.log 2 * min a b ≤ negMulLog a + negMulLog b - negMulLog (a + b) := by
  rcases le_total a b with hab | hab
  · rw [min_eq_left hab]
    exact log_two_mul_le_of_le ha hab
  · rw [min_eq_right hab]
    have := log_two_mul_le_of_le hb hab
    rw [add_comm b a] at this
    linarith

theorem log_two_mul_sum_min_le {Ω β : Type*} [Fintype Ω] [Fintype β] [DecidableEq β]
    {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) (u : Ω → ZMod 2) (O : Ω → β) :
    Real.log 2 * ∑ o, min (law P (fun ω => (u ω, O ω)) (0, o))
        (law P (fun ω => (u ω, O ω)) (1, o)) ≤
      entropyNats P (fun ω => (u ω, O ω)) - entropyNats P O := by
  have hO : ∀ o, law P O o =
      law P (fun ω => (u ω, O ω)) (0, o) + law P (fun ω => (u ω, O ω)) (1, o) := fun o => by
    rw [← sum_zmod_two (fun a => law P (fun ω => (u ω, O ω)) (a, o)), sum_law_fst]
  unfold entropyNats
  rw [Fintype.sum_prod_type, sum_zmod_two, ← sum_add_distrib, mul_sum, ← sum_sub_distrib]
  refine sum_le_sum fun o _ => ?_
  rw [hO]
  exact log_two_mul_min_le (law_nonneg hP _ _) (law_nonneg hP _ _)

end MAP

section Code

variable {𝒴 : Type*} [Fintype 𝒴] [DecidableEq 𝒴] {N : ℕ}

def channelProd (C : Statements.BinaryInputSymmetricChannel 𝒴) (x : Fin N → ZMod 2)
    (y : Fin N → 𝒴) : ℝ :=
  ∏ l, C.W (x l) (y l)

noncomputable def jointOutputLaw (C : Statements.BinaryInputSymmetricChannel 𝒴)
    (B : Matrix (Fin N) (Fin N) (ZMod 2)) (G : Finset (Fin N)) (i : Fin N) (a : ZMod 2)
    (z : ↥G → ZMod 2) (y : Fin N → 𝒴) : ℝ :=
  ∑ x, if (B *ᵥ x) i = a ∧ (fun l : ↥G => (B *ᵥ x) l) = z then
    (1 / 2) ^ N * channelProd C x y else 0

noncomputable def bitError (C : Statements.BinaryInputSymmetricChannel 𝒴)
    (B : Matrix (Fin N) (Fin N) (ZMod 2)) (F : Finset (Fin N)) (i : Fin N) : ℝ :=
  ∑ y : Fin N → 𝒴, min
    (∑ x ∈ univ.filter (fun x : Fin N → ZMod 2 => (∀ l ∈ F, (B *ᵥ x) l = 0) ∧ (B *ᵥ x) i = 0),
      channelProd C x y / (univ.filter (fun x : Fin N → ZMod 2 => ∀ l ∈ F, (B *ᵥ x) l = 0)).card)
    (∑ x ∈ univ.filter (fun x : Fin N → ZMod 2 => (∀ l ∈ F, (B *ᵥ x) l = 0) ∧ (B *ᵥ x) i = 1),
      channelProd C x y / (univ.filter (fun x : Fin N → ZMod 2 => ∀ l ∈ F, (B *ᵥ x) l = 0)).card)

def pairEquiv (α β γ : Type*) : (α → β) × (α → γ) ≃ (α → β × γ) where
  toFun q l := (q.1 l, q.2 l)
  invFun ω := (fun l => (ω l).1, fun l => (ω l).2)
  left_inv _ := rfl
  right_inv _ := rfl

def flipOutputs (C : Statements.BinaryInputSymmetricChannel 𝒴) (x₀ : Fin N → ZMod 2) :
    (Fin N → 𝒴) ≃ (Fin N → 𝒴) where
  toFun y l := if x₀ l = 1 then C.ι (y l) else y l
  invFun y l := if x₀ l = 1 then C.ι (y l) else y l
  left_inv y := funext fun l => by by_cases h : x₀ l = 1 <;> simp [h, C.involutive]
  right_inv y := funext fun l => by by_cases h : x₀ l = 1 <;> simp [h, C.involutive]

theorem zmod_two_cases : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide

theorem zmod_two_add_eq_iff : ∀ p q r : ZMod 2, p + q = r ↔ p = r + q := by decide

omit [DecidableEq 𝒴] in
theorem sum_channelProd (C : Statements.BinaryInputSymmetricChannel 𝒴) (x : Fin N → ZMod 2) :
    ∑ y, channelProd C x y = 1 := by
  unfold channelProd
  rw [← Fintype.prod_sum (fun l t => C.W (x l) t)]
  exact prod_eq_one fun l _ => C.sum_eq_one (x l)

omit [DecidableEq 𝒴] in
theorem channelProd_flip (C : Statements.BinaryInputSymmetricChannel 𝒴) (x x₀ : Fin N → ZMod 2)
    (y : Fin N → 𝒴) : channelProd C (x + x₀) (flipOutputs C x₀ y) = channelProd C x y := by
  unfold channelProd
  refine prod_congr rfl fun l _ => ?_
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  simp only [flipOutputs, Equiv.coe_fn_mk, Pi.add_apply]
  rcases zmod_two_cases (x₀ l) with h | h
  · simp [h, h01]
  · simp [h, C.symm]

omit [DecidableEq 𝒴] in
theorem prodLaw_pairEquiv (C : Statements.BinaryInputSymmetricChannel 𝒴) (x : Fin N → ZMod 2)
    (y : Fin N → 𝒴) :
    prodLaw (fun _ : Fin N => fun ω : ZMod 2 × 𝒴 => 1 / 2 * C.W ω.1 ω.2)
      (pairEquiv (Fin N) (ZMod 2) 𝒴 (x, y)) = (1 / 2) ^ N * channelProd C x y := by
  simp [prodLaw, pairEquiv, channelProd, prod_mul_distrib]

theorem law_eq_jointOutputLaw (C : Statements.BinaryInputSymmetricChannel 𝒴)
    (B : Matrix (Fin N) (Fin N) (ZMod 2)) (G : Finset (Fin N)) (i : Fin N) (a : ZMod 2)
    (z : ↥G → ZMod 2) (y : Fin N → 𝒴) :
    law (prodLaw fun _ : Fin N => fun ω : ZMod 2 × 𝒴 => 1 / 2 * C.W ω.1 ω.2)
      (fun ω => ((B *ᵥ fun l => (ω l).1) i,
        ((fun l : ↥G => (B *ᵥ fun l => (ω l).1) l), fun l => (ω l).2))) (a, (z, y)) =
      jointOutputLaw C B G i a z y := by
  rw [← law_comp_equiv (pairEquiv (Fin N) (ZMod 2) 𝒴)]
  unfold law jointOutputLaw
  rw [sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_eq_single y fun y' hy' => by simp [pairEquiv, hy']]
  simp only [prodLaw_pairEquiv]
  simp [pairEquiv]

omit [DecidableEq 𝒴] in
theorem jointOutputLaw_flip (C : Statements.BinaryInputSymmetricChannel 𝒴)
    {B : Matrix (Fin N) (Fin N) (ZMod 2)} (hB : IsUnit B) (G : Finset (Fin N)) (i : Fin N)
    (z : ↥G → ZMod 2) :
    ∃ (x₀ : Fin N → ZMod 2) (c : ZMod 2), ∀ a y,
      jointOutputLaw C B G i a z (flipOutputs C x₀ y) = jointOutputLaw C B G i (a + c) 0 y := by
  obtain ⟨v, hv⟩ : ∃ v : Fin N → ZMod 2, ∀ l (h : l ∈ G), v l = z ⟨l, h⟩ :=
    ⟨fun l => if h : l ∈ G then z ⟨l, h⟩ else 0, fun l h => by simp [h]⟩
  have hdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).1 hB
  have hBv : B *ᵥ (B⁻¹ *ᵥ v) = v := by
    rw [mulVec_mulVec, mul_nonsing_inv B hdet, one_mulVec]
  refine ⟨B⁻¹ *ᵥ v, v i, fun a y => ?_⟩
  unfold jointOutputLaw
  rw [← Equiv.sum_comp (Equiv.addRight (B⁻¹ *ᵥ v))]
  refine sum_congr rfl fun x _ => ?_
  simp only [Equiv.coe_addRight, mulVec_add, hBv, channelProd_flip]
  have hcond : ((B *ᵥ x + v) i = a ∧ (fun l : ↥G => (B *ᵥ x + v) l) = z) ↔
      ((B *ᵥ x) i = a + v i ∧ (fun l : ↥G => (B *ᵥ x) l) = 0) := by
    refine and_congr (zmod_two_add_eq_iff _ _ _) ?_
    simp only [funext_iff, Pi.add_apply, Pi.zero_apply, Subtype.forall]
    refine forall₂_congr fun l hl => ?_
    rw [hv l hl, add_eq_right]
  simp only [hcond]

omit [DecidableEq 𝒴] in
theorem sum_min_jointOutputLaw (C : Statements.BinaryInputSymmetricChannel 𝒴)
    {B : Matrix (Fin N) (Fin N) (ZMod 2)} (hB : IsUnit B) (G : Finset (Fin N)) (i : Fin N)
    (z : ↥G → ZMod 2) :
    ∑ y, min (jointOutputLaw C B G i 0 z y) (jointOutputLaw C B G i 1 z y) =
      ∑ y, min (jointOutputLaw C B G i 0 0 y) (jointOutputLaw C B G i 1 0 y) := by
  obtain ⟨x₀, c, h⟩ := jointOutputLaw_flip C hB G i z
  rw [← Equiv.sum_comp (flipOutputs C x₀)
    (fun y => min (jointOutputLaw C B G i 0 z y) (jointOutputLaw C B G i 1 z y))]
  simp only [h, zero_add]
  rcases zmod_two_cases c with rfl | rfl
  · simp
  · rw [show (1 : ZMod 2) + 1 = 0 by decide]
    exact sum_congr rfl fun y _ => min_comm _ _

omit [DecidableEq 𝒴] in
theorem sum_jointOutputLaw (C : Statements.BinaryInputSymmetricChannel 𝒴)
    {B : Matrix (Fin N) (Fin N) (ZMod 2)} (hB : IsUnit B) (G : Finset (Fin N)) (i : Fin N)
    (z : ↥G → ZMod 2) :
    ∑ a, ∑ y, jointOutputLaw C B G i a z y = ∑ a, ∑ y, jointOutputLaw C B G i a 0 y := by
  obtain ⟨x₀, c, h⟩ := jointOutputLaw_flip C hB G i z
  have h1 : ∀ a, ∑ y, jointOutputLaw C B G i a z y = ∑ y, jointOutputLaw C B G i (a + c) 0 y :=
    fun a => by
      rw [← Equiv.sum_comp (flipOutputs C x₀) (fun y => jointOutputLaw C B G i a z y)]
      simp only [h]
  simp only [h1]
  exact Equiv.sum_comp (Equiv.addRight c) (fun a => ∑ y, jointOutputLaw C B G i a 0 y)

end Code

end B0139
