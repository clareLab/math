module

public import B0088.Entropy.Bias
public import B0088.Kernel.NegativeType

@[expose] public section

namespace B0088

open Matrix Finset Real

structure IsNonnegCone {m : ℕ} (C : Set (Fin m → ℝ)) : Prop where
  zero_mem : (0 : Fin m → ℝ) ∈ C
  add_mem : ∀ x ∈ C, ∀ y ∈ C, x + y ∈ C
  smul_mem : ∀ c : ℝ, 0 ≤ c → ∀ x ∈ C, c • x ∈ C
  nonneg : ∀ z ∈ C, ∀ i, 0 ≤ z i

theorem bddAbove_image_inter_Iic {m : ℕ} {C : Set (Fin m → ℝ)} (hC : IsNonnegCone C)
    (l x : Fin m → ℝ) : BddAbove ((fun z => ∑ i, x i * z i) '' (C ∩ Set.Iic l)) := by
  refine ⟨∑ i, |x i| * |l i|, ?_⟩
  rintro _ ⟨z, ⟨hz, hzl⟩, rfl⟩
  refine sum_le_sum fun i _ => ?_
  have h0 := hC.nonneg z hz i
  have h1 : z i ≤ l i := hzl i
  calc x i * z i ≤ |x i| * |z i| := by rw [← abs_mul]; exact le_abs_self _
    _ ≤ |x i| * |l i| := by
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [abs_of_nonneg h0]
        exact h1.trans (le_abs_self _)

section Cone

variable {G : Type*} [Group G]

def energyCone {m : ℕ} (s : Fin m → G) (w : Fin m → ℝ) : Set (Fin m → ℝ) :=
  {z | ∃ d : G → ℝ, IsNegativeType d ∧ z = fun i => w i * d (s i)}

noncomputable def supportFunction {m : ℕ} (K : Set (Fin m → ℝ)) (x : Fin m → ℝ) : ℝ :=
  sSup ((fun z => ∑ i, x i * z i) '' K)

variable {m : ℕ} {s : Fin m → G} {w : Fin m → ℝ}

theorem zero_mem_energyCone : (0 : Fin m → ℝ) ∈ energyCone s w :=
  ⟨fun _ => 0, isNegativeType_zero, by ext i; simp⟩

theorem nonneg_of_mem_energyCone (hw : ∀ i, 0 ≤ w i) {z : Fin m → ℝ}
    (hz : z ∈ energyCone s w) (i : Fin m) : 0 ≤ z i := by
  obtain ⟨d, hd, rfl⟩ := hz
  exact mul_nonneg (hw i) (hd.nonneg _)

theorem isNonnegCone_energyCone (s : Fin m → G) (hw : ∀ i, 0 ≤ w i) :
    IsNonnegCone (energyCone s w) where
  zero_mem := zero_mem_energyCone
  add_mem := by
    rintro _ ⟨d, hd, rfl⟩ _ ⟨d', hd', rfl⟩
    exact ⟨_, hd.add hd', by ext i; simp only [Pi.add_apply]; ring⟩
  smul_mem := by
    rintro c hc _ ⟨d, hd, rfl⟩
    exact ⟨_, hd.smul hc, by ext i; simp only [Pi.smul_apply, smul_eq_mul]; ring⟩
  nonneg := fun _ hz i => nonneg_of_mem_energyCone hw hz i

theorem nonempty_truncated (x l : Fin m → ℝ) (hl : ∀ i, 0 ≤ l i) :
    ((fun z => ∑ i, x i * z i) '' (energyCone s w ∩ Set.Iic l)).Nonempty :=
  ⟨_, ⟨0, ⟨zero_mem_energyCone, fun i => hl i⟩, rfl⟩⟩

theorem le_supportFunction (hw : ∀ i, 0 ≤ w i) {l z : Fin m → ℝ}
    (hz : z ∈ energyCone s w ∩ Set.Iic l) (x : Fin m → ℝ) :
    ∑ i, x i * z i ≤ supportFunction (energyCone s w ∩ Set.Iic l) x :=
  le_csSup (bddAbove_image_inter_Iic (isNonnegCone_energyCone s hw) l x) ⟨z, hz, rfl⟩

theorem exists_near_supportFunction {l : Fin m → ℝ} (hl : ∀ i, 0 ≤ l i)
    (x : Fin m → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ z ∈ energyCone s w ∩ Set.Iic l,
      supportFunction (energyCone s w ∩ Set.Iic l) x - ε < ∑ i, x i * z i := by
  obtain ⟨_, ⟨z, hz, rfl⟩, h⟩ := exists_lt_of_lt_csSup (nonempty_truncated x l hl)
    (show supportFunction (energyCone s w ∩ Set.Iic l) x - ε <
      supportFunction (energyCone s w ∩ Set.Iic l) x by linarith)
  exact ⟨z, hz, h⟩

end Cone

theorem exp_sub_exp_ge {u p q δ : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hδ : 0 ≤ δ) (hpq : -δ ≤ p - q) :
    u * Real.exp (-u) * (p - q) - δ ≤ Real.exp (-(u * q)) - Real.exp (-(u * p)) := by
  have h1 : Real.exp (-(u * p)) * (1 + u * (p - q)) ≤ Real.exp (-(u * q)) := by
    have := Real.add_one_le_exp (u * (p - q))
    calc Real.exp (-(u * p)) * (1 + u * (p - q))
        ≤ Real.exp (-(u * p)) * Real.exp (u * (p - q)) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          linarith
      _ = Real.exp (-(u * q)) := by rw [← Real.exp_add]; ring_nf
  have h2 : Real.exp (-u) ≤ Real.exp (-(u * p)) := Real.exp_le_exp.mpr (by nlinarith)
  have h3 : Real.exp (-(u * p)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have h4 := Real.exp_pos (-u)
  rcases le_total q p with h | h
  · have : u * Real.exp (-u) * (p - q) ≤ Real.exp (-(u * p)) * u * (p - q) := by
      have := mul_le_mul_of_nonneg_right h2 (mul_nonneg hu0 (sub_nonneg.mpr h))
      nlinarith
    nlinarith
  · have ha : 0 ≤ Real.exp (-(u * p)) * u := mul_nonneg (Real.exp_pos _).le hu0
    have hb : Real.exp (-(u * p)) * u ≤ 1 := by nlinarith
    have hc : -δ ≤ Real.exp (-(u * p)) * u * (p - q) := by nlinarith
    have hd : u * Real.exp (-u) * (p - q) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hu0 h4.le) (by linarith)
    nlinarith

theorem uniformMean_mul_left {n : ℕ} (c : ℝ) (F : (Fin n → Bool) → ℝ) :
    uniformMean (fun σ => c * F σ) = c * uniformMean F :=
  uniformMean_smul c F

theorem uniformMean_sub {n : ℕ} (F H : (Fin n → Bool) → ℝ) :
    uniformMean (fun σ => F σ - H σ) = uniformMean F - uniformMean H := by
  simp only [sub_eq_add_neg, uniformMean_add, uniformMean_neg]

theorem uniformMean_rademacher_mul {m : ℕ} (i : Fin m) (F : (Fin m → Bool) → ℝ) :
    uniformMean (fun σ => rademacher (σ i) * F σ) =
      2⁻¹ * uniformMean (fun σ => F (Function.update σ i true) -
        F (Function.update σ i false)) := by
  have hinv : Function.Involutive fun σ : Fin m → Bool => Function.update σ i (!σ i) :=
    fun σ => by simp
  have key : ∀ σ : Fin m → Bool, rademacher (σ i) * F σ +
      rademacher (Function.update σ i (!σ i) i) * F (Function.update σ i (!σ i)) =
      F (Function.update σ i true) - F (Function.update σ i false) := by
    intro σ
    have e := Function.update_eq_self i σ
    cases h : σ i <;> rw [h] at e <;>
      simp only [Bool.not_false, Bool.not_true, Function.update_self, rademacher_true,
        rademacher_false, e] <;> ring
  have hsum : ∑ σ, rademacher (Function.update σ i (!σ i) i) * F (Function.update σ i (!σ i)) =
      ∑ σ, rademacher (σ i) * F σ :=
    Equiv.sum_comp (hinv.toPerm _) (fun σ => rademacher (σ i) * F σ)
  have h2 : 2 * ∑ σ, rademacher (σ i) * F σ =
      ∑ σ, (F (Function.update σ i true) - F (Function.update σ i false)) := by
    rw [two_mul]
    nth_rewrite 2 [← hsum]
    rw [← sum_add_distrib]
    exact sum_congr rfl fun σ _ => key σ
  simp only [uniformMean, smul_eq_mul]
  rw [← h2]
  ring

end B0088
