module

public import B0038.Seq.Select
public import B0038.Blocks.FinAlg

@[expose] public section

namespace B0038

open Polynomial Filter

universe u

noncomputable section

section Finite

variable {k : Type u} [Field k] {V : Type*} [AddCommGroup V] [Module k V]

theorem rk_comm_ev2_both_le [FiniteDimensional k V] (A B : Module.End k V) {N : ℕ}
    {f : k[X][X]} (hf : BoxLE N f) :
    rk (comm (ev2 A B f) A) + rk (comm (ev2 A B f) B) ≤
      ((N + 1) * N + (N + 1) * ((N + 1) * (N + 1))) * rk (comm A B) := by
  have h1 := rk_comm_ev2_left_le A B hf
  have h2 := rk_comm_ev2_right_le A B hf
  calc _ ≤ (N + 1) * (N * rk (comm A B)) + (N + 1) * ((N + 1) * ((N + 1) * rk (comm A B))) :=
        Nat.add_le_add h1 h2
    _ = _ := by ring

theorem rk_comm_aeval_shear_le [FiniteDimensional k V] (A B : Module.End k V) (D : ℕ)
    {g : k[X]} {n : ℕ} (hg : g.natDegree < n) :
    rk (comm (aeval (A - B ^ D) g) A) + rk (comm (aeval (A - B ^ D) g) B) ≤
      (D + 1) * (n * (n * rk (comm A B))) := by
  have hB := rk_comm_aeval_le (A - B ^ D) B g hg
  rw [comm_shear] at hB
  have e : comm (aeval (A - B ^ D) g) A = comm (aeval (A - B ^ D) g) (B ^ D) := by
    have h0 := comm_aeval_self (A - B ^ D) g
    have h1 : comm (aeval (A - B ^ D) g) A =
        comm (aeval (A - B ^ D) g) (A - B ^ D) + comm (aeval (A - B ^ D) g) (B ^ D) := by
      simp only [comm, mul_sub, sub_mul]
      abel
    rw [h1, h0, zero_add]
  rw [e]
  have h2 := (rk_comm_pow_le (aeval (A - B ^ D) g) B D).trans (Nat.mul_le_mul_left D hB)
  calc _ ≤ D * (n * (n * rk (comm A B))) + n * (n * rk (comm A B)) := Nat.add_le_add h2 hB
    _ = _ := by ring

variable {Z C : Submodule k V} (h : IsCompl Z C)

theorem rk_ev2_compress_pow_le [FiniteDimensional k V] (F G : Module.End k V) {N : ℕ}
    {f : k[X][X]} (hf : BoxLE N f) (J : ℕ) :
    rk (ev2 (compress h F) (compress h G) f ^ J) ≤ rk (compress h (ev2 F G f ^ J)) +
      J * ((N + 1) * ((N + 1) * ((N + 1) * defect F Z) + N * defect G Z)) +
      J * ((N + 1) * (2 * N * defect G Z + (N + 1) * ((N + 1) * defect F Z))) := by
  have h1 := rk_sub_le_rk_sub_add (ev2 (compress h F) (compress h G) f ^ J)
    (compress h (ev2 F G f) ^ J) 0
  rw [sub_zero, sub_zero] at h1
  have h2 := rk_pow_sub_pow_le (ev2 (compress h F) (compress h G) f) (compress h (ev2 F G f)) J
  have h3 := rk_compress_ev2_sub_le h F G hf
  rw [rk_sub_comm] at h3
  have h4 := rk_sub_le_rk_sub_add (compress h (ev2 F G f) ^ J)
    (compress h (ev2 F G f ^ J)) 0
  rw [sub_zero, sub_zero] at h4
  have h5 := rk_compress_pow_sub_le h (ev2 F G f) J
  rw [rk_sub_comm] at h5
  have h6 := defect_ev2_le (Z := Z) F G hf
  have m1 := Nat.mul_le_mul_left J h3
  have m2 := Nat.mul_le_mul_left J h6
  omega

theorem rk_ev2_shear_compress_pow_le [FiniteDimensional k V] (A B : Module.End k V) (D : ℕ)
    {N : ℕ} {f : k[X][X]} (hf : BoxLE N f) (J : ℕ) :
    rk (ev2 (compress h A - compress h B ^ D) (compress h B) f ^ J) ≤
      rk (ev2 (compress h (A - B ^ D)) (compress h B) f ^ J) +
        J * ((N + 1) * ((N + 1) * (N * (D * defect B Z)))) := by
  have h1 := rk_sub_le_rk_sub_add (ev2 (compress h A - compress h B ^ D) (compress h B) f ^ J)
    (ev2 (compress h (A - B ^ D)) (compress h B) f ^ J) 0
  rw [sub_zero, sub_zero] at h1
  have h2 := rk_pow_sub_pow_le (ev2 (compress h A - compress h B ^ D) (compress h B) f)
    (ev2 (compress h (A - B ^ D)) (compress h B) f) J
  have h3 := (rk_ev2_sub_ev2_le (compress h A - compress h B ^ D) (compress h (A - B ^ D))
    (compress h B) hf).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left _ (rk_shear_compress_le h A B D))))
  have m1 := Nat.mul_le_mul_left J h3
  omega

end Finite

namespace System

variable {σ : Setting.{u}} (S : System σ)

theorem negl_comm_ev2 (f : ∀ i, (σ.k i)[X][X]) (N : ℕ)
    (hf : ∀ᶠ i in (σ.ω : Filter ℕ), BoxLE N (f i)) :
    σ.Negl fun i => (rk (comm (ev2 (S.A i) (S.B i) (f i)) (S.A i)) +
      rk (comm (ev2 (S.A i) (S.B i) (f i)) (S.B i)) : ℝ) :=
  (S.comm_negl.const_mul (((N + 1) * N + (N + 1) * ((N + 1) * (N + 1)) : ℕ) : ℝ)
    (Nat.cast_nonneg _)).mono (by
      filter_upwards [hf] with i hi
      exact_mod_cast rk_comm_ev2_both_le (S.A i) (S.B i) hi)

theorem negl_comm_aeval_shear (D : ℕ) (g : ∀ i, (σ.k i)[X]) (n : ℕ)
    (hg : ∀ᶠ i in (σ.ω : Filter ℕ), (g i).natDegree < n) :
    σ.Negl fun i => (rk (comm (aeval (S.A i - S.B i ^ D) (g i)) (S.A i)) +
      rk (comm (aeval (S.A i - S.B i ^ D) (g i)) (S.B i)) : ℝ) :=
  (S.comm_negl.const_mul (((D + 1) * (n * n) : ℕ) : ℝ) (Nat.cast_nonneg _)).mono (by
      filter_upwards [hg] with i hi
      have := rk_comm_aeval_shear_le (S.A i) (S.B i) D hi
      have e : (D + 1) * (n * (n * rk (comm (S.A i) (S.B i)))) =
          (D + 1) * (n * n) * rk (comm (S.A i) (S.B i)) := by ring
      rw [e] at this
      exact_mod_cast this)

theorem negl_rk_ev2_compress_pow (Z C : ∀ i, Submodule (σ.k i) (S.X i))
    (hZC : ∀ i, IsCompl (Z i) (C i)) (F G : ∀ i, Module.End (σ.k i) (S.X i))
    (hF : σ.Negl fun i => (defect (F i) (Z i) : ℝ)) (hG : σ.Negl fun i => (defect (G i) (Z i) : ℝ))
    (f : ∀ i, (σ.k i)[X][X]) (N : ℕ) (hf : ∀ᶠ i in (σ.ω : Filter ℕ), BoxLE N (f i)) (J : ℕ)
    (hJ : σ.Negl fun i => (rk (compress (hZC i) (ev2 (F i) (G i) (f i) ^ J)) : ℝ)) :
    σ.Negl fun i => (rk (ev2 (compress (hZC i) (F i)) (compress (hZC i) (G i)) (f i) ^ J) : ℝ) := by
  obtain ⟨cF, hcF⟩ : ∃ c : ℕ,
      c = J * ((N + 1) * ((N + 1) * (N + 1))) + J * ((N + 1) * ((N + 1) * (N + 1))) := ⟨_, rfl⟩
  obtain ⟨cG, hcG⟩ : ∃ c : ℕ, c = J * ((N + 1) * N) + J * ((N + 1) * (2 * N)) := ⟨_, rfl⟩
  have hF' := hF.const_mul (cF : ℝ) (Nat.cast_nonneg _)
  have hG' := hG.const_mul (cG : ℝ) (Nat.cast_nonneg _)
  refine ((hJ.add_fun hF').add_fun hG').mono ?_
  filter_upwards [hf] with i hi
  have h1 := rk_ev2_compress_pow_le (hZC i) (F i) (G i) hi J
  have e : J * ((N + 1) * ((N + 1) * ((N + 1) * defect (F i) (Z i)) + N * defect (G i) (Z i))) +
      J * ((N + 1) * (2 * N * defect (G i) (Z i) + (N + 1) * ((N + 1) * defect (F i) (Z i)))) =
      cF * defect (F i) (Z i) + cG * defect (G i) (Z i) := by rw [hcF, hcG]; ring
  rw [add_assoc, e, ← add_assoc] at h1
  exact_mod_cast h1

theorem negl_rk_ev2_shear_compress_pow (D : ℕ) (Z C : ∀ i, Submodule (σ.k i) (S.X i))
    (hZC : ∀ i, IsCompl (Z i) (C i)) (hA : σ.Negl fun i => (defect (S.A i) (Z i) : ℝ))
    (hB : σ.Negl fun i => (defect (S.B i) (Z i) : ℝ)) (f : ∀ i, (σ.k i)[X][X]) (N : ℕ)
    (hf : ∀ᶠ i in (σ.ω : Filter ℕ), BoxLE N (f i)) (J : ℕ)
    (hJ : σ.Negl fun i => (rk (ev2 (S.A i - S.B i ^ D) (S.B i) (f i) ^ J) : ℝ)) :
    σ.Negl fun i => (rk (ev2 (compress (hZC i) (S.A i) - compress (hZC i) (S.B i) ^ D)
      (compress (hZC i) (S.B i)) (f i) ^ J) : ℝ) := by
  have hT : σ.Negl fun i => (defect (S.A i - S.B i ^ D) (Z i) : ℝ) :=
    (hA.add_fun (hB.const_mul (D : ℝ) (Nat.cast_nonneg _))).mono (Eventually.of_forall fun i => by
      exact_mod_cast defect_shear_le (S.A i) (S.B i) D (Z i))
  have hJ' : σ.Negl fun i => (rk (compress (hZC i) (ev2 (S.A i - S.B i ^ D) (S.B i) (f i) ^ J)) :
      ℝ) := hJ.mono (Eventually.of_forall fun i => by exact_mod_cast rk_compress_le (hZC i) _)
  have h1 := S.negl_rk_ev2_compress_pow Z C hZC (fun i => S.A i - S.B i ^ D) S.B hT hB f N
    hf J hJ'
  obtain ⟨cB, hcB⟩ : ∃ c : ℕ, c = J * ((N + 1) * ((N + 1) * (N * D))) := ⟨_, rfl⟩
  have hB' := hB.const_mul (cB : ℝ) (Nat.cast_nonneg _)
  refine (h1.add_fun hB').mono ?_
  filter_upwards [hf] with i hi
  have h2 := rk_ev2_shear_compress_pow_le (hZC i) (S.A i) (S.B i) D hi J
  have e : J * ((N + 1) * ((N + 1) * (N * (D * defect (S.B i) (Z i))))) =
      cB * defect (S.B i) (Z i) := by rw [hcB]; ring
  rw [e] at h2
  exact_mod_cast h2

end System

end

end B0038
