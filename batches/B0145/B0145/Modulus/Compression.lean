module

public import B0145.Modulus.Glue
public import B0038.Blocks.Torsion

@[expose] public section

namespace B0145.Modulus

open Module Polynomial B0038

universe u

noncomputable section

variable {k : Type u} [Field k] {V : Type*} [AddCommGroup V] [Module k V]
  [FiniteDimensional k V]

theorem rk_le_rk_add_rk_sub {U : Type*} [AddCommGroup U] [Module k U] [FiniteDimensional k U]
    (F G : V →ₗ[k] U) : rk F ≤ rk G + rk (F - G) := by
  have h := rk_add_le G (F - G)
  rwa [add_sub_cancel] at h

theorem rk_comm_le_two_mul (F G : Module.End k V) : rk (comm F G) ≤ 2 * rk F := by
  have h := rk_sub_le (F * G) (G * F)
  have h1 := rk_mul_le_left F G
  have h2 := rk_mul_le_right G F
  unfold B0038.comm
  omega

theorem rk_comm_sub_le (F F' G : Module.End k V) :
    rk (comm F' G) ≤ rk (comm F G) + 2 * rk (F' - F) := by
  have e : comm F' G = comm F G + comm (F' - F) G := by
    unfold B0038.comm
    simp only [sub_mul, mul_sub]
    abel
  rw [e]
  exact (rk_add_le _ _).trans (Nat.add_le_add_left (rk_comm_le_two_mul _ _) _)

omit [FiniteDimensional k V] in
theorem finrank_ker_smul_eq {c : k} (hc : c ≠ 0) (F : Module.End k V) :
    finrank k (LinearMap.ker (c • F)) = finrank k (LinearMap.ker F) := by
  rw [LinearMap.ker_smul F c hc]

theorem defect_shear_add_le (A B : Module.End k V) (D : ℕ) (Z : Submodule k V) :
    defect A Z ≤ defect (A - B ^ D) Z + D * defect B Z := by
  have h := defect_add_le (A - B ^ D) (B ^ D) Z
  rw [sub_add_cancel] at h
  exact h.trans (Nat.add_le_add_left (defect_pow_le B Z D) _)

theorem defect_ker_ev2_le (A B : Module.End k V) (D N : ℕ) {f : k[X][X]} (hf : BoxLE N f) :
    defect A (LinearMap.ker (ev2 (A - B ^ D) B f)) +
        defect B (LinearMap.ker (ev2 (A - B ^ D) B f)) ≤
      2 * ((D + 1) * (N + 1) ^ 3) * rk (comm A B) := by
  set Q := ev2 (A - B ^ D) B f
  have h1 := defect_shear_add_le A B D (LinearMap.ker Q)
  have h2 : defect (A - B ^ D) (LinearMap.ker Q) ≤ (N + 1) * (N * rk (comm A B)) := by
    refine (defect_ker_le _ Q).trans ?_
    have := rk_comm_ev2_left_le (A - B ^ D) B hf
    rwa [comm_shear] at this
  have h3 : defect B (LinearMap.ker Q) ≤ (N + 1) * ((N + 1) * ((N + 1) * rk (comm A B))) := by
    refine (defect_ker_le _ Q).trans ?_
    have := rk_comm_ev2_right_le (A - B ^ D) B hf
    rwa [comm_shear] at this
  set ρ := rk (comm A B)
  set dB := defect B (LinearMap.ker Q)
  have h4 : (N + 1) * (N * ρ) ≤ (N + 1) * ((N + 1) * ((N + 1) * ρ)) := by
    gcongr
    · omega
    · exact Nat.le_mul_of_pos_left _ (by omega)
  have h5 : D * dB ≤ D * ((N + 1) * ((N + 1) * ((N + 1) * ρ))) := Nat.mul_le_mul_left _ h3
  have e : 2 * ((D + 1) * (N + 1) ^ 3) * ρ =
      2 * ((N + 1) * ((N + 1) * ((N + 1) * ρ))) + 2 * (D * ((N + 1) * ((N + 1) * ((N + 1) * ρ)))) :=
    by ring
  omega

variable {Z W : Submodule k V} (h : IsCompl Z W)

theorem rk_compress_le_add (F G : Module.End k V) :
    rk (compress h F) ≤ rk (compress h G) + rk (F - G) := by
  refine (rk_le_rk_add_rk_sub _ (compress h G)).trans (Nat.add_le_add_left ?_ _)
  rw [← compress_sub]
  exact rk_compress_le h _

theorem rk_shear_compress_sub_le (A B : Module.End k V) (D : ℕ) :
    rk ((compress h A - compress h B ^ D) - compress h (A - B ^ D)) ≤ D * defect B Z :=
  rk_shear_compress_le h A B D

theorem shear_defect_le_mul (δA δB D : ℕ) : δA + D * δB ≤ (D + 1) * (δA + δB) := by
  have e : (D + 1) * (δA + δB) = D * δA + δA + (D * δB + δB) := by ring
  rw [e]
  omega

theorem cube_bound_le (N D X δA δB : ℕ) (hX : X ≤ D * δB) :
    (N + 1) * ((N + 1) * (N * X)) ≤ (N + 1) * ((N + 1) * ((N + 1) * ((D + 1) * (δA + δB)))) := by
  gcongr
  · omega
  · exact hX.trans (Nat.mul_le_mul (by omega) (by omega))

theorem linear_bound_le (N D δA δB : ℕ) :
    N * δB ≤ (N + 1) * ((N + 1) * ((D + 1) * (δA + δB))) := by
  calc N * δB ≤ (N + 1) * (1 * (1 * (δA + δB))) := by gcongr <;> omega
    _ ≤ (N + 1) * ((N + 1) * ((D + 1) * (δA + δB))) := by gcongr <;> omega

theorem rk_ev2_compress_le (A B : Module.End k V) (D N : ℕ) {f : k[X][X]} (hf : BoxLE N f) :
    rk (ev2 (compress h A - compress h B ^ D) (compress h B) f) ≤
      rk (compress h (ev2 (A - B ^ D) B f)) +
        4 * (N + 1) ^ 3 * (D + 1) * (defect A Z + defect B Z) := by
  have e1 := rk_ev2_sub_ev2_le (compress h A - compress h B ^ D) (compress h (A - B ^ D))
    (compress h B) hf
  have e2 := rk_shear_compress_le h A B D
  have e3 := rk_compress_ev2_sub_le h (A - B ^ D) B hf
  rw [rk_sub_comm] at e3
  have e4 : defect (A - B ^ D) Z ≤ (D + 1) * (defect A Z + defect B Z) :=
    (defect_shear_le A B D Z).trans (shear_defect_le_mul _ _ _)
  have t1 := rk_le_rk_add_rk_sub (ev2 (compress h A - compress h B ^ D) (compress h B) f)
    (ev2 (compress h (A - B ^ D)) (compress h B) f)
  have t2 := rk_le_rk_add_rk_sub (ev2 (compress h (A - B ^ D)) (compress h B) f)
    (compress h (ev2 (A - B ^ D) B f))
  have k1 := cube_bound_le N D _ (defect A Z) (defect B Z) e2
  have k2 := linear_bound_le N D (defect A Z) (defect B Z)
  set a := N + 1 with ha
  set X := a * (a * (a * ((D + 1) * (defect A Z + defect B Z)))) with hX
  have k3 : a * (2 * N * defect B Z + a * (a * defect (A - B ^ D) Z)) ≤ 3 * X := by
    have k4 : a * (a * defect (A - B ^ D) Z) ≤ a * (a * ((D + 1) * (defect A Z + defect B Z))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ e4)
    have k5 : 2 * N * defect B Z ≤ 2 * (a * (a * ((D + 1) * (defect A Z + defect B Z)))) := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ k2
    calc a * (2 * N * defect B Z + a * (a * defect (A - B ^ D) Z)) ≤
        a * (2 * (a * (a * ((D + 1) * (defect A Z + defect B Z)))) +
          a * (a * ((D + 1) * (defect A Z + defect B Z)))) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add k5 k4)
      _ = 3 * X := by rw [hX]; ring
  have e : 4 * a ^ 3 * (D + 1) * (defect A Z + defect B Z) = X + 3 * X := by rw [hX]; ring
  omega

theorem finrank_ker_ev2_compress_le' (A B : Module.End k V) (D N : ℕ) {f : k[X][X]}
    (hf : BoxLE N f) :
    finrank k (LinearMap.ker (ev2 (compress h A - compress h B ^ D) (compress h B) f)) ≤
      finrank k ↥(LinearMap.ker (ev2 (A - B ^ D) B f) ⊓ Z) +
        8 * (N + 1) ^ 3 * (D + 1) * (defect A Z + defect B Z) := by
  have e1 := rk_ev2_sub_ev2_le (compress h A - compress h B ^ D) (compress h (A - B ^ D))
    (compress h B) hf
  have e2 := rk_shear_compress_le h A B D
  have e3 := finrank_ker_ev2_compress_le h (A - B ^ D) B hf
  have e4 : defect (A - B ^ D) Z ≤ (D + 1) * (defect A Z + defect B Z) :=
    (defect_shear_le A B D Z).trans (shear_defect_le_mul _ _ _)
  have t1 := finrank_ker_le_add_rk_sub (ev2 (compress h A - compress h B ^ D) (compress h B) f)
    (ev2 (compress h (A - B ^ D)) (compress h B) f)
  have k1 := cube_bound_le N D _ (defect A Z) (defect B Z) e2
  have k2 := linear_bound_le N D (defect A Z) (defect B Z)
  set a := N + 1 with ha
  set Y := a * (a * ((D + 1) * (defect A Z + defect B Z))) with hY
  set X := a * Y with hX
  have k4 : a * (a * defect (A - B ^ D) Z) ≤ Y := by
    rw [hY]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ e4)
  have k5 : a * (a * (a * defect (A - B ^ D) Z) + N * defect B Z) ≤ 2 * X := by
    calc a * (a * (a * defect (A - B ^ D) Z) + N * defect B Z) ≤ a * (Y + Y) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add k4 k2)
      _ = 2 * X := by rw [hX]; ring
  have k6 : a * (2 * N * defect B Z + a * (a * defect (A - B ^ D) Z)) ≤ 3 * X := by
    have k7 : 2 * N * defect B Z ≤ 2 * Y := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ k2
    calc a * (2 * N * defect B Z + a * (a * defect (A - B ^ D) Z)) ≤ a * (2 * Y + Y) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add k7 k4)
      _ = 3 * X := by rw [hX]; ring
  have e : 8 * a ^ 3 * (D + 1) * (defect A Z + defect B Z) = 8 * X := by rw [hX, hY]; ring
  omega

theorem finrank_ker_aeval_compress_le' (A B : Module.End k V) (D n : ℕ) {p : k[X]}
    (hp : p.natDegree ≤ n) :
    finrank k (LinearMap.ker (aeval (compress h A - compress h B ^ D) p)) ≤
      finrank k ↥(LinearMap.ker (aeval (A - B ^ D) p) ⊓ Z) +
        8 * (n + 1) ^ 3 * (D + 1) * (defect A Z + defect B Z) := by
  have hb : BoxLE n (C p : k[X][X]) := ⟨by rw [natDegree_C]; omega, fun b => by
    rw [coeff_C]; split_ifs <;> simp [hp]⟩
  have := finrank_ker_ev2_compress_le' h A B D n hb
  rwa [ev2_C, ev2_C] at this

theorem compress_eq_zero_of_le (F : Module.End k V) (hZ : Z ≤ LinearMap.ker F) :
    compress h F = 0 :=
  compress_eq_zero_of_le_ker h hZ

theorem compress_aeval_of_defect_eq_zero (T : Module.End k V) (hT : defect T Z = 0) (p : k[X]) :
    compress h (aeval T p) = aeval (compress h T) p := by
  have := rk_compress_aeval_sub_le h T p (Nat.lt_succ_self p.natDegree)
  rw [hT, mul_zero, mul_zero] at this
  exact sub_eq_zero.1 (eq_zero_of_rk_eq_zero _ (Nat.le_zero.1 this))

end

end B0145.Modulus
