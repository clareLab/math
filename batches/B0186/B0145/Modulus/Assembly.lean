module

public import B0145.Modulus.Constants

@[expose] public section

namespace B0145.Modulus

open Module Polynomial B0038

universe u

noncomputable section

def fittingGrowth (t : ℕ) : ℕ := 2 ^ (t ^ 8) * (t * t + 1) ^ 3

def maxDegree (t : ℕ) : ℕ := 2 ^ (t ^ 8) * (t * t) + 1

def torsionCount (t : ℕ) : ℕ := t * (maxDegree t + 8) ^ 1200

def torsionBase (t : ℕ) : ℕ := maxDegree t + 8 + torsionCount t + 2 ^ torsionCount t

def torsionInputConst (t : ℕ) : ℕ :=
  1 + 2 * fittingGrowth t + 2 ^ (t ^ 8) * (2 ^ (t ^ 8) * (t * t) *
    (2 ^ (t ^ 8) * (t * t) + 1) ^ 4) + (2 ^ (t ^ 8) * (t * t) + 1) *
    (2 * (2 ^ (t ^ 8) * (t * t)) * fittingGrowth t +
      (2 ^ (t ^ 8) * (t * t) + 1) * ((2 ^ (t ^ 8) * (t * t) + 1) * fittingGrowth t))

def freeConst (t : ℕ) : ℕ :=
  fittingGrowth t + 2 * (t * t * (t * t + 1) ^ 4) + 5 * t ^ 3 * fittingGrowth t + t * t +
    t * t * (t * (1 + 2 * fittingGrowth t)) + fittingGrowth t

def totalConst (t : ℕ) : ℕ := freeConst t + torsionBase t ^ 3000 * torsionInputConst t

variable {k : Type u} [Field k] {V : Type*} [AddCommGroup V] [Module k V]
  [FiniteDimensional k V]

theorem free_part (A B : Module.End k V) (t : ℕ) (ht : 1 ≤ t) (f : k[X][X])
    (hf : BoxLE (t * t) f) (s : ℕ)
    (hgreedy : ∀ g : k[X][X], g ≠ 0 ∧ BoxLE t g →
      finrank k (LinearMap.ker (ev2 A B (f * g))) ≤ finrank k (LinearMap.ker (ev2 A B f)) + s)
    {V₁ W : Submodule k V} (h : IsCompl V₁ W) (hdisj : Disjoint (LinearMap.ker (ev2 A B f)) V₁)
    (δ ρ : ℕ) (hdA : defect A V₁ ≤ δ) (hdB : defect B V₁ ≤ δ) (hρ : rk (comm A B) ≤ ρ)
    (α β : Prop) :
    ApproxR α β (compress h A) (compress h B) (finrank k V₁ / t +
      (s + 2 * (t * t * (t * t + 1) ^ 4 * ρ) + 5 * t ^ 3 * δ + t * t +
        t * t * (t * (ρ + 2 * δ)) : ℕ)) := by
  have ht1 : t - 1 + 1 = t := Nat.sub_add_cancel ht
  have hK : ∀ c : Fin t × Fin t → k, c ≠ 0 →
      finrank k (LinearMap.ker (∑ x : Fin t × Fin t,
        c x • (compress h A ^ (x.1 : ℕ) * compress h B ^ (x.2 : ℕ)))) ≤
        s + 2 * (t * t * (t * t + 1) ^ 4 * ρ) + 5 * t ^ 3 * δ := by
    intro c hc
    rw [← ev2_boxPoly]
    have hg0 := boxPoly_ne_zero hc
    have hgb : BoxLE (t - 1) (boxPoly c) := boxLE_boxPoly c
    have hgN : BoxLE (t * t) (boxPoly c) := hgb.mono ((Nat.sub_le t 1).trans (Nat.le_mul_self t))
    have e1 := finrank_ker_ev2_compress_le h A B hgb
    rw [ht1] at e1
    have e2 : t * (t * (t * defect A V₁) + (t - 1) * defect B V₁) +
        t * (2 * (t - 1) * defect B V₁ + t * (t * defect A V₁)) ≤ 5 * t ^ 3 * δ := by
      calc t * (t * (t * defect A V₁) + (t - 1) * defect B V₁) +
          t * (2 * (t - 1) * defect B V₁ + t * (t * defect A V₁)) ≤
          t * (t * (t * δ) + t * δ) + t * (2 * t * δ + t * (t * δ)) := by
            have : t - 1 ≤ t := Nat.sub_le t 1
            gcongr
        _ ≤ 5 * t ^ 3 * δ := by
            have h2 : t * t * δ ≤ t * t * t * δ := by
              have : t * t * δ * 1 ≤ t * t * δ * t := Nat.mul_le_mul_left _ ht
              calc t * t * δ = t * t * δ * 1 := by ring
                _ ≤ t * t * δ * t := this
                _ = t * t * t * δ := by ring
            have e : t * (t * (t * δ) + t * δ) + t * (2 * t * δ + t * (t * δ)) =
                2 * (t * t * t * δ) + 3 * (t * t * δ) := by ring
            have e' : 5 * t ^ 3 * δ = 5 * (t * t * t * δ) := by ring
            omega
    have hBL := finrank_ker_add_inf_le (ev2 A B f) (ev2 A B (boxPoly c))
      (ev2 A B (f * boxPoly c)) V₁ hdisj
    have r1 := rk_ev2_mul_sub_le A B hf hgN
    have r2 := rk_ev2_mul_sub_le_swap A B hf hgN
    have hgr := hgreedy (boxPoly c) ⟨hg0, hgb.mono (Nat.sub_le t 1)⟩
    have r3 : t * t * (t * t + 1) ^ 4 * rk (comm A B) ≤ t * t * (t * t + 1) ^ 4 * ρ :=
      Nat.mul_le_mul_left _ hρ
    omega
  obtain ⟨A', B', c, uA, uB, hA, hB⟩ := free_level (compress h A) (compress h B) t
    (s + 2 * (t * t * (t * t + 1) ^ 4 * ρ) + 5 * t ^ 3 * δ) ht hK
  have hρ1 : rk (comm (compress h A) (compress h B)) ≤ ρ + 2 * δ := by
    have := rk_comm_compress_le h A B
    omega
  have hE : t * (s + 2 * (t * t * (t * t + 1) ^ 4 * ρ) + 5 * t ^ 3 * δ + t * t +
      t * t * (t * rk (comm (compress h A) (compress h B)))) ≤
      t * (s + 2 * (t * t * (t * t + 1) ^ 4 * ρ) + 5 * t ^ 3 * δ + t * t +
        t * t * (t * (ρ + 2 * δ))) := by
    gcongr
  have ht0 : 0 < t := by omega
  have key : ∀ x : ℕ, t * x ≤ finrank k V₁ + t * (s + 2 * (t * t * (t * t + 1) ^ 4 * ρ) +
      5 * t ^ 3 * δ + t * t + t * t * (t * (ρ + 2 * δ))) →
      (x : ℝ) ≤ finrank k V₁ / t + (s + 2 * (t * t * (t * t + 1) ^ 4 * ρ) + 5 * t ^ 3 * δ +
        t * t + t * t * (t * (ρ + 2 * δ)) : ℕ) := by
    intro x hx
    have := real_le_of_nat_mul_le (a := 1) ht0 (by rw [one_mul]; exact hx)
    rw [Nat.cast_one, one_div_mul_eq_div] at this
    exact this
  refine ⟨A', B', c, fun _ => uA, fun _ => uB, key _ ?_, key _ ?_⟩
  · omega
  · omega

theorem combine_bound {a b c d e p q r T n t : ℕ} (x y : ℝ) (_ht : 0 < t)
    (hNI : a + b + c + d + e ≤ p + q + r + T) (hp : (p : ℝ) ≤ n / t) (hq : (q : ℝ) ≤ n / t)
    (hr : (r : ℝ) ≤ n / t) (hx : x ≤ n / t) (hy : y ≤ n / t) :
    (a : ℝ) + (x + b) + (c + (y + d)) + e ≤ 5 * (n : ℝ) / t + T := by
  have h : ((a + b + c + d + e : ℕ) : ℝ) ≤ ((p + q + r + T : ℕ) : ℝ) := by exact_mod_cast hNI
  push_cast at h
  have e5 : 5 * (n : ℝ) / t = n / t + n / t + n / t + n / t + n / t := by ring
  linarith

theorem le_div_of_mul_le {t a n : ℕ} (ht : 0 < t) (h : t * a ≤ n) : (a : ℝ) ≤ n / t := by
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  rw [le_div_iff₀ ht']
  have : ((t * a : ℕ) : ℝ) ≤ n := by exact_mod_cast h
  push_cast at this
  linarith

theorem div_le_div_of_le_of_le {a b t D : ℕ} (hab : a ≤ b) (ht : 0 < t) (htD : t ≤ D) :
    (a : ℝ) / D ≤ b / t := by
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have hD' : (t : ℝ) ≤ D := by exact_mod_cast htD
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  calc (a : ℝ) / D ≤ b / D := div_le_div_of_nonneg_right hab' (by positivity)
    _ ≤ b / t := div_le_div_of_nonneg_left (by positivity) ht' hD'

set_option exponentiation.threshold 2048 in
theorem approx_main (A B : Module.End k V) (t : ℕ) (ht : 16 ≤ t) (hρ : 1 ≤ rk (comm A B)) :
    ApproxR (IsUnit A) (IsUnit B) A B
      (5 * (finrank k V : ℝ) / t + (totalConst t * rk (comm A B) : ℕ)) := by
  classical
  have ht0 : 0 < t := by omega
  obtain ⟨l, hlG, hlen, hgreedy⟩ := exists_greedy (fun f : k[X][X] => f ≠ 0 ∧ BoxLE t f)
    (fun f => finrank k (LinearMap.ker (ev2 A B f))) (finrank k V) (finrank k V / t)
    (fun _ => Submodule.finrank_le _)
  have hlent : l.length ≤ t := by
    have h1 := Nat.div_add_mod (finrank k V) t
    have h2 := Nat.mod_lt (finrank k V) ht0
    have h3 : l.length * (finrank k V / t + 1) < t * (finrank k V / t + 1) := by
      have : t * (finrank k V / t + 1) = t * (finrank k V / t) + t := by ring
      omega
    exact (Nat.lt_of_mul_lt_mul_right h3).le
  have hf0 : l.prod ≠ 0 := list_prod_ne_zero l fun f hf => (hlG f hf).1
  have hfbox : BoxLE (t * t) l.prod :=
    (boxLE_list_prod l fun f hf => (hlG f hf).2).mono (Nat.mul_le_mul_right _ hlent)
  generalize l.prod = f at hf0 hfbox hgreedy
  obtain ⟨j, hj1, hj2, C₁, hdisj, hC₁, hdimC₁, hkerdisj, hdefV, hdefZ⟩ :=
    dyadic_split (ev2 A B f) (t ^ 8) (Nat.one_le_pow _ _ ht0)
  have hJ : j ≤ 2 ^ (t ^ 8) :=
    hj2.trans (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _))
  set ρ := rk (comm A B) with hρdef
  have hcA : rk (comm (ev2 A B f) A) ≤ (t * t + 1) ^ 3 * ρ := by
    refine (rk_comm_ev2_left_le A B hfbox).trans ?_
    calc (t * t + 1) * (t * t * ρ) ≤ (t * t + 1) * ((t * t + 1) * ((t * t + 1) * ρ)) := by
          gcongr
          · omega
          · exact Nat.le_mul_of_pos_left _ (by omega)
      _ = (t * t + 1) ^ 3 * ρ := by ring
  have hcB : rk (comm (ev2 A B f) B) ≤ (t * t + 1) ^ 3 * ρ :=
    (rk_comm_ev2_right_le A B hfbox).trans (le_of_eq (by ring))
  have hjc : ∀ x, j * ((t * t + 1) ^ 3 * x) ≤ fittingGrowth t * x := fun x => by
    unfold fittingGrowth
    calc j * ((t * t + 1) ^ 3 * x) ≤ 2 ^ (t ^ 8) * ((t * t + 1) ^ 3 * x) :=
          Nat.mul_le_mul_right _ hJ
      _ = 2 ^ (t ^ 8) * (t * t + 1) ^ 3 * x := by ring
  have hdAZ : defect A (LinearMap.ker (ev2 A B f ^ j)) ≤ fittingGrowth t * ρ :=
    (hdefZ A).trans ((Nat.mul_le_mul_left _ hcA).trans (hjc ρ))
  have hdBZ : defect B (LinearMap.ker (ev2 A B f ^ j)) ≤ fittingGrowth t * ρ :=
    (hdefZ B).trans ((Nat.mul_le_mul_left _ hcB).trans (hjc ρ))
  have hdAV : defect A (fittingCompl (ev2 A B f) j) ≤ fittingGrowth t * ρ + finrank k C₁ :=
    (hdefV A).trans (Nat.add_le_add_right ((Nat.mul_le_mul_left _ hcA).trans (hjc ρ)) _)
  have hdBV : defect B (fittingCompl (ev2 A B f) j) ≤ fittingGrowth t * ρ + finrank k C₁ :=
    (hdefV B).trans (Nat.add_le_add_right ((Nat.mul_le_mul_left _ hcB).trans (hjc ρ)) _)
  obtain ⟨g₁, g₂, -⟩ := isCompl_three hdisj hC₁
  have HV := free_part A B t (by omega) f hfbox (finrank k V / t) hgreedy g₁ hkerdisj
    (fittingGrowth t * ρ + finrank k C₁) ρ hdAV hdBV le_rfl (IsUnit A) (IsUnit B)
  set D := j * (t * t) + 1 with hDdef
  have hDmax : D ≤ maxDegree t := by
    rw [hDdef]
    unfold maxDegree
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hJ) _
  have hm₂ : 1 ≤ torsionCount t := by
    unfold torsionCount
    exact Nat.mul_pos ht0 (pow_pos (by omega) _)
  have hq : BoxLE (D - 1) (f ^ j) := by
    rw [hDdef, Nat.add_sub_cancel]
    exact hfbox.pow j
  set z := torsionInputConst t with hzdef
  have hJN : j * (t * t) ≤ 2 ^ (t ^ 8) * (t * t) := Nat.mul_le_mul_right _ hJ
  have hx₀ : 1 ≤ z * ρ := by
    have : 1 ≤ z := by rw [hzdef]; unfold torsionInputConst; omega
    exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have hz1 : (1 + 2 * fittingGrowth t) * ρ ≤ z * ρ := by
    refine Nat.mul_le_mul_right _ ?_
    rw [hzdef]
    unfold torsionInputConst
    omega
  have HZ := torsion_approx (compress g₂ A) (compress g₂ B) D (torsionCount t) (by omega) hm₂
    (f ^ j) (pow_ne_zero _ hf0) hq (IsUnit A) (IsUnit B) (z * ρ) hx₀
    (by
      have h := rk_comm_compress_le g₂ A B
      have e : (1 + 2 * fittingGrowth t) * ρ = ρ + fittingGrowth t * ρ + fittingGrowth t * ρ := by
        ring
      omega)
    (by
      have h1 := rk_compress_ev2_sub_le g₂ A B (hfbox.pow j)
      have h2 := rk_le_rk_add_rk_sub (ev2 (compress g₂ A) (compress g₂ B) (f ^ j))
        (compress g₂ (ev2 A B (f ^ j)))
      rw [rk_sub_comm] at h1
      have h3 := rk_compress_le_add g₂ (ev2 A B (f ^ j)) (ev2 A B f ^ j)
      rw [compress_eq_zero_of_le g₂ _ le_rfl, rk_zero, zero_add] at h3
      have h4 := rk_ev2_pow_sub_le A B hfbox j
      rw [← hρdef] at h4
      have h5 : j * ((j * (t * t)) * (j * (t * t) + 1) ^ 4 * ρ) ≤
          2 ^ (t ^ 8) * ((2 ^ (t ^ 8) * (t * t)) * (2 ^ (t ^ 8) * (t * t) + 1) ^ 4) * ρ := by
        calc j * ((j * (t * t)) * (j * (t * t) + 1) ^ 4 * ρ) ≤
            2 ^ (t ^ 8) * ((2 ^ (t ^ 8) * (t * t)) * (2 ^ (t ^ 8) * (t * t) + 1) ^ 4 * ρ) := by
              gcongr
          _ = _ := by ring
      have h6 : (j * (t * t) + 1) * (2 * (j * (t * t)) *
          defect B (LinearMap.ker (ev2 A B f ^ j)) + (j * (t * t) + 1) *
            ((j * (t * t) + 1) * defect A (LinearMap.ker (ev2 A B f ^ j)))) ≤
          (2 ^ (t ^ 8) * (t * t) + 1) * (2 * (2 ^ (t ^ 8) * (t * t)) * fittingGrowth t +
            (2 ^ (t ^ 8) * (t * t) + 1) * ((2 ^ (t ^ 8) * (t * t) + 1) * fittingGrowth t)) * ρ := by
        calc (j * (t * t) + 1) * (2 * (j * (t * t)) *
            defect B (LinearMap.ker (ev2 A B f ^ j)) + (j * (t * t) + 1) *
              ((j * (t * t) + 1) * defect A (LinearMap.ker (ev2 A B f ^ j)))) ≤
            (2 ^ (t ^ 8) * (t * t) + 1) * (2 * (2 ^ (t ^ 8) * (t * t)) * (fittingGrowth t * ρ) +
              (2 ^ (t ^ 8) * (t * t) + 1) * ((2 ^ (t ^ 8) * (t * t) + 1) *
                (fittingGrowth t * ρ))) := by
              gcongr
          _ = _ := by ring
      have e : z * ρ = ρ + 2 * fittingGrowth t * ρ +
          2 ^ (t ^ 8) * ((2 ^ (t ^ 8) * (t * t)) * (2 ^ (t ^ 8) * (t * t) + 1) ^ 4) * ρ +
          (2 ^ (t ^ 8) * (t * t) + 1) * (2 * (2 ^ (t ^ 8) * (t * t)) * fittingGrowth t +
            (2 ^ (t ^ 8) * (t * t) + 1) * ((2 ^ (t ^ 8) * (t * t) + 1) * fittingGrowth t)) * ρ := by
        rw [hzdef]
        unfold torsionInputConst
        ring
      omega)
    (fun hA => by
      have h := finrank_ker_compress_le g₂ A
      rw [LinearMap.ker_eq_bot.2 ((Module.End.isUnit_iff A).1 hA).1, bot_inf_eq,
        finrank_bot] at h
      have : fittingGrowth t * ρ ≤ z * ρ := Nat.mul_le_mul_right _ (by
        rw [hzdef]; unfold torsionInputConst; omega)
      omega)
    (fun hB => by
      have h := finrank_ker_compress_le g₂ B
      rw [LinearMap.ker_eq_bot.2 ((Module.End.isUnit_iff B).1 hB).1, bot_inf_eq,
        finrank_bot] at h
      have : fittingGrowth t * ρ ≤ z * ρ := Nat.mul_le_mul_right _ (by
        rw [hzdef]; unfold torsionInputConst; omega)
      omega)
  have T := approxR_two hdisj hC₁ g₁ g₂ (A := A) (B := B)
    (δ₁ := ((fittingGrowth t * ρ + finrank k C₁ : ℕ) : ℝ)) (δ₂ := ((fittingGrowth t * ρ : ℕ) : ℝ))
    (by exact_mod_cast hdAV) (by exact_mod_cast hdBV) (by exact_mod_cast hdAZ)
    (by exact_mod_cast hdBZ) HV HZ
  refine T.mono ?_
  have hΛ : D + 8 ≤ torsionBase t := by
    unfold torsionBase
    exact (Nat.add_le_add_right hDmax 8).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  have hm : torsionCount t ≤ torsionBase t := by
    unfold torsionBase
    exact (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  have hpm : 2 ^ torsionCount t ≤ torsionBase t := by
    unfold torsionBase
    exact Nat.le_add_left _ _
  have hTC := torsionConst_le hΛ hm hpm
  have hSC : t * kernelTotalConst D ≤ torsionCount t := by
    have h1 := kernelTotalConst_le (Λ := D + 8) (D := D) le_rfl
    unfold torsionCount
    exact Nat.mul_le_mul_left _ (h1.trans (Nat.pow_le_pow_left (by omega) _))
  have h7 : 7 * t ^ 3 + 2 ≤ t ^ 7 := by
    have h4 : 16 ≤ t ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left ht 4)
    have h3 : 1 ≤ t ^ 3 := Nat.one_le_pow _ _ ht0
    have e : t ^ 7 = t ^ 3 * t ^ 4 := by ring
    nlinarith
  have hWc : t * ((7 * t ^ 3 + 2) * finrank k C₁) ≤ finrank k V := by
    calc t * ((7 * t ^ 3 + 2) * finrank k C₁) ≤ t * (t ^ 7 * finrank k C₁) := by gcongr
      _ = t ^ 8 * finrank k C₁ := by ring
      _ ≤ finrank k V := hdimC₁
  have hY :
      t * (kernelTotalConst D * (finrank k ↥(LinearMap.ker (ev2 A B f ^ j)) / torsionCount t)) ≤
      finrank k V := by
    calc t * (kernelTotalConst D * (finrank k ↥(LinearMap.ker (ev2 A B f ^ j)) / torsionCount t)) =
        t * kernelTotalConst D * (finrank k ↥(LinearMap.ker (ev2 A B f ^ j)) / torsionCount t) := by
          ring
      _ ≤ torsionCount t * (finrank k ↥(LinearMap.ker (ev2 A B f ^ j)) / torsionCount t) :=
          Nat.mul_le_mul_right _ hSC
      _ ≤ finrank k ↥(LinearMap.ker (ev2 A B f ^ j)) := Nat.mul_div_le _ _
      _ ≤ finrank k V := Submodule.finrank_le _
  have hTD : torsionConst D (torsionCount t) * (z * ρ) ≤ torsionBase t ^ 3000 * (z * ρ) :=
    Nat.mul_le_mul_right _ hTC
  have htt : t * t ≤ t * t * ρ := Nat.le_mul_of_pos_right _ hρ
  refine combine_bound (n := finrank k V) (t := t) _ _ ht0 (p := finrank k V / t)
    (q := (7 * t ^ 3 + 2) * finrank k C₁)
    (r := kernelTotalConst D * (finrank k ↥(LinearMap.ker (ev2 A B f ^ j)) / torsionCount t)) ?_
    (le_div_of_mul_le ht0 (Nat.mul_div_le _ _)) (le_div_of_mul_le ht0 hWc)
    (le_div_of_mul_le ht0 hY) ?_ ?_
  · have key : fittingGrowth t * ρ + finrank k C₁ + (finrank k V / t +
        2 * (t * t * (t * t + 1) ^ 4 * ρ) + 5 * t ^ 3 * (fittingGrowth t * ρ + finrank k C₁) +
        t * t + t * t * (t * (ρ + 2 * (fittingGrowth t * ρ + finrank k C₁)))) +
        fittingGrowth t * ρ + (torsionConst D (torsionCount t) * (z * ρ) +
          kernelTotalConst D * (finrank k ↥(LinearMap.ker (ev2 A B f ^ j)) / torsionCount t)) +
        finrank k C₁ + t * t * ρ + torsionBase t ^ 3000 * (z * ρ) =
        finrank k V / t + (7 * t ^ 3 + 2) * finrank k C₁ +
          kernelTotalConst D * (finrank k ↥(LinearMap.ker (ev2 A B f ^ j)) / torsionCount t) +
          totalConst t * ρ + t * t + torsionConst D (torsionCount t) * (z * ρ) := by
      rw [hzdef]
      unfold totalConst freeConst
      ring
    omega
  · exact div_le_div_of_le_of_le (Submodule.finrank_le _) ht0 le_rfl
  · have hDt : t ≤ D := by
      rw [hDdef]
      exact (Nat.le_mul_self t).trans ((Nat.le_mul_of_pos_left _ (by omega)).trans
        (Nat.le_succ _))
    exact div_le_div_of_le_of_le (Submodule.finrank_le _) ht0 hDt

end

end B0145.Modulus
