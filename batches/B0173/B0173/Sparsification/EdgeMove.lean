module

public import B0173.Sparsification.WeightSum
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

namespace B0173

open Finset

noncomputable section

variable {n : ℕ}

def stateNormSq (ψ : (Fin n → Fin 2) → ℂ) : ℝ := ∑ c, ‖ψ c‖ ^ 2

def relabelState (σ : Equiv.Perm (Fin n)) (ψ : (Fin n → Fin 2) → ℂ) : (Fin n → Fin 2) → ℂ :=
  fun c => ψ (c ∘ σ)

theorem sum_comp_perm (σ : Equiv.Perm (Fin n)) (F : (Fin n → Fin 2) → ℝ) :
    ∑ c, F (c ∘ σ) = ∑ c, F c :=
  Fintype.sum_equiv (σ.symm.arrowCongr (Equiv.refl (Fin 2))) _ _ fun _c => rfl

theorem sqrt_sum_norm_sq_add_le {ι : Type} (S : Finset ι) (a b : ι → ℂ) :
    Real.sqrt (∑ i ∈ S, ‖a i + b i‖ ^ 2) ≤
      Real.sqrt (∑ i ∈ S, ‖a i‖ ^ 2) + Real.sqrt (∑ i ∈ S, ‖b i‖ ^ 2) := by
  set A := ∑ i ∈ S, ‖a i‖ ^ 2
  set B := ∑ i ∈ S, ‖b i‖ ^ 2
  have hA : 0 ≤ A := sum_nonneg fun i _ => sq_nonneg _
  have hB : 0 ≤ B := sum_nonneg fun i _ => sq_nonneg _
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt S (fun i => ‖a i‖) (fun i => ‖b i‖)
  have h1 : ∑ i ∈ S, ‖a i + b i‖ ^ 2 ≤ A + 2 * ∑ i ∈ S, ‖a i‖ * ‖b i‖ + B := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have := norm_add_le (a i) (b i)
    have h0 : 0 ≤ ‖a i + b i‖ := norm_nonneg _
    nlinarith [norm_nonneg (a i), norm_nonneg (b i)]
  have h2 : A + 2 * ∑ i ∈ S, ‖a i‖ * ‖b i‖ + B ≤ (Real.sqrt A + Real.sqrt B) ^ 2 := by
    have e : (Real.sqrt A + Real.sqrt B) ^ 2 = A + 2 * (Real.sqrt A * Real.sqrt B) + B := by
      rw [add_sq, Real.sq_sqrt hA, Real.sq_sqrt hB]
      ring
    rw [e]
    linarith
  rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg A) (Real.sqrt_nonneg B))]
  exact Real.sqrt_le_sqrt (h1.trans h2)

theorem biasedEnergy_eq_sum_norm (s : Fin n → ℝ) (ψ : (Fin n → Fin 2) → ℂ) (x y : Fin n) :
    biasedEnergy s ψ x y = ∑ c, ‖if c x = 1 ∧ c y = 0 then
      (s x : ℂ) * ψ c - (s y : ℂ) * ψ (c ∘ Equiv.swap x y) else 0‖ ^ 2 := by
  unfold biasedEnergy
  refine sum_congr rfl fun c _ => ?_
  split_ifs <;> simp

theorem sqrt_biasedEnergy_add_le (s : Fin n → ℝ) (ψ χ : (Fin n → Fin 2) → ℂ) (x y : Fin n) :
    Real.sqrt (biasedEnergy s (ψ + χ) x y) ≤
      Real.sqrt (biasedEnergy s ψ x y) + Real.sqrt (biasedEnergy s χ x y) := by
  rw [biasedEnergy_eq_sum_norm, biasedEnergy_eq_sum_norm, biasedEnergy_eq_sum_norm]
  refine le_of_eq_of_le ?_ (sqrt_sum_norm_sq_add_le univ _ _)
  congr 1
  refine sum_congr rfl fun c _ => ?_
  congr 2
  split_ifs
  · simp only [Pi.add_apply]
    ring
  · simp

theorem biasedEnergy_le_stateNormSq {s : Fin n → ℝ} {K : ℝ} (hs : ∀ i, |s i| ≤ K)
    (χ : (Fin n → Fin 2) → ℂ) (x y : Fin n) :
    biasedEnergy s χ x y ≤ 4 * K ^ 2 * stateNormSq χ := by
  have hK : 0 ≤ K := (abs_nonneg _).trans (hs x)
  have h1 : ∀ c, (if c x = 1 ∧ c y = 0 then
      ‖(s x : ℂ) * χ c - (s y : ℂ) * χ (c ∘ Equiv.swap x y)‖ ^ 2 else 0) ≤
      2 * K ^ 2 * (‖χ c‖ ^ 2 + ‖χ (c ∘ Equiv.swap x y)‖ ^ 2) := by
    intro c
    split_ifs
    · have h2 := norm_sub_le ((s x : ℂ) * χ c) ((s y : ℂ) * χ (c ∘ Equiv.swap x y))
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs] at h2
      have hx := hs x
      have hy := hs y
      have ha := norm_nonneg (χ c)
      have hb := norm_nonneg (χ (c ∘ Equiv.swap x y))
      have h3 : |s x| * ‖χ c‖ + |s y| * ‖χ (c ∘ Equiv.swap x y)‖ ≤
          K * ‖χ c‖ + K * ‖χ (c ∘ Equiv.swap x y)‖ := by
        gcongr
      have h4 := norm_nonneg ((s x : ℂ) * χ c - (s y : ℂ) * χ (c ∘ Equiv.swap x y))
      nlinarith [sq_nonneg (‖χ c‖ - ‖χ (c ∘ Equiv.swap x y)‖)]
    · positivity
  unfold biasedEnergy stateNormSq
  refine (sum_le_sum fun c _ => h1 c).trans (le_of_eq ?_)
  rw [← mul_sum, sum_add_distrib, sum_comp_perm (Equiv.swap x y) (fun c => ‖χ c‖ ^ 2)]
  ring

theorem stateNormSq_relabel (σ : Equiv.Perm (Fin n)) (χ : (Fin n → Fin 2) → ℂ) :
    stateNormSq (relabelState σ χ) = stateNormSq χ :=
  sum_comp_perm σ fun c => ‖χ c‖ ^ 2

theorem stateNormSq_sub_relabel_swap (ψ : (Fin n → Fin 2) → ℂ) {x x' : Fin n} :
    stateNormSq (relabelState (Equiv.swap x x') ψ - ψ) =
      2 * biasedEnergy (fun _ => (1 : ℝ)) ψ x x' := by
  set sw := Equiv.swap x x'
  set A : (Fin n → Fin 2) → Prop := fun c => c x = 1 ∧ c x' = 0
  set f : (Fin n → Fin 2) → ℝ := fun c => ‖ψ c - ψ (c ∘ sw)‖ ^ 2
  have hsw : ∀ c : Fin n → Fin 2, c ∘ sw ∘ sw = c := fun c => by
    funext k
    simp [sw, Equiv.swap_apply_self]
  have hterm : ∀ c, ‖ψ (c ∘ sw) - ψ c‖ ^ 2 =
      (if A c then f c else 0) + (if A (c ∘ sw) then f (c ∘ sw) else 0) := by
    intro c
    by_cases hxx : x = x'
    · have : c ∘ sw = c := by
        funext k
        simp [sw, hxx]
      simp only [A, f, this, sub_self, norm_zero]
      split_ifs <;> simp
    by_cases h1 : A c
    · have h2 : ¬ A (c ∘ sw) := by
        simp only [A, Function.comp_apply, sw, Equiv.swap_apply_left, Equiv.swap_apply_right]
        omega
      rw [ite_eq_left h1, ite_eq_right h2, add_zero]
      simp only [f]
      rw [← norm_neg, neg_sub]
    · by_cases h2 : A (c ∘ sw)
      · rw [ite_eq_right h1, ite_eq_left h2, zero_add]
        simp only [f]
        rw [Function.comp_assoc, hsw]
      · rw [ite_eq_right h1, ite_eq_right h2, add_zero]
        have hc : c x = c x' := by
          simp only [A, Function.comp_apply, sw, Equiv.swap_apply_left,
            Equiv.swap_apply_right, not_and] at h1 h2
          rcases Fin.exists_fin_two.1 ⟨c x, rfl⟩ with h | h <;>
            rcases Fin.exists_fin_two.1 ⟨c x', rfl⟩ with h' | h' <;> simp_all
        have : c ∘ sw = c := by
          funext k
          simp only [Function.comp_apply, sw]
          by_cases hk : k = x
          · rw [hk, Equiv.swap_apply_left, hc]
          · by_cases hk' : k = x'
            · rw [hk', Equiv.swap_apply_right, hc]
            · rw [Equiv.swap_apply_of_ne_of_ne hk hk']
        rw [this, sub_self, norm_zero]
        norm_num
  unfold stateNormSq relabelState
  simp only [Pi.sub_apply, hterm]
  rw [sum_add_distrib, sum_comp_perm sw (fun c => if A c then f c else 0), ← two_mul]
  congr 1
  unfold biasedEnergy
  refine sum_congr rfl fun c _ => ?_
  simp only [A, f, Complex.ofReal_one, one_mul]
  rfl

theorem biasedEnergy_const_mul_le {s : Fin n → ℝ} {x x' : Fin n} {a : ℝ} (ha : 1 ≤ a)
    (hx : s x = a) (hx' : s x' = a) (ψ : (Fin n → Fin 2) → ℂ) :
    biasedEnergy (fun _ => (1 : ℝ)) ψ x x' ≤ biasedEnergy s ψ x x' := by
  unfold biasedEnergy
  refine sum_le_sum fun c _ => ?_
  split_ifs
  · rw [hx, hx']
    have e2 : ‖(a : ℂ) * ψ c - (a : ℂ) * ψ (c ∘ Equiv.swap x x')‖ ^ 2 =
        a ^ 2 * ‖ψ c - ψ (c ∘ Equiv.swap x x')‖ ^ 2 := by
      rw [← mul_sub, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [e2]
    simp only [Complex.ofReal_one, one_mul]
    have : 1 ≤ a ^ 2 := by nlinarith
    exact le_mul_of_one_le_left (sq_nonneg _) this
  · exact le_rfl

theorem biasedEnergy_relabel (s : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (hs : ∀ i, s (σ i) = s i)
    (ψ : (Fin n → Fin 2) → ℂ) (x y : Fin n) :
    biasedEnergy s ψ (σ x) (σ y) = biasedEnergy s (relabelState σ.symm ψ) x y := by
  unfold biasedEnergy relabelState
  rw [← sum_comp_perm σ.symm]
  refine sum_congr rfl fun c _ => ?_
  simp only [Function.comp_apply, Equiv.symm_apply_apply, hs]
  have e : c ∘ σ.symm ∘ Equiv.swap (σ x) (σ y) = c ∘ Equiv.swap x y ∘ σ.symm := by
    funext k
    simp only [Function.comp_apply]
    congr 1
    rw [Equiv.swap_apply_apply]
    simp
  rw [Function.comp_assoc, e, ← Function.comp_assoc]

theorem sqrt_biasedEnergy_move_le {L : Finset (Fin n)} {α β K : ℝ} (hα : 1 ≤ α ∧ α ≤ K)
    (hβ : 1 ≤ β ∧ β ≤ K) (ψ : (Fin n → Fin 2) → ℂ) {x x' y y' : Fin n} (hx : x ∈ L)
    (hx' : x' ∈ L) (hy : y ∉ L) (hy' : y' ∉ L) :
    Real.sqrt (biasedEnergy (sideField L α β) ψ x' y') ≤
      Real.sqrt (biasedEnergy (sideField L α β) ψ x y) +
        Real.sqrt (16 * K ^ 2 * (biasedEnergy (sideField L α β) ψ x x' +
          biasedEnergy (sideField L α β) ψ y y')) := by
  set s := sideField L α β with hsdef
  have hK : 0 ≤ K := by linarith [hα.1, hα.2]
  have hsK : ∀ i, |s i| ≤ K := fun i => by
    simp only [hsdef, sideField]
    split_ifs
    · rw [abs_of_nonneg (by linarith [hα.1])]
      exact hα.2
    · rw [abs_of_nonneg (by linarith [hβ.1])]
      exact hβ.2
  set σ₁ := Equiv.swap x x'
  set σ₂ := Equiv.swap y y'
  set σ := σ₁ * σ₂
  have hxy' : x ≠ y' := fun h => hy' (h ▸ hx)
  have hx'y : x' ≠ y := fun h => hy (h ▸ hx')
  have hxy : x ≠ y := fun h => hy (h ▸ hx)
  have hx'y' : x' ≠ y' := fun h => hy' (h ▸ hx')
  have hσx : σ x = x' := by
    simp only [σ, σ₁, σ₂, Equiv.Perm.mul_apply]
    rw [Equiv.swap_apply_of_ne_of_ne hxy hxy', Equiv.swap_apply_left]
  have hσy : σ y = y' := by
    simp only [σ, σ₁, σ₂, Equiv.Perm.mul_apply]
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (Ne.symm hxy') (Ne.symm hx'y')]
  have hsσ : ∀ i, s (σ i) = s i := by
    intro i
    simp only [σ, σ₁, σ₂, Equiv.Perm.mul_apply, hsdef, sideField]
    have h1 : ∀ j, (Equiv.swap x x' j ∈ L ↔ j ∈ L) := fun j => by
      by_cases a : j = x
      · subst a
        rw [Equiv.swap_apply_left]
        exact ⟨fun _ => hx, fun _ => hx'⟩
      · by_cases b : j = x'
        · subst b
          rw [Equiv.swap_apply_right]
          exact ⟨fun _ => hx', fun _ => hx⟩
        · rw [Equiv.swap_apply_of_ne_of_ne a b]
    have h2 : ∀ j, (Equiv.swap y y' j ∈ L ↔ j ∈ L) := fun j => by
      by_cases a : j = y
      · subst a
        rw [Equiv.swap_apply_left]
        exact ⟨fun h => absurd h hy', fun h => absurd h hy⟩
      · by_cases b : j = y'
        · subst b
          rw [Equiv.swap_apply_right]
          exact ⟨fun h => absurd h hy, fun h => absurd h hy'⟩
        · rw [Equiv.swap_apply_of_ne_of_ne a b]
    by_cases hi : i ∈ L
    · rw [ite_eq_left ((h1 _).2 ((h2 _).2 hi)), ite_eq_left hi]
    · rw [ite_eq_right (fun h => hi ((h2 _).1 ((h1 _).1 h))), ite_eq_right hi]
  have hmove : biasedEnergy s ψ x' y' = biasedEnergy s (relabelState σ.symm ψ) x y := by
    rw [← hσx, ← hσy]
    exact biasedEnergy_relabel s σ hsσ ψ x y
  have hdecomp : relabelState σ.symm ψ = ψ + (relabelState σ.symm ψ - ψ) := by abel
  have h1 := sqrt_biasedEnergy_add_le s ψ (relabelState σ.symm ψ - ψ) x y
  rw [← hdecomp, ← hmove] at h1
  have h2 := biasedEnergy_le_stateNormSq hsK (relabelState σ.symm ψ - ψ) x y
  have hσinv : σ.symm = σ₂ * σ₁ := by
    simp only [σ, σ₁, σ₂]
    rfl
  have hsplit : relabelState σ.symm ψ - ψ = relabelState σ₂ (relabelState σ₁ ψ - ψ) +
      (relabelState σ₂ ψ - ψ) := by
    funext c
    simp only [relabelState, Pi.sub_apply, Pi.add_apply, hσinv, Equiv.Perm.coe_mul,
      Function.comp_assoc]
    ring
  have hn1 : Real.sqrt (stateNormSq (relabelState σ.symm ψ - ψ)) ≤
      Real.sqrt (stateNormSq (relabelState σ₁ ψ - ψ)) +
        Real.sqrt (stateNormSq (relabelState σ₂ ψ - ψ)) := by
    rw [hsplit]
    have := sqrt_sum_norm_sq_add_le univ (relabelState σ₂ (relabelState σ₁ ψ - ψ))
      (relabelState σ₂ ψ - ψ)
    unfold stateNormSq
    refine this.trans (le_of_eq ?_)
    congr 2
    exact stateNormSq_relabel σ₂ _
  have hd1 : stateNormSq (relabelState σ₁ ψ - ψ) ≤ 2 * biasedEnergy s ψ x x' := by
    rw [stateNormSq_sub_relabel_swap]
    have : biasedEnergy (fun _ => (1 : ℝ)) ψ x x' ≤ biasedEnergy s ψ x x' :=
      biasedEnergy_const_mul_le hα.1 (by simp [hsdef, sideField, hx])
        (by simp [hsdef, sideField, hx']) ψ
    linarith
  have hd2 : stateNormSq (relabelState σ₂ ψ - ψ) ≤ 2 * biasedEnergy s ψ y y' := by
    rw [stateNormSq_sub_relabel_swap]
    have : biasedEnergy (fun _ => (1 : ℝ)) ψ y y' ≤ biasedEnergy s ψ y y' :=
      biasedEnergy_const_mul_le hβ.1 (by simp [hsdef, sideField, hy])
        (by simp [hsdef, sideField, hy']) ψ
    linarith
  have hE1 := biasedEnergy_nonneg s ψ x x'
  have hE2 := biasedEnergy_nonneg s ψ y y'
  have hN0 : 0 ≤ stateNormSq (relabelState σ.symm ψ - ψ) :=
    sum_nonneg fun c _ => sq_nonneg _
  have hN1 : 0 ≤ stateNormSq (relabelState σ₁ ψ - ψ) := sum_nonneg fun c _ => sq_nonneg _
  have hN2 : 0 ≤ stateNormSq (relabelState σ₂ ψ - ψ) := sum_nonneg fun c _ => sq_nonneg _
  have h3 : Real.sqrt (biasedEnergy s (relabelState σ.symm ψ - ψ) x y) ≤
      2 * K * Real.sqrt (stateNormSq (relabelState σ.symm ψ - ψ)) := by
    rw [show 2 * K = Real.sqrt (4 * K ^ 2) by
      rw [show (4 : ℝ) * K ^ 2 = (2 * K) ^ 2 by ring, Real.sqrt_sq (by linarith)],
      ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt h2
  have h4 : Real.sqrt (stateNormSq (relabelState σ₁ ψ - ψ)) +
      Real.sqrt (stateNormSq (relabelState σ₂ ψ - ψ)) ≤
      Real.sqrt (4 * (biasedEnergy s ψ x x' + biasedEnergy s ψ y y')) := by
    set u := Real.sqrt (stateNormSq (relabelState σ₁ ψ - ψ))
    set t := Real.sqrt (stateNormSq (relabelState σ₂ ψ - ψ))
    have hu : u ^ 2 ≤ 2 * biasedEnergy s ψ x x' := by
      rw [Real.sq_sqrt hN1]
      exact hd1
    have ht : t ^ 2 ≤ 2 * biasedEnergy s ψ y y' := by
      rw [Real.sq_sqrt hN2]
      exact hd2
    have hu0 : 0 ≤ u := Real.sqrt_nonneg _
    have ht0 : 0 ≤ t := Real.sqrt_nonneg _
    rw [← Real.sqrt_sq (add_nonneg hu0 ht0)]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (u - t)])
  have h5 : Real.sqrt (16 * K ^ 2 * (biasedEnergy s ψ x x' + biasedEnergy s ψ y y')) =
      2 * K * Real.sqrt (4 * (biasedEnergy s ψ x x' + biasedEnergy s ψ y y')) := by
    rw [show (16 : ℝ) * K ^ 2 * (biasedEnergy s ψ x x' + biasedEnergy s ψ y y') =
        (2 * K) ^ 2 * (4 * (biasedEnergy s ψ x x' + biasedEnergy s ψ y y')) by ring,
      Real.sqrt_mul (sq_nonneg (2 * K)), Real.sqrt_sq (by linarith)]
  have h6 : 2 * K * Real.sqrt (stateNormSq (relabelState σ.symm ψ - ψ)) ≤
      2 * K * Real.sqrt (4 * (biasedEnergy s ψ x x' + biasedEnergy s ψ y y')) :=
    mul_le_mul_of_nonneg_left (hn1.trans h4) (by linarith)
  linarith

end

end B0173
