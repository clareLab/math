module

public import B0088.Entropy.Bias
public import B0088.Importance.Operator

@[expose] public section

namespace B0088

open Finset
open scoped InnerProductSpace

noncomputable def stepWeight (p : ℝ) (t : Bool × Bool) : ℝ :=
  (bif t.1 then p else 1 - p) / 2

theorem sum_stepWeight (p : ℝ) : ∑ t, stepWeight p t = 1 := by
  simp only [stepWeight, Fintype.sum_prod_type, Fintype.sum_bool, Bool.cond_true,
    Bool.cond_false]
  ring

theorem stepWeight_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : Bool × Bool) :
    0 ≤ stepWeight p t := by
  rcases t with ⟨x, e⟩
  cases x <;> simp only [stepWeight, Bool.cond_true, Bool.cond_false] <;> linarith

noncomputable def walkMean {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℝ M] (p : Fin n → ℝ)
    (F : (Fin n → Bool × Bool) → (Fin n → Bool) → M) : M :=
  ∑ a, (∏ j, stepWeight (p j) (a j)) • uniformMean (F a)

section Mean

variable {M : Type*} [AddCommGroup M] [Module ℝ M]

omit [Module ℝ M] in
theorem sum_cons_eq {n : ℕ} {α : Type*} [Fintype α] (F : (Fin (n + 1) → α) → M) :
    ∑ a, F a = ∑ t, ∑ a, F (Fin.cons t a) :=
  ((Fin.consEquiv fun _ => α).sum_comp F).symm.trans (Fintype.sum_prod_type _)

theorem walkMean_succ {n : ℕ} (p : Fin (n + 1) → ℝ)
    (F : (Fin (n + 1) → Bool × Bool) → (Fin (n + 1) → Bool) → M) :
    walkMean p F = ∑ t, ∑ c, (stepWeight (p 0) t / 2) •
      walkMean (fun j => p j.succ) (fun a b => F (Fin.cons t a) (Fin.cons c b)) := by
  simp only [walkMean]
  rw [sum_cons_eq]
  refine sum_congr rfl fun t _ => ?_
  rw [Fintype.sum_bool, smul_sum, smul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [uniformMean_succ, Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  module

theorem sum_stepWeight_smul (p : ℝ) (X : M) :
    ∑ t, ∑ _c : Bool, (stepWeight p t / 2) • X = X := by
  calc ∑ t, ∑ _c : Bool, (stepWeight p t / 2) • X = ∑ t, stepWeight p t • X :=
        sum_congr rfl fun t _ => by rw [Fintype.sum_bool, ← add_smul, add_halves]
    _ = (∑ t, stepWeight p t) • X := (sum_smul ..).symm
    _ = X := by rw [sum_stepWeight, one_smul]

theorem walkMean_succ_eq {n : ℕ} (p : Fin (n + 1) → ℝ)
    (F : (Fin (n + 1) → Bool × Bool) → (Fin (n + 1) → Bool) → M)
    (F' : (Fin n → Bool × Bool) → (Fin n → Bool) → M)
    (h : ∀ t c a b, F (Fin.cons t a) (Fin.cons c b) = F' a b) :
    walkMean p F = walkMean (fun j => p j.succ) F' := by
  rw [walkMean_succ]
  simp only [h]
  exact sum_stepWeight_smul _ _

theorem walkMean_const : ∀ {n : ℕ} (p : Fin n → ℝ) (X : M), walkMean p (fun _ _ => X) = X
  | 0, p, X => by simp [walkMean, uniformMean]
  | n + 1, p, X => by
    rw [walkMean_succ_eq p _ (fun _ _ => X) fun _ _ _ _ => rfl]
    exact walkMean_const _ X

theorem walkMean_sub {n : ℕ} (p : Fin n → ℝ)
    (F F' : (Fin n → Bool × Bool) → (Fin n → Bool) → M) :
    walkMean p (fun a b => F a b - F' a b) = walkMean p F - walkMean p F' := by
  simp only [walkMean, uniformMean, sum_sub_distrib, smul_sub]

theorem walkMean_smul {n : ℕ} (p : Fin n → ℝ) (r : ℝ)
    (F : (Fin n → Bool × Bool) → (Fin n → Bool) → M) :
    walkMean p (fun a b => r • F a b) = r • walkMean p F := by
  unfold walkMean
  rw [smul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [uniformMean_smul, smul_comm]

end Mean

theorem walkMean_mul_left {n : ℕ} (p : Fin n → ℝ) (r : ℝ)
    (F : (Fin n → Bool × Bool) → (Fin n → Bool) → ℝ) :
    walkMean p (fun a b => r * F a b) = r * walkMean p F :=
  walkMean_smul p r F

theorem walkMean_mono {n : ℕ} {p : Fin n → ℝ} (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1)
    {F F' : (Fin n → Bool × Bool) → (Fin n → Bool) → ℝ} (h : ∀ a b, F a b ≤ F' a b) :
    walkMean p F ≤ walkMean p F' := by
  unfold walkMean
  refine sum_le_sum fun a _ => ?_
  rw [smul_eq_mul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (uniformMean_le (h a))
    (prod_nonneg fun j _ => stepWeight_nonneg (hp j).1 (hp j).2 _)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem map_real_smul (U : H ≃ₗᵢ[ℂ] H) (r : ℝ) (x : H) : U (r • x) = r • U x := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul, ← RCLike.real_smul_eq_coe_smul]

theorem walkMean_apply {n : ℕ} (p : Fin n → ℝ) (U : H ≃ₗᵢ[ℂ] H)
    (F : (Fin n → Bool × Bool) → (Fin n → Bool) → H) :
    walkMean p (fun a b => U (F a b)) = U (walkMean p F) := by
  simp only [walkMean, uniformMean, map_sum, map_real_smul]

theorem walkMean_re_inner {n : ℕ} (p : Fin n → ℝ) (v : H)
    (F : (Fin n → Bool × Bool) → (Fin n → Bool) → H) :
    walkMean p (fun a b => RCLike.re ⟪v, F a b⟫_ℂ) = RCLike.re ⟪v, walkMean p F⟫_ℂ := by
  simp only [walkMean, uniformMean, inner_sum, map_sum, re_inner_real_smul_right, smul_eq_mul]

variable {G : Type*} [Group G]

def stepElement (s : G) (t : Bool × Bool) (c : Bool) : G :=
  bif t.1 then (bif c then (bif t.2 then s else s⁻¹) else 1) else 1

def walk : (n : ℕ) → (Fin n → G) → (Fin n → Bool × Bool) → (Fin n → Bool) → G
  | 0, _, _, _ => 1
  | n + 1, s, a, b =>
    stepElement (s 0) (a 0) (b 0) * walk n (Fin.tail s) (Fin.tail a) (Fin.tail b)

def prefixWalk : (n : ℕ) → (Fin n → G) → (Fin n → Bool × Bool) → (Fin n → Bool) → Fin n → G
  | 0, _, _, _, i => i.elim0
  | n + 1, s, a, b, i => Fin.cases 1 (fun k => stepElement (s 0) (a 0) (b 0) *
      prefixWalk n (Fin.tail s) (Fin.tail a) (Fin.tail b) k) i

def suffixWalk : (n : ℕ) → (Fin n → G) → (Fin n → Bool × Bool) → (Fin n → Bool) → Fin n → G
  | 0, _, _, _, i => i.elim0
  | n + 1, s, a, b, i => Fin.cases (walk n (Fin.tail s) (Fin.tail a) (Fin.tail b))
      (fun k => suffixWalk n (Fin.tail s) (Fin.tail a) (Fin.tail b) k) i

section Walks

variable {n : ℕ} (s : Fin (n + 1) → G) (a : Fin (n + 1) → Bool × Bool) (b : Fin (n + 1) → Bool)

theorem walk_succ : walk (n + 1) s a b =
    stepElement (s 0) (a 0) (b 0) * walk n (Fin.tail s) (Fin.tail a) (Fin.tail b) :=
  rfl

theorem prefixWalk_zero : prefixWalk (n + 1) s a b 0 = 1 :=
  rfl

theorem prefixWalk_succ (k : Fin n) : prefixWalk (n + 1) s a b k.succ =
    stepElement (s 0) (a 0) (b 0) * prefixWalk n (Fin.tail s) (Fin.tail a) (Fin.tail b) k :=
  rfl

theorem suffixWalk_zero : suffixWalk (n + 1) s a b 0 =
    walk n (Fin.tail s) (Fin.tail a) (Fin.tail b) :=
  rfl

theorem suffixWalk_succ (k : Fin n) : suffixWalk (n + 1) s a b k.succ =
    suffixWalk n (Fin.tail s) (Fin.tail a) (Fin.tail b) k :=
  rfl

end Walks

theorem walk_eq_prefixWalk_mul : ∀ (n : ℕ) (s : Fin n → G) (a : Fin n → Bool × Bool)
    (b : Fin n → Bool) (i : Fin n),
    walk n s a b = prefixWalk n s a b i * stepElement (s i) (a i) (b i) * suffixWalk n s a b i
  | 0, _, _, _, i => i.elim0
  | n + 1, s, a, b, i => by
    refine Fin.cases ?_ (fun k => ?_) i
    · rw [walk_succ, prefixWalk_zero, suffixWalk_zero, one_mul]
    · rw [walk_succ, prefixWalk_succ, suffixWalk_succ,
        walk_eq_prefixWalk_mul n (Fin.tail s) (Fin.tail a) (Fin.tail b) k]
      simp only [Fin.tail, mul_assoc]

theorem prefixWalk_congr : ∀ (n : ℕ) (s : Fin n → G) (a : Fin n → Bool × Bool)
    (b b' : Fin n → Bool) (i : Fin n), (∀ j, j < i → b j = b' j) →
    prefixWalk n s a b i = prefixWalk n s a b' i
  | 0, _, _, _, _, i => i.elim0
  | n + 1, s, a, b, b', i => by
    refine Fin.cases ?_ (fun k => ?_) i
    · intro _
      rfl
    · intro h
      rw [prefixWalk_succ, prefixWalk_succ, h 0 (Fin.succ_pos k),
        prefixWalk_congr n (Fin.tail s) (Fin.tail a) (Fin.tail b) (Fin.tail b') k
          fun j hj => h j.succ (Fin.succ_lt_succ_iff.mpr hj)]

theorem walkMean_walk : ∀ (n : ℕ) (p : Fin n → ℝ) (s : Fin n → G)
    (π : G →* H ≃ₗᵢ[ℂ] H) (v : H),
    walkMean p (fun a b => π (walk n s a b) v) =
      lazyProduct n (fun j => π (s j)) (fun j => p j / 2) v
  | 0, p, s, π, v => by
    simp only [walk, map_one, LinearIsometryEquiv.coe_one, id_eq]
    exact walkMean_const p v
  | n + 1, p, s, π, v => by
    have ih := walkMean_walk n (fun j => p j.succ) (Fin.tail s) π v
    rw [walkMean_succ, lazyProduct_succ]
    have e : ∀ t c, walkMean (fun j => p j.succ) (fun a b =>
        π (walk (n + 1) s (Fin.cons t a) (Fin.cons c b)) v) =
        π (stepElement (s 0) t c) (lazyProduct n (fun j => π (s j.succ))
          (fun j => p j.succ / 2) v) := by
      intro t c
      simp only [walk_succ, Fin.cons_zero, Fin.tail_cons, map_mul, LinearIsometryEquiv.coe_mul,
        Function.comp_apply]
      rw [walkMean_apply, ih]
      rfl
    simp only [e]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, stepElement, stepWeight, Bool.cond_true,
      Bool.cond_false, map_one, LinearIsometryEquiv.coe_one, id_eq, map_inv,
      LinearIsometryEquiv.coe_inv, lazyAverage]
    module

theorem walkMean_norm_sq_le {n : ℕ} {p : Fin n → ℝ} (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1)
    (s : Fin n → G) (π : G →* H ≃ₗᵢ[ℂ] H) (v : H) :
    walkMean p (fun a b => ‖π (walk n s a b) v - v‖ ^ 2) ≤ ∑ j, p j * ‖π (s j) v - v‖ ^ 2 := by
  have e : ∀ g : G, ‖π g v - v‖ ^ 2 = 2 * ‖v‖ ^ 2 - 2 * RCLike.re ⟪v, π g v⟫_ℂ := fun g => by
    rw [norm_sub_sq (𝕜 := ℂ), LinearIsometryEquiv.norm_map, inner_re_symm]
    ring
  have hl : walkMean p (fun a b => ‖π (walk n s a b) v - v‖ ^ 2) = 2 * ‖v‖ ^ 2 -
      2 * RCLike.re ⟪v, lazyProduct n (fun j => π (s j)) (fun j => p j / 2) v⟫_ℂ := by
    simp only [e]
    rw [walkMean_sub, walkMean_const, walkMean_mul_left, walkMean_re_inner, walkMean_walk]
  rw [hl]
  have h := re_inner_sub_lazyProduct_le (fun j => π (s j)) (fun j => p j / 2)
    (fun j => ⟨by linarith [(hp j).1], by linarith [(hp j).2]⟩) v
  rw [inner_sub_right, map_sub, inner_self_eq_norm_sq] at h
  have h2 : ∑ j, p j / 2 * ‖π (s j) v - v‖ ^ 2 = (∑ j, p j * ‖π (s j) v - v‖ ^ 2) / 2 := by
    rw [sum_div]
    exact sum_congr rfl fun j _ => by ring
  rw [h2] at h
  linarith

theorem walkMean_indicator : ∀ (n : ℕ) (p : Fin n → ℝ) (i : Fin n),
    walkMean p (fun a _ => bif (a i).1 then (1 : ℝ) else 0) = p i
  | 0, _, i => i.elim0
  | n + 1, p, i => by
    refine Fin.cases ?_ (fun k => ?_) i
    · rw [walkMean_succ]
      simp only [Fin.cons_zero, walkMean_const]
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, stepWeight, Bool.cond_true,
        Bool.cond_false, smul_eq_mul]
      ring
    · rw [walkMean_succ_eq p _ (fun a _ => bif (a k).1 then (1 : ℝ) else 0)
        fun t c a b => by simp only [Fin.cons_succ]]
      exact walkMean_indicator n _ k

noncomputable def nearestSign (π : G →* H ≃ₗᵢ[ℂ] H) (v : H) (g : G) (e : Bool) (y : H) : ℝ :=
  if ‖y - π (bif e then g else g⁻¹) v‖ < ‖y - v‖ then 1 else -1

theorem norm_map_sub_eq (π : G →* H ≃ₗᵢ[ℂ] H) (v : H) (g : G) (e : Bool) :
    ‖π (bif e then g else g⁻¹) v - v‖ = ‖π g v - v‖ := by
  cases e
  · have h : π g⁻¹ v - v = π g⁻¹ (v - π g v) := by
      rw [map_sub, map_inv, LinearIsometryEquiv.coe_inv, LinearIsometryEquiv.symm_apply_apply]
    simp only [Bool.cond_false]
    rw [h, LinearIsometryEquiv.norm_map, norm_sub_rev]
  · rfl

theorem rademacher_mul_nearestSign (π : G →* H ≃ₗᵢ[ℂ] H) (v : H) (g : G) (e c : Bool) (u : H)
    (hu : ‖u - v‖ < ‖π g v - v‖ / 2) :
    rademacher c * nearestSign π v g e (π (stepElement g (true, e) c) u) = 1 := by
  have hd := norm_map_sub_eq π v g e
  set h : G := bif e then g else g⁻¹ with hh
  cases c
  · have hs : stepElement g (true, e) false = 1 := rfl
    rw [hs, map_one, LinearIsometryEquiv.coe_one, id_eq]
    have h1 : ‖π h v - v‖ ≤ ‖π h v - u‖ + ‖u - v‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    have h2 : ¬‖u - π h v‖ < ‖u - v‖ := by
      have := norm_sub_rev u (π h v)
      exact not_lt.mpr (by linarith)
    simp only [nearestSign, ← hh, h2, ite_false, rademacher_false]
    norm_num
  · have hs : stepElement g (true, e) true = h := rfl
    rw [hs]
    have h1 : ‖π h u - π h v‖ = ‖u - v‖ := by
      rw [← map_sub, LinearIsometryEquiv.norm_map]
    have h2 : ‖π h v - v‖ ≤ ‖π h v - π h u‖ + ‖π h u - v‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    have h3 : ‖π h u - π h v‖ < ‖π h u - v‖ := by
      have := norm_sub_rev (π h v) (π h u)
      linarith
    simp only [nearestSign, ← hh, h3, ite_true, rademacher_true]
    norm_num

theorem neg_one_le_rademacher_mul_nearestSign (π : G →* H ≃ₗᵢ[ℂ] H) (v : H) (g : G) (e c : Bool)
    (y : H) : -1 ≤ rademacher c * nearestSign π v g e y := by
  unfold nearestSign
  cases c <;> split_ifs <;> norm_num

theorem indicator_le_four_mul {x d : ℝ} (hd : 0 < d) (hx : 0 ≤ x) :
    (if x < d / 2 then (0 : ℝ) else 1) ≤ 4 * x ^ 2 / d ^ 2 := by
  split_ifs with h
  · positivity
  · rw [le_div_iff₀ (by positivity)]
    nlinarith

noncomputable def stepSignCorrelation (π : G →* H ≃ₗᵢ[ℂ] H) (v : H) {n : ℕ} (s : Fin n → G)
    (i : Fin n) (a : Fin n → Bool × Bool) (b : Fin n → Bool) : ℝ :=
  (bif (a i).1 then 1 else 0) * (rademacher (b i) *
    nearestSign π v (s i) (a i).2 (π (stepElement (s i) (a i) (b i) * suffixWalk n s a b i) v))

theorem walkMean_stepSignCorrelation_ge : ∀ (n : ℕ) (p : Fin n → ℝ), (∀ j, 0 ≤ p j ∧ p j ≤ 1) →
    ∀ (s : Fin n → G) (π : G →* H ≃ₗᵢ[ℂ] H) (v : H) (i : Fin n), 0 < ‖π (s i) v - v‖ →
    (∑ j, if i < j then p j * ‖π (s j) v - v‖ ^ 2 else 0) ≤ ‖π (s i) v - v‖ ^ 2 / 16 →
    p i / 2 ≤ walkMean p (stepSignCorrelation π v s i)
  | 0, _, _, _, _, _, i => i.elim0
  | n + 1, p, hp, s, π, v, i => by
    refine Fin.cases ?_ (fun k => ?_) i
    · intro hd hcond
      set d := ‖π (s 0) v - v‖
      have hp' : ∀ j : Fin n, 0 ≤ p j.succ ∧ p j.succ ≤ 1 := fun j => hp j.succ
      have hcond' : ∑ j : Fin n, p j.succ * ‖π (Fin.tail s j) v - v‖ ^ 2 ≤ d ^ 2 / 16 := by
        rw [Fin.sum_univ_succ] at hcond
        simp only [lt_self_iff_false, ite_false, zero_add, Fin.succ_pos, ite_true] at hcond
        exact hcond
      have key : ∀ e c, 1 / 2 ≤ walkMean (fun j => p j.succ) (fun a b => rademacher c *
          nearestSign π v (s 0) e
            (π (stepElement (s 0) (true, e) c * walk n (Fin.tail s) a b) v)) := by
        intro e c
        have h1 : ∀ a b, 1 - 2 * (4 * ‖π (walk n (Fin.tail s) a b) v - v‖ ^ 2 / d ^ 2) ≤
            rademacher c * nearestSign π v (s 0) e
              (π (stepElement (s 0) (true, e) c * walk n (Fin.tail s) a b) v) := by
          intro a b
          rw [map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply]
          have hi := indicator_le_four_mul hd (norm_nonneg (π (walk n (Fin.tail s) a b) v - v))
          by_cases hu : ‖π (walk n (Fin.tail s) a b) v - v‖ < d / 2
          · rw [rademacher_mul_nearestSign π v (s 0) e c _ hu]
            have : 0 ≤ 4 * ‖π (walk n (Fin.tail s) a b) v - v‖ ^ 2 / d ^ 2 := by positivity
            linarith
          · simp only [hu, ite_false] at hi
            have := neg_one_le_rademacher_mul_nearestSign π v (s 0) e c
              (π (stepElement (s 0) (true, e) c) (π (walk n (Fin.tail s) a b) v))
            linarith
        refine le_trans ?_ (walkMean_mono hp' h1)
        rw [walkMean_sub, walkMean_const, walkMean_mul_left]
        have h2 : walkMean (fun j => p j.succ)
            (fun a b => 4 * ‖π (walk n (Fin.tail s) a b) v - v‖ ^ 2 / d ^ 2) =
            4 / d ^ 2 * walkMean (fun j => p j.succ)
              (fun a b => ‖π (walk n (Fin.tail s) a b) v - v‖ ^ 2) := by
          rw [← walkMean_mul_left]
          congr 1
          funext a b
          ring
        rw [h2]
        have h3 := walkMean_norm_sq_le hp' (Fin.tail s) π v
        have h4 : 4 / d ^ 2 * walkMean (fun j => p j.succ)
            (fun a b => ‖π (walk n (Fin.tail s) a b) v - v‖ ^ 2) ≤ 4 / d ^ 2 * (d ^ 2 / 16) :=
          mul_le_mul_of_nonneg_left (h3.trans hcond') (by positivity)
        have h5 : 4 / d ^ 2 * (d ^ 2 / 16) = 1 / 4 := by
          field_simp
          ring
        linarith
      rw [walkMean_succ]
      have hterm : ∀ t c, stepWeight (p 0) t / 2 * (bif t.1 then 1 / 2 else 0) ≤
          (stepWeight (p 0) t / 2) • walkMean (fun j => p j.succ)
            (fun a b => stepSignCorrelation π v s 0 (Fin.cons t a) (Fin.cons c b)) := by
        intro t c
        have hw : 0 ≤ stepWeight (p 0) t / 2 := by
          have := stepWeight_nonneg (hp 0).1 (hp 0).2 t
          linarith
        rcases t with ⟨x, e⟩
        rw [smul_eq_mul]
        cases x
        · simp only [stepSignCorrelation, Fin.cons_zero, Bool.cond_false, zero_mul,
            walkMean_const, mul_zero, le_refl]
        · refine mul_le_mul_of_nonneg_left ?_ hw
          simp only [stepSignCorrelation, Fin.cons_zero, Bool.cond_true, one_mul, suffixWalk_zero,
            Fin.tail_cons]
          exact key e c
      refine le_trans ?_ (sum_le_sum fun t _ => sum_le_sum fun c _ => hterm t c)
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, stepWeight, Bool.cond_true,
        Bool.cond_false]
      linarith
    · intro hd hcond
      rw [walkMean_succ_eq p _ (stepSignCorrelation π v (Fin.tail s) k)
        fun t c a b => by
          simp only [stepSignCorrelation, Fin.cons_succ, suffixWalk_succ, Fin.tail_cons]
          rfl]
      refine walkMean_stepSignCorrelation_ge n (fun j => p j.succ) (fun j => hp j.succ)
        (Fin.tail s) π v k hd ?_
      rw [Fin.sum_univ_succ] at hcond
      simp only [Fin.not_lt_zero, ite_false, zero_add, Fin.succ_lt_succ_iff] at hcond
      exact hcond

end B0088
