module

public import B0039.Comparison.CouplingSplit
public import B0039.Comparison.LogObstruction
public import B0039.Comparison.PairLaws

@[expose] public section

namespace B0039

noncomputable section

section Trunc

variable {m k : ℕ}

def incrEnergy {X : Type*} [PseudoMetricSpace X] (p : (Fin m → LampVal k) → ℝ)
    (f : (Fin m → LampVal k) → X) : ℝ :=
  ∑ s, 1 / nQ m k * ∑ z, p z * dist (f s) (f (s + z)) ^ 2

def lampVar {X : Type*} [PseudoMetricSpace X] (f : (Fin m → LampVal k) → X) : ℝ :=
  ∑ s, ∑ s', 1 / nQ m k * (1 / nQ m k) * dist (f s) (f s') ^ 2

theorem sum_inv_nQ : ∑ _s : Fin m → LampVal k, 1 / nQ m k = 1 := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  unfold nQ
  exact mul_one_div_cancel (Nat.cast_ne_zero.2 Fintype.card_pos.ne')

theorem shift_le_four {X : Type*} [PseudoMetricSpace X] (f : (Fin m → LampVal k) → X)
    (z : Fin m → LampVal k) :
    ∑ s, 1 / nQ m k * dist (f s) (f (s + z)) ^ 2 ≤ 4 * lampVar f := by
  have hQ := nQ_pos m k
  have hQ' : (0 : ℝ) ≤ 1 / nQ m k := by positivity
  have h1 : ∀ s, 1 / nQ m k * dist (f s) (f (s + z)) ^ 2 ≤
      ∑ t, 1 / nQ m k * (1 / nQ m k) *
        (2 * dist (f s) (f t) ^ 2 + 2 * dist (f t) (f (s + z)) ^ 2) := by
    intro s
    have e : 1 / nQ m k * dist (f s) (f (s + z)) ^ 2 =
        ∑ t : Fin m → LampVal k, 1 / nQ m k * (1 / nQ m k) * dist (f s) (f (s + z)) ^ 2 := by
      rw [← Finset.sum_mul, ← Finset.mul_sum, sum_inv_nQ, mul_one]
    rw [e]
    refine Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (sq_dist_le _ _ _) ?_
    positivity
  refine (Finset.sum_le_sum fun s _ => h1 s).trans (le_of_eq ?_)
  have e2 : ∑ s, ∑ t : Fin m → LampVal k, 1 / nQ m k * (1 / nQ m k) *
      dist (f t) (f (s + z)) ^ 2 = lampVar f := by
    unfold lampVar
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    exact sum_shift z (fun s => 1 / nQ m k * (1 / nQ m k) * dist (f t) (f s) ^ 2)
  have e3 : ∑ s, ∑ t : Fin m → LampVal k, 1 / nQ m k * (1 / nQ m k) *
      (2 * dist (f s) (f t) ^ 2 + 2 * dist (f t) (f (s + z)) ^ 2) =
      2 * lampVar f + 2 * ∑ s, ∑ t : Fin m → LampVal k, 1 / nQ m k * (1 / nQ m k) *
        dist (f t) (f (s + z)) ^ 2 := by
    unfold lampVar
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by ring
    · exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by ring
  rw [e3, e2]
  ring

theorem incrEnergy_eq {X : Type*} [PseudoMetricSpace X] (p : (Fin m → LampVal k) → ℝ)
    (f : (Fin m → LampVal k) → X) :
    incrEnergy p f = ∑ z, p z * ∑ s, 1 / nQ m k * dist (f s) (f (s + z)) ^ 2 := by
  unfold incrEnergy
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun s _ => by ring

theorem card_prob_le {α : Type*} [Fintype α] {p : α → ℝ} (hp : IsLaw p) {c : ℝ} (hc : 0 < c) :
    ((Finset.univ.filter fun z => c ≤ p z).card : ℝ) ≤ 1 / c := by
  rw [le_div_iff₀ hc]
  calc ((Finset.univ.filter fun z => c ≤ p z).card : ℝ) * c
      = ∑ z ∈ Finset.univ.filter (fun z => c ≤ p z), c := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ z ∈ Finset.univ.filter (fun z => c ≤ p z), p z :=
        Finset.sum_le_sum fun z hz => (Finset.mem_filter.1 hz).2
    _ ≤ ∑ z, p z := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun z _ _ => hp.1 z
    _ = 1 := hp.2

theorem tail_le {α : Type*} [Fintype α] {p : α → ℝ} (hp : IsLaw p) {θ : ℝ} (hθ : 0 < θ) :
    ∑ z ∈ Finset.univ.filter (fun z => ¬ (2 : ℝ) ^ (-θ) ≤ p z), p z ≤ entropy p / θ := by
  have hl := Real.log_pos one_lt_two
  rw [le_div_iff₀ hθ]
  have hterm : ∀ z, 0 ≤ Real.negMulLog (p z) / Real.log 2 := by
    intro z
    have h1 : p z ≤ 1 := by
      have := Finset.single_le_sum (fun z' (_ : z' ∈ Finset.univ) => hp.1 z')
        (Finset.mem_univ z)
      rw [hp.2] at this
      exact this
    exact div_nonneg (Real.negMulLog_nonneg (hp.1 z) h1) hl.le
  calc (∑ z ∈ Finset.univ.filter (fun z => ¬ (2 : ℝ) ^ (-θ) ≤ p z), p z) * θ
      = ∑ z ∈ Finset.univ.filter (fun z => ¬ (2 : ℝ) ^ (-θ) ≤ p z), p z * θ := by
        rw [Finset.sum_mul]
    _ ≤ ∑ z ∈ Finset.univ.filter (fun z => ¬ (2 : ℝ) ^ (-θ) ≤ p z),
        Real.negMulLog (p z) / Real.log 2 := by
        refine Finset.sum_le_sum fun z hz => ?_
        have hz' : p z < (2 : ℝ) ^ (-θ) := not_le.1 (Finset.mem_filter.1 hz).2
        rcases (hp.1 z).eq_or_lt with h0 | h0
        · rw [← h0, zero_mul, Real.negMulLog_zero, zero_div]
        · have hlog : Real.log (p z) < -θ * Real.log 2 := by
            rw [← Real.log_rpow two_pos]
            exact Real.log_lt_log h0 hz'
          rw [Real.negMulLog, le_div_iff₀ hl]
          nlinarith
    _ ≤ ∑ z, Real.negMulLog (p z) / Real.log 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun z _ _ => hterm z
    _ = entropy p := rfl

theorem nQ_eq_two_pow (m k : ℕ) : nQ m k = (2 : ℝ) ^ (k * m) := by
  unfold nQ
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin, ZMod.card,
    Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]

theorem sub_comm_two (s s' : Fin m → LampVal k) : s' - s = s - s' := by
  rw [← neg_sub]
  funext i j
  exact ZMod.neg_eq_self_mod_two _

theorem sum_translate (s : Fin m → LampVal k) (g : (Fin m → LampVal k) → ℝ) :
    ∑ z, g (s + z) = ∑ s', g s' :=
  Equiv.sum_comp (Equiv.addLeft s) g

theorem km_le_entropy (hH : NoHadamardExpanders) (hkm : 1 ≤ k * m)
    {p : (Fin m → LampVal k) → ℝ} (hp : IsLaw p) {K₀ : ℝ} (hK₀ : 1 ≤ K₀)
    (hV : ∀ (X : HadamardSpace) (f : (Fin m → LampVal k) → X), lampVar f ≤ K₀ * incrEnergy p f) :
    ((k * m : ℕ) : ℝ) ≤ 221608 * K₀ * (8 * K₀ * (entropy p + 1) + 2) := by
  classical
  have hK0 : 0 < K₀ := by linarith
  have hH0 := entropy_nonneg_of_law hp
  have hθ0 : 0 < 8 * K₀ * (entropy p + 1) := by positivity
  have htail := tail_le hp hθ0
  have htl : ∑ z ∈ Finset.univ.filter (fun z => ¬ (2 : ℝ) ^ (-(8 * K₀ * (entropy p + 1))) ≤ p z),
      p z ≤ 1 / (8 * K₀) := by
    refine htail.trans ?_
    rw [div_le_div_iff₀ hθ0 (by positivity)]
    nlinarith
  set Gz := Finset.univ.filter (fun z => (2 : ℝ) ^ (-(8 * K₀ * (entropy p + 1))) ≤ p z)
    with hGz
  set tl := ∑ z ∈ Finset.univ.filter (fun z => ¬ (2 : ℝ) ^ (-(8 * K₀ * (entropy p + 1))) ≤ p z),
    p z with htldef
  have htl0 : 0 ≤ tl := Finset.sum_nonneg fun z _ => hp.1 z
  have hsplit : ∑ z ∈ Gz, p z + tl = 1 := by
    rw [hGz, htldef, Finset.sum_filter_add_sum_filter_not, hp.2]
  let p' : (Fin m → LampVal k) → ℝ := fun z =>
    (if z ∈ Gz then p z else 0) + (if z = 0 then tl else 0)
  have hp' : IsLaw p' := by
    refine ⟨fun z => ?_, ?_⟩
    · have h1 : 0 ≤ (if z ∈ Gz then p z else 0) := by split_ifs; exacts [hp.1 z, le_rfl]
      have h2 : 0 ≤ (if z = 0 then tl else 0) := by split_ifs; exacts [htl0, le_rfl]
      exact add_nonneg h1 h2
    · show ∑ z, ((if z ∈ Gz then p z else 0) + (if z = 0 then tl else 0)) = 1
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ← Finset.sum_filter]
      simp only [Finset.mem_univ, ite_true, Finset.filter_mem_eq_inter, Finset.univ_inter]
      exact hsplit
  have hIncr : ∀ (X : HadamardSpace) (f : (Fin m → LampVal k) → X),
      incrEnergy p f ≤ incrEnergy p' f + 4 * tl * lampVar f := by
    intro X f
    rw [incrEnergy_eq, incrEnergy_eq]
    have hT0 : ∑ s, 1 / nQ m k * dist (f s) (f (s + 0)) ^ 2 = 0 := by
      simp
    have e1 : ∑ z, p' z * ∑ s, 1 / nQ m k * dist (f s) (f (s + z)) ^ 2 =
        ∑ z ∈ Gz, p z * ∑ s, 1 / nQ m k * dist (f s) (f (s + z)) ^ 2 := by
      simp only [p', add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
      rw [Finset.sum_ite_eq', ← Finset.sum_filter]
      simp only [Finset.mem_univ, ite_true, Finset.filter_mem_eq_inter, Finset.univ_inter,
        add_zero, dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        Finset.sum_const_zero]
    have e2 : ∑ z, p z * ∑ s, 1 / nQ m k * dist (f s) (f (s + z)) ^ 2 =
        ∑ z ∈ Gz, p z * ∑ s, 1 / nQ m k * dist (f s) (f (s + z)) ^ 2 +
        ∑ z ∈ Finset.univ.filter (fun z => ¬ (2 : ℝ) ^ (-(8 * K₀ * (entropy p + 1))) ≤ p z),
          p z * ∑ s, 1 / nQ m k * dist (f s) (f (s + z)) ^ 2 := by
      rw [hGz, Finset.sum_filter_add_sum_filter_not]
    have h3 : ∑ z ∈ Finset.univ.filter (fun z => ¬ (2 : ℝ) ^ (-(8 * K₀ * (entropy p + 1))) ≤ p z),
        p z * ∑ s, 1 / nQ m k * dist (f s) (f (s + z)) ^ 2 ≤ 4 * tl * lampVar f := by
      calc ∑ z ∈ Finset.univ.filter (fun z => ¬ (2 : ℝ) ^ (-(8 * K₀ * (entropy p + 1))) ≤ p z),
            p z * ∑ s, 1 / nQ m k * dist (f s) (f (s + z)) ^ 2
          ≤ ∑ z ∈ Finset.univ.filter (fun z => ¬ (2 : ℝ) ^ (-(8 * K₀ * (entropy p + 1))) ≤ p z),
            p z * (4 * lampVar f) :=
            Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (shift_le_four f z) (hp.1 z)
        _ = 4 * tl * lampVar f := by
            rw [htldef, ← Finset.sum_mul]
            ring
    rw [e1, e2]
    linarith
  have hV' : ∀ (X : HadamardSpace) (f : (Fin m → LampVal k) → X),
      lampVar f ≤ 2 * K₀ * incrEnergy p' f := by
    intro X f
    have h1 := hV X f
    have h2 := hIncr X f
    have hVar0 : 0 ≤ lampVar f := Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun s' _ =>
      mul_nonneg (by have := nQ_pos m k; positivity) (sq_nonneg _)
    have e : 4 * K₀ * (1 / (8 * K₀)) = 1 / 2 := by
      rw [mul_one_div, div_eq_iff (ne_of_gt (by linarith))]
      ring
    have h3 : 4 * K₀ * tl ≤ 1 / 2 := by
      have := mul_le_mul_of_nonneg_left htl (by linarith : (0 : ℝ) ≤ 4 * K₀)
      linarith
    have h4 : K₀ * (4 * tl * lampVar f) ≤ lampVar f / 2 := by
      have := mul_le_mul_of_nonneg_right h3 hVar0
      nlinarith
    have h5 := mul_le_mul_of_nonneg_left h2 hK0.le
    nlinarith
  let Q : Matrix (Fin m → LampVal k) (Fin m → LampVal k) ℝ := fun s s' => p' (s' - s)
  have hQrow : ∀ s, ∑ s', Q s s' = 1 := fun s => by
    show ∑ s', p' (s' - s) = 1
    rw [← sum_translate s (fun s' => p' (s' - s))]
    simp only [add_sub_cancel_left]
    exact hp'.2
  have hQ : IsStoch Q := ⟨fun s s' => hp'.1 _, hQrow⟩
  have hQs : ∀ s s', Q s s' = Q s' s := fun s s' => by
    show p' (s' - s) = p' (s - s')
    rw [sub_comm_two]
  have hGcard : ((Gz.card : ℕ) : ℝ) ≤ (2 : ℝ) ^ (8 * K₀ * (entropy p + 1)) := by
    have := card_prob_le hp (Real.rpow_pos_of_pos two_pos (-(8 * K₀ * (entropy p + 1))))
    rw [one_div, ← Real.rpow_neg two_pos.le, neg_neg] at this
    exact this
  set dd := ⌊(2 : ℝ) ^ (8 * K₀ * (entropy p + 1))⌋₊ + 1 with hdd
  have hGdd : Gz.card + 1 ≤ dd := by
    have := Nat.le_floor hGcard
    omega
  have hsupp : ∀ s, (Finset.univ.filter fun s' => 0 < Q s s').card ≤ dd := by
    intro s
    have hsub : (Finset.univ.filter fun s' => 0 < Q s s') ⊆
        (insert 0 Gz).image (fun z => s + z) := by
      intro s' hs'
      have hpos : 0 < p' (s' - s) := (Finset.mem_filter.1 hs').2
      refine Finset.mem_image.2 ⟨s' - s, ?_, by rw [add_comm, sub_add_cancel]⟩
      rw [Finset.mem_insert]
      by_contra hcon
      push Not at hcon
      have h0 : p' (s' - s) = 0 := by
        show (if s' - s ∈ Gz then p (s' - s) else 0) + (if s' - s = 0 then tl else 0) = 0
        rw [ite_eq_right hcon.2, ite_eq_right hcon.1, add_zero]
      linarith
    calc (Finset.univ.filter fun s' => 0 < Q s s').card
        ≤ ((insert 0 Gz).image (fun z => s + z)).card := Finset.card_le_card hsub
      _ ≤ (insert 0 Gz).card := Finset.card_image_le
      _ ≤ Gz.card + 1 := Finset.card_insert_le _ _
      _ ≤ dd := hGdd
  have hβ : ∀ (X : HadamardSpace) (f : (Fin m → LampVal k) → X),
      (∑ i, ∑ j, dist (f i) (f j) ^ 2) / (Fintype.card (Fin m → LampVal k) : ℝ) ^ 2 ≤
        2 * K₀ * (∑ i, ∑ j, Q i j * dist (f i) (f j) ^ 2) /
          Fintype.card (Fin m → LampVal k) := by
    intro X f
    have h1 := hV' X f
    have eV : lampVar f = (∑ i, ∑ j, dist (f i) (f j) ^ 2) /
        (Fintype.card (Fin m → LampVal k) : ℝ) ^ 2 := by
      unfold lampVar nQ
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by ring
    have eE : incrEnergy p' f = (∑ i, ∑ j, Q i j * dist (f i) (f j) ^ 2) /
        Fintype.card (Fin m → LampVal k) := by
      unfold incrEnergy nQ
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← sum_translate s (fun s' => Q s s' * dist (f s) (f s') ^ 2), Finset.mul_sum,
        Finset.sum_div]
      refine Finset.sum_congr rfl fun z _ => ?_
      show 1 / _ * (p' z * dist (f s) (f (s + z)) ^ 2) =
        p' (s + z - s) * dist (f s) (f (s + z)) ^ 2 / _
      rw [add_sub_cancel_left]
      ring
    rw [← eV, mul_div_assoc, ← eE]
    exact h1
  have hn2 : 2 ≤ Fintype.card (Fin m → LampVal k) := by
    have h1 : (2 : ℝ) ≤ nQ m k := by
      rw [nQ_eq_two_pow]
      have h2 : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (k * m) := pow_le_pow_right₀ (by norm_num) hkm
      simpa using h2
    unfold nQ at h1
    exact_mod_cast h1
  have hdd1 : 0 < dd := by omega
  have hsk := sparse_kernel hH hn2 hQ hQs hdd1 hsupp (by linarith : 1 ≤ 2 * K₀) hβ
  have hlog1 : Real.logb 2 (Fintype.card (Fin m → LampVal k) : ℝ) = ((k * m : ℕ) : ℝ) := by
    have h1 : (Fintype.card (Fin m → LampVal k) : ℝ) = nQ m k := rfl
    rw [h1, nQ_eq_two_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  have hlog2 : Real.logb 2 ((dd : ℝ) + 1) ≤ 8 * K₀ * (entropy p + 1) + 2 := by
    have h1 : (dd : ℝ) + 1 ≤ (2 : ℝ) ^ (8 * K₀ * (entropy p + 1) + 2) := by
      rw [hdd]
      push_cast
      have h2 := Nat.floor_le
        (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (8 * K₀ * (entropy p + 1)))
      have h3 : (1 : ℝ) ≤ (2 : ℝ) ^ (8 * K₀ * (entropy p + 1)) :=
        Real.one_le_rpow (by norm_num) hθ0.le
      rw [Real.rpow_add two_pos, Real.rpow_two]
      nlinarith
    calc Real.logb 2 ((dd : ℝ) + 1) ≤ Real.logb 2 ((2 : ℝ) ^ (8 * K₀ * (entropy p + 1) + 2)) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) h1
      _ = 8 * K₀ * (entropy p + 1) + 2 := Real.logb_rpow two_pos (by norm_num)
  rw [hlog1] at hsk
  have hpos : 0 ≤ 110804 * (2 * K₀) := by linarith
  calc ((k * m : ℕ) : ℝ) ≤ 110804 * (2 * K₀) * Real.logb 2 ((dd : ℝ) + 1) := hsk
    _ ≤ 110804 * (2 * K₀) * (8 * K₀ * (entropy p + 1) + 2) :=
        mul_le_mul_of_nonneg_left hlog2 hpos
    _ = 221608 * K₀ * (8 * K₀ * (entropy p + 1) + 2) := by ring

end Trunc

end

end B0039
