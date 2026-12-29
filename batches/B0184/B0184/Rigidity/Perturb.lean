module

public import B0184.Rigidity.Channel

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

theorem mul_log_le_tangent {x a : ℝ} (hx : 0 ≤ x) (ha : 0 < a) :
    x * log x ≤ x * log a + x * (x - a) / a := by
  rcases hx.eq_or_lt with h | h
  · rw [← h]
    simp
  have hl := Real.log_le_sub_one_of_pos (div_pos h ha)
  rw [Real.log_div h.ne' ha.ne', div_sub_one ha.ne'] at hl
  have h2 := mul_le_mul_of_nonneg_left hl h.le
  rw [← mul_div_assoc] at h2
  linarith

theorem second_difference {a h : ℝ} (ha : 0 < a) (h1 : 0 ≤ a + h) (h2 : 0 ≤ a - h) :
    -(negMulLog (a + h) + negMulLog (a - h) - 2 * negMulLog a) ≤ 2 * h ^ 2 / a := by
  have t1 := mul_log_le_tangent h1 ha
  have t2 := mul_log_le_tangent h2 ha
  have e : (a + h) * (a + h - a) / a + (a - h) * (a - h - a) / a = 2 * h ^ 2 / a := by ring
  simp only [negMulLog]
  linarith

theorem midpoint_negMulLog {a t : ℝ} (h1 : 0 ≤ a + t) (h2 : 0 ≤ a - t) :
    negMulLog (a + t) + negMulLog (a - t) - 2 * negMulLog a ≤ 0 := by
  have h := Real.concaveOn_negMulLog.2 (Set.mem_Ici.mpr h1) (Set.mem_Ici.mpr h2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at h
  have e : 1 / 2 * (a + t) + 1 / 2 * (a - t) = a := by ring
  rw [e] at h
  linarith

variable {A B V : Type} [Fintype A] [Fintype B] [Fintype V]

theorem law_channelWeight_fst {Q : Table A B} {κ : A × B → V → ℝ} (hκ : IsChannel κ) {T : Type}
    (g : A × B → T) (t : T) : law (channelWeight Q κ) (fun ω => g ω.1) t = law Q g t := by
  rw [law_def, law_def, sum_filter, sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun z _ => ?_
  unfold channelWeight
  split_ifs
  · show ∑ x, Q z * κ z x = Q z
    rw [← mul_sum, (hκ z).2, mul_one]
  · simp

theorem law_XW (μ : (A × B) × V → ℝ) (x : A) (w : V) :
    law μ (fun ω => (ω.1.1, ω.2)) (x, w) = ∑ y, μ ((x, y), w) := by
  rw [law_def, sum_filter, Fintype.sum_prod_type, Fintype.sum_prod_type, sum_eq_single x]
  · refine sum_congr rfl fun y _ => ?_
    rw [sum_eq_single w]
    · simp
    · intro v _ hv
      simp [hv]
    · intro h
      exact absurd (mem_univ w) h
  · intro a _ ha
    simp [ha]
  · intro h
    exact absurd (mem_univ x) h

variable {P : Table A B}

def perturbed (P : Table A B) (K : A × B → V → ℝ) (s : A → V → ℝ) (v : ℝ) :
    A × B → V → ℝ :=
  fun z w => if 0 < P z then K z w + v * (K z w - s z.1 w) else K z w

def perturbationWeight (P : Table A B) (K : A × B → V → ℝ) (s : A → V → ℝ)
    (ω : (A × B) × V) : ℝ :=
  P ω.1 * (K ω.1 ω.2 - s ω.1.1 ω.2)

omit [Fintype V] in
theorem channelWeight_perturbed (hP : IsLaw P) (K : A × B → V → ℝ) (s : A → V → ℝ) (v : ℝ) :
    channelWeight P (perturbed P K s v) =
      fun ω => 1 * channelWeight P K ω + v * perturbationWeight P K s ω := by
  funext ω
  unfold channelWeight perturbed perturbationWeight
  split_ifs with h
  · ring
  · have h0 : P ω.1 = 0 := le_antisymm (not_lt.mp h) (hP.1 _)
    rw [h0]
    ring

structure ChannelData (P : Table A B) (K : A × B → V → ℝ) (s : A → V → ℝ) (κ : ℝ) : Prop where
  channel : IsChannel K
  side : ∀ x, IsLaw (s x)
  marginal : ∀ x w, ∑ y, P (x, y) * K (x, y) w = (∑ y, P (x, y)) * s x w
  support : ∀ z w, 0 < P z → K z w = 0 → s z.1 w = 0
  lower : ∀ z w, 0 < P z → 0 < K z w → κ ≤ K z w
  pos : 0 < κ

variable {K : A × B → V → ℝ} {s : A → V → ℝ} {κ : ℝ}

omit [Fintype A] in
theorem ChannelData.perturbed_channel (h : ChannelData P K s κ) {v : ℝ} (hv : |v| ≤ κ / 2) :
    IsChannel (perturbed P K s v) := by
  intro z
  have hk := h.channel z
  refine ⟨fun w => ?_, ?_⟩
  · unfold perturbed
    split_ifs with hz
    · rcases (hk.1 w).eq_or_lt with h0 | h0
      · rw [← h0, h.support z w hz h0.symm]
        simp
      · have hl := h.lower z w hz h0
        have hk1 : K z w ≤ 1 := by
          rw [← hk.2]
          exact single_le_sum (fun i _ => hk.1 i) (mem_univ w)
        have hs1 : s z.1 w ≤ 1 := by
          rw [← (h.side z.1).2]
          exact single_le_sum (fun i _ => (h.side z.1).1 i) (mem_univ w)
        have hs0 := (h.side z.1).1 w
        have hab : |v * (K z w - s z.1 w)| ≤ κ / 2 := by
          rw [abs_mul]
          have : |K z w - s z.1 w| ≤ 1 := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
          nlinarith [abs_nonneg v]
        have := neg_abs_le (v * (K z w - s z.1 w))
        linarith
    · exact hk.1 w
  · unfold perturbed
    split_ifs with hz
    · rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, hk.2, (h.side z.1).2]
      ring
    · exact hk.2

theorem ChannelData.law_XW_perturbed (hP : IsLaw P) (h : ChannelData P K s κ) (v : ℝ) :
    law (channelWeight P (perturbed P K s v)) (fun ω => (ω.1.1, ω.2)) =
      law (channelWeight P K) (fun ω => (ω.1.1, ω.2)) := by
  funext t
  obtain ⟨x, w⟩ := t
  rw [channelWeight_perturbed hP, law_add_smul, law_XW (perturbationWeight P K s)]
  have h0 : ∑ y, perturbationWeight P K s ((x, y), w) = 0 := by
    unfold perturbationWeight
    simp only [mul_sub, sum_sub_distrib, h.marginal x w, ← sum_mul]
    ring
  rw [h0]
  ring

theorem ChannelData.entropy_eq_of_XW (hP : IsLaw P) (h : ChannelData P K s κ) {v : ℝ}
    (hv : |v| ≤ κ / 2) {T : Type} (g : A × V → T) :
    entropy (channelWeight P (perturbed P K s v)) (fun ω => g (ω.1.1, ω.2)) =
      entropy (channelWeight P K) (fun ω => g (ω.1.1, ω.2)) := by
  refine entropy_eq_of_law_eq (isLaw_channelWeight hP (h.perturbed_channel hv)).1
    (isLaw_channelWeight hP h.channel).1 _ _ fun t => ?_
  have e1 := law_comp_fintype (channelWeight P (perturbed P K s v))
    (fun ω : (A × B) × V => (ω.1.1, ω.2)) g t
  have e2 := law_comp_fintype (channelWeight P K) (fun ω : (A × B) × V => (ω.1.1, ω.2)) g t
  rw [h.law_XW_perturbed hP v] at e1
  exact e1.trans e2.symm

theorem ChannelData.entropy_eq_of_source (hP : IsLaw P) {κ' : A × B → V → ℝ}
    (hκ' : IsChannel κ') {T : Type} (g : A × B → T) :
    entropy (channelWeight P κ') (fun ω => g ω.1) = entropy P g :=
  entropy_eq_of_law_eq (isLaw_channelWeight hP hκ').1 hP.1 _ _ fun t =>
    law_channelWeight_fst hκ' g t


theorem ChannelData.weight_zero (hP : IsLaw P) (h : ChannelData P K s κ) {ω : (A × B) × V}
    (h0 : channelWeight P K ω = 0) : perturbationWeight P K s ω = 0 := by
  unfold channelWeight at h0
  unfold perturbationWeight
  rcases mul_eq_zero.mp h0 with hz | hk
  · rw [hz, zero_mul]
  · rcases (hP.1 ω.1).eq_or_lt with hz | hz
    · rw [← hz, zero_mul]
    · rw [hk, h.support ω.1 ω.2 hz hk, sub_self, mul_zero]

theorem ChannelData.term_bound (hP : IsLaw P) (h : ChannelData P K s κ) {v : ℝ}
    (hv : |v| ≤ κ / 2) (ω : (A × B) × V) :
    -(negMulLog (channelWeight P K ω + v * perturbationWeight P K s ω) +
      negMulLog (channelWeight P K ω + -v * perturbationWeight P K s ω) -
      2 * negMulLog (channelWeight P K ω)) ≤
      2 * v ^ 2 * (P ω.1 * |K ω.1 ω.2 - s ω.1.1 ω.2| / κ) := by
  have hk := h.channel ω.1
  have hs := h.side ω.1.1
  have hP0 := hP.1 ω.1
  have hrhs : 0 ≤ 2 * v ^ 2 * (P ω.1 * |K ω.1 ω.2 - s ω.1.1 ω.2| / κ) := by
    have := h.pos
    positivity
  rcases (mul_nonneg hP0 (hk.1 ω.2)).eq_or_lt with h0 | h0
  · have hc0 : channelWeight P K ω = 0 := h0.symm
    have hw := h.weight_zero hP hc0
    rw [hc0, hw]
    simpa using hrhs
  have hp := (h.perturbed_channel hv)
  have hm := (h.perturbed_channel (v := -v) (by rwa [abs_neg]))
  have e1 := congrFun (channelWeight_perturbed hP K s v) ω
  have e2 := congrFun (channelWeight_perturbed hP K s (-v)) ω
  simp only [one_mul] at e1 e2
  have n1 : 0 ≤ channelWeight P K ω + v * perturbationWeight P K s ω := by
    rw [← e1]
    exact mul_nonneg hP0 ((hp ω.1).1 ω.2)
  have n2 : 0 ≤ channelWeight P K ω + -v * perturbationWeight P K s ω := by
    rw [← e2]
    exact mul_nonneg hP0 ((hm ω.1).1 ω.2)
  have hsd := second_difference (a := channelWeight P K ω) (h := v * perturbationWeight P K s ω)
    h0 n1 (by linarith)
  have e3 : channelWeight P K ω + -v * perturbationWeight P K s ω =
      channelWeight P K ω - v * perturbationWeight P K s ω := by ring
  rw [e3]
  refine hsd.trans ?_
  have hPpos : 0 < P ω.1 := lt_of_le_of_ne hP0 fun e => by
    rw [← e, zero_mul] at h0
    exact lt_irrefl 0 h0
  have hKpos : 0 < K ω.1 ω.2 := lt_of_le_of_ne (hk.1 ω.2) fun e => by
    rw [← e, mul_zero] at h0
    exact lt_irrefl 0 h0
  have hκK := h.lower ω.1 ω.2 hPpos hKpos
  have hk1 : K ω.1 ω.2 ≤ 1 := by
    rw [← hk.2]
    exact single_le_sum (fun i _ => hk.1 i) (mem_univ ω.2)
  have hs1 : s ω.1.1 ω.2 ≤ 1 := by
    rw [← hs.2]
    exact single_le_sum (fun i _ => hs.1 i) (mem_univ ω.2)
  have habs : |K ω.1 ω.2 - s ω.1.1 ω.2| ≤ 1 :=
    abs_sub_le_iff.mpr ⟨by linarith [hs.1 ω.2], by linarith [hk.1 ω.2]⟩
  have hsq : (K ω.1 ω.2 - s ω.1.1 ω.2) ^ 2 ≤ |K ω.1 ω.2 - s ω.1.1 ω.2| := by
    rw [← sq_abs]
    nlinarith [abs_nonneg (K ω.1 ω.2 - s ω.1.1 ω.2)]
  unfold perturbationWeight channelWeight
  rw [div_le_iff₀ (mul_pos hPpos hKpos)]
  have hκ := h.pos
  have key : (K ω.1 ω.2 - s ω.1.1 ω.2) ^ 2 * κ ≤ |K ω.1 ω.2 - s ω.1.1 ω.2| * K ω.1 ω.2 := by
    nlinarith [abs_nonneg (K ω.1 ω.2 - s ω.1.1 ω.2)]
  have e4 : 2 * v ^ 2 * (P ω.1 * |K ω.1 ω.2 - s ω.1.1 ω.2| / κ) * (P ω.1 * K ω.1 ω.2) =
      2 * v ^ 2 * P ω.1 ^ 2 * (|K ω.1 ω.2 - s ω.1.1 ω.2| * K ω.1 ω.2) / κ := by
    field_simp
  rw [e4, le_div_iff₀ hκ]
  have hv2 : 0 ≤ 2 * v ^ 2 * P ω.1 ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left key hv2]

theorem ChannelData.sum_bound (hP : IsLaw P) (h : ChannelData P K s κ) :
    ∑ ω : (A × B) × V, P ω.1 * |K ω.1 ω.2 - s ω.1.1 ω.2| / κ ≤ 2 / κ := by
  rw [← sum_div]
  refine div_le_div_of_nonneg_right ?_ h.pos.le
  calc ∑ ω : (A × B) × V, P ω.1 * |K ω.1 ω.2 - s ω.1.1 ω.2|
      ≤ ∑ ω : (A × B) × V, P ω.1 * (K ω.1 ω.2 + s ω.1.1 ω.2) := by
        refine sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (hP.1 _)
        have := (h.channel ω.1).1 ω.2
        have := (h.side ω.1.1).1 ω.2
        exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    _ = 2 := by
        rw [Fintype.sum_prod_type]
        simp only [mul_add, sum_add_distrib, ← mul_sum, (h.channel _).2, (h.side _).2, mul_one]
        rw [hP.2]
        norm_num

theorem ChannelData.cost_perturbed (hP : IsLaw P) (h : ChannelData P K s κ) {v : ℝ}
    (hv : |v| ≤ κ / 2)
    (hopt : costEOf (channelWeight P K) (fun ω => ω.1.1) (fun ω => ω.1.2) (fun ω => ω.2) ≤
      costEOf (channelWeight P (perturbed P K s (-v))) (fun ω => ω.1.1) (fun ω => ω.1.2)
        (fun ω => ω.2)) :
    costEOf (channelWeight P (perturbed P K s v)) (fun ω => ω.1.1) (fun ω => ω.1.2)
        (fun ω => ω.2) ≤
      costEOf (channelWeight P K) (fun ω => ω.1.1) (fun ω => ω.1.2) (fun ω => ω.2) +
        12 * v ^ 2 / κ := by
  have hvm : |-v| ≤ κ / 2 := by rwa [abs_neg]
  have hp := h.perturbed_channel hv
  have hm := h.perturbed_channel hvm
  have hl0 := isLaw_channelWeight hP h.channel
  have hlp := isLaw_channelWeight hP hp
  have hlm := isLaw_channelWeight hP hm
  rw [costEOf_eq_entropies hlp, costEOf_eq_entropies hl0]
  rw [costEOf_eq_entropies hl0, costEOf_eq_entropies hlm] at hopt
  have x1 : entropy (channelWeight P (perturbed P K s v)) (fun i => (i.1.1, i.2)) =
      entropy (channelWeight P K) (fun i => (i.1.1, i.2)) := h.entropy_eq_of_XW hP hv (fun p => p)
  have x2 : entropy (channelWeight P (perturbed P K s (-v))) (fun i => (i.1.1, i.2)) =
      entropy (channelWeight P K) (fun i => (i.1.1, i.2)) :=
    h.entropy_eq_of_XW hP hvm (fun p => p)
  have w1 : entropy (channelWeight P (perturbed P K s v)) (fun i => i.2) =
      entropy (channelWeight P K) (fun i => i.2) := h.entropy_eq_of_XW hP hv (fun p => p.2)
  have w2 : entropy (channelWeight P (perturbed P K s (-v))) (fun i => i.2) =
      entropy (channelWeight P K) (fun i => i.2) := h.entropy_eq_of_XW hP hvm (fun p => p.2)
  have a1 := ChannelData.entropy_eq_of_source hP hp Prod.fst
  have a2 := ChannelData.entropy_eq_of_source hP hm Prod.fst
  have a3 := ChannelData.entropy_eq_of_source hP h.channel Prod.fst
  have b1 := ChannelData.entropy_eq_of_source hP hp Prod.snd
  have b2 := ChannelData.entropy_eq_of_source hP hm Prod.snd
  have b3 := ChannelData.entropy_eq_of_source hP h.channel Prod.snd
  have c1 := ChannelData.entropy_eq_of_source hP hp (fun z => (z.1, z.2))
  have c2 := ChannelData.entropy_eq_of_source hP hm (fun z => (z.1, z.2))
  have c3 := ChannelData.entropy_eq_of_source hP h.channel (fun z => (z.1, z.2))
  have hlaw : ∀ (u : ℝ) (t : B × V), law (channelWeight P (perturbed P K s u))
      (fun i => (i.1.2, i.2)) t = law (channelWeight P K) (fun i => (i.1.2, i.2)) t +
        u * law (perturbationWeight P K s) (fun i => (i.1.2, i.2)) t := by
    intro u t
    rw [channelWeight_perturbed hP K s u, law_add_smul, one_mul]
  have hyw : entropy (channelWeight P (perturbed P K s v)) (fun i => (i.1.2, i.2)) +
      entropy (channelWeight P (perturbed P K s (-v))) (fun i => (i.1.2, i.2)) -
      2 * entropy (channelWeight P K) (fun i => (i.1.2, i.2)) ≤ 0 := by
    rw [Alphabet.H_law _ (fun i : (A × B) × V => (i.1.2, i.2)),
      Alphabet.H_law _ (fun i : (A × B) × V => (i.1.2, i.2)),
      Alphabet.H_law _ (fun i : (A × B) × V => (i.1.2, i.2))]
    unfold Alphabet.H
    rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_nonpos fun t _ => ?_
    have n1 := law_nonneg hlp.1 (fun i : (A × B) × V => (i.1.2, i.2)) t
    have n2 := law_nonneg hlm.1 (fun i : (A × B) × V => (i.1.2, i.2)) t
    rw [hlaw v t] at n1 ⊢
    rw [hlaw (-v) t] at n2 ⊢
    have e : law (channelWeight P K) (fun i => (i.1.2, i.2)) t +
        -v * law (perturbationWeight P K s) (fun i => (i.1.2, i.2)) t =
        law (channelWeight P K) (fun i => (i.1.2, i.2)) t -
          v * law (perturbationWeight P K s) (fun i => (i.1.2, i.2)) t := by ring
    rw [e] at n2 ⊢
    exact midpoint_negMulLog n1 n2
  have eH : ∀ c : (A × B) × V → ℝ, (∀ ω, 0 ≤ c ω) →
      entropy c (fun i => (i.1.1, i.1.2, i.2)) = Alphabet.H c := fun c hc => by
    rw [Alphabet.H_id]
    exact entropy_comp_injective hc id (φ := fun p : (A × B) × V => (p.1.1, p.1.2, p.2))
      (fun p q e => by
        simp only [Prod.mk.injEq] at e
        exact Prod.ext (Prod.ext e.1 e.2.1) e.2.2)
  have hxyw : -(entropy (channelWeight P (perturbed P K s v)) (fun i => (i.1.1, i.1.2, i.2)) +
      entropy (channelWeight P (perturbed P K s (-v))) (fun i => (i.1.1, i.1.2, i.2)) -
      2 * entropy (channelWeight P K) (fun i => (i.1.1, i.1.2, i.2))) ≤ 4 * v ^ 2 / κ := by
    rw [eH _ hlp.1, eH _ hlm.1, eH _ hl0.1]
    unfold Alphabet.H
    rw [channelWeight_perturbed hP K s v, channelWeight_perturbed hP K s (-v)]
    simp only [one_mul]
    rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib, ← sum_neg_distrib]
    calc ∑ ω, -(negMulLog (channelWeight P K ω + v * perturbationWeight P K s ω) +
          negMulLog (channelWeight P K ω + -v * perturbationWeight P K s ω) -
          2 * negMulLog (channelWeight P K ω))
        ≤ ∑ ω : (A × B) × V, 2 * v ^ 2 * (P ω.1 * |K ω.1 ω.2 - s ω.1.1 ω.2| / κ) :=
          sum_le_sum fun ω _ => h.term_bound hP hv ω
      _ = 2 * v ^ 2 * ∑ ω : (A × B) × V, P ω.1 * |K ω.1 ω.2 - s ω.1.1 ω.2| / κ := by
          rw [mul_sum]
      _ ≤ 2 * v ^ 2 * (2 / κ) :=
          mul_le_mul_of_nonneg_left (h.sum_bound hP) (by positivity)
      _ = 4 * v ^ 2 / κ := by ring
  have e12 : 3 * (4 * v ^ 2 / κ) = 12 * v ^ 2 / κ := by ring
  linarith

end B0184
