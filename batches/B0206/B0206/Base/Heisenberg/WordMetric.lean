module

public import B0206.Base.Definitions

@[expose] public section

namespace B0206.Base

namespace DiscreteHeisenberg

@[simp]
theorem mul_p (g h : DiscreteHeisenberg) : (g * h).p = g.p + h.p :=
  rfl

@[simp]
theorem mul_q (g h : DiscreteHeisenberg) : (g * h).q = g.q + h.q :=
  rfl

@[simp]
theorem mul_r (g h : DiscreteHeisenberg) : (g * h).r = g.r + h.r + g.p * h.q :=
  rfl

@[simp]
theorem one_p : (1 : DiscreteHeisenberg).p = 0 :=
  rfl

@[simp]
theorem one_q : (1 : DiscreteHeisenberg).q = 0 :=
  rfl

@[simp]
theorem one_r : (1 : DiscreteHeisenberg).r = 0 :=
  rfl

@[simp]
theorem inv_p (g : DiscreteHeisenberg) : g⁻¹.p = -g.p :=
  rfl

@[simp]
theorem inv_q (g : DiscreteHeisenberg) : g⁻¹.q = -g.q :=
  rfl

@[simp]
theorem inv_r (g : DiscreteHeisenberg) : g⁻¹.r = -g.r + g.p * g.q :=
  rfl

@[simp]
theorem a_p : a.p = 1 :=
  rfl

@[simp]
theorem a_q : a.q = 0 :=
  rfl

@[simp]
theorem a_r : a.r = 0 :=
  rfl

@[simp]
theorem b_p : b.p = 0 :=
  rfl

@[simp]
theorem b_q : b.q = 1 :=
  rfl

@[simp]
theorem b_r : b.r = 0 :=
  rfl

@[simp]
theorem z_p : z.p = 0 :=
  rfl

@[simp]
theorem z_q : z.q = 0 :=
  rfl

@[simp]
theorem z_r : z.r = 1 :=
  rfl

theorem generator_zero : generator 0 = a :=
  rfl

theorem generator_one : generator 1 = a⁻¹ :=
  rfl

theorem generator_two : generator 2 = b :=
  rfl

theorem generator_three : generator 3 = b⁻¹ :=
  rfl

theorem forall_fin_four {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (i : Fin 4) : P i := by
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

theorem abs_generator_p_le (i : Fin 4) : |(generator i).p| ≤ 1 := by
  revert i
  refine forall_fin_four ?_ ?_ ?_ ?_ <;>
    simp [generator_zero, generator_one, generator_two, generator_three]

theorem abs_generator_q_le (i : Fin 4) : |(generator i).q| ≤ 1 := by
  revert i
  refine forall_fin_four ?_ ?_ ?_ ?_ <;>
    simp [generator_zero, generator_one, generator_two, generator_three]

theorem generator_r (i : Fin 4) : (generator i).r = 0 := by
  revert i
  refine forall_fin_four ?_ ?_ ?_ ?_ <;>
    simp [generator_zero, generator_one, generator_two, generator_three]

def inverseLetter : Fin 4 → Fin 4 :=
  ![1, 0, 3, 2]

theorem generator_inverseLetter (i : Fin 4) : generator (inverseLetter i) = (generator i)⁻¹ := by
  revert i
  refine forall_fin_four ?_ ?_ ?_ ?_
  · rfl
  · exact (inv_inv a).symm
  · rfl
  · exact (inv_inv b).symm

theorem prod_inverse_word (w : List (Fin 4)) :
    ((w.map inverseLetter).reverse.map generator).prod = ((w.map generator).prod)⁻¹ := by
  rw [List.prod_inv_reverse, List.map_reverse, List.map_map, List.map_map]
  simp only [Function.comp_def, generator_inverseLetter]

theorem wordDist_le {g h : DiscreteHeisenberg} (w : List (Fin 4))
    (hw : g * (w.map generator).prod = h) : wordDist g h ≤ w.length :=
  Nat.sInf_le ⟨w, rfl, hw⟩

theorem exists_word_mul {g h : DiscreteHeisenberg} {m n : ℕ}
    (hg : ∃ w : List (Fin 4), w.length ≤ m ∧ (w.map generator).prod = g)
    (hh : ∃ w : List (Fin 4), w.length ≤ n ∧ (w.map generator).prod = h) :
    ∃ w : List (Fin 4), w.length ≤ m + n ∧ (w.map generator).prod = g * h := by
  obtain ⟨v, hv, rfl⟩ := hg
  obtain ⟨w, hw, rfl⟩ := hh
  refine ⟨v ++ w, ?_, ?_⟩
  · rw [List.length_append]
    omega
  · rw [List.map_append, List.prod_append]

theorem exists_word_pow (i : Fin 4) (n : ℕ) :
    ∃ w : List (Fin 4), w.length ≤ n ∧ (w.map generator).prod = generator i ^ n :=
  ⟨List.replicate n i, by simp, by rw [List.map_replicate, List.prod_replicate]⟩

theorem mk_mul_mk (p q r p' q' r' : ℤ) :
    (⟨p, q, r⟩ * ⟨p', q', r'⟩ : DiscreteHeisenberg) = ⟨p + p', q + q', r + r' + p * q'⟩ :=
  rfl

theorem a_pow (n : ℕ) : a ^ n = ⟨n, 0, 0⟩ := by
  induction n with
  | zero => ext <;> simp
  | succ n ih =>
    rw [pow_succ, ih]
    ext <;> simp only [mul_p, mul_q, mul_r, a_p, a_q, a_r] <;> push_cast <;> ring

theorem a_inv_pow (n : ℕ) : a⁻¹ ^ n = ⟨-n, 0, 0⟩ := by
  induction n with
  | zero => ext <;> simp
  | succ n ih =>
    rw [pow_succ, ih]
    ext <;> simp only [mul_p, mul_q, mul_r, inv_p, inv_q, inv_r, a_p, a_q, a_r] <;>
      push_cast <;> ring

theorem b_pow (n : ℕ) : b ^ n = ⟨0, n, 0⟩ := by
  induction n with
  | zero => ext <;> simp
  | succ n ih =>
    rw [pow_succ, ih]
    ext <;> simp only [mul_p, mul_q, mul_r, b_p, b_q, b_r] <;>
      push_cast
    ring

theorem b_inv_pow (n : ℕ) : b⁻¹ ^ n = ⟨0, -n, 0⟩ := by
  induction n with
  | zero => ext <;> simp
  | succ n ih =>
    rw [pow_succ, ih]
    ext <;> simp only [mul_p, mul_q, mul_r, inv_p, inv_q, inv_r, b_p, b_q, b_r] <;>
      push_cast
    ring

theorem exists_word_horizontal_p (p : ℤ) :
    ∃ w : List (Fin 4), w.length ≤ p.natAbs ∧ (w.map generator).prod = ⟨p, 0, 0⟩ := by
  rcases Int.natAbs_eq p with h | h
  · obtain ⟨w, hw, hw'⟩ := exists_word_pow 0 p.natAbs
    refine ⟨w, hw, ?_⟩
    rw [hw', generator_zero, a_pow, ← h]
  · obtain ⟨w, hw, hw'⟩ := exists_word_pow 1 p.natAbs
    refine ⟨w, hw, ?_⟩
    rw [hw', generator_one, a_inv_pow, ← h]

theorem exists_word_horizontal_q (q : ℤ) :
    ∃ w : List (Fin 4), w.length ≤ q.natAbs ∧ (w.map generator).prod = ⟨0, q, 0⟩ := by
  rcases Int.natAbs_eq q with h | h
  · obtain ⟨w, hw, hw'⟩ := exists_word_pow 2 q.natAbs
    refine ⟨w, hw, ?_⟩
    rw [hw', generator_two, b_pow, ← h]
  · obtain ⟨w, hw, hw'⟩ := exists_word_pow 3 q.natAbs
    refine ⟨w, hw, ?_⟩
    rw [hw', generator_three, b_inv_pow, ← h]

theorem commutator_eq (k u : ℤ) :
    (⟨k, 0, 0⟩ * ⟨0, u, 0⟩ * ⟨-k, 0, 0⟩ * ⟨0, -u, 0⟩ : DiscreteHeisenberg) = ⟨0, 0, k * u⟩ := by
  ext <;> simp only [mul_p, mul_q, mul_r] <;> ring

theorem commutator_eq_neg (k u : ℤ) :
    (⟨0, u, 0⟩ * ⟨k, 0, 0⟩ * ⟨0, -u, 0⟩ * ⟨-k, 0, 0⟩ : DiscreteHeisenberg) =
      ⟨0, 0, -(k * u)⟩ := by
  ext <;> simp only [mul_p, mul_q, mul_r] <;> ring

theorem exists_word_center_mul (k u : ℕ) :
    ∃ w : List (Fin 4), w.length ≤ 2 * k + 2 * u ∧
      (w.map generator).prod = ⟨0, 0, (k : ℤ) * u⟩ := by
  have h := exists_word_mul (exists_word_mul (exists_word_mul (exists_word_horizontal_p k)
    (exists_word_horizontal_q u)) (exists_word_horizontal_p (-k)))
    (exists_word_horizontal_q (-u))
  rw [commutator_eq] at h
  obtain ⟨w, hw, hw'⟩ := h
  refine ⟨w, ?_, hw'⟩
  simp only [Int.natAbs_neg, Int.natAbs_natCast] at hw
  omega

theorem exists_word_center_neg_mul (k u : ℕ) :
    ∃ w : List (Fin 4), w.length ≤ 2 * k + 2 * u ∧
      (w.map generator).prod = ⟨0, 0, -((k : ℤ) * u)⟩ := by
  have h := exists_word_mul (exists_word_mul (exists_word_mul (exists_word_horizontal_q u)
    (exists_word_horizontal_p k)) (exists_word_horizontal_q (-u)))
    (exists_word_horizontal_p (-k))
  rw [commutator_eq_neg] at h
  obtain ⟨w, hw, hw'⟩ := h
  refine ⟨w, ?_, hw'⟩
  simp only [Int.natAbs_neg, Int.natAbs_natCast] at hw
  omega

theorem center_mul_center (x y : ℤ) :
    (⟨0, 0, x⟩ * ⟨0, 0, y⟩ : DiscreteHeisenberg) = ⟨0, 0, x + y⟩ := by
  ext <;> simp

theorem exists_word_center (m : ℤ) (k : ℕ) (hm : |m| ≤ (k : ℤ) ^ 2) :
    ∃ w : List (Fin 4), w.length ≤ 6 * k ∧ (w.map generator).prod = ⟨0, 0, m⟩ := by
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    have hm0 : m = 0 := by simpa using hm
    subst hm0
    exact ⟨[], by simp, rfl⟩
  set N := m.natAbs with hN
  have hNk : N ≤ k * k := by
    have h1 : (N : ℤ) = |m| := Int.natCast_natAbs m
    have h2 : (N : ℤ) ≤ (k : ℤ) * k := by rw [h1, ← sq]; exact hm
    exact_mod_cast h2
  set u := N / k with hu
  set v := N % k with hv
  have hdiv : k * u + v = N := Nat.div_add_mod N k
  have huk : u ≤ k := Nat.div_le_of_le_mul hNk
  have hvk : v < k := Nat.mod_lt N hk
  rcases Int.natAbs_eq m with h | h
  · have h' := exists_word_mul (exists_word_center_mul k u) (exists_word_center_mul v 1)
    rw [center_mul_center] at h'
    obtain ⟨w, hw, hw'⟩ := h'
    refine ⟨w, by omega, ?_⟩
    rw [hw']
    congr 1
    rw [h, ← hN, ← hdiv]
    push_cast
    ring
  · have h' := exists_word_mul (exists_word_center_neg_mul k u) (exists_word_center_neg_mul v 1)
    rw [center_mul_center] at h'
    obtain ⟨w, hw, hw'⟩ := h'
    refine ⟨w, by omega, ?_⟩
    rw [hw']
    congr 1
    rw [h, ← hN, ← hdiv]
    push_cast
    ring

theorem decomposition (g : DiscreteHeisenberg) :
    g = ⟨g.p, 0, 0⟩ * ⟨0, g.q, 0⟩ * ⟨0, 0, g.r - g.p * g.q⟩ := by
  ext <;> simp

theorem exists_word_le (g : DiscreteHeisenberg) (k : ℕ) (hk : |g.r - g.p * g.q| ≤ (k : ℤ) ^ 2) :
    ∃ w : List (Fin 4), w.length ≤ g.p.natAbs + g.q.natAbs + 6 * k ∧
      (w.map generator).prod = g := by
  have h := exists_word_mul (exists_word_mul (exists_word_horizontal_p g.p)
    (exists_word_horizontal_q g.q)) (exists_word_center _ k hk)
  rwa [← decomposition] at h

theorem wordDist_one_le (g : DiscreteHeisenberg) (k : ℕ) (hk : |g.r - g.p * g.q| ≤ (k : ℤ) ^ 2) :
    wordDist 1 g ≤ g.p.natAbs + g.q.natAbs + 6 * k := by
  obtain ⟨w, hw, hw'⟩ := exists_word_le g k hk
  exact (wordDist_le w (by rw [one_mul, hw'])).trans hw

theorem exists_word (g : DiscreteHeisenberg) :
    ∃ w : List (Fin 4), (w.map generator).prod = g := by
  have hk : |g.r - g.p * g.q| ≤ ((g.r - g.p * g.q).natAbs : ℤ) ^ 2 := by
    rw [Int.natCast_natAbs]
    rcases eq_or_ne (g.r - g.p * g.q) 0 with h0 | h0
    · simp [h0]
    · nlinarith [Int.one_le_abs h0]
  obtain ⟨w, -, hw⟩ := exists_word_le g _ hk
  exact ⟨w, hw⟩

theorem wordDist_spec (g h : DiscreteHeisenberg) :
    ∃ w : List (Fin 4), w.length = wordDist g h ∧ g * (w.map generator).prod = h := by
  obtain ⟨w, hw⟩ := exists_word (g⁻¹ * h)
  have hne : {n | ∃ w : List (Fin 4), w.length = n ∧ g * (w.map generator).prod = h}.Nonempty :=
    ⟨w.length, w, rfl, by rw [hw, mul_inv_cancel_left]⟩
  exact Nat.sInf_mem hne

theorem wordDist_self (g : DiscreteHeisenberg) : wordDist g g = 0 :=
  Nat.eq_zero_of_le_zero (wordDist_le [] (by simp))

theorem eq_of_wordDist_eq_zero {g h : DiscreteHeisenberg} (hgh : wordDist g h = 0) : g = h := by
  obtain ⟨w, hw, hw'⟩ := wordDist_spec g h
  rw [hgh, List.length_eq_zero_iff] at hw
  subst hw
  simpa using hw'

theorem wordDist_triangle (g h k : DiscreteHeisenberg) :
    wordDist g k ≤ wordDist g h + wordDist h k := by
  obtain ⟨v, hv, hv'⟩ := wordDist_spec g h
  obtain ⟨w, hw, hw'⟩ := wordDist_spec h k
  calc wordDist g k ≤ (v ++ w).length :=
        wordDist_le _ (by rw [List.map_append, List.prod_append, ← mul_assoc, hv', hw'])
    _ = wordDist g h + wordDist h k := by rw [List.length_append, hv, hw]

theorem wordDist_comm_le (g h : DiscreteHeisenberg) : wordDist h g ≤ wordDist g h := by
  obtain ⟨w, hw, hw'⟩ := wordDist_spec g h
  calc wordDist h g ≤ ((w.map inverseLetter).reverse).length := wordDist_le _ (by
        rw [prod_inverse_word, ← hw', mul_inv_cancel_right])
    _ = wordDist g h := by rw [List.length_reverse, List.length_map, hw]

theorem wordDist_comm (g h : DiscreteHeisenberg) : wordDist g h = wordDist h g :=
  le_antisymm (wordDist_comm_le h g) (wordDist_comm_le g h)

theorem wordDist_mul_left (k g h : DiscreteHeisenberg) :
    wordDist (k * g) (k * h) = wordDist g h := by
  unfold wordDist
  congr 1
  ext n
  simp only [Set.mem_ofPred_eq, mul_assoc, mul_right_inj]

theorem wordDist_eq_one (g h : DiscreteHeisenberg) : wordDist g h = wordDist 1 (g⁻¹ * h) := by
  rw [← wordDist_mul_left g⁻¹, inv_mul_cancel]

theorem wordDist_one_mul_le (g h : DiscreteHeisenberg) :
    wordDist 1 (g * h) ≤ wordDist 1 g + wordDist 1 h := by
  calc wordDist 1 (g * h) ≤ wordDist 1 g + wordDist g (g * h) := wordDist_triangle _ _ _
    _ = wordDist 1 g + wordDist 1 h := by
      rw [← wordDist_mul_left g 1 h, mul_one]

theorem abs_coords_le_length (w : List (Fin 4)) :
    |(w.map generator).prod.p| ≤ w.length ∧ |(w.map generator).prod.q| ≤ w.length ∧
      |(w.map generator).prod.r| ≤ (w.length : ℤ) ^ 2 := by
  induction w with
  | nil => simp
  | cons i w ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have hp := abs_generator_p_le i
    have hq := abs_generator_q_le i
    have hr := generator_r i
    simp only [List.map_cons, List.prod_cons, mul_p, mul_q, mul_r, hr, List.length_cons,
      zero_add]
    push_cast
    set x := (w.map generator).prod
    set L : ℤ := (w.length : ℤ) with hL
    have hL0 : 0 ≤ L := Int.natCast_nonneg _
    refine ⟨(abs_add_le _ _).trans (by linarith), (abs_add_le _ _).trans (by linarith), ?_⟩
    have hm : |(generator i).p * x.q| ≤ L := by
      rw [abs_mul]
      nlinarith [abs_nonneg (generator i).p, abs_nonneg x.q]
    calc |x.r + (generator i).p * x.q| ≤ |x.r| + |(generator i).p * x.q| := abs_add_le _ _
      _ ≤ (L + 1) ^ 2 := by nlinarith

theorem abs_p_le_wordDist (g : DiscreteHeisenberg) : |g.p| ≤ wordDist 1 g := by
  obtain ⟨w, hw, hg⟩ := wordDist_spec 1 g
  rw [one_mul] at hg
  have h := (abs_coords_le_length w).1
  rwa [hg, hw] at h

theorem abs_q_le_wordDist (g : DiscreteHeisenberg) : |g.q| ≤ wordDist 1 g := by
  obtain ⟨w, hw, hg⟩ := wordDist_spec 1 g
  rw [one_mul] at hg
  have h := (abs_coords_le_length w).2.1
  rwa [hg, hw] at h

theorem abs_r_le_wordDist (g : DiscreteHeisenberg) : |g.r| ≤ (wordDist 1 g : ℤ) ^ 2 := by
  obtain ⟨w, hw, hg⟩ := wordDist_spec 1 g
  rw [one_mul] at hg
  have h := (abs_coords_le_length w).2.2
  rwa [hg, hw] at h

end DiscreteHeisenberg

end B0206.Base
