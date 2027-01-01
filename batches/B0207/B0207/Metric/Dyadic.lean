module

public import B0207.Metric.WordComparison
public import Mathlib.Topology.Algebra.Order.Floor
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Data.Set.Countable

@[expose] public section

namespace B0207

noncomputable section

open Filter Topology

def dyadicRationals : Set ℝ :=
  {x | ∃ e : ℕ, ∃ p : ℤ, x = p / 2 ^ e}

def dyadicPoints : Set (ℝ × ℝ × ℝ) :=
  dyadicRationals ×ˢ dyadicRationals ×ˢ dyadicRationals

theorem mem_dyadicRationals_iff {x : ℝ} :
    x ∈ dyadicRationals ↔ ∃ e : ℕ, ∃ p : ℤ, x * 2 ^ e = p := by
  constructor
  · rintro ⟨e, p, rfl⟩
    exact ⟨e, p, by field_simp⟩
  · rintro ⟨e, p, h⟩
    exact ⟨e, p, by rw [← h]; field_simp⟩

theorem dyadicRationals_mul_pow_of_le {x : ℝ} {e e' : ℕ} {p : ℤ} (h : x * 2 ^ e = p)
    (he : e ≤ e') : ∃ q : ℤ, x * 2 ^ e' = q := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le he
  refine ⟨p * 2 ^ d, ?_⟩
  rw [pow_add, ← mul_assoc, h]
  push_cast
  ring

theorem intCast_mem_dyadicRationals (p : ℤ) : (p : ℝ) ∈ dyadicRationals :=
  ⟨0, p, by simp⟩

theorem zero_mem_dyadicRationals : (0 : ℝ) ∈ dyadicRationals := by
  simpa using intCast_mem_dyadicRationals 0

theorem add_mem_dyadicRationals {x y : ℝ} (hx : x ∈ dyadicRationals)
    (hy : y ∈ dyadicRationals) : x + y ∈ dyadicRationals := by
  rw [mem_dyadicRationals_iff] at *
  obtain ⟨e, p, hp⟩ := hx
  obtain ⟨f, q, hq⟩ := hy
  obtain ⟨p', hp'⟩ := dyadicRationals_mul_pow_of_le hp (le_max_left e f)
  obtain ⟨q', hq'⟩ := dyadicRationals_mul_pow_of_le hq (le_max_right e f)
  exact ⟨max e f, p' + q', by rw [add_mul, hp', hq']; push_cast; ring⟩

theorem neg_mem_dyadicRationals {x : ℝ} (hx : x ∈ dyadicRationals) :
    -x ∈ dyadicRationals := by
  obtain ⟨e, p, rfl⟩ := hx
  exact ⟨e, -p, by push_cast; ring⟩

theorem sub_mem_dyadicRationals {x y : ℝ} (hx : x ∈ dyadicRationals)
    (hy : y ∈ dyadicRationals) : x - y ∈ dyadicRationals := by
  rw [sub_eq_add_neg]; exact add_mem_dyadicRationals hx (neg_mem_dyadicRationals hy)

theorem mul_mem_dyadicRationals {x y : ℝ} (hx : x ∈ dyadicRationals)
    (hy : y ∈ dyadicRationals) : x * y ∈ dyadicRationals := by
  obtain ⟨e, p, rfl⟩ := hx
  obtain ⟨f, q, rfl⟩ := hy
  exact ⟨e + f, p * q, by push_cast; rw [pow_add]; field_simp⟩

theorem two_zpow_mem_dyadicRationals (e : ℤ) : (2 : ℝ) ^ e ∈ dyadicRationals := by
  rcases le_or_gt 0 e with he | he
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le he
    exact ⟨0, 2 ^ n, by simp⟩
  · obtain ⟨n, hn⟩ := Int.exists_eq_neg_ofNat he.le
    exact ⟨n, 1, by rw [hn, zpow_neg, zpow_natCast]; simp⟩

theorem dense_dyadicRationals : Dense dyadicRationals := by
  rw [Metric.dense_iff]
  intro x r hr
  obtain ⟨e, he⟩ := exists_pow_lt_of_lt_one hr (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨⌊x * 2 ^ e⌋ / 2 ^ e, ?_, e, _, rfl⟩
  rw [Metric.mem_ball, Real.dist_eq]
  have h2 : (0 : ℝ) < 2 ^ e := by positivity
  have h1 := Int.floor_le (x * 2 ^ e)
  have h3 := Int.lt_floor_add_one (x * 2 ^ e)
  have hpow : (1 / 2 : ℝ) ^ e = 1 / 2 ^ e := by rw [div_pow, one_pow]
  rw [hpow] at he
  rw [abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ h2]
    have := (div_lt_iff₀ h2).mp he
    nlinarith
  · rw [sub_lt_iff_lt_add]
    calc (⌊x * 2 ^ e⌋ : ℝ) / 2 ^ e ≤ x * 2 ^ e / 2 ^ e := by gcongr
      _ = x := by field_simp
      _ < r + x := by linarith

theorem dyadicRationals_countable : dyadicRationals.Countable := by
  have : dyadicRationals = Set.range fun ep : ℕ × ℤ => (ep.2 : ℝ) / 2 ^ ep.1 := by
    ext x; simp [dyadicRationals, eq_comm]
  rw [this]
  exact Set.countable_range _

theorem dense_dyadicPoints : Dense dyadicPoints :=
  dense_dyadicRationals.prod (dense_dyadicRationals.prod dense_dyadicRationals)

theorem dyadicPoints_countable : dyadicPoints.Countable :=
  dyadicRationals_countable.prod (dyadicRationals_countable.prod dyadicRationals_countable)

theorem heisenbergMul_mem_dyadicPoints {g h : ℝ × ℝ × ℝ} (hg : g ∈ dyadicPoints)
    (hh : h ∈ dyadicPoints) : heisenbergMul g h ∈ dyadicPoints := by
  obtain ⟨hg1, hg2, hg3⟩ := hg
  obtain ⟨hh1, hh2, hh3⟩ := hh
  exact ⟨add_mem_dyadicRationals hg1 hh1, add_mem_dyadicRationals hg2 hh2,
    add_mem_dyadicRationals (add_mem_dyadicRationals hg3 hh3) (mul_mem_dyadicRationals hg1 hh2)⟩

theorem heisenbergInv_mem_dyadicPoints {g : ℝ × ℝ × ℝ} (hg : g ∈ dyadicPoints) :
    heisenbergInv g ∈ dyadicPoints := by
  obtain ⟨hg1, hg2, hg3⟩ := hg
  exact ⟨neg_mem_dyadicRationals hg1, neg_mem_dyadicRationals hg2,
    add_mem_dyadicRationals (neg_mem_dyadicRationals hg3) (mul_mem_dyadicRationals hg1 hg2)⟩

theorem dilation_mem_dyadicPoints {g : ℝ × ℝ × ℝ} (hg : g ∈ dyadicPoints) (e : ℤ) :
    dilation ((2 : ℝ) ^ e) g ∈ dyadicPoints := by
  obtain ⟨hg1, hg2, hg3⟩ := hg
  have h := two_zpow_mem_dyadicRationals e
  exact ⟨mul_mem_dyadicRationals h hg1, mul_mem_dyadicRationals h hg2,
    mul_mem_dyadicRationals (by rw [sq]; exact mul_mem_dyadicRationals h h) hg3⟩

theorem horizontalStep_mem_dyadicPoints (i : Fin 2) {t : ℝ} (ht : t ∈ dyadicRationals) :
    horizontalStep i t ∈ dyadicPoints := by
  fin_cases i <;> simp [horizontalStep, dyadicPoints, ht, zero_mem_dyadicRationals]

theorem centralElement_mem_dyadicPoints {t : ℝ} (ht : t ∈ dyadicRationals) :
    centralElement t ∈ dyadicPoints := by
  simp [centralElement, dyadicPoints, ht, zero_mem_dyadicRationals]

theorem ofDiscrete_mem_dyadicPoints (g : B0207.DiscreteHeisenberg) :
    ofDiscrete g ∈ dyadicPoints :=
  ⟨intCast_mem_dyadicRationals _, intCast_mem_dyadicRationals _, intCast_mem_dyadicRationals _⟩

theorem zero_mem_dyadicPoints : (0 : ℝ × ℝ × ℝ) ∈ dyadicPoints :=
  ⟨zero_mem_dyadicRationals, zero_mem_dyadicRationals, zero_mem_dyadicRationals⟩

theorem exists_dilation_mem_range_ofDiscrete {g : ℝ × ℝ × ℝ} (hg : g ∈ dyadicPoints) :
    ∃ e : ℕ, ∀ e' : ℕ, e ≤ e' → dilation ((2 : ℝ) ^ e') g ∈ Set.range ofDiscrete := by
  obtain ⟨hg1, hg2, hg3⟩ := hg
  rw [mem_dyadicRationals_iff] at hg1 hg2 hg3
  obtain ⟨e1, p1, h1⟩ := hg1
  obtain ⟨e2, p2, h2⟩ := hg2
  obtain ⟨e3, p3, h3⟩ := hg3
  refine ⟨max e1 (max e2 e3), fun e' he' => ?_⟩
  obtain ⟨q1, hq1⟩ := dyadicRationals_mul_pow_of_le h1 (le_of_max_le_left he')
  obtain ⟨q2, hq2⟩ :=
    dyadicRationals_mul_pow_of_le h2 (le_of_max_le_left (le_of_max_le_right he'))
  obtain ⟨q3, hq3⟩ := dyadicRationals_mul_pow_of_le h3
    ((le_of_max_le_right (le_of_max_le_right he')).trans (Nat.le_mul_of_pos_left e' two_pos))
  refine ⟨B0207.DiscreteHeisenberg.mk q1 q2 q3, ?_⟩
  simp only [ofDiscrete, dilation, ← hq1, ← hq2, ← hq3, Prod.mk.injEq]
  refine ⟨by ring, by ring, ?_⟩
  rw [← pow_mul, mul_comm e' 2, pow_mul]
  ring

theorem exists_dilation_subset_range_ofDiscrete (K : Finset (ℝ × ℝ × ℝ))
    (hK : ∀ g ∈ K, g ∈ dyadicPoints) :
    ∃ e : ℕ, ∀ g ∈ K, dilation ((2 : ℝ) ^ e) g ∈ Set.range ofDiscrete := by
  choose e he using fun g : K => exists_dilation_mem_range_ofDiscrete (hK g.1 g.2)
  refine ⟨Finset.univ.sup e, fun g hg => he ⟨g, hg⟩ _ ?_⟩
  exact Finset.le_sup (f := e) (Finset.mem_univ (⟨g, hg⟩ : K))

end

end B0207
