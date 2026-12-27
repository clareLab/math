module

public import B0167.Subset.Cells

@[expose] public section

namespace B0167

open Finset Real

noncomputable section

variable {n : ℕ} {v : Fin n → Pt n}

def nearCentres (v : Fin n → Pt n) (K : ℕ) (x : Fin n) (s : ℝ) : Finset (Fin n) :=
  univ.filter fun y => 0 < radius v K y ∧ ‖v x - v y‖ < s * radius v K y

theorem nearCentres_mono {K : ℕ} {x : Fin n} {s t : ℝ} (h : s ≤ t) :
    nearCentres v K x s ⊆ nearCentres v K x t := fun y hy => by
  obtain ⟨-, h1, h2⟩ := mem_filter.1 hy
  exact mem_filter.2 ⟨mem_univ _, h1, lt_of_lt_of_le h2 (mul_le_mul_of_nonneg_right h h1.le)⟩

theorem self_mem_nearCentres {K : ℕ} {x : Fin n} (hx : 0 < radius v K x) {s : ℝ} (hs : 0 < s) :
    x ∈ nearCentres v K x s :=
  mem_filter.2 ⟨mem_univ _, hx, by simp [mul_pos hs hx]⟩

theorem dist_lt_third_of_near {K : ℕ} (hK1 : 1 ≤ K) (hK : K ≤ n) (hn : 0 < n) {x y : Fin n}
    {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ 1 / 4) (h : ‖v x - v y‖ < s * radius v K y) :
    ‖v x - v y‖ < radius v K x / 3 := by
  have h2 := radius_le_add (v := v) hK1 hK hn x y
  have hD0 := norm_nonneg (v x - v y)
  have hr0 := radius_nonneg (v := v) K x
  have h3 : s * radius v K y ≤ s * (radius v K x + ‖v x - v y‖) :=
    mul_le_mul_of_nonneg_left h2 hs0
  have h4 : s * (radius v K x + ‖v x - v y‖) ≤ 1 / 4 * (radius v K x + ‖v x - v y‖) :=
    mul_le_mul_of_nonneg_right hs (by linarith)
  linarith

theorem mem_nearCentres_of_meet {K : ℕ} (hK1 : 1 ≤ K) (hK : K ≤ n) (hn : 0 < n) {x y z : Fin n}
    {a β : ℝ} (ha : 0 < a) (hβ0 : 0 ≤ β) (hβ : β + 2 * a ≤ 1 / 4) (hy : 0 < radius v K y)
    (hyz : ‖v y - v z‖ < β * radius v K y) (hxz : ‖v x - v z‖ < a * radius v K x) :
    y ∈ nearCentres v K x (β + 2 * a) := by
  refine mem_filter.2 ⟨mem_univ _, hy, ?_⟩
  set D := ‖v x - v y‖ with hD
  set r := radius v K x with hr
  set ry := radius v K y with hry
  have hD0 : 0 ≤ D := norm_nonneg _
  have hr0 : 0 ≤ r := radius_nonneg K x
  have htri : D ≤ ‖v x - v z‖ + ‖v z - v y‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
  have hzy : ‖v z - v y‖ = ‖v y - v z‖ := norm_sub_rev _ _
  have h1 : D < a * r + β * ry := by linarith
  have h2 : ry ≤ r + D := radius_le_add hK1 hK hn x y
  have h3 : r ≤ ry + D := by
    have := radius_le_add (v := v) hK1 hK hn y x
    rw [norm_sub_rev] at this
    exact this
  have h4 : β * ry ≤ β * (r + D) := mul_le_mul_of_nonneg_left h2 hβ0
  have h5 : β * D ≤ 1 / 4 * D := mul_le_mul_of_nonneg_right (by linarith) hD0
  have h6 : (a + β) * r ≤ 1 / 4 * r := mul_le_mul_of_nonneg_right (by linarith) hr0
  have hD3 : D < r / 3 := by linarith
  have hry2 : r < 2 * ry := by linarith
  have h7 : a * r < 2 * a * ry := by
    have := mul_lt_mul_of_pos_left hry2 ha
    linarith
  linarith

theorem mem_centreBall_of_near {K : ℕ} (hK1 : 1 ≤ K) (hK : K ≤ n) (hn : 0 < n) {x y z : Fin n}
    {a β : ℝ} (ha : 0 < a) (hβ0 : 2 * a ≤ β) (hβ : β + 2 * a ≤ 1 / 4)
    (hy : y ∈ nearCentres v K x (β - 2 * a)) (hxz : ‖v x - v z‖ < a * radius v K x) :
    z ∈ centreBall v K β y := by
  obtain ⟨-, hy0, hxy⟩ := mem_filter.1 hy
  refine mem_filter.2 ⟨mem_univ _, hy0, ?_⟩
  have hD3 := dist_lt_third_of_near (v := v) hK1 hK hn (by linarith) (by linarith) hxy
  have h3 : radius v K x ≤ radius v K y + ‖v x - v y‖ := by
    have := radius_le_add (v := v) hK1 hK hn y x
    rw [norm_sub_rev] at this
    exact this
  have hry2 : radius v K x < 2 * radius v K y := by linarith [radius_nonneg (v := v) K x]
  have h7 : a * radius v K x < 2 * a * radius v K y := by
    have := mul_lt_mul_of_pos_left hry2 ha
    linarith
  have htri : ‖v y - v z‖ ≤ ‖v y - v x‖ + ‖v x - v z‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
  rw [norm_sub_rev (v y) (v x)] at htri
  linarith

theorem card_nearCentres_le {K : ℕ} (hK1 : 1 ≤ K) (hK : K ≤ n) (hn : 0 < n) (x : Fin n)
    {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ 1 / 4) : (nearCentres v K x s).card ≤ K - 1 := by
  refine le_trans (Finset.card_le_card fun y hy => ?_) (card_lt_radius_le (v := v) hK1 x)
  obtain ⟨-, -, hxy⟩ := mem_filter.1 hy
  have := dist_lt_third_of_near (v := v) hK1 hK hn hs0 hs hxy
  have hr0 := radius_nonneg (v := v) K x
  exact mem_filter.2 ⟨mem_univ _, by
    rcases hr0.eq_or_lt with h0 | hpos
    · rw [← h0] at this ⊢
      linarith [norm_nonneg (v x - v y)]
    · linarith⟩

theorem padded_of_isFirst {K : ℕ} (hK1 : 1 ≤ K) (hK : K ≤ n) (hn : 0 < n) {x : Fin n}
    (_hx : 0 < radius v K x) {a β : ℝ} (ha : 0 < a) (hβ0 : 2 * a ≤ β)
    (hβ : β + 2 * a ≤ 1 / 4) {ρ : Equiv.Perm (Fin n)} {y : Fin n}
    (hy : y ∈ nearCentres v K x (β - 2 * a))
    (hfirst : IsFirst ρ (nearCentres v K x (β + 2 * a)) y) :
    ∀ z, ‖v x - v z‖ < a * radius v K x → z ∈ cell v K β ρ y := by
  intro z hz
  refine mem_filter.2 ⟨mem_univ _, mem_filter.2 ⟨mem_univ _,
    mem_centreBall_of_near hK1 hK hn ha hβ0 hβ hy hz⟩, fun y' hy' => ?_⟩
  obtain ⟨-, h1, h2⟩ := mem_filter.1 (mem_filter.1 hy').2
  exact hfirst.2 y' (mem_nearCentres_of_meet hK1 hK hn ha (by linarith) hβ h1 h2 hz)

theorem cellDist_ge_of_padded {K : ℕ} (hK1 : 1 ≤ K) (hKn : K - 1 < n) {β : ℝ} (hβ1 : β ≤ 1)
    {ρ : Equiv.Perm (Fin n)} {x y : Fin n} {c : ℝ}
    (h : ∀ z, ‖v x - v z‖ < c → z ∈ cell v K β ρ y) : c ≤ cellDist v (cell v K β ρ y) x := by
  have hne : (univ \ cell v K β ρ y).Nonempty := by
    have h1 := card_cell_le (v := v) hK1 hβ1 ρ y
    have h2 : (cell v K β ρ y).card < (univ : Finset (Fin n)).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨w, -, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card h2
    exact ⟨w, mem_sdiff.2 ⟨mem_univ _, hw⟩⟩
  unfold cellDist
  rw [dite_eq_left hne]
  refine (Finset.le_inf'_iff hne _).2 fun w hw => ?_
  by_contra hlt
  push Not at hlt
  exact (mem_sdiff.1 hw).2 (h w hlt)

end

end B0167
