module

public import B0073.LazebnikUstimenko.Homomorphism

@[expose] public section

namespace B0073

variable {F : Type*}

def projection (v : ℕ → F) (m : ℕ) : F :=
  if m = 0 then v 0 else if m = 1 then v 2 else v (2 * m - 1)

theorem projection_zero (v : ℕ → F) : projection v 0 = v 0 := by
  unfold projection
  rw [ite_eq_left rfl]

theorem projection_one (v : ℕ → F) : projection v 1 = v 2 := by
  unfold projection
  rw [ite_eq_right (by omega), ite_eq_left rfl]

theorem projection_of_two_le (v : ℕ → F) {m : ℕ} (hm : 2 ≤ m) :
    projection v m = v (2 * m - 1) := by
  unfold projection
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

variable [Field F]

theorem projection_eq_zero {k N : ℕ} (hk : 2 ≤ k) (hN : 2 * N ≤ k + 1) {v : ℕ → F}
    (hv : ∀ t, t ≤ k → v t = 0) {m : ℕ} (hm : m ≤ N) : projection v m = 0 := by
  rcases (by omega : m = 0 ∨ m = 1 ∨ 2 ≤ m) with rfl | rfl | hm2
  · rw [projection_zero, hv 0 (by omega)]
  · rw [projection_one, hv 2 hk]
  · rw [projection_of_two_le v hm2, hv _ (by omega)]

theorem projection_sub_of_isIncident_right {k N : ℕ} (hk : 2 ≤ k) (hN : 2 * N ≤ k + 1)
    {w a a' : ℕ → F} (ha : a 1 = a 2) (ha' : a' 1 = a' 2) (h : IsIncident k a w)
    (h' : IsIncident k a' w) {m : ℕ} (hm : 1 ≤ m) (hmN : m ≤ N) :
    projection a' m - projection a m = if m % 2 = 1 then (a' 0 - a 0) * projection w (m - 1)
      else w 0 * (projection a' (m - 1) - projection a (m - 1)) := by
  rcases (by omega : m = 1 ∨ m = 2 ∨ 3 ≤ m) with rfl | rfl | hm3
  · have e := h 2 le_rfl hk
    have e' := h' 2 le_rfl hk
    norm_num at e e'
    norm_num [projection]
    linear_combination e' - e
  · have e := h 3 (by norm_num) (by omega)
    have e' := h' 3 (by norm_num) (by omega)
    norm_num at e e'
    rw [ha] at e
    rw [ha'] at e'
    norm_num [projection]
    linear_combination e' - e
  · have e := h (2 * m - 1) (by omega) (by omega)
    have e' := h' (2 * m - 1) (by omega) (by omega)
    rw [projection_of_two_le a' (by omega), projection_of_two_le a (by omega),
      projection_of_two_le w (by omega : 2 ≤ m - 1), projection_of_two_le a' (by omega : 2 ≤ m - 1),
      projection_of_two_le a (by omega : 2 ≤ m - 1), show 2 * (m - 1) - 1 = 2 * m - 1 - 2 by omega]
    rcases Nat.mod_two_eq_zero_or_one m with hp | hp
    · rw [ite_eq_left (by omega)] at e e'
      rw [ite_eq_right (by omega)]
      linear_combination e' - e
    · rw [ite_eq_right (by omega)] at e e'
      rw [ite_eq_left hp]
      linear_combination e' - e

theorem projection_sub_of_isIncident_left {k N : ℕ} (hk : 2 ≤ k) (hN : 2 * N ≤ k + 1)
    {w a a' : ℕ → F} (hw : w 1 = w 2) (h : IsIncident k w a) (h' : IsIncident k w a')
    {m : ℕ} (hm : 1 ≤ m) (hmN : m ≤ N) :
    projection a' m - projection a m = if m % 2 = 0 then (a' 0 - a 0) * projection w (m - 1)
      else w 0 * (projection a' (m - 1) - projection a (m - 1)) := by
  rcases (by omega : m = 1 ∨ m = 2 ∨ 3 ≤ m) with rfl | rfl | hm3
  · have e := h 2 le_rfl hk
    have e' := h' 2 le_rfl hk
    norm_num at e e'
    norm_num [projection]
    linear_combination e' - e
  · have e := h 3 (by norm_num) (by omega)
    have e' := h' 3 (by norm_num) (by omega)
    norm_num at e e'
    rw [hw] at e e'
    norm_num [projection]
    linear_combination e' - e
  · have e := h (2 * m - 1) (by omega) (by omega)
    have e' := h' (2 * m - 1) (by omega) (by omega)
    rw [projection_of_two_le a' (by omega), projection_of_two_le a (by omega),
      projection_of_two_le w (by omega : 2 ≤ m - 1), projection_of_two_le a' (by omega : 2 ≤ m - 1),
      projection_of_two_le a (by omega : 2 ≤ m - 1), show 2 * (m - 1) - 1 = 2 * m - 1 - 2 by omega]
    rcases Nat.mod_two_eq_zero_or_one m with hp | hp
    · rw [ite_eq_left (by omega)] at e e'
      rw [ite_eq_left hp]
      linear_combination e' - e
    · rw [ite_eq_right (by omega)] at e e'
      rw [ite_eq_right (by omega)]
      linear_combination e' - e

theorem projection_eq_zero_of_isIncident {k N : ℕ} (hk : 2 ≤ k) (hN : 2 * N ≤ k + 1)
    {l r : ℕ → F} (h : IsIncident k l r) (hr : ∀ m, m ≤ N → projection r m = 0) {m : ℕ}
    (hm : 1 ≤ m) (hmN : m ≤ N) : projection l m = 0 := by
  have hr0 : r 0 = 0 := by
    rw [← projection_zero r]
    exact hr 0 (Nat.zero_le _)
  rcases (by omega : m = 1 ∨ m = 2 ∨ 3 ≤ m) with rfl | rfl | hm3
  · have e := h 2 le_rfl hk
    have h1 := hr 1 hmN
    rw [projection_one] at h1 ⊢
    norm_num at e
    linear_combination e - h1 + l 0 * hr0
  · have e := h 3 (by norm_num) (by omega)
    have h1 := hr 2 hmN
    rw [projection_of_two_le _ le_rfl] at h1 ⊢
    norm_num at e h1 ⊢
    linear_combination e - h1 + l 1 * hr0
  · have e := h (2 * m - 1) (by omega) (by omega)
    have h1 := hr m hmN
    have h2 := hr (m - 1) (by omega)
    rw [projection_of_two_le _ (by omega)] at h1 ⊢
    rw [projection_of_two_le _ (by omega), show 2 * (m - 1) - 1 = 2 * m - 1 - 2 by omega] at h2
    split_ifs at e
    · linear_combination e - h1 + l (2 * m - 1 - 2) * hr0
    · linear_combination e - h1 + l 0 * h2

def IsNonbacktrackingWalk (k n : ℕ) (w : ℕ → ℕ → F) : Prop :=
  (∀ j, j ≤ n → (j % 2 = 0 → w j 1 = 0) ∧ (j % 2 = 1 → w j 1 = w j 2)) ∧
    (∀ j, j < n → (j % 2 = 0 → IsIncident k (w (j + 1)) (w j)) ∧
      (j % 2 = 1 → IsIncident k (w j) (w (j + 1)))) ∧
    ∀ j, 0 < j → j < n → w (j + 1) 0 ≠ w (j - 1) 0

namespace IsNonbacktrackingWalk

variable {k N n : ℕ} {w : ℕ → ℕ → F}

theorem projection_sub (hw : IsNonbacktrackingWalk k n w) (hk : 2 ≤ k) (hN : 2 * N ≤ k + 1)
    {j : ℕ} (hj : 0 < j) (hjn : j < n) {m : ℕ} (hm : 1 ≤ m) (hmN : m ≤ N) :
    projection (w (j + 1)) m - projection (w (j - 1)) m =
      if (m + j) % 2 = 1 then (w (j + 1) 0 - w (j - 1) 0) * projection (w j) (m - 1)
      else w j 0 * (projection (w (j + 1)) (m - 1) - projection (w (j - 1)) (m - 1)) := by
  obtain ⟨hs, hi, -⟩ := hw
  rcases Nat.mod_two_eq_zero_or_one j with hp | hp
  · have h1 := (hi (j - 1) (by omega)).2 (by omega)
    have h2 := (hi j hjn).1 hp
    rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at h1
    rw [projection_sub_of_isIncident_right hk hN ((hs (j - 1) (by omega)).2 (by omega))
      ((hs (j + 1) (by omega)).2 (by omega)) h1 h2 hm hmN]
    by_cases hc : m % 2 = 1
    · rw [ite_eq_left hc, ite_eq_left (by omega)]
    · rw [ite_eq_right hc, ite_eq_right (by omega)]
  · have h1 := (hi (j - 1) (by omega)).1 (by omega)
    have h2 := (hi j hjn).2 hp
    rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at h1
    rw [projection_sub_of_isIncident_left hk hN ((hs j (by omega)).2 hp) h1 h2 hm hmN]
    by_cases hc : m % 2 = 0
    · rw [ite_eq_left hc, ite_eq_left (by omega)]
    · rw [ite_eq_right hc, ite_eq_right (by omega)]

theorem layers (hw : IsNonbacktrackingWalk k n w) (hk : 2 ≤ k) (hN : 2 * N ≤ k + 1)
    (h0 : ∀ m, m ≤ N → projection (w 0) m = 0) :
    ∀ j, 1 ≤ j → j ≤ n → (∀ m, j - 1 ≤ m → m ≤ N → projection (w (j - 1)) m = 0) ∧
      (∀ m, j ≤ m → m ≤ N → projection (w j) m = 0) ∧
      (2 ≤ j → j ≤ N + 2 → projection (w j) (j - 2) ≠ 0) := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base =>
    intro hn
    refine ⟨fun m _ hm => h0 m hm, fun m hm1 hmN => ?_, fun h => absurd h (by norm_num)⟩
    have hinc := (hw.2.1 0 (by omega)).1 rfl
    exact projection_eq_zero_of_isIncident hk hN hinc h0 hm1 hmN
  | succ j hj ih =>
    intro hn
    obtain ⟨hZp, hZ, hNZ⟩ := ih (by omega)
    have hu : w (j + 1) 0 - w (j - 1) 0 ≠ 0 := sub_ne_zero.mpr (hw.2.2 j (by omega) (by omega))
    have hD := fun m (hm1 : 1 ≤ m) (hmN : m ≤ N) =>
      hw.projection_sub hk hN (j := j) (by omega) (by omega) (m := m) hm1 hmN
    refine ⟨fun m hm hmN => hZ m (by omega) hmN, fun m hm => ?_, fun h2 hN2 => ?_⟩
    · induction m, hm using Nat.le_induction with
      | base =>
        intro hmN
        have := hD (j + 1) (by omega) hmN
        rw [ite_eq_left (by omega), hZp (j + 1) (by omega) hmN, sub_zero, Nat.add_sub_cancel,
          hZ j le_rfl (by omega), mul_zero] at this
        exact this
      | succ m hm ihm =>
        intro hmN
        have := hD (m + 1) (by omega) hmN
        rw [hZp (m + 1) (by omega) hmN, sub_zero, Nat.add_sub_cancel] at this
        rw [this]
        split_ifs
        · rw [hZ m (by omega) (by omega), mul_zero]
        · rw [ihm (by omega), hZp m (by omega) (by omega), sub_zero, mul_zero]
    · rcases (by omega : j = 1 ∨ 2 ≤ j) with rfl | hj2
      · have hb := hw.2.2 1 (by norm_num) (by omega)
        have h00 : w 0 0 = 0 := by
          rw [← projection_zero (w 0)]
          exact h0 0 (Nat.zero_le _)
        norm_num at hb ⊢
        rw [projection_zero]
        rwa [h00] at hb
      · have := hD (j - 1) (by omega) (by omega)
        rw [hZp (j - 1) le_rfl (by omega), sub_zero, ite_eq_left (by omega),
          show j - 1 - 1 = j - 2 by omega] at this
        rw [show j + 1 - 2 = j - 1 by omega, this]
        exact mul_ne_zero hu (hNZ hj2 (by omega))

theorem reverse (hw : IsNonbacktrackingWalk k n w) (hn : n % 2 = 0) :
    IsNonbacktrackingWalk k n (fun j => w (n - j)) := by
  obtain ⟨hs, hi, hb⟩ := hw
  refine ⟨fun j hj => ⟨fun hp => (hs (n - j) (by omega)).1 (by omega),
    fun hp => (hs (n - j) (by omega)).2 (by omega)⟩, fun j hj => ⟨fun hp => ?_, fun hp => ?_⟩,
    fun j hj0 hjn => ?_⟩
  · have := (hi (n - (j + 1)) (by omega)).2 (by omega)
    rwa [show n - (j + 1) + 1 = n - j by omega] at this
  · have := (hi (n - (j + 1)) (by omega)).1 (by omega)
    rwa [show n - (j + 1) + 1 = n - j by omega] at this
  · have := hb (n - j) (by omega) (by omega)
    rw [show n - j + 1 = n - (j - 1) by omega, show n - j - 1 = n - (j + 1) by omega] at this
    exact fun e => this e.symm

theorem le_length (hw : IsNonbacktrackingWalk k n w) (hk : 2 ≤ k) (hN : 2 * N ≤ k + 1)
    (hn : n % 2 = 0) (hn2 : 2 ≤ n) (h0 : ∀ m, m ≤ N → projection (w 0) m = 0)
    (hn0 : ∀ m, m ≤ N → projection (w n) m = 0) : 2 * N + 4 ≤ n := by
  by_contra hlt
  obtain ⟨i, rfl⟩ : ∃ i, n = 2 * i := ⟨n / 2, by omega⟩
  rcases (by omega : i = 1 ∨ 2 ≤ i) with rfl | hi2
  · have hb := hw.2.2 1 (by norm_num) (by norm_num)
    have a := h0 0 (Nat.zero_le _)
    have b := hn0 0 (Nat.zero_le _)
    rw [projection_zero] at a b
    norm_num at hb b
    exact hb (by rw [a, b])
  · have hf := hw.layers hk hN h0
    have hb := (hw.reverse hn).layers hk hN (by simpa using hn0)
    obtain ⟨-, hZ, -⟩ := hf (i - 1) (by omega) (by omega)
    obtain ⟨-, -, hNZ⟩ := hf i (by omega) (by omega)
    obtain ⟨-, hZb, -⟩ := hb (i - 1) (by omega) (by omega)
    have hZ1 := hZ (i - 1) le_rfl (by omega)
    have hZ2 := hZb (i - 1) le_rfl (by omega)
    simp only [show 2 * i - (i - 1) = i + 1 by omega] at hZ2
    have hD := hw.projection_sub hk hN (j := i) (by omega) (by omega) (m := i - 1) (by omega)
      (by omega)
    rw [hZ2, hZ1, sub_zero, ite_eq_left (by omega), show i - 1 - 1 = i - 2 by omega] at hD
    have hu : w (i + 1) 0 - w (i - 1) 0 ≠ 0 := sub_ne_zero.mpr (hw.2.2 i (by omega) (by omega))
    exact mul_ne_zero hu (hNZ (by omega) (by omega)) hD.symm

end IsNonbacktrackingWalk

end B0073
