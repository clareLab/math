module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

namespace B0155

open Finset

variable {k : ℕ}

def prefixCount (w : Fin k → ℕ) (r m : ℕ) : ℕ :=
  ∑ l : Fin k, if l.val < m ∧ w l = r then 1 else 0

def IsYamanouchi (w : Fin k → ℕ) : Prop :=
  ∀ m : Fin k, 0 < w m → prefixCount w (w m) m < prefixCount w (w m - 1) m

instance (w : Fin k → ℕ) : Decidable (IsYamanouchi w) := by
  unfold IsYamanouchi
  infer_instance

def latticeWords (k : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset fun _ => range k).filter IsYamanouchi

abbrev StandardTableau (k : ℕ) := {w : Fin k → ℕ // w ∈ latticeWords k}

def shape (w : Fin k → ℕ) (r : ℕ) : ℕ := prefixCount w r k

def column (w : Fin k → ℕ) (m : Fin k) : ℕ := prefixCount w (w m) m

def content (w : Fin k → ℕ) (m : Fin k) : ℤ := (column w m : ℤ) - w m

theorem isYamanouchi_iff (w : Fin k → ℕ) :
    IsYamanouchi w ↔
      ∀ m : Fin k, ∀ r, w m = r + 1 → prefixCount w (r + 1) m < prefixCount w r m := by
  constructor
  · intro h m r hr
    have := h m (by omega)
    rw [hr] at this
    simpa using this
  · intro h m hm
    obtain ⟨r, hr⟩ : ∃ r, w m = r + 1 := ⟨w m - 1, by omega⟩
    have := h m r hr
    rw [hr]
    simpa using this

theorem prefixCount_zero (w : Fin k → ℕ) (r : ℕ) : prefixCount w r 0 = 0 := by
  simp [prefixCount]

theorem prefixCount_succ (w : Fin k → ℕ) (r : ℕ) (m : Fin k) :
    prefixCount w r (m.val + 1) = prefixCount w r m + if w m = r then 1 else 0 := by
  have h : ∀ l : Fin k, (if l.val < m.val + 1 ∧ w l = r then 1 else 0) =
      (if l.val < m.val ∧ w l = r then 1 else 0) + (if l = m ∧ w l = r then 1 else 0) := by
    intro l
    by_cases h1 : l = m
    · subst h1
      simp
    · have h2 : l.val ≠ m.val := fun h => h1 (Fin.ext h)
      by_cases h3 : l.val < m.val
      · have h4 : l.val < m.val + 1 := by omega
        simp [h1, h3, h4]
      · have h4 : ¬ l.val < m.val + 1 := by omega
        simp [h1, h3, h4]
  unfold prefixCount
  rw [Finset.sum_congr rfl fun l _ => h l, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single m]
  · simp
  · intro l _ hl
    simp [hl]
  · simp

theorem prefixCount_of_le (w : Fin k → ℕ) (r : ℕ) {m : ℕ} (hm : k ≤ m) :
    prefixCount w r m = shape w r := by
  unfold shape prefixCount
  refine Finset.sum_congr rfl fun l _ => ?_
  have h1 : l.val < m := by omega
  have h2 : l.val < k := l.isLt
  simp [h1, h2]

theorem prefixCount_succ_of_le (w : Fin k → ℕ) (r : ℕ) {m : ℕ} (hm : k ≤ m) :
    prefixCount w r (m + 1) = prefixCount w r m := by
  rw [prefixCount_of_le w r hm, prefixCount_of_le w r (by omega)]

theorem prefixCount_mono (w : Fin k → ℕ) (r : ℕ) {m m' : ℕ} (h : m ≤ m') :
    prefixCount w r m ≤ prefixCount w r m' := by
  unfold prefixCount
  refine Finset.sum_le_sum fun l _ => ?_
  by_cases h1 : l.val < m ∧ w l = r
  · have h2 : l.val < m' ∧ w l = r := ⟨by omega, h1.2⟩
    simp [h1, h2]
  · simp [h1]

theorem exists_of_prefixCount_pos {w : Fin k → ℕ} {r m : ℕ} (h : 0 < prefixCount w r m) :
    ∃ l : Fin k, l.val < m ∧ w l = r := by
  by_contra hc
  push Not at hc
  have : prefixCount w r m = 0 := by
    unfold prefixCount
    refine Finset.sum_eq_zero fun l _ => ?_
    have : ¬ (l.val < m ∧ w l = r) := fun h => hc l h.1 h.2
    simp [this]
  omega

theorem prefixCount_succ_le {w : Fin k → ℕ} (hw : IsYamanouchi w) (r m : ℕ) :
    prefixCount w (r + 1) m ≤ prefixCount w r m := by
  rw [isYamanouchi_iff] at hw
  induction m with
  | zero => simp [prefixCount_zero]
  | succ m ih =>
    by_cases hm : m < k
    · have h1 := prefixCount_succ w (r + 1) ⟨m, hm⟩
      have h2 := prefixCount_succ w r ⟨m, hm⟩
      simp only at h1 h2
      rw [h1, h2]
      by_cases h3 : w ⟨m, hm⟩ = r + 1
      · have h4 := hw ⟨m, hm⟩ r h3
        simp only at h4
        have h5 : w ⟨m, hm⟩ ≠ r := by omega
        simp only [h3, ite_true]
        omega
      · simp only [h3, ite_false]
        split_ifs <;> omega
    · rw [prefixCount_succ_of_le w _ (by omega), prefixCount_succ_of_le w _ (by omega)]
      exact ih

theorem prefixCount_antitone {w : Fin k → ℕ} (hw : IsYamanouchi w) (m : ℕ) {r r' : ℕ}
    (h : r ≤ r') : prefixCount w r' m ≤ prefixCount w r m := by
  induction r', h using Nat.le_induction with
  | base => exact le_rfl
  | succ r' _ ih => exact (prefixCount_succ_le hw r' m).trans ih

theorem shape_antitone {w : Fin k → ℕ} (hw : IsYamanouchi w) {r r' : ℕ} (h : r ≤ r') :
    shape w r' ≤ shape w r :=
  prefixCount_antitone hw k h

theorem le_of_isYamanouchi {w : Fin k → ℕ} (hw : IsYamanouchi w) (m : Fin k) : w m ≤ m.val := by
  have hw' := (isYamanouchi_iff w).1 hw
  suffices H : ∀ M, ∀ m : Fin k, m.val = M → w m ≤ M from H m.val m rfl
  intro M
  induction M using Nat.strong_induction_on with
  | _ M ih =>
    intro m hm
    rcases hwm : w m with _ | r
    · omega
    · have h1 := hw' m r hwm
      obtain ⟨l, hl, hlr⟩ := exists_of_prefixCount_pos (by omega : 0 < prefixCount w r m)
      have h2 := ih l.val (by omega) l rfl
      omega

theorem mem_latticeWords {w : Fin k → ℕ} : w ∈ latticeWords k ↔ IsYamanouchi w := by
  unfold latticeWords
  rw [Finset.mem_filter, Fintype.mem_piFinset]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨fun m => ?_, h⟩
    have := le_of_isYamanouchi h m
    have := m.isLt
    rw [Finset.mem_range]
    omega

theorem prefixCount_congr {w v : Fin k → ℕ} {m : ℕ} (h : ∀ l : Fin k, l.val < m → w l = v l)
    (r : ℕ) : prefixCount w r m = prefixCount v r m := by
  unfold prefixCount
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hl : l.val < m
  · rw [h l hl]
  · simp [hl]

theorem content_injective {w v : Fin k → ℕ} (_hw : IsYamanouchi w) (hv : IsYamanouchi v)
    (h : ∀ m, content w m = content v m) : w = v := by
  suffices H : ∀ M, ∀ m : Fin k, m.val < M → w m = v m from funext fun m => H _ m m.isLt
  intro M
  induction M with
  | zero => intro m hm; omega
  | succ M ih =>
    intro m hm
    by_cases hlt : m.val < M
    · exact ih m hlt
    · have hpre : ∀ l : Fin k, l.val < m.val → w l = v l := fun l hl => ih l (by omega)
      have hc := h m
      unfold content column at hc
      rw [prefixCount_congr hpre] at hc
      have h1 : w m ≤ v m → prefixCount v (v m) m ≤ prefixCount v (w m) m :=
        fun hle => prefixCount_antitone hv m hle
      have h2 : v m ≤ w m → prefixCount v (w m) m ≤ prefixCount v (v m) m :=
        fun hle => prefixCount_antitone hv m hle
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hl | hl
      · have := h1 hl.le
        omega
      · have := h2 hl.le
        omega

theorem content_zero {w : Fin k → ℕ} (hw : IsYamanouchi w) (m : Fin k) (hm : m.val = 0) :
    content w m = 0 := by
  have h := le_of_isYamanouchi hw m
  have h0 : w m = 0 := by omega
  unfold content column
  rw [h0]
  have : prefixCount w 0 m = 0 := by
    unfold prefixCount
    refine Finset.sum_eq_zero fun l _ => ?_
    have : ¬ (l.val < m.val) := by omega
    simp [this]
  rw [this]
  simp

section Swap

variable (w : Fin k → ℕ) {a b : Fin k}

theorem prefixCount_comp_swap (hab : b.val = a.val + 1) (r : ℕ) {m : ℕ} (hm : m ≠ b.val) :
    prefixCount (w ∘ Equiv.swap a b) r m = prefixCount w r m := by
  unfold prefixCount
  refine Fintype.sum_equiv (Equiv.swap a b) _ _ fun l => ?_
  simp only [Function.comp_apply]
  have hiff : (Equiv.swap a b l).val < m ↔ l.val < m := by
    by_cases hla : l = a
    · subst hla
      rw [Equiv.swap_apply_left]
      omega
    · by_cases hlb : l = b
      · subst hlb
        rw [Equiv.swap_apply_right]
        omega
      · rw [Equiv.swap_apply_of_ne_of_ne hla hlb]
  simp only [hiff]

theorem prefixCount_at_succ (hab : b.val = a.val + 1) (r : ℕ) :
    prefixCount w r b.val = prefixCount w r a.val + if w a = r then 1 else 0 := by
  rw [hab, prefixCount_succ]

theorem prefixCount_comp_swap_at (hab : b.val = a.val + 1) (r : ℕ) :
    prefixCount (w ∘ Equiv.swap a b) r b.val =
      prefixCount w r a.val + if w b = r then 1 else 0 := by
  rw [hab, prefixCount_succ (w ∘ Equiv.swap a b) r a,
    prefixCount_comp_swap w hab r (by omega : a.val ≠ b.val)]
  simp [Equiv.swap_apply_left]

theorem shape_comp_swap (hab : b.val = a.val + 1) (r : ℕ) :
    shape (w ∘ Equiv.swap a b) r = shape w r :=
  prefixCount_comp_swap w hab r (by have := b.isLt; omega)

theorem content_comp_swap (hab : b.val = a.val + 1) (hd : w a ≠ w b) (m : Fin k) :
    content (w ∘ Equiv.swap a b) m = content w (Equiv.swap a b m) := by
  have hne : a ≠ b := fun h => by rw [h] at hab; omega
  by_cases hma : m = a
  · subst hma
    rw [Equiv.swap_apply_left]
    unfold content column
    simp only [Function.comp_apply, Equiv.swap_apply_left]
    rw [prefixCount_comp_swap w hab _ (by omega : m.val ≠ b.val), prefixCount_at_succ w hab]
    simp [hd]
  · by_cases hmb : m = b
    · subst hmb
      rw [Equiv.swap_apply_right]
      unfold content column
      simp only [Function.comp_apply, Equiv.swap_apply_right]
      rw [prefixCount_comp_swap_at w hab]
      simp [Ne.symm hd]
    · rw [Equiv.swap_apply_of_ne_of_ne hma hmb]
      unfold content column
      simp only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hma hmb]
      rw [prefixCount_comp_swap w hab _ (fun h => hmb (Fin.ext h))]

theorem isYamanouchi_comp_swap_iff {w : Fin k → ℕ} (hw : IsYamanouchi w) (hab : b.val = a.val + 1) :
    IsYamanouchi (w ∘ Equiv.swap a b) ↔
      (∀ t, w b = t + 1 → prefixCount w (t + 1) a < prefixCount w t a) ∧
      (∀ t, w a = t + 1 → prefixCount w (t + 1) a + (if w b = t + 1 then 1 else 0) <
        prefixCount w t a + (if w b = t then 1 else 0)) := by
  have hne : a ≠ b := fun h => by rw [h] at hab; omega
  rw [isYamanouchi_iff] at hw ⊢
  have hpa : ∀ r, prefixCount (w ∘ Equiv.swap a b) r a = prefixCount w r a :=
    fun r => prefixCount_comp_swap w hab r (by omega)
  constructor
  · intro H
    refine ⟨fun t ht => ?_, fun t ht => ?_⟩
    · have := H a t (by simpa [Equiv.swap_apply_left] using ht)
      rwa [hpa, hpa] at this
    · have := H b t (by simpa [Equiv.swap_apply_right] using ht)
      rwa [prefixCount_comp_swap_at w hab, prefixCount_comp_swap_at w hab] at this
  · rintro ⟨H1, H2⟩ m t ht
    by_cases hma : m = a
    · subst hma
      simp only [Function.comp_apply, Equiv.swap_apply_left] at ht
      rw [hpa, hpa]
      exact H1 t ht
    · by_cases hmb : m = b
      · subst hmb
        simp only [Function.comp_apply, Equiv.swap_apply_right] at ht
        rw [prefixCount_comp_swap_at w hab, prefixCount_comp_swap_at w hab]
        exact H2 t ht
      · simp only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hma hmb] at ht
        have hmb' : m.val ≠ b.val := fun h => hmb (Fin.ext h)
        rw [prefixCount_comp_swap w hab _ hmb', prefixCount_comp_swap w hab _ hmb']
        exact hw m t ht

def IsAdmissibleSwap (w : Fin k → ℕ) (a b : Fin k) : Prop :=
  IsYamanouchi (w ∘ Equiv.swap a b) ∧ w a ≠ w b

instance (a b : Fin k) : Decidable (IsAdmissibleSwap w a b) := by
  unfold IsAdmissibleSwap
  infer_instance

theorem content_gap {w : Fin k → ℕ} (hab : b.val = a.val + 1) :
    content w b - content w a = ((prefixCount w (w b) a : ℤ) + (if w a = w b then 1 else 0) - w b) -
      ((prefixCount w (w a) a : ℤ) - w a) := by
  unfold content column
  rw [prefixCount_at_succ w hab]
  split_ifs <;> push_cast <;> ring

theorem isAdmissibleSwap_iff_gap {w : Fin k → ℕ} (hw : IsYamanouchi w) (hab : b.val = a.val + 1) :
    (IsAdmissibleSwap w a b ↔ content w b - content w a ≤ -2 ∨ 2 ≤ content w b - content w a) ∧
      (¬ IsAdmissibleSwap w a b →
        content w b - content w a = 1 ∨ content w b - content w a = -1) := by
  have hY := (isYamanouchi_iff w).1 hw
  rw [content_gap hab]
  unfold IsAdmissibleSwap
  rw [isYamanouchi_comp_swap_iff hw hab]
  have hμ : ∀ x y, x ≤ y → prefixCount w y a ≤ prefixCount w x a :=
    fun x y h => prefixCount_antitone hw a h
  have hA : ∀ t, w a = t + 1 → prefixCount w (t + 1) a < prefixCount w t a := fun t ht =>
    hY a t ht
  have hB : ∀ t, w b = t + 1 → prefixCount w (t + 1) a + (if w a = t + 1 then 1 else 0) <
      prefixCount w t a + (if w a = t then 1 else 0) := by
    intro t ht
    have := hY b t ht
    rwa [prefixCount_at_succ w hab, prefixCount_at_succ w hab] at this
  rcases lt_trichotomy (w b) (w a) with hsr | hsr | hsr
  · have hrs : w a ≠ w b := by omega
    have hc1 : ∀ t, w b = t + 1 → prefixCount w (t + 1) a < prefixCount w t a := by
      intro t ht
      have := hB t ht
      have h1 : w a ≠ t + 1 := by omega
      have h2 : w a ≠ t := by omega
      simpa [h1, h2] using this
    have hc2 : ∀ t, w a = t + 1 → prefixCount w (t + 1) a + (if w b = t + 1 then 1 else 0) <
        prefixCount w t a + (if w b = t then 1 else 0) := by
      intro t ht
      have := hA t ht
      have h1 : w b ≠ t + 1 := by omega
      simp only [h1, ite_false]
      split_ifs <;> omega
    obtain ⟨t, ht⟩ : ∃ t, w a = t + 1 := ⟨w a - 1, by omega⟩
    have hg2 := hA t ht
    have hg4 := hμ (w b) t (by omega)
    have hg1 : prefixCount w (w a) a = prefixCount w (t + 1) a := by rw [ht]
    rw [ite_eq_right hrs]
    refine ⟨⟨fun _ => Or.inr ?_, fun _ => ⟨⟨hc1, hc2⟩, hrs⟩⟩, fun h => absurd ⟨⟨hc1, hc2⟩, hrs⟩ h⟩
    rw [hg1]
    omega
  · have hrs : w a = w b := hsr.symm
    rw [ite_eq_left hrs]
    refine ⟨⟨fun h => absurd hrs h.2, fun h => ?_⟩, fun _ => Or.inl ?_⟩
    · exfalso
      rw [hsr] at h
      omega
    · rw [hsr]
      ring
  · have hrs : w a ≠ w b := by omega
    rw [ite_eq_right hrs]
    by_cases hs1 : w b = w a + 1
    · have hc2 : ∀ t, w a = t + 1 → prefixCount w (t + 1) a + (if w b = t + 1 then 1 else 0) <
          prefixCount w t a + (if w b = t then 1 else 0) := by
        intro t ht
        have := hA t ht
        have h1 : w b ≠ t + 1 := by omega
        have h2 : w b ≠ t := by omega
        simp only [h1, h2, ite_false]
        omega
      have hg1 := hμ (w a) (w a + 1) (by omega)
      by_cases hlt : prefixCount w (w a + 1) a < prefixCount w (w a) a
      · have hc1 : ∀ t, w b = t + 1 → prefixCount w (t + 1) a < prefixCount w t a := by
          intro t ht
          have : t = w a := by omega
          subst this
          exact hlt
        refine ⟨⟨fun _ => Or.inl ?_, fun _ => ⟨⟨hc1, hc2⟩, hrs⟩⟩,
          fun h => absurd ⟨⟨hc1, hc2⟩, hrs⟩ h⟩
        rw [hs1]
        push_cast
        omega
      · have hnc : ¬ ∀ t, w b = t + 1 → prefixCount w (t + 1) a < prefixCount w t a :=
          fun h => hlt (h (w a) hs1)
        refine ⟨⟨fun h => absurd h.1.1 hnc, fun h => ?_⟩, fun _ => Or.inr ?_⟩
        · exfalso
          rw [hs1] at h
          push_cast at h
          omega
        · rw [hs1]
          push_cast
          omega
    · have hc1 : ∀ t, w b = t + 1 → prefixCount w (t + 1) a < prefixCount w t a := by
        intro t ht
        have := hB t ht
        have h1 : w a ≠ t + 1 := by omega
        have h2 : w a ≠ t := by omega
        simpa [h1, h2] using this
      have hc2 : ∀ t, w a = t + 1 → prefixCount w (t + 1) a + (if w b = t + 1 then 1 else 0) <
          prefixCount w t a + (if w b = t then 1 else 0) := by
        intro t ht
        have := hA t ht
        have h1 : w b ≠ t + 1 := by omega
        have h2 : w b ≠ t := by omega
        simp only [h1, h2, ite_false]
        omega
      have hg1 := hμ (w a) (w b) hsr.le
      refine ⟨⟨fun _ => Or.inl ?_, fun _ => ⟨⟨hc1, hc2⟩, hrs⟩⟩,
        fun h => absurd ⟨⟨hc1, hc2⟩, hrs⟩ h⟩
      omega

theorem content_ne_of_adjacent {w : Fin k → ℕ} (hw : IsYamanouchi w) {c : Fin k}
    (hab : b.val = a.val + 1) (hbc : c.val = b.val + 1) : content w a ≠ content w c := by
  have hY := (isYamanouchi_iff w).1 hw
  have hpc : ∀ x, prefixCount w x c = prefixCount w x a + (if w a = x then 1 else 0) +
      (if w b = x then 1 else 0) := by
    intro x
    rw [hbc, prefixCount_succ w x b, prefixCount_at_succ w hab]
  have F1 : w c ≤ w a → prefixCount w (w a) c ≤ prefixCount w (w c) c :=
    fun h => prefixCount_antitone hw c h
  have F1' : w a ≤ w c → prefixCount w (w c) c ≤ prefixCount w (w a) c :=
    fun h => prefixCount_antitone hw c h
  have F2 : w a + 1 ≤ w c → prefixCount w (w c) c ≤ prefixCount w (w a + 1) c :=
    fun h => prefixCount_antitone hw c h
  have F2' : w c ≤ w a + 1 → prefixCount w (w a + 1) c ≤ prefixCount w (w c) c :=
    fun h => prefixCount_antitone hw c h
  have F3 : prefixCount w (w a + 1) a ≤ prefixCount w (w a) a := prefixCount_succ_le hw (w a) a
  have F4 : w c = w a + 1 → prefixCount w (w a + 1) c < prefixCount w (w a) c :=
    fun h => hY c (w a) h
  unfold content column
  simp only [hpc] at F1 F1' F2 F2' F4 ⊢
  intro hcon
  push_cast at hcon
  split_ifs at F1 F1' F2 F2' F4 hcon <;> omega

end Swap

end B0155

