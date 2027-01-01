module

public import Mathlib.Order.Zorn
public import Mathlib.Algebra.Group.Submonoid.Defs
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace B0177

universe u

structure OrderUnitPreorder (M : Type u) [AddCommMonoid M] where
  le : M → M → Prop
  refl : ∀ x, le x x
  trans : ∀ x y z, le x y → le y z → le x z
  add_right : ∀ x y z, le x y → le (x + z) (y + z)
  zero_le : ∀ x, le 0 x
  unit : M
  bound : ∀ x, ∃ N : ℕ, le x (N • unit)

theorem nsmul_nsmul {M : Type u} [AddCommMonoid M] (k j : ℕ) (y : M) :
    k • (j • y) = (k * j) • y := by
  induction k with
  | zero => simp
  | succ k ih => rw [succ_nsmul, ih, ← add_nsmul, Nat.succ_mul]

namespace OrderUnitPreorder

variable {M : Type u} [AddCommMonoid M] (D : OrderUnitPreorder M)

theorem le_of_eq {x y : M} (h : x = y) : D.le x y := h ▸ D.refl x

theorem add_left {x y : M} (z : M) (h : D.le x y) : D.le (z + x) (z + y) := by
  have h' := D.add_right x y z h
  rwa [add_comm x z, add_comm y z] at h'

theorem add_le_add {x y x' y' : M} (h : D.le x y) (h' : D.le x' y') :
    D.le (x + x') (y + y') :=
  D.trans _ _ _ (D.add_right x y x' h) (D.add_left y h')

theorem nsmul_le_nsmul {x y : M} (h : D.le x y) (k : ℕ) : D.le (k • x) (k • y) := by
  induction k with
  | zero => simpa using D.refl 0
  | succ k ih =>
    rw [succ_nsmul, succ_nsmul]
    exact D.add_le_add ih h

end OrderUnitPreorder

structure PartialState {M : Type u} [AddCommMonoid M] (D : OrderUnitPreorder M)
    (S : AddSubmonoid M) (v : M → ℝ) where
  dom : AddSubmonoid M
  w : M → ℝ
  le_dom : S ≤ dom
  add : ∀ x ∈ dom, ∀ y ∈ dom, w (x + y) = w x + w y
  mono : ∀ x ∈ dom, ∀ y ∈ dom, D.le x y → w x ≤ w y
  agree : ∀ x ∈ S, w x = v x

namespace PartialState

variable {M : Type u} [AddCommMonoid M] {D : OrderUnitPreorder M} {S : AddSubmonoid M}
  {v : M → ℝ}

instance : Preorder (PartialState D S v) where
  le p q := p.dom ≤ q.dom ∧ ∀ x ∈ p.dom, p.w x = q.w x
  le_refl p := ⟨le_rfl, fun _ _ => rfl⟩
  le_trans p q r hpq hqr := ⟨hpq.1.trans hqr.1, fun x hx => (hpq.2 x hx).trans (hqr.2 x (hpq.1 hx))⟩

theorem w_zero (p : PartialState D S v) : p.w 0 = 0 := by
  have h := p.add 0 p.dom.zero_mem 0 p.dom.zero_mem
  rw [add_zero] at h
  linarith

theorem w_nsmul (p : PartialState D S v) {x : M} (hx : x ∈ p.dom) (k : ℕ) :
    p.w (k • x) = k * p.w x := by
  induction k with
  | zero => simp [p.w_zero]
  | succ k ih =>
    rw [succ_nsmul, p.add _ (p.dom.nsmul_mem hx k) _ hx, ih]
    push_cast
    ring

variable (hu : D.unit ∈ S) (hv1 : v D.unit = 1)
include hu hv1

theorem w_unit (p : PartialState D S v) : p.w D.unit = 1 := by
  rw [p.agree _ hu, hv1]

theorem eq_coeff (p : PartialState D S v) (x : M) {s s' : M} (hs : s ∈ p.dom) (hs' : s' ∈ p.dom)
    (m : ℕ) (h : D.le (s + m • x) (s' + m • x)) : p.w s ≤ p.w s' := by
  obtain ⟨N, hN⟩ := D.bound (m • x)
  have hj : ∀ j : ℕ, D.le (j • s + m • x) (j • s' + m • x) := by
    intro j
    induction j with
    | zero => simpa using D.refl (m • x)
    | succ j ih =>
      have e1 : (j + 1) • s + m • x = (j • s + m • x) + s := by
        rw [succ_nsmul]
        abel
      have e2 : (j • s' + m • x) + s = j • s' + (s + m • x) := by abel
      have e3 : j • s' + (s' + m • x) = (j + 1) • s' + m • x := by
        rw [succ_nsmul]
        abel
      rw [e1, ← e3]
      exact D.trans _ _ _ (D.add_right _ _ s ih) (e2 ▸ D.add_left (j • s') h)
  have hu' : D.unit ∈ p.dom := p.le_dom hu
  have key : ∀ j : ℕ, (j : ℝ) * p.w s ≤ j * p.w s' + N := by
    intro j
    have h1 : D.le (j • s) (j • s' + N • D.unit) := by
      have a1 : D.le (j • s) (j • s + m • x) := by
        have := D.add_left (j • s) (D.zero_le (m • x))
        rwa [add_zero] at this
      exact D.trans _ _ _ a1 (D.trans _ _ _ (hj j) (D.add_left (j • s') hN))
    have h2 := p.mono _ (p.dom.nsmul_mem hs j) _
      (p.dom.add_mem (p.dom.nsmul_mem hs' j) (p.dom.nsmul_mem hu' N)) h1
    rw [p.w_nsmul hs, p.add _ (p.dom.nsmul_mem hs' j) _ (p.dom.nsmul_mem hu' N),
      p.w_nsmul hs', p.w_nsmul hu', p.w_unit hu hv1, mul_one] at h2
    exact h2
  rcases le_or_gt (p.w s) (p.w s') with hle | hlt
  · exact hle
  exfalso
  obtain ⟨j, hj'⟩ := exists_nat_gt ((N : ℝ) / (p.w s - p.w s'))
  have hpos : 0 < p.w s - p.w s' := by linarith
  have := key j
  rw [div_lt_iff₀ hpos] at hj'
  nlinarith

theorem extend (p : PartialState D S v) (x : M) : ∃ q : PartialState D S v, p ≤ q ∧ x ∈ q.dom := by
  classical
  let Lo : Set ℝ := {t | ∃ s ∈ p.dom, ∃ s' ∈ p.dom, ∃ m a : ℕ, 0 < a ∧
    D.le (s + m • x) (s' + (m + a) • x) ∧ t = (p.w s - p.w s') / a}
  have cross : ∀ s₂ ∈ p.dom, ∀ s₂' ∈ p.dom, ∀ n b : ℕ, 0 < b →
      D.le (s₂ + (n + b) • x) (s₂' + n • x) → ∀ t ∈ Lo, t ≤ (p.w s₂' - p.w s₂) / b := by
    intro s₂ hs₂ s₂' hs₂' n b hb h₂ t ht
    obtain ⟨s₁, hs₁, s₁', hs₁', m, a, ha, h₁, rfl⟩ := ht
    have c₁ := D.nsmul_le_nsmul h₁ b
    have c₂ := D.nsmul_le_nsmul h₂ a
    have c := D.add_le_add c₁ c₂
    have e₁ : b • (s₁ + m • x) + a • (s₂ + (n + b) • x) =
        (b • s₁ + a • s₂) + (b * m + a * (n + b)) • x := by
      rw [nsmul_add, nsmul_add, nsmul_nsmul, nsmul_nsmul, add_nsmul]
      abel
    have e₂ : b • (s₁' + (m + a) • x) + a • (s₂' + n • x) =
        (b • s₁' + a • s₂') + (b * m + a * (n + b)) • x := by
      rw [nsmul_add, nsmul_add, nsmul_nsmul, nsmul_nsmul,
        show b * m + a * (n + b) = b * (m + a) + a * n by ring, add_nsmul]
      abel
    rw [e₁, e₂] at c
    have hmem₁ : b • s₁ + a • s₂ ∈ p.dom :=
      p.dom.add_mem (p.dom.nsmul_mem hs₁ b) (p.dom.nsmul_mem hs₂ a)
    have hmem₂ : b • s₁' + a • s₂' ∈ p.dom :=
      p.dom.add_mem (p.dom.nsmul_mem hs₁' b) (p.dom.nsmul_mem hs₂' a)
    have hw := p.eq_coeff hu hv1 x hmem₁ hmem₂ _ c
    rw [p.add _ (p.dom.nsmul_mem hs₁ b) _ (p.dom.nsmul_mem hs₂ a),
      p.add _ (p.dom.nsmul_mem hs₁' b) _ (p.dom.nsmul_mem hs₂' a), p.w_nsmul hs₁,
      p.w_nsmul hs₂, p.w_nsmul hs₁', p.w_nsmul hs₂'] at hw
    have ha' : (0 : ℝ) < a := by exact_mod_cast ha
    have hb' : (0 : ℝ) < b := by exact_mod_cast hb
    rw [div_le_div_iff₀ ha' hb']
    nlinarith
  have hne : (0 : ℝ) ∈ Lo := ⟨0, p.dom.zero_mem, 0, p.dom.zero_mem, 0, 1, one_pos,
    by simp only [zero_nsmul, zero_add, one_nsmul]; exact D.zero_le x, by simp⟩
  obtain ⟨N, hN⟩ := D.bound x
  have hu' : D.unit ∈ p.dom := p.le_dom hu
  have hbdd : BddAbove Lo := by
    refine ⟨(p.w (N • D.unit) - p.w 0) / ((1 : ℕ) : ℝ), fun t ht => ?_⟩
    refine cross 0 p.dom.zero_mem _ (p.dom.nsmul_mem hu' N) 0 1 one_pos ?_ t ht
    simp only [zero_add, one_nsmul, zero_nsmul, add_zero]
    exact hN
  let t := sSup Lo
  have key : ∀ s ∈ p.dom, ∀ s' ∈ p.dom, ∀ m n : ℕ, D.le (s + m • x) (s' + n • x) →
      p.w s + m * t ≤ p.w s' + n * t := by
    intro s hs s' hs' m n h
    rcases lt_trichotomy m n with hmn | rfl | hmn
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hmn
      have hmem : (p.w s - p.w s') / ((k + 1 : ℕ) : ℝ) ∈ Lo :=
        ⟨s, hs, s', hs', m, k + 1, Nat.succ_pos k, by rwa [← add_assoc], rfl⟩
      have hle := le_csSup hbdd hmem
      have hk : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      rw [div_le_iff₀ hk] at hle
      push_cast at hle ⊢
      nlinarith
    · have := p.eq_coeff hu hv1 x hs hs' m h
      linarith
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hmn
      have hle : t ≤ (p.w s' - p.w s) / ((k + 1 : ℕ) : ℝ) :=
        csSup_le ⟨0, hne⟩ (cross s hs s' hs' n (k + 1) (Nat.succ_pos k) (by rwa [← add_assoc]))
      have hk : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      rw [le_div_iff₀ hk] at hle
      push_cast at hle ⊢
      nlinarith
  let dom' : AddSubmonoid M :=
    { carrier := {y | ∃ sm : M × ℕ, sm.1 ∈ p.dom ∧ y = sm.1 + sm.2 • x}
      zero_mem' := ⟨(0, 0), p.dom.zero_mem, by simp⟩
      add_mem' := by
        rintro _ _ ⟨⟨s₁, m₁⟩, hs₁, rfl⟩ ⟨⟨s₂, m₂⟩, hs₂, rfl⟩
        refine ⟨(s₁ + s₂, m₁ + m₂), p.dom.add_mem hs₁ hs₂, ?_⟩
        simp only [add_nsmul]
        abel }
  let w' : M → ℝ := fun y =>
    if h : ∃ sm : M × ℕ, sm.1 ∈ p.dom ∧ y = sm.1 + sm.2 • x then
      p.w (Classical.choose h).1 + (Classical.choose h).2 * t
    else p.w y
  have hval : ∀ s ∈ p.dom, ∀ m : ℕ, w' (s + m • x) = p.w s + m * t := by
    intro s hs m
    have h : ∃ sm : M × ℕ, sm.1 ∈ p.dom ∧ s + m • x = sm.1 + sm.2 • x := ⟨(s, m), hs, rfl⟩
    have hw : w' (s + m • x) = p.w (Classical.choose h).1 + (Classical.choose h).2 * t :=
      dite_eq_left_of_eq_true (eq_true h)
    rw [hw]
    obtain ⟨h₁, h₂⟩ := Classical.choose_spec h
    have a₁ := key _ h₁ s hs _ m (D.le_of_eq h₂.symm)
    have a₂ := key s hs _ h₁ m _ (D.le_of_eq h₂)
    linarith
  have hdom : ∀ y ∈ dom', ∃ s ∈ p.dom, ∃ m : ℕ, y = s + m • x := by
    rintro y ⟨⟨s, m⟩, hs, rfl⟩
    exact ⟨s, hs, m, rfl⟩
  refine ⟨⟨dom', w', fun s hs => ⟨(s, 0), p.le_dom hs, by simp⟩, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro y₁ hy₁ y₂ hy₂
    obtain ⟨s₁, hs₁, m₁, rfl⟩ := hdom y₁ hy₁
    obtain ⟨s₂, hs₂, m₂, rfl⟩ := hdom y₂ hy₂
    have e : s₁ + m₁ • x + (s₂ + m₂ • x) = (s₁ + s₂) + (m₁ + m₂) • x := by
      rw [add_nsmul]
      abel
    rw [e, hval _ (p.dom.add_mem hs₁ hs₂), hval _ hs₁, hval _ hs₂, p.add _ hs₁ _ hs₂]
    push_cast
    ring
  · intro y₁ hy₁ y₂ hy₂ hle
    obtain ⟨s₁, hs₁, m₁, rfl⟩ := hdom y₁ hy₁
    obtain ⟨s₂, hs₂, m₂, rfl⟩ := hdom y₂ hy₂
    rw [hval _ hs₁, hval _ hs₂]
    exact key _ hs₁ _ hs₂ _ _ hle
  · intro s hs
    have := hval s (p.le_dom hs) 0
    simp only [zero_nsmul, add_zero, Nat.cast_zero, zero_mul] at this
    rw [this, p.agree s hs]
  · intro s hs
    exact ⟨(s, 0), hs, by simp⟩
  · intro s hs
    have := hval s hs 0
    simp only [zero_nsmul, add_zero, Nat.cast_zero, zero_mul] at this
    exact this.symm
  · exact ⟨(0, 1), p.dom.zero_mem, by rw [zero_add, one_nsmul]⟩

end PartialState

theorem exists_monotone_extension {M : Type u} [AddCommMonoid M] (D : OrderUnitPreorder M)
    (S : AddSubmonoid M) (v : M → ℝ) (hu : D.unit ∈ S) (hv1 : v D.unit = 1)
    (hadd : ∀ x ∈ S, ∀ y ∈ S, v (x + y) = v x + v y)
    (hmono : ∀ x ∈ S, ∀ y ∈ S, D.le x y → v x ≤ v y) :
    ∃ w : M → ℝ, (∀ x y, w (x + y) = w x + w y) ∧ (∀ x y, D.le x y → w x ≤ w y) ∧
      ∀ x ∈ S, w x = v x := by
  classical
  let p₀ : PartialState D S v := ⟨S, v, le_rfl, hadd, hmono, fun _ _ => rfl⟩
  have : Nonempty (PartialState D S v) := ⟨p₀⟩
  obtain ⟨m, hm⟩ := zorn_le_nonempty (α := PartialState D S v) (by
    intro c hc ⟨y, hy⟩
    have hW : ∀ z, (∃ p ∈ c, z ∈ p.dom) → ∀ p ∈ c, z ∈ p.dom → ∀ q ∈ c, z ∈ q.dom →
        p.w z = q.w z := by
      intro z _ p hp hzp q hq hzq
      rcases hc.total hp hq with h | h
      · exact h.2 z hzp
      · exact (h.2 z hzq).symm
    let W : M → ℝ := fun z => if h : ∃ p ∈ c, z ∈ p.dom then (Classical.choose h).w z else 0
    have hWp : ∀ p ∈ c, ∀ z ∈ p.dom, W z = p.w z := by
      intro p hp z hz
      have h : ∃ p ∈ c, z ∈ p.dom := ⟨p, hp, hz⟩
      have hWz : W z = (Classical.choose h).w z := dite_eq_left_of_eq_true (eq_true h)
      rw [hWz]
      exact hW z h _ (Classical.choose_spec h).1 (Classical.choose_spec h).2 p hp hz
    have hpair : ∀ p ∈ c, ∀ q ∈ c, ∃ r ∈ c, p.dom ≤ r.dom ∧ q.dom ≤ r.dom := by
      intro p hp q hq
      rcases hc.total hp hq with h | h
      · exact ⟨q, hq, h.1, le_rfl⟩
      · exact ⟨p, hp, le_rfl, h.1⟩
    let dom : AddSubmonoid M :=
      { carrier := {z | ∃ p ∈ c, z ∈ p.dom}
        zero_mem' := ⟨y, hy, y.dom.zero_mem⟩
        add_mem' := by
          rintro a b ⟨p, hp, ha⟩ ⟨q, hq, hb⟩
          obtain ⟨r, hr, hpr, hqr⟩ := hpair p hp q hq
          exact ⟨r, hr, r.dom.add_mem (hpr ha) (hqr hb)⟩ }
    refine ⟨⟨dom, W, fun s hs => ⟨y, hy, y.le_dom hs⟩, ?_, ?_, ?_⟩, fun p hp => ⟨?_, ?_⟩⟩
    · rintro a ⟨p, hp, ha⟩ b ⟨q, hq, hb⟩
      obtain ⟨r, hr, hpr, hqr⟩ := hpair p hp q hq
      rw [hWp r hr _ (r.dom.add_mem (hpr ha) (hqr hb)), hWp r hr _ (hpr ha),
        hWp r hr _ (hqr hb), r.add _ (hpr ha) _ (hqr hb)]
    · rintro a ⟨p, hp, ha⟩ b ⟨q, hq, hb⟩ hab
      obtain ⟨r, hr, hpr, hqr⟩ := hpair p hp q hq
      rw [hWp r hr _ (hpr ha), hWp r hr _ (hqr hb)]
      exact r.mono _ (hpr ha) _ (hqr hb) hab
    · intro s hs
      rw [hWp y hy _ (y.le_dom hs), y.agree s hs]
    · intro z hz
      exact ⟨p, hp, hz⟩
    · intro z hz
      exact (hWp p hp z hz).symm)
  have htop : ∀ x, x ∈ m.dom := by
    intro x
    obtain ⟨q, hmq, hxq⟩ := m.extend hu hv1 x
    exact (hm hmq).1 hxq
  exact ⟨m.w, fun x y => m.add x (htop x) y (htop y),
    fun x y h => m.mono x (htop x) y (htop y) h, m.agree⟩

end B0177
