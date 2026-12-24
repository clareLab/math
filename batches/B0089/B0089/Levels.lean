module

public import B0089.SuffixSupport

@[expose] public section

namespace B0089

open B0009 B0009.Statements B0009.Resolution B0009.Pebbling B0009.Pebbling.XorPebbling
  B0009.Pebbling.Repeated B0009.Pebbling.Repeated.Downloads Finset

variable {p : Shape} {k s q B G a b m L : Nat}
  {T : Statements.Refutation (problem p.graph k) k s Semantic}

theorem exists_downloads_eq (T : Statements.Refutation (problem p.graph k) k s Semantic)
    (ab : a ≤ b) (stop : b ≤ T.last) (u : Nat) (left : T.downloads a ≤ u)
    (right : u ≤ T.downloads b) :
    ∃ t, a ≤ t ∧ t ≤ b ∧ T.downloads t = u := by
  induction b, ab using Nat.le_induction with
  | base => exact ⟨a, le_rfl, le_rfl, le_antisymm left right⟩
  | succ b ab ih =>
    by_cases earlier : u ≤ T.downloads b
    · obtain ⟨t, at', tb, hit⟩ := ih (by omega) earlier
      exact ⟨t, at', by omega, hit⟩
    have := (T.downloads_step stop).2
    exact ⟨b+1, by omega, le_rfl, by omega⟩

theorem exists_progress_gain (T : Statements.Refutation (problem p.graph k) k s Semantic)
    (hk : 0 < k) (hbudget : T.downloads T.last ≤ q * B) (large : q * G < p.h * p.r) :
    ∃ a b, a ≤ b ∧ b ≤ T.last ∧ T.downloads b - T.downloads a ≤ B ∧
      progress T a + G < progress T b := by
  by_contra! no
  have cap (n t : Nat) (stop : t ≤ T.last) (fit : T.downloads t ≤ n*B) :
      progress T t ≤ n*G := by
    induction n generalizing t with
    | zero =>
      have := progress_le T (Nat.zero_le t) stop
      rw [progress_zero T hk] at this
      omega
    | succ n ih =>
      rw [Nat.succ_mul] at fit ⊢
      by_cases small : T.downloads t ≤ n*B
      · exact (ih t stop small).trans (Nat.le_add_right ..)
      obtain ⟨u, _, ut, atU⟩ := exists_downloads_eq T (Nat.zero_le t) stop (n*B)
        (by rw [T.downloads_zero]; omega) (by omega)
      exact (no u t ut stop (by omega)).trans
        (Nat.add_le_add (ih u (ut.trans stop) atU.le) le_rfl)
  have := cap q T.last le_rfl hbudget
  rw [progress_last T] at this
  omega

theorem first_crossing (T : Statements.Refutation (problem p.graph k) k s Semantic)
    (ab : a ≤ b) (stop : b ≤ T.last)
    (y : Nat) (low : progress T a < y) (high : y ≤ progress T b) :
    ∃ t, a < t ∧ t ≤ b ∧ progress T t = y ∧
      ∀ i, a ≤ i → i < t → progress T i < y := by
  classical
  have ex : ∃ i, a ≤ i ∧ i ≤ b ∧ y ≤ progress T i := ⟨b, ab, le_rfl, high⟩
  let i := Nat.find ex
  have hi : a ≤ i ∧ i ≤ b ∧ y ≤ progress T i := Nat.find_spec ex
  have lt : a < i := by
    by_contra! e
    have eq : i = a := by omega
    rw [eq] at hi
    omega
  have before (u : Nat) (au : a ≤ u) (ui : u < i) : progress T u < y := by
    by_contra! ge
    have le : i ≤ u := Nat.find_min' ex ⟨au, ui.le.trans hi.2.1, ge⟩
    omega
  have eq : i-1+1 = i := by omega
  have prev := before (i-1) (by omega) (by omega)
  have next := progress_le T (Nat.le_succ (i-1)) (by omega)
  have downloads_step := T.downloads_step (i := i-1) (by omega)
  rw [Nat.succ_eq_add_one, eq] at next
  rw [eq] at downloads_step
  exact ⟨i, lt, hi.2.1, by omega, before⟩

def levelStep (p : Shape) (k s L : Nat) := L + gapBound p k s + 1

structure Level (T : Statements.Refutation (problem p.graph k) k s Semantic)
    (a b L j u v : Nat) : Prop where
  left : a ≤ u
  order : u ≤ v
  right : v ≤ b
  duration : L ≤ T.downloads v - T.downloads u
  lower : ∀ i, u ≤ i → i ≤ v → progress T a + j * levelStep p k s L + gapBound p k s <
    progress T i
  upper : ∀ i, a ≤ i → i ≤ v → progress T i ≤ progress T a + (j+1) * levelStep p k s L

theorem exists_level (T : Statements.Refutation (problem p.graph k) k s Semantic)
    (ab : a ≤ b) (stop : b ≤ T.last)
    (gain : progress T a + m * levelStep p k s L ≤ progress T b) (j : Nat) (hj : j < m) :
    ∃ u v, Level T a b L j u v := by
  let y := progress T a + (j+1) * levelStep p k s L
  have level : y ≤ progress T b := (Nat.add_le_add le_rfl
    (Nat.mul_le_mul_right (levelStep p k s L) hj)).trans gain
  have step : y = progress T a + j*levelStep p k s L + L + gapBound p k s + 1 := by
    unfold y
    rw [Nat.succ_mul]
    unfold levelStep
    omega
  obtain ⟨v, av, vb, eq, first⟩ := first_crossing T ab stop y (by omega) level
  have valid := vb.trans stop
  have rise := progress_le T av.le valid
  obtain ⟨u, au, uv, exactLoad⟩ := exists_downloads_eq T av.le valid (T.downloads v - L)
    (by omega) (by omega)
  refine ⟨u, v, au, uv, vb, by omega, ?_, ?_⟩
  · intro i ui iv
    have := T.mono ui (iv.trans valid)
    have := progress_le T iv valid
    omega
  · intro i ai iv
    change progress T i ≤ y
    rcases iv.eq_or_lt with rfl | lt
    · exact eq.le
    exact (first i ai lt).le

end B0089
