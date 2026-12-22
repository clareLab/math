module

public import B0018.Statements.Basic
import Mathlib.Tactic.Linarith

@[expose] public section

namespace B0018
open Finset Nat Statements

def cofactor (x : ℕ) := x / x.minFac

variable {n x y : ℕ}

theorem minFac_mul_cofactor (x : ℕ) : x.minFac * cofactor x = x :=
  Nat.mul_div_cancel' (minFac_dvd x)

theorem composite_split (hn : 7 ≤ n) (hx : x ∈ roughComposites n (n / 2)) :
    x.minFac ∈ bandPrimes n ∧ (cofactor x).Prime ∧ n < cofactor x ∧ cofactor x < 2*n+2 := by
  obtain ⟨hx, composite⟩ := mem_filter.mp hx
  obtain ⟨hx, large⟩ := mem_filter.mp hx
  obtain ⟨lo, hi⟩ := Finset.mem_Ioo.mp hx
  have pos : 1 < x := by nlinarith
  have hp := minFac_prime (ne_of_gt pos)
  have small : x.minFac ≤ n := by
    have := minFac_sq_le_self (by omega : 0 < x) composite
    nlinarith
  have big : n < cofactor x := by
    by_contra! h
    have := Nat.mul_le_mul small h
    rw [minFac_mul_cofactor] at this
    nlinarith
  have bound : cofactor x < 2*n+2 := by
    by_contra! h
    have := Nat.mul_le_mul (show n+1 ≤ 2*x.minFac by omega) h
    nlinarith [minFac_mul_cofactor x]
  refine ⟨mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨large, small⟩, hp⟩, ?_, big, bound⟩
  by_contra hcomp
  have le : x.minFac ≤ (cofactor x).minFac :=
    minFac_le_of_dvd (minFac_prime (by omega : cofactor x ≠ 1)).two_le
      ((minFac_dvd (cofactor x)).trans (Nat.div_dvd_of_dvd (minFac_dvd x)))
  have sq := minFac_sq_le_self (by omega : 0 < cofactor x) hcomp
  have four : 4 ≤ (cofactor x).minFac := by omega
  nlinarith [show n + 1 ≤ 2 * (cofactor x).minFac by omega]

private theorem inside (hx : x ∈ roughComposites n (n / 2)) : n^2 < x ∧ x < (n+1)^2 :=
  Finset.mem_Ioo.mp (mem_filter.mp (mem_filter.mp hx).1).1

private theorem odd_gap {p q : ℕ} (a : p.Prime) (b : q.Prime) (lo : 2 < p)
    (lt : p < q) : q = p+2 ∨ p+4 ≤ q := by
  obtain ⟨i, hi⟩ := a.odd_of_ne_two (by omega)
  obtain ⟨j, hj⟩ := b.odd_of_ne_two (by omega)
  omega

theorem cofactor_collision (hn : 7 ≤ n) (hx : x ∈ roughComposites n (n / 2))
    (hy : y ∈ roughComposites n (n / 2)) (lt : x < y) (same : x.minFac = y.minFac) :
    cofactor y = cofactor x + 2 ∧ cofactor x ∈ twinStarts n := by
  obtain ⟨bandx, px, low, _⟩ := composite_split hn hx
  obtain ⟨_, py, _, high⟩ := composite_split hn hy
  have large := (Finset.mem_Ioc.mp (mem_filter.mp bandx).1).1
  have prod : x.minFac * cofactor y = y := by rw [same, minFac_mul_cofactor]
  have ord : cofactor x < cofactor y :=
    Nat.lt_of_mul_lt_mul_left
      (by rw [minFac_mul_cofactor, prod]; exact lt : x.minFac * _ < x.minFac * _)
  have eq := (odd_gap px py (by omega) ord).resolve_right (by
    intro gap
    have h := Nat.mul_le_mul_left x.minFac gap
    rw [Nat.mul_add, minFac_mul_cofactor, prod] at h
    nlinarith [(inside hx).1, (inside hy).2, show n+1 ≤ 2*x.minFac by omega])
  exact ⟨eq, mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨low, by omega⟩, px, eq ▸ py⟩⟩

theorem cofactor_injective (hn : 7 ≤ n) :
    Set.InjOn cofactor ↑(roughComposites n (n / 2)) := by
  have unique {x y} (hx : x ∈ roughComposites n (n / 2)) (hy : y ∈ roughComposites n (n / 2))
      (same : cofactor x = cofactor y) : ¬ x < y := by
    obtain ⟨a, _, big, _⟩ := composite_split hn hx
    obtain ⟨b, _⟩ := composite_split hn hy
    obtain ⟨ha, pa⟩ := mem_filter.mp a
    have pb := (mem_filter.mp b).2
    have small := (Finset.mem_Ioc.mp ha).1
    have prod : y.minFac * cofactor x = y := by rw [same, minFac_mul_cofactor]
    intro lt
    have ord : x.minFac < y.minFac :=
      Nat.lt_of_mul_lt_mul_right
        (by rw [minFac_mul_cofactor, prod]; exact lt : _ * cofactor x < _ * cofactor x)
    have gap : x.minFac + 2 ≤ y.minFac := by
      have := odd_gap pa pb (by omega) ord
      omega
    have h := Nat.mul_le_mul_right (cofactor x) gap
    rw [Nat.add_mul, minFac_mul_cofactor, prod] at h
    nlinarith [(inside hx).1, (inside hy).2]
  intro x hx y hy same
  exact le_antisymm (not_lt.mp (unique hy hx same.symm)) (not_lt.mp (unique hx hy same))

theorem composite_bound (hn : 7 ≤ n) :
    (roughComposites n (n / 2)).card ≤
      (bandPrimes n).card + min (bandPrimes n).card (twinStarts n).card := by
  let more := fun x => ∃ y ∈ roughComposites n (n / 2), x < y ∧ x.minFac = y.minFac
  let last := (roughComposites n (n / 2)).filter (fun x => ¬ more x)
  let early := (roughComposites n (n / 2)).filter more
  have final : last.card ≤ (bandPrimes n).card := by
    refine card_le_card_of_injOn minFac
      (fun x hx => (composite_split hn (mem_filter.mp hx).1).1) ?_
    intro x hx y hy same
    obtain ⟨cx, nox⟩ := mem_filter.mp hx
    obtain ⟨cy, noy⟩ := mem_filter.mp hy
    exact le_antisymm (not_lt.mp fun lt => noy ⟨x, cx, lt, same.symm⟩)
      (not_lt.mp fun lt => nox ⟨y, cy, lt, same⟩)
  have byTwin : early.card ≤ (twinStarts n).card := by
    refine card_le_card_of_injOn cofactor ?_ ?_
    · intro x hx
      obtain ⟨cx, y, cy, lt, same⟩ := mem_filter.mp hx
      exact (cofactor_collision hn cx cy lt same).2
    · exact (cofactor_injective hn).mono (filter_subset _ _)
  have byFactor : early.card ≤ (bandPrimes n).card := by
    have once {x y} (hx : x ∈ early) (hy : y ∈ early) (same : x.minFac = y.minFac) :
        ¬ x < y := by
      intro lt
      have cx := (mem_filter.mp hx).1
      obtain ⟨cy, z, cz, lt', eq⟩ := mem_filter.mp hy
      have a := (cofactor_collision hn cx cy lt same).1
      have b := (cofactor_collision hn cy cz lt' eq).1
      have c := (cofactor_collision hn cx cz (lt.trans lt') (same.trans eq)).1
      omega
    refine card_le_card_of_injOn minFac
      (fun x hx => (composite_split hn (mem_filter.mp hx).1).1) ?_
    exact fun _ hx _ hy e =>
      le_antisymm (not_lt.mp (once hy hx e.symm)) (not_lt.mp (once hx hy e))
  rw [← card_filter_add_card_filter_not (s := roughComposites n (n / 2)) more, Nat.add_comm]
  exact Nat.add_le_add final (le_min byFactor byTwin)

end B0018
