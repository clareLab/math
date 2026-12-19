module

public import B0022.Statements.Main
public import B0012.Core
public import B0013.RegisterWords
import Mathlib.Tactic.Ring

@[expose] public section

namespace B0022.Alternation
open Finset B0022.Statements
open B0012.Statements (ClauseSet Block Assignment Miss Lose step put exist bound)
open B0013.Register (Seed stream)

def LoseOn (l : List Seed) (K : ClauseSet) : List Block → Assignment → Prop
  | [], a => Miss K a
  | b :: ps, a => ∃ y ∈ l, ∀ x ∈ l, LoseOn l K ps (step a b (stream y) (stream x))

theorem bound_step (k d n : ℕ) : bound k d n ≤ bound k d (n + 1) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · cases n <;> simp [bound]
  show _ ≤ (2 * (k + d * bound k d n) + 1) ^ d
  refine le_trans ?_ (Nat.le_self_pow (by omega) _)
  have := Nat.le_mul_of_pos_left (bound k d n) hd
  omega

theorem bound_mono (k d : ℕ) {n m : ℕ} (h : n ≤ m) : bound k d n ≤ bound k d m :=
  monotone_nat_of_le_succ (bound_step k d) h

theorem lose_on_iff {l : List Seed} {K : ClauseSet} {d k σ N t : ℕ}
    (cov : ∀ I : Finset ℕ, (∀ i ∈ I, i < N) → I.card ≤ σ →
      ∀ a : Assignment, ∃ z ∈ l, ∀ i ∈ I, stream z i = a i)
    (wide : ∀ c ∈ K, c.length ≤ d) (big : d * bound k d t ≤ σ) (many : k ≤ σ) :
    ∀ (ps : List Block) (a : Assignment), ps.length ≤ t → (exist ps).card ≤ k →
      (∀ b ∈ ps, ∀ i ∈ b.1 ∪ b.2, i < N) → (LoseOn l K ps a ↔ Lose K ps a)
  | [], _, _, _, _ => Iff.rfl
  | b :: ps, a, len, cnt, inside => by
    have e : exist (b :: ps) = b.2 ∪ exist ps := rfl
    rw [e] at cnt
    have len1 : ps.length + 1 ≤ t := by simpa using len
    have ih := fun a => lose_on_iff cov wide big many ps a (by omega)
      ((card_le_card subset_union_right).trans cnt)
      (fun b' h => inside b' (List.mem_cons_of_mem _ h))
    constructor
    · rintro ⟨y, -, win⟩
      refine ⟨stream y, fun x => ?_⟩
      obtain ⟨z, hz, agree⟩ := cov b.2
        (fun i hi => inside b List.mem_cons_self i (mem_union_right _ hi))
        (((card_le_card subset_union_left).trans cnt).trans many) x
      have same : step a b (stream y) (stream z) = step a b (stream y) x := by
        funext i
        by_cases hi : i ∈ b.2 <;> simp [step, put, hi, agree]
      rw [← same]
      exact (ih _).mp (win z hz)
    rintro ⟨y, hy⟩
    obtain ⟨I, sub, card, keep⟩ := B0012.small_cores.2 K b ps d k a y wide (e ▸ cnt) hy
    have small : I.card ≤ σ :=
      card.trans ((Nat.mul_le_mul_left d (bound_mono k d len1)).trans big)
    obtain ⟨z, hz, agree⟩ := cov I
      (fun i hi => inside b List.mem_cons_self i (mem_union_left _ (sub hi))) small y
    exact ⟨z, hz, fun x _ => (ih _).mpr (keep _ agree _)⟩

def odds (t : ℕ) : List ℕ := (List.range t).map fun i => 2 * i + 1

def oddCount (t : ℕ) (labels : List ℕ) : ℕ := (labels.filter fun j => j ∈ odds t).length

theorem mem_exist {ps : List Block} {i : ℕ} : i ∈ exist ps ↔ ∃ b ∈ ps, i ∈ b.2 := by
  induction ps with
  | nil => simp [exist]
  | cons b ps ih => simp [exist, ih]

theorem tally (P : ℕ → Prop) [DecidablePred P] (l : List ℕ) :
    ((range l.length).filter fun i => P (l.getD i 0)).card =
      (l.filter fun j => decide (P j)).length := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l x ih =>
    have same : ((range l.length).filter fun i => P ((l ++ [x]).getD i 0)) =
        (range l.length).filter fun i => P (l.getD i 0) := by
      refine filter_congr fun i hi => ?_
      rw [List.getD_append _ _ _ _ (mem_range.mp hi)]
    have last : (l ++ [x]).getD l.length 0 = x := by simp
    have fresh : l.length ∉ (range l.length).filter fun i => P (l.getD i 0) := by simp
    rw [List.length_append, List.length_singleton, range_add_one, filter_insert, last, same,
      List.filter_append]
    by_cases hx : P x
    · simp only [hx, ↓reduceIte]
      rw [card_insert_of_notMem fresh, ih]
      simp [hx]
    simp only [hx, ↓reduceIte]
    rw [ih]
    simp [hx]

theorem exist_prefix (t : ℕ) (labels : List ℕ) :
    (exist (labelPrefix t labels)).card ≤ oddCount t labels := by
  refine (card_le_card (s := exist (labelPrefix t labels))
    (t := (range labels.length).filter fun i => labels.getD i 0 ∈ odds t) ?_).trans_eq
    (tally (fun j => j ∈ odds t) labels)
  intro i hi
  obtain ⟨b, hb, hi⟩ := mem_exist.mp hi
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hb
  simp only [labelBlock, mem_filter, mem_range] at hi
  simp only [mem_filter, mem_range, hi.1, true_and, List.getD_eq_getElem?_getD, hi.2,
    Option.getD_some, odds, List.mem_map, List.mem_range]
  exact ⟨r, List.mem_range.mp hr, rfl⟩

theorem filter_odds (t : ℕ) (labels : List ℕ) :
    (labels.filter fun j => j ∈ odds t).length ≤ (labels.filter fun j => j % 2 = 1).length := by
  induction labels with
  | nil => simp
  | cons j js ih =>
    by_cases h : j ∈ odds t
    · have odd : j % 2 = 1 := by
        obtain ⟨i, -, rfl⟩ := List.mem_map.mp h
        omega
      simp [h, odd]
      omega
    by_cases odd : j % 2 = 1
    · simp [h, odd]
      omega
    simpa [h, odd] using ih

theorem oddCount_le (t : ℕ) (p : LabelledInstance) : oddCount t p.1 ≤ oddLabels p :=
  filter_odds t p.1

def growth (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | t + 1 => (2 + 2 * d * growth d t) ^ d

theorem bound_le {d : ℕ} (hd : 1 ≤ d) (k : ℕ) :
    ∀ t, bound k d t ≤ growth d t * (k + 1) ^ (d ^ t)
  | 0 => by simp [bound, growth]
  | t + 1 => by
    have ih := bound_le hd k t
    have one : k + 1 ≤ (k + 1) ^ (d ^ t) := Nat.le_self_pow (pow_ne_zero _ (by omega)) _
    have base : 2 * (k + d * bound k d t) + 1 ≤ (2 + 2 * d * growth d t) * (k + 1) ^ (d ^ t) := by
      have h1 : d * bound k d t ≤ d * (growth d t * (k + 1) ^ (d ^ t)) :=
        Nat.mul_le_mul_left _ ih
      have h2 : (2 + 2 * d * growth d t) * (k + 1) ^ (d ^ t) =
          2 * (k + 1) ^ (d ^ t) + 2 * (d * (growth d t * (k + 1) ^ (d ^ t))) := by ring
      rw [h2]
      omega
    calc bound k d (t + 1) = (2 * (k + d * bound k d t) + 1) ^ d := rfl
      _ ≤ ((2 + 2 * d * growth d t) * (k + 1) ^ (d ^ t)) ^ d := Nat.pow_le_pow_left base d
      _ = growth d (t + 1) * (k + 1) ^ (d ^ (t + 1)) := by
        rw [mul_pow, ← pow_mul, pow_succ]; rfl

end B0022.Alternation
