module

public import B0013.OuterOrder
public import B0013.Powers

@[expose] public section

namespace B0013
open Statements Finset

variable {X : Finset ℕ} {p q : Block} {a : Assignment} {d k : ℕ}

def Four (f : CNF) (p q : Block) (a : Assignment) :=
  ∀ y, ∃ x, ∀ u, ∃ v, eval f (step (step a p y x) q u v) = true

theorem four_semantics (f : CNF) (p q : Block) (a : Assignment) :
    Lose f.toFinset [p, q] a ↔ ¬ Four f p q a := by
  classical
  simp only [Lose, falsified_iff, Four]
  push Not
  rfl

def Indexed (f : CNF) (N : ℕ) : Prop := ∀ c ∈ f, ∀ l ∈ c, l.1 < N

def fill (a : Assignment) (V : Finset ℕ) (x : V → Bool) : Assignment :=
  fun i => if h : i ∈ V then x ⟨i, h⟩ else a i

def UniversalOn (rows : Finset Assignment) (N R : ℕ) : Prop :=
  ∀ I : Finset ℕ, (∀ i ∈ I, i < N) → I.card ≤ R →
    ∀ a : Assignment, ∃ b ∈ rows, ∀ i ∈ I, b i = a i

private theorem indices {f : CNF} {N : ℕ} (idx : Indexed f N) (i : ℕ)
    (hi : i ∈ vars f.toFinset) : i < N := by
  obtain ⟨c, hc, m⟩ := mem_biUnion.mp hi
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp m)
  exact idx c (List.mem_toFinset.mp hc) l hl

theorem outer_rows {N : ℕ} {f : CNF} {rows : Finset Assignment}
    (width : Width f d) (idx : Indexed f N) (cap : (p.2 ∪ q.2).card ≤ k)
    (cover : UniversalOn rows N (outerRadius k q.2.card d)) :
    Lose f.toFinset [p, q] a ↔ ∃ z ∈ rows, Fails p.2 q f.toFinset (put a p.1 z) := by
  constructor
  · rintro ⟨y, bad⟩
    obtain ⟨I, sub, _, small, keep⟩ := fails_on_subcube (a := put a p.1 y) width cap bad
    obtain ⟨z, mem, same⟩ := cover I (fun i h => indices idx i (sub h)) small y
    refine ⟨z, mem, keep _ (fun i hi => ?_)⟩
    simp [put, same i hi]
  rintro ⟨z, _, bad⟩
  exact ⟨z, bad⟩

theorem inner_rows {N : ℕ} {f : CNF} {rows : Finset Assignment}
    (width : Width f d) (idx : Indexed f N) (cover : UniversalOn rows N (radius q.2.card d)) :
    Lose f.toFinset [q] a ↔ ∃ u ∈ rows, ∀ v : ↥q.2 → Bool,
      eval f (fill (put a q.1 u) q.2 v) ≠ true := by
  constructor
  · rintro ⟨u, bad⟩
    have stuck : ¬ Completes f q.2 (put a q.1 u) := by
      rintro ⟨v, ag, yes⟩
      have eq : step a q u v = v := by
        funext i
        by_cases hit : i ∈ q.2
        · simp [step, put, hit]
        simpa [step, put, hit] using ag i hit
      exact (falsified_iff f _).mp (bad v) (by rwa [eq])
    obtain ⟨I, small, _, occurs, freeze⟩ := failed_subcube width stuck
    have low (i) (hi : i ∈ I) : i < N := by
      obtain ⟨c, hc, l, hl, rfl⟩ := occurs i hi
      exact idx c hc l hl
    obtain ⟨z, hz, same⟩ := cover I low small u
    refine ⟨z, hz, fun v yes => freeze (put a q.1 z) ?_ ⟨fill (put a q.1 z) q.2 v,
      fun i hi => by simp [fill, hi], yes⟩⟩
    intro i hi
    simp [put, same i hi]
  rintro ⟨u, _, no⟩
  refine ⟨u, fun v => (falsified_iff f _).mpr ?_⟩
  have eq : fill (put a q.1 u) q.2 (fun i => v i.val) = step a q u v := by
    funext i
    by_cases hit : i ∈ q.2 <;> simp [step, put, fill, hit]
  rw [← eq]
  exact no _

def TestFour (Y U : Finset Assignment) (f : CNF) (p q : Block) (a : Assignment) :=
  ∃ y ∈ Y, ∀ x : ↥p.2 → Bool, ∃ u ∈ U, ∀ v : ↥q.2 → Bool,
    eval f (fill (put (fill (put a p.1 y) p.2 x) q.1 u) q.2 v) ≠ true

theorem two_radii {N : ℕ} {f : CNF} {Y U : Finset Assignment} (width : Width f d)
    (idx : Indexed f N) (cap : (p.2 ∪ q.2).card ≤ k)
    (outer : UniversalOn Y N (outerRadius k q.2.card d))
    (inner : UniversalOn U N (radius q.2.card d)) :
    ¬ Four f p q a ↔ TestFour Y U f p q a := by
  rw [← four_semantics, outer_rows width idx cap outer]
  constructor
  · rintro ⟨y, mem, bad⟩
    refine ⟨y, mem, fun x => (inner_rows width idx inner).mp ?_⟩
    let g := fill (put a p.1 y) p.2 x
    have eq : put (put a p.1 y) p.2 g = g := by
      funext i
      by_cases inside : i ∈ p.2 <;> simp [put, g, fill, inside]
    have h := bad g
    rw [eq] at h
    exact h
  rintro ⟨y, mem, bad⟩
  refine ⟨y, mem, fun x => ?_⟩
  have eq : fill (put a p.1 y) p.2 (fun i => x i.val) = put (put a p.1 y) p.2 x := by
    funext i
    by_cases inside : i ∈ p.2 <;> simp [fill, put, inside]
  rw [← eq, inner_rows width idx inner]
  exact bad _

def exponent (d : ℕ) := (d - 1) * (d - 2) + 1

def coefficient (d : ℕ) := (1 + 2 * (2 * d + 3) ^ (d - 2)) * d

theorem outer_exponent {k b d : ℕ} (width : 2 ≤ d) (cap : b ≤ k) :
    outerRadius k b d ≤ coefficient d * (k + 1) ^ exponent d := by
  rw [exponent, Nat.add_comm ((d - 1) * (d - 2)) 1]
  exact outer_order width cap

end B0013
