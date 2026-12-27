module

public import B0141.LocalDensity
public import B0141.SelbergMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace B0141
open Finset
open scoped Classical
noncomputable section

def siftedSet (N : ℕ) (P : Finset ℕ) : Finset ℕ :=
  (range N).filter fun i => ∀ q ∈ P, ¬q ∣ value 1 N i * value 3 N i

def siftedMultiples (N p : ℕ) (P : Finset ℕ) : Finset ℕ :=
  (siftedSet N P).filter fun i => p ∣ value 1 N i * value 3 N i

theorem siftedMultiples_subset (N p : ℕ) (P : Finset ℕ) :
    siftedMultiples N p P ⊆ siftedSet N P := filter_subset _ _

theorem card_siftedMultiples_le {N p : ℕ} (hp : p.Prime) {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ 0 < localDensity q) (hpP : p ∉ P) {ξ : ℝ} (hξ : 1 < ξ) :
    ((siftedMultiples N p P).card : ℝ) ≤ N * localDensity p / selbergSum P localDensity ξ +
      4 * (ξ * (1 + Real.log ξ) ^ 4) ^ 2 := by
  set I := (range N).filter fun i => p ∣ value 1 N i * value 3 N i
  set D := fun i => P.filter fun q => q ∣ value 1 N i * value 3 N i
  have hP1 : ∀ q ∈ P, 1 ≤ q := fun q hq => (hP q hq).1.one_lt.le
  have hg : ∀ q ∈ P, 0 < localDensity q ∧ localDensity q < 1 :=
    fun q hq => ⟨(hP q hq).2, localDensity_lt_one (hP q hq).1⟩
  have b := selberg_upper_bound hP1 hg hξ I D (fun i _ => filter_subset _ _)
    (N * localDensity p)
  have e : I.filter (fun i => D i = ∅) = siftedMultiples N p P := by
    ext i
    simp only [I, D, siftedMultiples, siftedSet, mem_filter, mem_range, filter_eq_empty_iff]
    tauto
  rw [e] at b
  refine b.trans (add_le_add le_rfl ?_)
  refine selberg_error_le (fun q hq => (hP q hq).1) hξ.le (by norm_num)
    (fun U => ((I.filter fun i => U ⊆ D i).card : ℝ) - N * localDensity p *
      ∏ q ∈ U, localDensity q) fun U hU => ?_
  have pU : p ∉ U := fun h => hpP (hU h)
  have eU : I.filter (fun i => U ⊆ D i) = (range N).filter fun i =>
      ∀ q ∈ insert p U, q ∣ value 1 N i * value 3 N i := by
    ext i
    simp only [I, D, mem_filter, mem_range, forall_mem_insert, subset_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h1, h2, fun q hq => (h3 hq).2⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h1, h2⟩, fun q hq => ⟨hU hq, h3 q hq⟩⟩
  have c := card_common_divisors (N := N) (T := insert p U) fun q hq => by
    rcases mem_insert.mp hq with h | h
    · exact h ▸ hp
    · exact (hP q (hU h)).1
  rw [prod_insert pU, card_insert_of_notMem pU, pow_succ] at c
  rw [eU, mul_assoc]
  linarith

theorem siftedSet_insert {N n : ℕ} {P : Finset ℕ} :
    siftedSet N (insert n P) =
      (siftedSet N P).filter fun i => ¬n ∣ value 1 N i * value 3 N i := by
  ext i
  simp only [siftedSet, mem_filter, mem_range, forall_mem_insert]
  tauto

theorem card_siftedSet_sieveSet (N n : ℕ) :
    ((siftedSet N (sieveSet localDensity n)).card : ℝ) =
      N - ∑ p ∈ sieveSet localDensity n,
        ((siftedMultiples N p (sieveSet localDensity p)).card : ℝ) := by
  induction n with
  | zero => simp [siftedSet, sieveSet]
  | succ n ih =>
    rw [sieveSet_succ]
    split_ifs with h
    · rw [sum_insert (not_mem_sieveSet _ n), siftedSet_insert]
      have s := card_filter_add_card_filter_not
        (s := siftedSet N (sieveSet localDensity n))
        (fun i => n ∣ value 1 N i * value 3 N i)
      have s' : ((siftedMultiples N n (sieveSet localDensity n)).card : ℝ) +
          (((siftedSet N (sieveSet localDensity n)).filter
            fun i => ¬n ∣ value 1 N i * value 3 N i).card : ℝ) =
          (siftedSet N (sieveSet localDensity n)).card := by
        exact_mod_cast s
      linarith
    · exact ih

end
end B0141
