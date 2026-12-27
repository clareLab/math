module

public import B0157.Statements.Main
public import B0061.RandomSubmatrix

@[expose] public section

namespace B0157

open Finset Matrix B0061.Statements B0061

section Bern

variable {α : Type*} [DecidableEq α]

theorem bern_inter_eq_empty {Ω H : Finset α} (hH : H ⊆ Ω) (p : ℝ) :
    bern p Ω (fun S => if S ∩ H = ∅ then 1 else 0) = (1 - p) ^ H.card := by
  have h := bern_inter hH p (fun U => if U = ∅ then (1 : ℝ) else 0)
  rw [h]
  unfold bern
  simp only [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq' H.powerset ∅, ite_eq_left (Finset.empty_mem_powerset H)]
  simp

end Bern

section Average

variable {n : ℕ}

theorem bernoulliAvg_add (a b : ℝ) (f g : Finset (Fin n) → Finset (Fin n) → ℝ) :
    bernoulliAvg a b (fun I J => f I J + g I J) = bernoulliAvg a b f + bernoulliAvg a b g := by
  unfold bernoulliAvg
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun J _ => by ring

theorem bernoulliAvg_const_mul (a b c : ℝ) (f : Finset (Fin n) → Finset (Fin n) → ℝ) :
    bernoulliAvg a b (fun I J => c * f I J) = c * bernoulliAvg a b f := by
  unfold bernoulliAvg
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun J _ => by ring

theorem bernoulliAvg_mul_const (a b c : ℝ) (f : Finset (Fin n) → Finset (Fin n) → ℝ) :
    bernoulliAvg a b (fun I J => f I J * c) = bernoulliAvg a b f * c := by
  simp only [mul_comm _ c]
  exact bernoulliAvg_const_mul a b c f

theorem bernoulliAvg_sum {ι : Type*} (s : Finset ι) (a b : ℝ)
    (f : ι → Finset (Fin n) → Finset (Fin n) → ℝ) :
    bernoulliAvg a b (fun I J => ∑ x ∈ s, f x I J) = ∑ x ∈ s, bernoulliAvg a b (f x) := by
  simp only [bernoulliAvg_eq_bern]
  have h : ∀ I : Finset (Fin n), bern b univ (fun J => ∑ x ∈ s, f x I J) =
      ∑ x ∈ s, bern b univ (fun J => f x I J) := fun I => bern_sum b univ s (fun x J => f x I J)
  rw [bern_congr fun I _ => h I]
  exact bern_sum a univ s _

theorem bernoulliAvg_mem_left (a b : ℝ) (x : Fin n) :
    bernoulliAvg a b (fun I _ => if x ∈ I then (1 : ℝ) else 0) = a := by
  rw [bernoulliAvg_eq_bern]
  simp only [bern_const]
  exact bern_mem (mem_univ x) a

theorem bernoulliAvg_mem_right (a b : ℝ) (x : Fin n) :
    bernoulliAvg a b (fun _ J => if x ∈ J then (1 : ℝ) else 0) = b := by
  rw [bernoulliAvg_eq_bern]
  simp only [bern_mem (mem_univ x)]
  exact bern_const a univ b

theorem bernoulliAvg_mem_mul (a b : ℝ) (x y : Fin n) :
    bernoulliAvg a b (fun I J => (if x ∈ I then (1 : ℝ) else 0) * if y ∈ J then 1 else 0) =
      a * b := by
  rw [bernoulliAvg_eq_bern]
  simp only [bern_const_mul, bern_mem (mem_univ y)]
  rw [bern_mul_const, bern_mem (mem_univ x)]

theorem bernoulliAvg_mem_mul_inter_eq_empty (a b : ℝ) (x : Fin n) (H : Finset (Fin n)) :
    bernoulliAvg a b (fun I J => (if x ∈ I then (1 : ℝ) else 0) *
        (1 - if J ∩ H = ∅ then 1 else 0)) = a * (1 - (1 - b) ^ H.card) := by
  rw [bernoulliAvg_eq_bern]
  have h : ∀ I : Finset (Fin n), bern b univ (fun J => (if x ∈ I then (1 : ℝ) else 0) *
      (1 - if J ∩ H = ∅ then 1 else 0)) = (if x ∈ I then 1 else 0) * (1 - (1 - b) ^ H.card) :=
    fun I => by rw [bern_const_mul, bern_sub, bern_const, bern_inter_eq_empty (subset_univ H)]
  rw [bern_congr fun I _ => h I, bern_mul_const, bern_mem (mem_univ x)]

theorem card_eq_sum_indicator (S : Finset (Fin n)) :
    (S.card : ℝ) = ∑ x, if x ∈ S then (1 : ℝ) else 0 := by
  rw [Finset.sum_boole, Finset.filter_mem_eq_inter, univ_inter]

end Average

end B0157
