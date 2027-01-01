module

public import B0184.Alphabet.Cells
public import B0184.Lists.Flagged

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

namespace Alphabet

variable {k : ℕ} {a ε : ℝ}

abbrev Letter (k : ℕ) := Fin k ⊕ Bool


def fill (x : Fin k → ℝ) (b : Bool) : Letter k → ℝ :=
  Sum.elim x (fun t => if t = b then 1 - ∑ i, x i else 0)

def increasing (a : ℝ) (i : Fin k) := 256 ^ i.val / a

def decreasing (i : Fin k) : ℝ := 1 / ((k : ℝ) * 256 ^ i.val)

def uniform (k : ℕ) : Letter k → ℝ := Sum.elim (fun _ => 1 / (k : ℝ)) (fun _ => 0)

theorem isLaw_fill {x : Fin k → ℝ} (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, x i ≤ 1) (b : Bool) :
    IsLaw (fill x b) := by
  constructor
  · rintro (i | t)
    · exact hx i
    · simp only [fill, Sum.elim_inr]
      split <;> linarith
  · simp [fill, Fintype.sum_sum_type]

theorem isLaw_increasing (ha : 256 ^ k ≤ a) (b : Bool) :
    IsLaw (fill (increasing a (k := k)) b) := by
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha
  apply isLaw_fill (fun i => by unfold increasing; positivity)
  unfold increasing
  rw [← sum_div, div_le_one ha0, Fin.sum_univ_eq_sum_range (fun n => (256 : ℝ) ^ n),
    geom_sum_eq (by norm_num : (256 : ℝ) ≠ 1)]
  linarith

theorem isLaw_decreasing (hk : 2 ≤ k) (b : Bool) :
    IsLaw (fill (decreasing (k := k)) b) := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  apply isLaw_fill (fun _ => by unfold decreasing; positivity)
  have e : ∀ i : Fin k, decreasing i = (1 / 256 : ℝ) ^ i.val / k := by
    intro i
    rw [decreasing, div_pow, one_pow, div_div, mul_comm]
  simp only [e]
  rw [← sum_div, div_le_one hk0,
    Fin.sum_univ_eq_sum_range (fun n => (1 / 256 : ℝ) ^ n)]
  linarith [geom_sum_le_inv (by norm_num : (0 : ℝ) ≤ 1 / 256) (by norm_num) k]

theorem isLaw_uniform (hk : 0 < k) : IsLaw (uniform k) := by
  constructor
  · rintro (i | b)
    · change 0 ≤ 1 / (k : ℝ)
      positivity
    · exact le_rfl
  · simp [uniform, Fintype.sum_sum_type, hk.ne']

def diagonal (ε : ℝ) (z : Letter k × Letter k) :=
  if z.1 = z.2 then ε * uniform k z.1 else 0

def product (d : ℝ) (f g : Letter k → ℝ) (z : Letter k × Letter k) := d * (f z.1 * g z.2)

theorem diagonal_laws (ε : ℝ) (k : ℕ) :
    law (diagonal ε) Prod.fst = (fun i => ε * uniform k i) ∧
    law (diagonal ε) Prod.snd = (fun i => ε * uniform k i) := by
  constructor <;> funext i <;>
    simp [law_def, sum_filter, Fintype.sum_prod_type, diagonal]

theorem product_laws (d : ℝ) {f g : Letter k → ℝ} (hf : IsLaw f) (hg : IsLaw g) :
    law (product d f g) Prod.fst = (fun i => d * f i) ∧
    law (product d f g) Prod.snd = (fun i => d * g i) := by
  constructor
  · funext i
    change law (fun z => d * prodWeight f g z) (fun z => id z.1) i = _
    rw [law_smul_weight, law_prodWeight_fst hg id]
    simp [law_def, sum_filter]
  · funext i
    change law (fun z => d * prodWeight f g z) (fun z => id z.2) i = _
    rw [law_smul_weight, law_prodWeight_snd hf id]
    simp [law_def, sum_filter]

end Alphabet

end B0184
