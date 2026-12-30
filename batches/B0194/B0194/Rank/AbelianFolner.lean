module

public import B0194.Lemmas
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public noncomputable section

namespace B0194

open Filter Topology
open scoped Classical

variable {G : Type*}

theorem exists_small_growth (f : ℕ → ℕ) (d : ℕ) (hf : ∀ n, 0 < n → 0 < f n)
    (hu : ∀ n, f n ≤ n ^ d) {r : ℝ} (hr : 1 < r) :
    ∃ n : ℕ, 0 < n ∧ (f (n + 1) : ℝ) ≤ r * f n := by
  by_contra! h
  have hp : 0 < r := by linarith
  have hl (n : ℕ) : 0 < n → r ^ n ≤ r * f n := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro _
      by_cases hn : n = 0
      · subst n
        rw [zero_add, pow_one]
        exact le_mul_of_one_le_right hp.le
          (by exact_mod_cast (show 1 ≤ f 1 from hf 1 zero_lt_one))
      have hn' := Nat.pos_of_ne_zero hn
      rw [pow_succ', mul_le_mul_iff_right₀ hp]
      exact (ih hn').trans (h n hn').le
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt d hr).const_mul r
  rw [mul_zero] at ht
  obtain ⟨n, hn, hh⟩ := ((eventually_gt_atTop 0).and
    (ht.eventually (gt_mem_nhds zero_lt_one))).exists
  rw [← mul_div_assoc, div_lt_iff₀ (pow_pos hp n), one_mul] at hh
  exact hh.not_ge ((hl n hn).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hu n) hp.le))

variable [CommGroup G]

def powersBox (S : Finset G) (n : ℕ) : Finset G :=
  Finset.univ.image fun f : S → Fin n => ∏ i : S, (i : G) ^ (f i).val

theorem mem_powersBox_succ (S : Finset G) (n : ℕ) {y : G} (hy : y ∈ powersBox S n)
    (a : S → ℕ) (ha : ∀ i, a i ≤ 1) :
    (∏ i : S, (i : G) ^ a i) * y ∈ powersBox S (n + 1) := by
  obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hy
  let g : S → Fin (n + 1) := fun i => ⟨a i + (f i).val, by
    have := (f i).isLt
    have := ha i
    omega⟩
  refine Finset.mem_image.mpr ⟨g, Finset.mem_univ _, ?_⟩
  simp only [g, pow_add, Finset.prod_mul_distrib]

theorem abelian_folner (S : Finset G) {δ : ℝ} (hδ : 0 < δ) :
    ∃ P U : Finset G, P.Nonempty ∧ P ⊆ U ∧ (U.card : ℝ) ≤ (1 + δ) * P.card ∧
      ∀ a ∈ S, ∀ b ∈ P, a * b ∈ U := by
  have hn (n : ℕ) (h : 0 < n) : (powersBox S n).Nonempty := by
    have : Nonempty (S → Fin n) := ⟨fun _ => ⟨0, h⟩⟩
    exact Finset.univ_nonempty.image _
  have hc (n : ℕ) : (powersBox S n).card ≤ n ^ S.card := by
    unfold powersBox
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  obtain ⟨n, hp, he⟩ := exists_small_growth (fun n => (powersBox S n).card) S.card
    (fun n h => (hn n h).card_pos) hc (show 1 < 1 + δ by linarith)
  refine ⟨_, _, hn n hp, ?_, he, ?_⟩
  · intro y hy
    simpa using mem_powersBox_succ S n hy (fun _ => 0) (fun _ => zero_le_one)
  · intro a ha b hb
    let j : S := ⟨a, ha⟩
    have h := mem_powersBox_succ S n hb (fun i => if i = j then 1 else 0)
      (fun i => by split <;> simp)
    have hu (i : S) : (i : G) ^ (if i = j then 1 else 0 : ℕ) =
        if i = j then (i : G) else 1 := by split <;> simp
    simp only [hu] at h
    simpa [j] using h

end B0194
