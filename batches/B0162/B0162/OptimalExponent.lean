module

public import B0162.IntersectionMatrix
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace B0162

open Finset Matrix

variable (a l : ℕ)

noncomputable def countVector (x : KSubset l (2 * 2 ^ a - 1) → ZMod 2) :
    ZMod (2 * 2 ^ a) × (Fin l → ZMod (2 * 2 ^ a)) :=
  (∑ T, ((x T).val : ZMod (2 * 2 ^ a)), fun p =>
    ∑ T ∈ univ.filter (fun T : KSubset l (2 * 2 ^ a - 1) => p ∈ T.1),
      ((x T).val : ZMod (2 * 2 ^ a)))

def starSet (S : KSubset l (2 * 2 ^ a - 1)) : Finset (KSubset l (2 * 2 ^ a - 1)) :=
  univ.filter fun T => intersectionMatrix l (2 ^ a) S T = none

def starCoefficient (S T : KSubset l (2 * 2 ^ a - 1)) : ℕ :=
  (((2 ^ a - 1 : ℕ) : ZMod (2 * 2 ^ a)) - ((S.1 ∩ T.1).card : ZMod (2 * 2 ^ a))).val

def baseCoefficient (ω : ZMod (2 * 2 ^ a) × (Fin l → ZMod (2 * 2 ^ a)))
    (S : KSubset l (2 * 2 ^ a - 1)) : ℕ :=
  (∑ p ∈ S.1, ω.2 p - ((2 ^ a - 1 : ℕ) : ZMod (2 * 2 ^ a)) * ω.1).val

def decoder (ω : ZMod (2 * 2 ^ a) × (Fin l → ZMod (2 * 2 ^ a))) (S : KSubset l (2 * 2 ^ a - 1))
    (x : KSubset l (2 * 2 ^ a - 1) → ZMod 2) : ZMod 2 :=
  (((baseCoefficient a l ω S + ∑ T ∈ starSet a l S, starCoefficient a l S T * (x T).val).choose
    (2 ^ a) : ℕ) : ZMod 2)

theorem decoder_consistent (ω : ZMod (2 * 2 ^ a) × (Fin l → ZMod (2 * 2 ^ a))) :
    Consistent (intersectionMatrix l (2 ^ a)) (decoder a l ω) := by
  intro S x y hxy
  have h : ∑ T ∈ starSet a l S, starCoefficient a l S T * (x T).val =
      ∑ T ∈ starSet a l S, starCoefficient a l S T * (y T).val :=
    sum_congr rfl fun T hT => by rw [hxy T (mem_filter.1 hT).2]
  simp only [decoder, h]

theorem decoder_hasDegreeAtMost (ω : ZMod (2 * 2 ^ a) × (Fin l → ZMod (2 * 2 ^ a)))
    (S : KSubset l (2 * 2 ^ a - 1)) : HasDegreeAtMost (2 ^ a) (decoder a l ω S) :=
  hasDegreeAtMost_iff.2 (choose_linear_mem (starCoefficient a l S) (starSet a l S) _ _)

theorem decoder_countVector (x : KSubset l (2 * 2 ^ a - 1) → ZMod 2)
    (S : KSubset l (2 * 2 ^ a - 1)) : decoder a l (countVector a l x) S x = x S := by
  have : NeZero (2 * 2 ^ a) := ⟨by positivity⟩
  have hpos : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  set X : KSubset l (2 * 2 ^ a - 1) → ZMod (2 * 2 ^ a) := fun T => ((x T).val : ZMod (2 * 2 ^ a))
    with hX
  set D : ZMod (2 * 2 ^ a) := ((2 ^ a - 1 : ℕ) : ZMod (2 * 2 ^ a)) with hD
  set g : KSubset l (2 * 2 ^ a - 1) → ZMod (2 * 2 ^ a) :=
    fun T => ((S.1 ∩ T.1).card : ZMod (2 * 2 ^ a)) - D with hg
  have hinter : ∑ p ∈ S.1, (countVector a l x).2 p =
      ∑ T, ((S.1 ∩ T.1).card : ZMod (2 * 2 ^ a)) * X T := by
    simp only [countVector, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun T _ => ?_
    rw [sum_ite_mem, sum_const, nsmul_eq_mul]
  have hbase : ((baseCoefficient a l (countVector a l x) S : ℕ) : ZMod (2 * 2 ^ a)) =
      ∑ T, g T * X T := by
    rw [baseCoefficient, ZMod.natCast_zmod_val, hinter]
    simp only [countVector, hg, sub_mul, sum_sub_distrib, mul_sum]
    rfl
  have hstar : ∀ T, ((starCoefficient a l S T : ℕ) : ZMod (2 * 2 ^ a)) = -g T := by
    intro T
    rw [starCoefficient, ZMod.natCast_zmod_val, hg]
    ring
  have hS : S ∉ starSet a l S := by
    intro h
    have h' := (mem_filter.1 h).2
    simp [intersectionMatrix] at h'
  have hgS : g S = ((2 ^ a : ℕ) : ZMod (2 * 2 ^ a)) := by
    have e : ((2 * 2 ^ a - 1 : ℕ) : ZMod (2 * 2 ^ a)) = D + ((2 ^ a : ℕ) : ZMod (2 * 2 ^ a)) := by
      rw [hD, ← Nat.cast_add]
      congr 1
      omega
    rw [hg]
    simp only [inter_self, S.2, e]
    ring
  have hrest : ∀ T ∈ univ.filter (fun T => ¬ T ∈ starSet a l S), T ≠ S → g T * X T = 0 := by
    intro T hT hTS
    have hT' : intersectionMatrix l (2 ^ a) S T ≠ none := by
      simpa [starSet] using (mem_filter.1 hT).2
    have hc : (S.1 ∩ T.1).card = 2 ^ a - 1 := by
      by_contra hc
      exact hT' (by simp [intersectionMatrix, Ne.symm hTS, hc])
    rw [hg]
    simp only [hc, hD, sub_self, zero_mul]
  have hm : (((baseCoefficient a l (countVector a l x) S + ∑ T ∈ starSet a l S,
      starCoefficient a l S T * (x T).val : ℕ) : ℕ) : ZMod (2 * 2 ^ a)) =
      ((2 ^ a * (x S).val : ℕ) : ZMod (2 * 2 ^ a)) := by
    push_cast
    rw [hbase]
    simp only [hstar, neg_mul, sum_neg_distrib]
    rw [← sum_filter_add_sum_filter_not univ (fun T => T ∈ starSet a l S)]
    have e1 : univ.filter (fun T => T ∈ starSet a l S) = starSet a l S := by
      ext T
      simp
    rw [e1, sum_eq_single_of_mem S (by simpa using hS) hrest, hgS]
    simp only [hX]
    push_cast
    abel
  have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).1 hm
  have hlt : 2 ^ a * (x S).val < 2 * 2 ^ a := by
    have := zmod_two_val_le_one (x S)
    nlinarith
  rw [Nat.mod_eq_of_lt hlt] at hmod
  unfold decoder
  rw [cast_choose_of_mod a _ _ (zmod_two_val_le_one (x S)) hmod, ZMod.natCast_zmod_val]

theorem card_pair_zmod : Fintype.card (ZMod (2 * 2 ^ a) × (Fin l → ZMod (2 * 2 ^ a))) =
    2 ^ ((a + 1) * (l + 1)) := by
  have : NeZero (2 * 2 ^ a) := ⟨by positivity⟩
  rw [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_succ', ← pow_succ',
    ← pow_mul]

theorem exists_large_solutions : ∃ ω : ZMod (2 * 2 ^ a) × (Fin l → ZMod (2 * 2 ^ a)),
    (2 : ℝ) ^ ((l.choose (2 * 2 ^ a - 1) : ℝ) - (l + 1) * (a + 1)) ≤
      ((solutions (1 : Matrix (KSubset l (2 * 2 ^ a - 1)) _ (ZMod 2)) (decoder a l ω)).card :
        ℝ) := by
  have : NeZero (2 * 2 ^ a) := ⟨by positivity⟩
  obtain ⟨ω, hω⟩ := Fintype.exists_le_card_fiber_of_nsmul_le_card (countVector a l)
    (b := (2 : ℝ) ^ ((l.choose (2 * 2 ^ a - 1) : ℝ) - (l + 1) * (a + 1))) (by
      rw [card_pair_zmod, nsmul_eq_mul, Fintype.card_fun, ZMod.card, card_kSubset, Nat.cast_pow,
        Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_natCast,
        ← Real.rpow_add two_pos]
      apply le_of_eq
      congr 1
      push_cast
      ring)
  refine ⟨ω, hω.trans ?_⟩
  have hsub : (univ.filter fun x => countVector a l x = ω) ⊆
      solutions (1 : Matrix (KSubset l (2 * 2 ^ a - 1)) _ (ZMod 2)) (decoder a l ω) := by
    intro x hx
    have hx' : countVector a l x = ω := (mem_filter.1 hx).2
    simp only [solutions, mem_filter, mem_univ, true_and, one_mulVec]
    funext S
    rw [← hx']
    exact (decoder_countVector a l x S).symm
  exact_mod_cast card_le_card hsub

theorem pow_div_le_minRank (hl : 4 * 2 ^ a ≤ l) :
    ((l : ℝ) / (4 * ((2 ^ a : ℕ) : ℝ))) ^ (2 ^ a) ≤
      (minRank (intersectionMatrix l (2 ^ a)) : ℝ) := by
  have hpos : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  obtain ⟨M, hM, hr⟩ := exists_rank_eq_minRank (intersectionMatrix l (2 ^ a))
  have h0 := card_le_rank_mul_choose a l hM
  rw [hr] at h0
  set d := 2 ^ a with hd
  set r := minRank (intersectionMatrix l d) with hrdef
  have hcm := Nat.choose_mul (n := l) (k := 2 * d - 1) (s := d - 1) (by omega)
  rw [show 2 * d - 1 - (d - 1) = d by omega] at hcm
  have hc0 : 0 < l.choose (d - 1) := Nat.choose_pos (by omega)
  have h1 : (l - (d - 1)).choose d ≤ r * (2 * d - 1).choose (d - 1) := by
    have h5 : l.choose (d - 1) * (l - (d - 1)).choose d ≤
        l.choose (d - 1) * (r * (2 * d - 1).choose (d - 1)) := by
      rw [← hcm]
      calc l.choose (2 * d - 1) * (2 * d - 1).choose (d - 1) ≤
          (r * l.choose (d - 1)) * (2 * d - 1).choose (d - 1) := Nat.mul_le_mul_right _ h0
        _ = l.choose (d - 1) * (r * (2 * d - 1).choose (d - 1)) := by ring
    exact Nat.le_of_mul_le_mul_left h5 hc0
  have h2 := Nat.pow_le_choose (α := ℝ) d (l - (d - 1))
  rw [show l - (d - 1) + 1 - d = l - 2 * d + 2 by omega] at h2
  have h4 : d.factorial * (2 * d - 1).choose (d - 1) ≤ (2 * d) ^ d := by
    have e : (2 * d - 1).choose (d - 1) = (2 * d - 1).choose d := by
      rw [← Nat.choose_symm (by omega : d - 1 ≤ 2 * d - 1), show 2 * d - 1 - (d - 1) = d by omega]
    rw [e, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact (Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left (by omega) _)
  have hr0 : (0 : ℝ) < (2 * d - 1).choose (d - 1) := by exact_mod_cast Nat.choose_pos (by omega)
  have hf0 : (0 : ℝ) < d.factorial := by exact_mod_cast Nat.factorial_pos d
  have hl' : (4 : ℝ) * d ≤ l := by exact_mod_cast hl
  have hlr : (l : ℝ) / 2 ≤ ((l - 2 * d + 2 : ℕ) : ℝ) := by
    push_cast [Nat.cast_sub (show 2 * d ≤ l by omega)]
    linarith
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hpos
  calc ((l : ℝ) / (4 * (d : ℝ))) ^ d = ((l : ℝ) / 2) ^ d / ((2 * d : ℕ) : ℝ) ^ d := by
        rw [← div_pow, div_div]
        push_cast
        ring_nf
    _ ≤ ((l - 2 * d + 2 : ℕ) : ℝ) ^ d / ((2 * d : ℕ) : ℝ) ^ d := by gcongr
    _ ≤ ((l - 2 * d + 2 : ℕ) : ℝ) ^ d / ((d.factorial : ℝ) * (2 * d - 1).choose (d - 1)) := by
        gcongr
        exact_mod_cast h4
    _ = (((l - 2 * d + 2 : ℕ) : ℝ) ^ d / d.factorial) / (2 * d - 1).choose (d - 1) := by
        rw [div_div]
    _ ≤ ((l - (d - 1)).choose d : ℝ) / (2 * d - 1).choose (d - 1) := by gcongr
    _ ≤ r := by
        rw [div_le_iff₀ hr0]
        exact_mod_cast h1

theorem optimal_exponent : ∀ a l : ℕ,
    let d := 2 ^ a
    let A := intersectionMatrix l d
    let n := l.choose (2 * d - 1)
    Fintype.card (KSubset l (2 * d - 1)) = n ∧ IsCompletion A 1 ∧
    n ≤ minRank A * l.choose (d - 1) ∧ minRank A ≤ l.choose d ∧
    ∃ f, Consistent A f ∧ (∀ S, HasDegreeAtMost d (f S)) ∧
      (2 : ℝ) ^ ((n : ℝ) - (l + 1) * (a + 1)) ≤
        ((solutions (1 : Matrix (KSubset l (2 * d - 1)) _ (ZMod 2)) f).card : ℝ) ∧
      (4 * d ≤ l → ((l : ℝ) / (4 * d)) ^ d ≤ (minRank A : ℝ) ∧
        (2 : ℝ) ^ ((n : ℝ) - 8 * d * (1 + a) * (minRank A : ℝ) ^ ((1 : ℝ) / d)) ≤
          ((solutions (1 : Matrix (KSubset l (2 * d - 1)) _ (ZMod 2)) f).card : ℝ)) := by
  intro a l d A n
  have hdpos : 0 < d := Nat.two_pow_pos a
  obtain ⟨ω, hsol⟩ := exists_large_solutions a l
  refine ⟨card_kSubset l (2 * d - 1), ?_, ?_, minRank_le_choose a l, decoder a l ω,
    decoder_consistent a l ω, decoder_hasDegreeAtMost a l ω, hsol, fun hl => ?_⟩
  · intro S T x h
    rw [Matrix.one_apply]
    by_cases hST : S = T
    · subst hST
      have h' : A S S = some 1 := by simp [A, intersectionMatrix]
      obtain rfl := Option.some.inj (h'.symm.trans h)
      simp
    · rw [ite_eq_right hST]
      by_cases hc : (S.1 ∩ T.1).card = d - 1
      · have h' : A S T = some 0 := by simp [A, intersectionMatrix, hST, hc]
        exact Option.some.inj (h'.symm.trans h)
      · have h' : A S T = none := by simp [A, intersectionMatrix, hST, hc]
        exact absurd (h'.symm.trans h) (by simp)
  · obtain ⟨M, hM, hr⟩ := exists_rank_eq_minRank A
    rw [← hr]
    exact card_le_rank_mul_choose a l hM
  · have hlb := pow_div_le_minRank a l hl
    refine ⟨hlb, ?_⟩
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hdpos
    have hroot : (l : ℝ) / (4 * d) ≤ (minRank A : ℝ) ^ ((1 : ℝ) / d) := by
      have h1 := Real.rpow_le_rpow (by positivity) hlb (by positivity : (0 : ℝ) ≤ 1 / d)
      have h2 : (((l : ℝ) / (4 * d)) ^ d) ^ ((1 : ℝ) / d) = (l : ℝ) / (4 * d) := by
        rw [one_div]
        exact Real.pow_rpow_inv_natCast (by positivity) (by omega)
      rw [h2] at h1
      exact h1
    have hl' : (4 : ℝ) * d ≤ l := by exact_mod_cast hl
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hdpos
    have hl1 : (l : ℝ) + 1 ≤ 2 * l := by linarith
    have hlr : (l : ℝ) ≤ 4 * d * (minRank A : ℝ) ^ ((1 : ℝ) / d) := by
      rw [div_le_iff₀ (by positivity)] at hroot
      linarith
    refine le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) hsol
    have e1 := mul_le_mul_of_nonneg_right hl1 (by positivity : (0 : ℝ) ≤ a + 1)
    have e2 := mul_le_mul_of_nonneg_right hlr (by positivity : (0 : ℝ) ≤ a + 1)
    nlinarith

end B0162
