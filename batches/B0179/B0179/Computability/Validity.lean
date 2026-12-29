module

public import B0179.Computability.Cut
public import B0179.Computability.BinaryIndex
public import B0177.Profile.Regular
public import B0179.Statements.Main

@[expose] public noncomputable section

namespace B0179

open B0177

namespace RankProfile

open B0177.RankProfile

open Primrec HaltingProbability

universe u

theorem primrec_int_ofNat : Primrec Int.ofNat := by
  apply Primrec.encode_iff.mp
  exact nat_mul.comp (const 2) Primrec.id

theorem primrec_int_negSucc : Primrec Int.negSucc := by
  apply Primrec.encode_iff.mp
  exact nat_add.comp (nat_mul.comp (const 2) Primrec.id) (const 1)

theorem primrec_int_sub : Primrec₂ (fun a b : ℕ => (a : ℤ) - b) := by
  have he (a b : ℕ) : (if b ≤ a then Int.ofNat (a - b) else Int.negSucc (b - a - 1)) =
      (a : ℤ) - b := by
    split <;> simp only [Int.ofNat_eq_natCast, Int.negSucc_eq] <;> omega
  exact (Primrec.ite (nat_le.comp snd fst)
    (primrec_int_ofNat.comp (nat_sub.comp fst snd))
    (primrec_int_negSucc.comp (nat_sub.comp (nat_sub.comp snd fst) (const 1)))).to₂.of_eq he

theorem primrec_coefficient (a b : ℤ) :
    Primrec fun p : ℕ × ℕ => (p.2 : ℤ) * a - p.1 * b := by
  refine (primrec_int_sub.comp
    (nat_add.comp (nat_mul.comp snd (const a.toNat)) (nat_mul.comp fst (const (-b).toNat)))
    (nat_add.comp (nat_mul.comp snd (const (-a).toNat)) (nat_mul.comp fst (const b.toNat)))
    ).of_eq fun p => ?_
  push_cast
  have ha : (a.toNat : ℤ) - (-a).toNat = a := by omega
  have hb : (b.toNat : ℤ) - (-b).toNat = b := by omega
  linear_combination (p.2 : ℤ) * ha - (p.1 : ℤ) * hb

variable {N : ℕ}

theorem primrec_writeForm_difference (a b : Form N) :
    Primrec fun p => writeForm (difference a b p) := by
  exact Primrec.list_ofFn (f := fun i : Fin (2 ^ N) => fun p =>
    difference a b p (Function.invFun binaryIndex i.val)) fun _ => primrec_coefficient _ _

theorem evaluate_difference (a b : Form N) (h : Profile N) (p : ℕ × ℕ) :
    evaluate (difference a b p) h = p.2 * evaluate a h - p.1 * evaluate b h := by
  simp only [evaluate, difference, Int.cast_sub, Int.cast_mul, Int.cast_natCast, sub_mul,
    Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]

theorem valid_difference_iff {D : Set (Profile N)} {a b : Form N} {α : ℝ}
    (h : ExactRatio D a b α) (hb : ∀ t ∈ D, 0 ≤ evaluate b t) (p : ℕ × ℕ) :
    Valid D (difference a b p) ↔ lowerCut α p := by
  constructor
  · intro hv
    by_contra hn
    have hg : α * p.2 < p.1 := lt_of_not_ge hn
    obtain ⟨ε, hε, hε'⟩ : ∃ ε : ℝ, 0 < ε ∧ (α + ε) * p.2 < p.1 := by
      refine ⟨(p.1 - α * p.2) / ((p.2 : ℝ) + 1), div_pos (sub_pos.mpr hg) (by positivity), ?_⟩
      field_simp
      linarith
    obtain ⟨t, ht, hbt, hat⟩ := h.2 ε hε
    have hp := hv t ht
    rw [evaluate_difference] at hp
    linarith [mul_le_mul_of_nonneg_left hat.le (Nat.cast_nonneg (α := ℝ) p.2),
      mul_lt_mul_of_pos_right hε' hbt]
  · intro hp t ht
    rw [evaluate_difference]
    exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_right hp (hb t ht)).trans
      (by
        rw [mul_comm α, mul_assoc]
        exact mul_le_mul_of_nonneg_left (h.1 t ht) (Nat.cast_nonneg _)))

theorem computable_lowerCut_of_validity {D : Set (Profile N)} {a b : Form N} {α : ℝ}
    (h : ExactRatio D a b α) (hb : ∀ t ∈ D, 0 ≤ evaluate b t)
    (hc : ComputablePred (fun l : List ℤ => Valid D (readForm N l))) :
    ComputablePred (lowerCut α) := by
  classical
  have hh : ComputablePred fun p => Valid D (readForm N (writeForm (difference a b p))) :=
    Computable.computablePred (hc.decide.comp (primrec_writeForm_difference a b).to_comp)
  exact hh.of_eq fun p => by rw [readForm_writeForm]; exact valid_difference_iff h hb p

theorem undecidable_of_optimalRatio
    (h : ∀ α : ℝ, 0 ≤ α → UpperSemicomputable α → HasOptimalRatio.{u} α) :
    Statements.RegularValidityUndecidable.{u} := by
  obtain ⟨N, a, b, hg, he⟩ := h limit (zero_le_one.trans one_le_limit) upperSemicomputable
  have hb := fun t ht => (hg t (regularProfiles_polymatroid.{u} ht)).2
  refine ⟨N, a, b, ?_⟩
  rw [regularRankProfiles.{u} N, and_self]
  refine ⟨fun hc => not_computable_lowerCut (computable_lowerCut_of_validity he hb hc), ?_⟩
  intro hc
  exact not_computable_lowerCut (hc.of_eq (valid_difference_iff he hb))

end RankProfile

end B0179
