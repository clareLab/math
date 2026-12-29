module

public import B0185.Rigidity.Equality

@[expose] public section

noncomputable section

namespace B0185

open B0184

open Finset Real Classical

section Distance

variable {A B Ω : Type} [Fintype A] [Fintype B] [Fintype Ω]

def productDistance (Q : Table A B) : ℝ :=
  tv Q (prodWeight (law Q Prod.fst) (law Q Prod.snd))

omit [Fintype Ω] in
theorem productDistance_nonneg (Q : Table A B) : 0 ≤ productDistance Q := tv_nonneg _ _

theorem tv_triangle (P Q R : A → ℝ) : tv P R ≤ tv P Q + tv Q R := by
  unfold tv
  have h := sum_le_sum fun i (_ : i ∈ univ) => abs_sub_le (P i) (Q i) (R i)
  rw [sum_add_distrib] at h
  linarith

theorem tv_fst (Q R : Table A B) : tv (law Q Prod.fst) (law R Prod.fst) ≤ tv Q R := by
  unfold tv
  have h : ∑ x, |law Q Prod.fst x - law R Prod.fst x| ≤ ∑ z : A × B, |Q z - R z| := by
    rw [Fintype.sum_prod_type]
    refine sum_le_sum fun x _ => ?_
    rw [law_fst_prod, law_fst_prod, ← sum_sub_distrib]
    exact abs_sum_le_sum_abs _ _
  linarith

theorem tv_snd (Q R : Table A B) : tv (law Q Prod.snd) (law R Prod.snd) ≤ tv Q R := by
  unfold tv
  have h : ∑ y, |law Q Prod.snd y - law R Prod.snd y| ≤ ∑ z : A × B, |Q z - R z| := by
    rw [Fintype.sum_prod_type, sum_comm]
    refine sum_le_sum fun y _ => ?_
    rw [law_snd_prod, law_snd_prod, ← sum_sub_distrib]
    exact abs_sum_le_sum_abs _ _
  linarith

theorem tv_prodWeight {p p' : A → ℝ} {q q' : B → ℝ} (hp' : IsLaw p') (hq : IsLaw q) :
    tv (prodWeight p q) (prodWeight p' q') ≤ tv p p' + tv q q' := by
  unfold tv prodWeight
  have h : ∑ z : A × B, |p z.1 * q z.2 - p' z.1 * q' z.2| ≤
      ∑ x, |p x - p' x| + ∑ y, |q y - q' y| := by
    have e : ∀ z : A × B, |p z.1 * q z.2 - p' z.1 * q' z.2| ≤
        |p z.1 - p' z.1| * q z.2 + p' z.1 * |q z.2 - q' z.2| := by
      intro z
      have e1 : p z.1 * q z.2 - p' z.1 * q' z.2 =
          (p z.1 - p' z.1) * q z.2 + p' z.1 * (q z.2 - q' z.2) := by ring
      rw [e1]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (hq.1 _), abs_of_nonneg (hp'.1 _)]
    refine (sum_le_sum fun z _ => e z).trans (le_of_eq ?_)
    rw [sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [← mul_sum, ← sum_mul, hq.2, hp'.2, mul_one, one_mul]
  linarith

theorem tv_le_errorProbability {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (U V : Ω → A) :
    tv (law μ U) (law μ V) ≤ errorProbability μ U V := by
  unfold tv errorProbability prob
  have e : ∀ x, law μ U x - law μ V x =
      ∑ ω, μ ω * ((if U ω = x then 1 else 0) - (if V ω = x then 1 else 0)) := by
    intro x
    rw [law_eq_sum_indicator, law_eq_sum_indicator, ← sum_sub_distrib]
    exact sum_congr rfl fun ω _ => by ring
  have h1 : ∀ x, |law μ U x - law μ V x| ≤
      ∑ ω, μ ω * |(if U ω = x then (1 : ℝ) else 0) - (if V ω = x then 1 else 0)| := by
    intro x
    rw [e x]
    refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun ω _ => ?_))
    rw [abs_mul, abs_of_nonneg (hμ ω)]
  have h2 : ∀ ω, ∑ x, |(if U ω = x then (1 : ℝ) else 0) - (if V ω = x then 1 else 0)| =
      if U ω ≠ V ω then 2 else 0 := by
    intro ω
    by_cases h : U ω = V ω
    · simp [h]
    · have e1 : ∀ x, |(if U ω = x then (1 : ℝ) else 0) - (if V ω = x then 1 else 0)| =
          (if U ω = x then 1 else 0) + (if V ω = x then 1 else 0) := by
        intro x
        by_cases h1 : U ω = x <;> by_cases h2 : V ω = x
        · exact absurd (h1.trans h2.symm) h
        all_goals simp [h1, h2]
      rw [sum_congr rfl fun x _ => e1 x, sum_add_distrib, sum_ite_eq, sum_ite_eq]
      simp only [mem_univ, ↓reduceIte, ne_eq, h, not_false_eq_true]
      norm_num
  have h3 := sum_le_sum fun x (_ : x ∈ univ) => h1 x
  rw [sum_comm] at h3
  simp only [← mul_sum, h2] at h3
  rw [sum_filter]
  have h4 : ∑ ω, μ ω * (if U ω ≠ V ω then (2 : ℝ) else 0) =
      2 * ∑ ω, (if U ω ≠ V ω then μ ω else 0) := by
    rw [mul_sum]
    exact sum_congr rfl fun ω _ => by split_ifs <;> ring
  calc (∑ i, |law μ U i - law μ V i|) / 2 ≤ ∑ ω, (if U ω ≠ V ω then μ ω else 0) := by
        linarith
    _ = _ := sum_congr rfl fun ω _ => by split_ifs <;> rfl

theorem mutualInfo_le_modulus {Q : Table A B} (hQ : IsLaw Q) {d : ℕ}
    (hd : Fintype.card (A × B) ≤ d) :
    M Q ≤ entropyModulus d (tv Q (prodWeight (law Q Prod.fst) (law Q Prod.snd))) := by
  have hX := isLaw_law hQ Prod.fst
  have hY := isLaw_law hQ Prod.snd
  have hprod := isLaw_prodWeight hX hY
  have ht := entropy_transport hQ hprod hd le_rfl
  have e1 : entropy (prodWeight (law Q Prod.fst) (law Q Prod.snd)) id =
      entropy (law Q Prod.fst) id + entropy (law Q Prod.snd) id :=
    entropy_prodWeight_pair hX hY id id
  have e2 : entropy (law Q Prod.fst) id = entropy Q Prod.fst :=
    entropy_eq_of_law_eq hX.1 hQ.1 _ _ fun x => law_id _ x
  have e3 : entropy (law Q Prod.snd) id = entropy Q Prod.snd :=
    entropy_eq_of_law_eq hY.1 hQ.1 _ _ fun x => law_id _ x
  have e4 : entropy Q (fun z => (z.1, z.2)) = entropy Q id := rfl
  unfold M mutualInfo
  rw [e4]
  linarith

theorem tv_le_sqrt (Q R : A → ℝ) {d : ℕ} (hd : Fintype.card A ≤ d) :
    tv Q R ≤ √((d : ℝ) * ∑ i, (Q i - R i) ^ 2) / 2 := by
  unfold tv
  have h := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i => |Q i - R i|)
  simp only [sq_abs, card_univ] at h
  have h2 : (∑ i, |Q i - R i|) ^ 2 ≤ (d : ℝ) * ∑ i, (Q i - R i) ^ 2 :=
    h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hd)
      (sum_nonneg fun _ _ => sq_nonneg _))
  have h3 := Real.abs_le_sqrt h2
  rw [abs_of_nonneg (sum_nonneg fun _ _ => abs_nonneg _)] at h3
  linarith

theorem condMutualInfo_eq_sum_M {μ : Ω → ℝ} (hμ : IsLaw μ) (Z : Ω → A × B) {U : Type}
    (F : Ω → U) :
    condMutualInfo μ (fun ω => (Z ω).1) (fun ω => (Z ω).2) F =
      ∑ ω, μ ω * M (posterior μ Z F ω) := by
  rw [← info_expected hμ F]
  refine sum_congr rfl fun ω _ => ?_
  rcases (hμ.1 ω).eq_or_lt with h0 | h0
  · rw [← h0, zero_mul, zero_mul]
  have hg := isLaw_given hμ (law_pos hμ.1 F h0)
  have hQ : IsLaw (posterior μ Z F ω) := isLaw_law hg _
  congr 1
  simp only [M, mutualInfo]
  rw [entropy_eq_of_law_eq hQ.1 hg.1 Prod.fst (fun ω => (Z ω).1) fun x =>
      (law_comp_fintype _ Z Prod.fst x).symm,
    entropy_eq_of_law_eq hQ.1 hg.1 Prod.snd (fun ω => (Z ω).2) fun y =>
      (law_comp_fintype _ Z Prod.snd y).symm,
    entropy_eq_of_law_eq hQ.1 hg.1 (fun i => (i.1, i.2)) (fun ω => ((Z ω).1, (Z ω).2)) fun p =>
      (law_comp_fintype _ Z (fun i => (i.1, i.2)) p).symm]

end Distance

end B0185
