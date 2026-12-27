module

public import B0155.Chain.Spectral
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

namespace B0155

open Matrix Finset

noncomputable section

theorem totalVariation_triangle {S : Type} [Fintype S] (μ ρ ν : S → ℝ) :
    totalVariation μ ν ≤ totalVariation μ ρ + totalVariation ρ ν := by
  unfold totalVariation
  rw [← add_div, ← Finset.sum_add_distrib]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun s _ => ?_) (by norm_num)
  calc |μ s - ν s| = |(μ s - ρ s) + (ρ s - ν s)| := by ring_nf
    _ ≤ |μ s - ρ s| + |ρ s - ν s| := abs_add_le _ _

theorem totalVariation_comm {S : Type} [Fintype S] (μ ν : S → ℝ) :
    totalVariation μ ν = totalVariation ν μ := by
  unfold totalVariation
  simp only [abs_sub_comm]

theorem sum_prod_apply_fun {k : ℕ} {β : Type} [Fintype β] [DecidableEq β] (f : Fin k → β → ℝ) :
    ∑ y : Fin k → β, ∏ ν, f ν (y ν) = ∏ ν, ∑ b, f ν b := by
  rw [Finset.prod_univ_sum (fun _ => (Finset.univ : Finset β)) f, Fintype.piFinset_univ]

def hellingerAffinity {S : Type} [Fintype S] (μ ν : S → ℝ) : ℝ :=
  ∑ s, Real.sqrt (μ s * ν s)

theorem one_sub_hellingerAffinity_le {S : Type} [Fintype S] {μ ν : S → ℝ}
    (hμ : ∀ s, 0 ≤ μ s) (hν : ∀ s, 0 ≤ ν s) (h1 : ∑ s, μ s = 1) (h2 : ∑ s, ν s = 1) :
    1 - hellingerAffinity μ ν ≤ totalVariation μ ν := by
  have hmin : ∀ s, |μ s - ν s| = μ s + ν s - 2 * min (μ s) (ν s) := by
    intro s
    rcases le_total (μ s) (ν s) with h | h
    · rw [min_eq_left h, abs_of_nonpos (by linarith)]
      ring
    · rw [min_eq_right h, abs_of_nonneg (by linarith)]
      ring
  have hle : ∀ s, min (μ s) (ν s) ≤ Real.sqrt (μ s * ν s) := by
    intro s
    refine Real.le_sqrt_of_sq_le ?_
    rcases le_total (μ s) (ν s) with h | h
    · rw [min_eq_left h]
      nlinarith [hμ s]
    · rw [min_eq_right h]
      nlinarith [hν s]
  unfold totalVariation hellingerAffinity
  simp only [hmin, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, h1, h2]
  have := Finset.sum_le_sum fun s (_ : s ∈ univ) => hle s
  linarith

theorem totalVariation_le_sqrt_hellingerAffinity {S : Type} [Fintype S] {μ ν : S → ℝ}
    (hμ : ∀ s, 0 ≤ μ s) (hν : ∀ s, 0 ≤ ν s) (h1 : ∑ s, μ s = 1) (h2 : ∑ s, ν s = 1) :
    totalVariation μ ν ≤ Real.sqrt (1 - hellingerAffinity μ ν ^ 2) := by
  set A := hellingerAffinity μ ν
  have hsq : ∀ s, μ s - ν s = (Real.sqrt (μ s) - Real.sqrt (ν s)) *
      (Real.sqrt (μ s) + Real.sqrt (ν s)) := by
    intro s
    rw [show (Real.sqrt (μ s) - Real.sqrt (ν s)) * (Real.sqrt (μ s) + Real.sqrt (ν s)) =
      Real.sqrt (μ s) ^ 2 - Real.sqrt (ν s) ^ 2 by ring, Real.sq_sqrt (hμ s), Real.sq_sqrt (hν s)]
  have hprod : ∀ s, Real.sqrt (μ s * ν s) = Real.sqrt (μ s) * Real.sqrt (ν s) :=
    fun s => Real.sqrt_mul (hμ s) _
  have hA1 : ∑ s, (Real.sqrt (μ s) - Real.sqrt (ν s)) ^ 2 = 2 - 2 * A := by
    have : ∀ s, (Real.sqrt (μ s) - Real.sqrt (ν s)) ^ 2 =
        μ s + ν s - 2 * Real.sqrt (μ s * ν s) := by
      intro s
      rw [sub_sq, Real.sq_sqrt (hμ s), Real.sq_sqrt (hν s), hprod]
      ring
    simp only [this, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, h1, h2, A,
      hellingerAffinity]
    ring
  have hA2 : ∑ s, (Real.sqrt (μ s) + Real.sqrt (ν s)) ^ 2 = 2 + 2 * A := by
    have : ∀ s, (Real.sqrt (μ s) + Real.sqrt (ν s)) ^ 2 =
        μ s + ν s + 2 * Real.sqrt (μ s * ν s) := by
      intro s
      rw [add_sq, Real.sq_sqrt (hμ s), Real.sq_sqrt (hν s), hprod]
      ring
    simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, h1, h2, A, hellingerAffinity]
    ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq univ (fun s => |Real.sqrt (μ s) - Real.sqrt (ν s)|)
    (fun s => Real.sqrt (μ s) + Real.sqrt (ν s))
  simp only [sq_abs] at hcs
  rw [hA1, hA2] at hcs
  have hsum : ∑ s, |μ s - ν s| = ∑ s, |Real.sqrt (μ s) - Real.sqrt (ν s)| *
      (Real.sqrt (μ s) + Real.sqrt (ν s)) := by
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hsq, abs_mul, abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  unfold totalVariation
  rw [hsum]
  refine Real.le_sqrt_of_sq_le ?_
  have h0 : 0 ≤ ∑ s, |Real.sqrt (μ s) - Real.sqrt (ν s)| * (Real.sqrt (μ s) + Real.sqrt (ν s)) :=
    Finset.sum_nonneg fun s _ => mul_nonneg (abs_nonneg _)
      (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  nlinarith

theorem hellingerAffinity_le_one {S : Type} [Fintype S] {μ ν : S → ℝ}
    (hμ : ∀ s, 0 ≤ μ s) (hν : ∀ s, 0 ≤ ν s) (h1 : ∑ s, μ s = 1) (h2 : ∑ s, ν s = 1) :
    hellingerAffinity μ ν ≤ 1 := by
  have h : ∀ s, Real.sqrt (μ s * ν s) ≤ (μ s + ν s) / 2 := by
    intro s
    rw [Real.sqrt_le_left (by linarith [hμ s, hν s])]
    nlinarith [sq_nonneg (μ s - ν s)]
  unfold hellingerAffinity
  calc ∑ s, Real.sqrt (μ s * ν s) ≤ ∑ s, (μ s + ν s) / 2 := Finset.sum_le_sum fun s _ => h s
    _ = 1 := by rw [← Finset.sum_div, Finset.sum_add_distrib, h1, h2]; norm_num

theorem sqrt_prod_of_nonneg {ι : Type} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    Real.sqrt (∏ i ∈ s, f i) = ∏ i ∈ s, Real.sqrt (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Real.sqrt_mul (hf i), ih]

theorem hellingerAffinity_prod {k : ℕ} {β : Type} [Fintype β] [DecidableEq β] (μ ν : β → ℝ)
    (hμ : ∀ s, 0 ≤ μ s) (hν : ∀ s, 0 ≤ ν s) :
    hellingerAffinity (fun y : Fin k → β => ∏ i, μ (y i)) (fun y => ∏ i, ν (y i)) =
      hellingerAffinity μ ν ^ k := by
  unfold hellingerAffinity
  have h : ∀ y : Fin k → β, Real.sqrt ((∏ i, μ (y i)) * ∏ i, ν (y i)) =
      ∏ i, Real.sqrt (μ (y i) * ν (y i)) := by
    intro y
    rw [← Finset.prod_mul_distrib]
    exact sqrt_prod_of_nonneg _ _ fun i => mul_nonneg (hμ _) (hν _)
  simp only [h]
  rw [sum_prod_apply_fun (fun _ b => Real.sqrt (μ b * ν b)), Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

theorem totalVariation_marginal_le {k : ℕ} {β : Type} [Fintype β] [DecidableEq β]
    (μ ν : (Fin (k + 1) → β) → ℝ) :
    totalVariation (fun b => ∑ y' : Fin k → β, μ (Fin.cons b y'))
        (fun b => ∑ y' : Fin k → β, ν (Fin.cons b y')) ≤ totalVariation μ ν := by
  unfold totalVariation
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  calc ∑ b, |∑ y' : Fin k → β, μ (Fin.cons b y') - ∑ y' : Fin k → β, ν (Fin.cons b y')|
      ≤ ∑ b, ∑ y' : Fin k → β, |μ (Fin.cons b y') - ν (Fin.cons b y')| := by
        refine Finset.sum_le_sum fun b _ => ?_
        rw [← Finset.sum_sub_distrib]
        exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ y, |μ y - ν y| := by
        rw [← Fintype.sum_prod_type']
        exact Fintype.sum_equiv (Fin.consEquiv fun _ => β) _ _ fun p => rfl

theorem sum_fun_cons {k : ℕ} {β : Type} [Fintype β] (F : (Fin (k + 1) → β) → ℝ) :
    ∑ y, F y = ∑ b, ∑ y' : Fin k → β, F (Fin.cons b y') := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ => β) _ _ fun p => rfl).symm

theorem abs_prod_sub_prod_le {ι : Type} (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) (hb : ∀ i, 0 ≤ b i ∧ b i ≤ 1) :
    |∏ i ∈ s, a i - ∏ i ∈ s, b i| ≤ ∑ i ∈ s, |a i - b i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    have hA0 : 0 ≤ ∏ j ∈ s, a j := Finset.prod_nonneg fun j _ => (ha j).1
    have hA1 : ∏ j ∈ s, a j ≤ 1 := Finset.prod_le_one₀ (fun j _ => (ha j).1) fun j _ => (ha j).2
    have e : a i * ∏ j ∈ s, a j - b i * ∏ j ∈ s, b j =
        (a i - b i) * ∏ j ∈ s, a j + b i * (∏ j ∈ s, a j - ∏ j ∈ s, b j) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hA0, abs_of_nonneg (hb i).1]
    have h1 : |a i - b i| * ∏ j ∈ s, a j ≤ |a i - b i| :=
      mul_le_of_le_one_right (abs_nonneg _) hA1
    have h2 : b i * |∏ j ∈ s, a j - ∏ j ∈ s, b j| ≤ |∏ j ∈ s, a j - ∏ j ∈ s, b j| :=
      mul_le_of_le_one_left (abs_nonneg _) (hb i).2
    linarith

section Walk

variable {n : ℕ} {w : Matrix (Fin n) (Fin n) ℝ} (hw : IsEdgeRates w)

include hw

theorem transitionMatrix_walk_mem (t : ℝ) (ht : 0 ≤ t) (a b : Fin n) :
    0 ≤ transitionMatrix (generator w) t a b ∧ transitionMatrix (generator w) t a b ≤ 1 := by
  have h0 := fun b => transitionMatrix_nonneg (q := w) (fun a b _ => hw.2.2 a b) ht a b
  refine ⟨h0 b, ?_⟩
  rw [← sum_transitionMatrix_row w t a]
  exact Finset.single_le_sum (fun b _ => h0 b) (mem_univ b)

theorem exists_independentWalks_le (hc : IsConnectedEdgeRates w) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ t, 0 ≤ t ∧ worstCaseDistance (generator (independentWalksRates k w)) t ≤ ε := by
  set δ := 2 * ε / ((n : ℝ) ^ k * k + 1)
  have hδ : 0 < δ := by positivity
  obtain ⟨T, hT0, hT⟩ := eventually_transitionMatrix_walk_close hw hc hδ
  refine ⟨T, hT0, worstCaseDistance_le hε.le fun x => ?_⟩
  unfold totalVariation
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hy : ∀ y : Fin k → Fin n, |transitionMatrix (generator (independentWalksRates k w)) T x y -
      1 / ((n ^ k : ℕ) : ℝ)| ≤ k * δ := by
    intro y
    rw [transitionMatrix_independentWalks_apply hw]
    have e : (1 : ℝ) / ((n ^ k : ℕ) : ℝ) = ∏ _ν : Fin k, (1 / (n : ℝ)) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      push_cast
      rw [_root_.one_div_pow]
    have hn1 : (1 : ℝ) / n ≤ 1 := by
      rcases Nat.eq_zero_or_pos n with h | h
      · simp [h]
      · rw [div_le_one (by exact_mod_cast h)]
        exact_mod_cast h
    rw [e]
    refine (abs_prod_sub_prod_le univ _ _ (fun ν => transitionMatrix_walk_mem hw T hT0 _ _)
      (fun _ => ⟨by positivity, hn1⟩)).trans ?_
    calc ∑ ν : Fin k, |transitionMatrix (generator w) T (x ν) (y ν) - 1 / n|
        ≤ ∑ _ν : Fin k, δ := Finset.sum_le_sum fun ν _ => hT T le_rfl _ _
      _ = k * δ := by simp
  calc (∑ y, |transitionMatrix (generator (independentWalksRates k w)) T x y -
        1 / ((n ^ k : ℕ) : ℝ)|) / 2 ≤ (∑ _y : Fin k → Fin n, (k * δ)) / 2 :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ => hy y) (by norm_num)
    _ = (n : ℝ) ^ k * k * δ / 2 := by
        simp [Finset.card_univ]
        ring
    _ ≤ ε := by
        have hpos : (0 : ℝ) < (n : ℝ) ^ k * k + 1 := by positivity
        have : (n : ℝ) ^ k * k * δ = 2 * ε * ((n : ℝ) ^ k * k / ((n : ℝ) ^ k * k + 1)) := by
          simp only [δ]
          field_simp
        rw [this]
        have h1 : (n : ℝ) ^ k * k / ((n : ℝ) ^ k * k + 1) ≤ 1 := by
          rw [div_le_one hpos]
          linarith
        nlinarith
end Walk

def pairDistance {S : Type} [Fintype S] [DecidableEq S] (L : Matrix S S ℝ) (t : ℝ) : ℝ :=
  ⨆ p : S × S, totalVariation (transitionMatrix L t p.1) (transitionMatrix L t p.2)

section Pair

variable {S : Type} [Fintype S] [DecidableEq S]

theorem le_pairDistance (L : Matrix S S ℝ) (t : ℝ) (a b : S) :
    totalVariation (transitionMatrix L t a) (transitionMatrix L t b) ≤ pairDistance L t :=
  le_ciSup (f := fun p : S × S => totalVariation (transitionMatrix L t p.1)
    (transitionMatrix L t p.2)) (Set.finite_range _).bddAbove (a, b)

theorem pairDistance_le {L : Matrix S S ℝ} {t c : ℝ} (hc : 0 ≤ c)
    (h : ∀ a b, totalVariation (transitionMatrix L t a) (transitionMatrix L t b) ≤ c) :
    pairDistance L t ≤ c := by
  rcases isEmpty_or_nonempty S with hS | hS
  · simp [pairDistance, hc]
  · exact ciSup_le fun p => h p.1 p.2

theorem pairDistance_nonneg (L : Matrix S S ℝ) (t : ℝ) : 0 ≤ pairDistance L t := by
  rcases isEmpty_or_nonempty S with hS | hS
  · simp [pairDistance]
  · obtain ⟨a⟩ := hS
    exact (totalVariation_nonneg _ _).trans (le_pairDistance L t a a)

theorem pairDistance_le_two_mul {q : S → S → ℝ} (_hq : IsReversibleRates q) (t : ℝ) :
    pairDistance (generator q) t ≤ 2 * worstCaseDistance (generator q) t := by
  refine pairDistance_le (by linarith [worstCaseDistance_nonneg (generator q) t]) fun a b => ?_
  refine (totalVariation_triangle _ (fun _ => 1 / (Fintype.card S : ℝ)) _).trans ?_
  rw [totalVariation_comm (fun _ => _) (transitionMatrix _ t b)]
  linarith [totalVariation_le_worstCaseDistance (generator q) t a,
    totalVariation_le_worstCaseDistance (generator q) t b]

theorem worstCaseDistance_le_pairDistance {q : S → S → ℝ} (hq : IsReversibleRates q) (t : ℝ) :
    worstCaseDistance (generator q) t ≤ pairDistance (generator q) t := by
  refine worstCaseDistance_le (pairDistance_nonneg _ t) fun a => ?_
  rcases isEmpty_or_nonempty S with hS | hS
  · exact isEmptyElim a
  have hN : (0 : ℝ) < Fintype.card S := by exact_mod_cast Fintype.card_pos
  set P := transitionMatrix (generator q) t
  have hcol : ∀ y, ∑ b, P b y = 1 := sum_transitionMatrix_column hq.1 t
  have hy : ∀ y, |P a y - 1 / (Fintype.card S : ℝ)| ≤
      (∑ b, |P a y - P b y|) / Fintype.card S := by
    intro y
    have e : P a y - 1 / (Fintype.card S : ℝ) = (∑ b, (P a y - P b y)) / Fintype.card S := by
      rw [Finset.sum_sub_distrib, hcol y, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp
    rw [e, abs_div, abs_of_pos hN]
    exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hN.le
  unfold totalVariation
  calc (∑ y, |P a y - 1 / (Fintype.card S : ℝ)|) / 2
      ≤ (∑ y, (∑ b, |P a y - P b y|) / Fintype.card S) / 2 :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ => hy y) (by norm_num)
    _ = (∑ b, (∑ y, |P a y - P b y|) / 2) / Fintype.card S := by
        rw [← Finset.sum_div, Finset.sum_comm, ← Finset.sum_div]
        ring
    _ ≤ (∑ _b : S, pairDistance (generator q) t) / Fintype.card S := by
        refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun b _ => ?_) hN.le
        exact le_pairDistance (generator q) t a b
    _ = pairDistance (generator q) t := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        field_simp

theorem pairDistance_add {q : S → S → ℝ} (hq : IsReversibleRates q) {s t : ℝ} (_hs : 0 ≤ s)
    (_ht : 0 ≤ t) :
    pairDistance (generator q) (s + t) ≤
      pairDistance (generator q) s * pairDistance (generator q) t := by
  have hnn := fun u (hu : 0 ≤ u) => transitionMatrix_nonneg (q := q) (fun a b _ => hq.2 a b) hu
  refine pairDistance_le (mul_nonneg (pairDistance_nonneg _ s) (pairDistance_nonneg _ t))
    fun a b => ?_
  set P := transitionMatrix (generator q) s
  set K := transitionMatrix (generator q) t
  set D : S → ℝ := fun z => P a z - P b z
  set m := totalVariation (P a) (P b)
  have hsum : ∑ z, D z = 0 := by
    have r1 : ∑ z, P a z = 1 := sum_transitionMatrix_row q s a
    have r2 : ∑ z, P b z = 1 := sum_transitionMatrix_row q s b
    simp only [D, Finset.sum_sub_distrib, r1, r2, sub_self]
  set Dp : S → ℝ := fun z => max (D z) 0
  set Dm : S → ℝ := fun z => max (-D z) 0
  have hD : ∀ z, D z = Dp z - Dm z := fun z => by
    simp only [Dp, Dm]
    rcases le_total (D z) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]
      ring
    · rw [max_eq_left h, max_eq_right (by linarith)]
      ring
  have habs : ∀ z, |D z| = Dp z + Dm z := fun z => by
    simp only [Dp, Dm]
    rcases le_total (D z) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h]
      ring
    · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h]
      ring
  have hpm : ∑ z, Dp z = ∑ z, Dm z := by
    have := hsum
    simp only [hD, Finset.sum_sub_distrib] at this
    linarith
  have hm : ∑ z, Dp z = m := by
    have h2 : ∑ z, |D z| = 2 * m := by
      simp only [m, totalVariation, D]
      ring
    simp only [habs, Finset.sum_add_distrib] at h2
    linarith
  have hDp0 : ∀ z, 0 ≤ Dp z := fun z => le_max_right _ _
  have hDm0 : ∀ z, 0 ≤ Dm z := fun z => le_max_right _ _
  have hrow : ∀ c : S, transitionMatrix (generator q) (s + t) c = P c ᵥ* K :=
    fun c => transitionMatrix_add_apply _ s t c
  rw [hrow a, hrow b]
  rcases (totalVariation_nonneg (P a) (P b)).eq_or_lt with h0 | hpos
  · have hz : ∀ z, D z = 0 := by
      intro z
      have : |D z| ≤ 0 := by
        have hle : |D z| ≤ ∑ z, |D z| :=
          Finset.single_le_sum (f := fun z => |D z|) (fun z _ => abs_nonneg _) (mem_univ z)
        have h2 : ∑ z, |D z| = 2 * m := by simp only [m, totalVariation, D]; ring
        linarith
      exact abs_nonpos_iff.1 this
    have he : P a = P b := funext fun z => by have := hz z; simp only [D] at this; linarith
    rw [he]
    unfold totalVariation
    simp only [sub_self, abs_zero, Finset.sum_const_zero, zero_div]
    exact mul_nonneg (pairDistance_nonneg _ s) (pairDistance_nonneg _ t)
  have hy : ∀ y, (P a ᵥ* K) y - (P b ᵥ* K) y =
      (∑ z, ∑ z', Dp z * Dm z' * (K z y - K z' y)) / m := by
    intro y
    have e1 : (P a ᵥ* K) y - (P b ᵥ* K) y = ∑ z, Dp z * K z y - ∑ z, Dm z * K z y := by
      simp only [Matrix.vecMul, dotProduct, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      have := hD z
      simp only [D] at this
      rw [show P a z * K z y - P b z * K z y = (P a z - P b z) * K z y by ring, this]
      ring
    have hA : ∑ z, ∑ z', Dp z * Dm z' * K z y = (∑ z', Dm z') * ∑ z, Dp z * K z y := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun z' _ => by ring
    have hB : ∑ z, ∑ z', Dp z * Dm z' * K z' y = (∑ z, Dp z) * ∑ z', Dm z' * K z' y := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z' _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun z _ => by ring
    have e2 : ∑ z, ∑ z', Dp z * Dm z' * (K z y - K z' y) =
        ∑ z, ∑ z', Dp z * Dm z' * K z y - ∑ z, ∑ z', Dp z * Dm z' * K z' y := by
      simp only [mul_sub, Finset.sum_sub_distrib]
    have hm0 : m ≠ 0 := hpos.ne'
    rw [e1, e2, hA, hB, ← hpm, hm]
    field_simp
  have hpos' : 0 < m := hpos
  unfold totalVariation
  simp only [hy, abs_div, abs_of_pos hpos']
  have hb : ∀ y, |∑ z, ∑ z', Dp z * Dm z' * (K z y - K z' y)| ≤
      ∑ z, ∑ z', Dp z * Dm z' * |K z y - K z' y| := by
    intro y
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z' _ => ?_)
    rw [abs_mul, abs_of_nonneg (mul_nonneg (hDp0 z) (hDm0 z'))]
  have hsumy : ∑ y, (∑ z, ∑ z', Dp z * Dm z' * |K z y - K z' y|) =
      ∑ z, ∑ z', Dp z * Dm z' * (2 * totalVariation (K z) (K z')) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z' _ => ?_
    rw [← Finset.mul_sum]
    unfold totalVariation
    ring
  have hK : ∑ z, ∑ z', Dp z * Dm z' * (2 * totalVariation (K z) (K z')) ≤
      2 * pairDistance (generator q) t * (m * m) := by
    calc ∑ z, ∑ z', Dp z * Dm z' * (2 * totalVariation (K z) (K z'))
        ≤ ∑ z, ∑ z', Dp z * Dm z' * (2 * pairDistance (generator q) t) := by
          refine Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun z' _ => ?_
          exact mul_le_mul_of_nonneg_left (by linarith [le_pairDistance (generator q) t z z'])
            (mul_nonneg (hDp0 z) (hDm0 z'))
      _ = 2 * pairDistance (generator q) t * ((∑ z, Dp z) * ∑ z', Dm z') := by
          rw [Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun z' _ => by ring
      _ = 2 * pairDistance (generator q) t * (m * m) := by rw [← hpm, hm]
  have hmd : m ≤ pairDistance (generator q) s := le_pairDistance _ s a b
  calc (∑ y, |∑ z, ∑ z', Dp z * Dm z' * (K z y - K z' y)| / m) / 2
      ≤ (∑ y, (∑ z, ∑ z', Dp z * Dm z' * |K z y - K z' y|) / m) / 2 := by
        refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ => ?_) (by norm_num)
        exact div_le_div_of_nonneg_right (hb y) hpos.le
    _ = (∑ z, ∑ z', Dp z * Dm z' * (2 * totalVariation (K z) (K z'))) / m / 2 := by
        rw [← Finset.sum_div, hsumy]
    _ ≤ (2 * pairDistance (generator q) t * (m * m)) / m / 2 := by
        gcongr
    _ = m * pairDistance (generator q) t := by
        field_simp
    _ ≤ pairDistance (generator q) s * pairDistance (generator q) t :=
        mul_le_mul_of_nonneg_right hmd (pairDistance_nonneg _ t)

end Pair

end

end B0155
