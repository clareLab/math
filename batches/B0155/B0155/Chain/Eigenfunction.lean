module

public import B0155.Chain.Interchange

@[expose] public section

namespace B0155

open Matrix Finset

noncomputable section

theorem transitionMatrix_apply_of_sum_eigen {S J : Type} [Fintype S] [DecidableEq S] [Fintype J]
    {q : S → S → ℝ} (hq : IsReversibleRates q) (φ : J → S → ℝ) (c : J → ℝ)
    (hφ : ∀ j, generator q *ᵥ φ j = c j • φ j) {N : ℝ} (hN : N ≠ 0) (x : S)
    (hδ : ∀ y, ∑ j, φ j y = if y = x then N else 0) (t : ℝ) (y : S) :
    transitionMatrix (generator q) t x y = (∑ j, Real.exp (-c j * t) * φ j y) / N := by
  have hP : transitionMatrix (generator q) t *ᵥ (∑ j, φ j) =
      ∑ j, Real.exp (-c j * t) • φ j := by
    rw [Matrix.mulVec_sum]
    exact Finset.sum_congr rfl fun j _ => transitionMatrix_mulVec (hφ j) t
  have hfun : (∑ j, φ j) = fun z => if z = x then N else 0 := by
    funext z
    rw [Finset.sum_apply, hδ]
  rw [hfun] at hP
  have hy := congrFun hP y
  simp only [Matrix.mulVec, dotProduct, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hy
  rw [← (transitionMatrix_isSymm (generator_isSymm hq.1) t).apply x y, eq_div_iff hN, hy]

theorem transitionMatrix_independentWalksRates_mulVec_prod_sum_family {n k : ℕ}
    (w : Matrix (Fin n) (Fin n) ℝ) {J : Type} [Fintype J] [DecidableEq J]
    (φ : Fin k → J → Fin n → ℝ) (c : J → ℝ) (hφ : ∀ ν j, generator w *ᵥ φ ν j = c j • φ ν j)
    (t : ℝ) :
    transitionMatrix (generator (independentWalksRates k w)) t *ᵥ
        (fun y => ∏ ν, ∑ j, φ ν j (y ν)) =
      fun y => ∏ ν, ∑ j, Real.exp (-c j * t) * φ ν j (y ν) := by
  have h1 : (fun y : Fin k → Fin n => ∏ ν, ∑ j, φ ν j (y ν)) =
      ∑ f : Fin k → J, fun y => ∏ ν, φ ν (f ν) (y ν) := by
    funext y
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.sum_apply]
  rw [h1, Matrix.mulVec_sum]
  funext y
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.sum_apply]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [transitionMatrix_mulVec (generator_independentWalksRates_mulVec_prod w
    (fun ν => φ ν (f ν)) (fun ν => c (f ν)) fun ν => hφ ν (f ν)), Pi.smul_apply, smul_eq_mul,
    Finset.prod_mul_distrib, ← Real.exp_sum]
  congr 2
  rw [← Finset.sum_neg_distrib, Finset.sum_mul]

theorem transitionMatrix_independentWalksRates_apply_of_sum_eigen {n k : ℕ} {J : Type}
    [Fintype J] [DecidableEq J] {w : Matrix (Fin n) (Fin n) ℝ} (hs : w.IsSymm)
    (hw : ∀ i j, 0 ≤ w i j) (φ : Fin n → J → Fin n → ℝ) (c : J → ℝ)
    (hφ : ∀ a j, generator w *ᵥ φ a j = c j • φ a j) {N : ℝ} (hN : N ≠ 0)
    (hδ : ∀ a b, ∑ j, φ a j b = if b = a then N else 0) (t : ℝ) (x y : Fin k → Fin n) :
    transitionMatrix (generator (independentWalksRates k w)) t x y =
      ∏ ν, ((∑ j, Real.exp (-c j * t) * φ (x ν) j (y ν)) / N) := by
  have hP := transitionMatrix_independentWalksRates_mulVec_prod_sum_family (k := k) w
    (fun ν => φ (x ν)) c (fun ν j => hφ (x ν) j) t
  have hfun : (fun z : Fin k → Fin n => ∏ ν, ∑ j, φ (x ν) j (z ν)) =
      fun z => if z = x then N ^ k else 0 := by
    funext z
    simp only [hδ]
    rw [Finset.prod_ite_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    by_cases hz : z = x
    · subst hz
      simp
    · rw [ite_eq_right hz, ite_eq_right]
      intro h
      exact hz (funext fun ν => h ν (Finset.mem_univ ν))
  rw [hfun] at hP
  have hy := congrFun hP y
  simp only [Matrix.mulVec, dotProduct, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] at hy
  have hsymm := (transitionMatrix_isSymm (generator_isSymm
    (isReversibleRates_independentWalksRates (k := k) hs hw).1) t).apply x y
  rw [← hsymm, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    eq_div_iff (pow_ne_zero _ hN), hy]

theorem abs_prod_one_add_sub_one_le {ι : Type} (s : Finset ι) (δ : ι → ℝ) :
    |∏ i ∈ s, (1 + δ i) - 1| ≤ ∏ i ∈ s, (1 + |δ i|) - 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    have e : (1 + δ i) * ∏ j ∈ s, (1 + δ j) - 1 =
        (1 + δ i) * (∏ j ∈ s, (1 + δ j) - 1) + δ i := by ring
    rw [e]
    calc |(1 + δ i) * (∏ j ∈ s, (1 + δ j) - 1) + δ i|
        ≤ |1 + δ i| * |∏ j ∈ s, (1 + δ j) - 1| + |δ i| := by
          rw [← abs_mul]
          exact abs_add_le _ _
      _ ≤ (1 + |δ i|) * (∏ j ∈ s, (1 + |δ j|) - 1) + |δ i| := by
          gcongr
          calc |1 + δ i| ≤ |1| + |δ i| := abs_add_le _ _
            _ = 1 + |δ i| := by rw [abs_one]
      _ = (1 + |δ i|) * ∏ j ∈ s, (1 + |δ j|) - 1 := by ring

theorem totalVariation_le_of_abs_sub_le {S : Type} [Fintype S] (μ : S → ℝ) {c δ : ℝ}
    (hc : 0 < c) (h : ∀ s, |c * μ s - 1| ≤ δ) :
    totalVariation μ (fun _ => 1 / c) ≤ Fintype.card S * δ / (2 * c) := by
  unfold totalVariation
  have h' : ∀ s, |μ s - 1 / c| ≤ δ / c := fun s => by
    rw [show μ s - 1 / c = (c * μ s - 1) / c by field_simp, abs_div, abs_of_pos hc]
    exact div_le_div_of_nonneg_right (h s) hc.le
  calc (∑ s, |μ s - 1 / c|) / 2 ≤ (∑ _s : S, δ / c) / 2 :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun s _ => h' s) (by norm_num)
    _ = Fintype.card S * δ / (2 * c) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        field_simp

theorem mixingTime_le_mixingTime {S S' : Type} [Fintype S] [DecidableEq S] [Fintype S']
    [DecidableEq S'] {qA : S → S → ℝ} {qB : S' → S' → ℝ} (hB : IsReversibleRates qB) {ε : ℝ}
    (hε : 0 ≤ ε)
    (hle : ∀ t, 0 ≤ t → worstCaseDistance (generator qA) t ≤ worstCaseDistance (generator qB) t)
    (hex : ∃ t, 0 ≤ t ∧ worstCaseDistance (generator qB) t ≤ ε) :
    mixingTime (generator qA) ε ≤ mixingTime (generator qB) ε :=
  mixingTime_le (mixingTime_nonneg _ _) ((hle _ (mixingTime_nonneg _ _)).trans
    (worstCaseDistance_mixingTime_le hB hε hex))

theorem exists_exp_neg_mul_le {ε c : ℝ} (hε : 0 < ε) (hc : 0 < c) :
    ∃ t, 0 ≤ t ∧ ∀ s, t ≤ s → Real.exp (-c * s) ≤ ε := by
  refine ⟨|Real.log ε| / c, by positivity, fun s hs => ?_⟩
  have h1 : |Real.log ε| ≤ c * s := by rwa [div_le_iff₀ hc, mul_comm] at hs
  calc Real.exp (-c * s) ≤ Real.exp (Real.log ε) :=
        Real.exp_le_exp.2 (by linarith [neg_abs_le (Real.log ε)])
    _ = ε := Real.exp_log hε

theorem sum_fun_fin_two {β M : Type} [Fintype β] [AddCommMonoid M] (F : (Fin 2 → β) → M) :
    ∑ y, F y = ∑ a, ∑ b, F ![a, b] := by
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (piFinTwoEquiv fun _ => β) _ _ fun y => ?_
  congr 1
  funext i
  fin_cases i <;> rfl

theorem sum_fun_fin_three {β M : Type} [Fintype β] [AddCommMonoid M] (F : (Fin 3 → β) → M) :
    ∑ y, F y = ∑ a, ∑ b, ∑ c, F ![a, b, c] := by
  let e : (Fin 3 → β) ≃ β × β × β :=
    { toFun := fun y => (y 0, y 1, y 2)
      invFun := fun p => ![p.1, p.2.1, p.2.2]
      left_inv := fun y => by
        funext i
        fin_cases i <;> rfl
      right_inv := fun p => rfl }
  rw [Fintype.sum_equiv e F (fun p => F ![p.1, p.2.1, p.2.2]) fun y => by
    congr 1
    funext i
    fin_cases i <;> rfl]
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun a _ => Fintype.sum_prod_type _

theorem transitionMatrix_independentWalks_unitRates_apply {n k : ℕ} {J : Type} [Fintype J]
    [DecidableEq J] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T : Fin n → J → Fin n → ℤ)
    (c : J → ℤ) {N : ℤ} (hN : N ≠ 0)
    (heig : ∀ a j i, ∑ r, (if G.Adj i r then T a j i - T a j r else 0) = c j * T a j i)
    (hδ : ∀ a b, ∑ j, T a j b = if b = a then N else 0) (t : ℝ) (x y : Fin k → Fin n) :
    transitionMatrix (generator (independentWalksRates k (unitRates G))) t x y =
      ∏ ν, ((∑ j, Real.exp (-(c j : ℝ) * t) * (T (x ν) j (y ν) : ℝ)) / N) := by
  refine transitionMatrix_independentWalksRates_apply_of_sum_eigen (unitRates_isSymm G)
    (unitRates_nonneg G) (fun a j b => (T a j b : ℝ)) (fun j => (c j : ℝ))
    (fun a j => generator_unitRates_mulVec_int G _ _ (heig a j)) (by exact_mod_cast hN)
    (fun a b => ?_) t x y
  have h := congrArg (fun m : ℤ => (m : ℝ)) (hδ a b)
  simp only [Int.cast_sum] at h
  rw [h]
  split_ifs <;> simp

theorem transitionMatrix_interchange_unitRates_apply {n k : ℕ} {J : Type} [Fintype J]
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (F : J → (Fin k → Fin n) → ℤ) (c : J → ℤ)
    {N : ℤ} (hN : N ≠ 0) (x₀ : Fin k ↪ Fin n) (g₀ : Fin k → Fin n) (hx₀ : (x₀ : Fin k → Fin n) = g₀)
    (heig : ∀ j (g : Fin k → Fin n), Function.Injective g →
      ∑ a, ∑ b, (if a < b ∧ G.Adj a b then F j g - F j (Equiv.swap a b ∘ g) else 0) =
        c j * F j g)
    (hδ : ∀ g : Fin k → Fin n, Function.Injective g →
      ∑ j, F j g = if g = g₀ then N else 0) (t : ℝ) (y : Fin k ↪ Fin n) :
    transitionMatrix (generator (interchangeRates k (unitRates G))) t x₀ y =
      (∑ j, Real.exp (-(c j : ℝ) * t) * (F j y : ℝ)) / N := by
  refine transitionMatrix_apply_of_sum_eigen (isReversibleRates_interchange_unitRates k G)
    (fun j x => (F j x : ℝ)) (fun j => (c j : ℝ))
    (fun j => generator_interchange_unitRates_mulVec_int G (fun x => F j x) (c j)
      fun x => heig j x x.injective) (by exact_mod_cast hN) x₀ (fun z => ?_) t y
  have h := congrArg (fun m : ℤ => (m : ℝ)) (hδ z z.injective)
  simp only [Int.cast_sum] at h
  rw [h]
  have hiff : (z : Fin k → Fin n) = g₀ ↔ z = x₀ :=
    ⟨fun h' => DFunLike.coe_injective (h'.trans hx₀.symm), fun h' => h' ▸ hx₀⟩
  by_cases hz : z = x₀
  · rw [ite_eq_left (hiff.2 hz), ite_eq_left hz]
  · rw [ite_eq_right (fun h' => hz (hiff.1 h')), ite_eq_right hz, Int.cast_zero]

theorem independentWalksRates_unitRates_add {n k : ℕ} [NeZero n] (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hadj : ∀ i j c : Fin n, G.Adj (i + c) (j + c) ↔ G.Adj i j)
    (c y z : Fin k → Fin n) :
    independentWalksRates k (unitRates G) (y + c) (z + c) =
      independentWalksRates k (unitRates G) y z := by
  unfold independentWalksRates
  refine Finset.sum_congr rfl fun ν _ => ?_
  simp only [Pi.add_apply, add_left_inj, unitRates_apply, hadj]

theorem worstCaseDistance_independentWalks_unitRates {n k : ℕ} [NeZero n]
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hadj : ∀ i j c : Fin n, G.Adj (i + c) (j + c) ↔ G.Adj i j) (t : ℝ) :
    worstCaseDistance (generator (independentWalksRates k (unitRates G))) t =
      totalVariation (transitionMatrix (generator (independentWalksRates k (unitRates G))) t 0)
        (fun _ => 1 / (Fintype.card (Fin k → Fin n) : ℝ)) :=
  worstCaseDistance_eq_of_transitive 0 (fun x => ⟨Equiv.addRight x, by simp,
    fun y z => independentWalksRates_unitRates_add G hadj x y z⟩) t

theorem totalVariation_of_agreement {n k : ℕ} (hn : 0 < n) (μ : (Fin k → Fin n) → ℝ) (A B : ℝ)
    (agree disagree : Fin n → ℕ)
    (h : ∀ y, μ y = (∏ ν, A ^ agree (y ν) * B ^ disagree (y ν)) / n ^ k) :
    totalVariation μ (fun _ => 1 / (Fintype.card (Fin k → Fin n) : ℝ)) =
      (∑ y : Fin k → Fin n, |A ^ (∑ ν, agree (y ν)) * B ^ (∑ ν, disagree (y ν)) - 1|) /
        (2 * n ^ k) := by
  unfold totalVariation
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hpos : (0 : ℝ) < n ^ k := by positivity
  have hterm : ∀ y : Fin k → Fin n, |μ y - 1 / ((n ^ k : ℕ) : ℝ)| =
      |A ^ (∑ ν, agree (y ν)) * B ^ (∑ ν, disagree (y ν)) - 1| / n ^ k := by
    intro y
    rw [h y, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum,
      show ∀ X : ℝ, X / n ^ k - 1 / ((n ^ k : ℕ) : ℝ) = (X - 1) / n ^ k from fun X => by
        push_cast
        ring, abs_div, abs_of_pos hpos]
  simp only [hterm, ← Finset.sum_div, div_div]
  ring

end

end B0155
