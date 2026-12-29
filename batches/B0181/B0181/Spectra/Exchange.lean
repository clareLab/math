module

public import B0181.Flock.ExchangeEquations
public import B0181.Spectra.Inequations

@[expose] public section

noncomputable section

open B0178

namespace B0181

open scoped Classical

namespace DifferencePolynomial

def sumList {ι : Type} {m k : ℕ} (f : ι → DifferencePolynomial m k) :
    List ι → DifferencePolynomial m k
  | [] => const 0
  | i :: l => add (f i) (sumList f l)

theorem eval_sumList {ι K : Type} [Field K] {m k : ℕ} (f : ι → DifferencePolynomial m k)
    (l : List ι) (σ : Fin k → K ≃+* K) (x : Fin m → K) :
    (sumList f l).eval σ x = (l.map fun i => (f i).eval σ x).sum := by
  induction l <;> simp_all [sumList, eval]

end DifferencePolynomial

open DifferencePolynomial

variable {α K : Type} [DecidableEq α] [Field K] {m k : ℕ}
  (e : (Finset α × α × α) ≃ Fin m)

def exchangePolynomial (T : Set (Finset α)) (B : Finset α) (i j : α) :
    DifferencePolynomial m k :=
  if j ∈ B then (if j = i then const 1 else const 0)
  else if insert j (B.erase i) ∈ T then var (e (B, i, j)) else const 0

def exchangeValues (x : Fin m → K) (B : Finset α) (i j : α) : K := x (e (B, i, j))

theorem eval_exchangePolynomial (T : Set (Finset α)) (B : Finset α) (i j : α)
    (σ : Fin k → K ≃+* K) (x : Fin m → K) :
    (exchangePolynomial e T B i j).eval σ x = exchangeCoefficient T (exchangeValues e x) B i j := by
  unfold exchangePolynomial exchangeCoefficient
  split_ifs <;> simp [eval, exchangeValues]

def exchangeEquation (T : Set (Finset α)) (B C : Finset α) (i j : α) :
    DifferencePolynomial m m :=
  add (sumList (fun l => mul (exchangePolynomial e T B i l)
    (apply (e (B, i, l)) (exchangePolynomial e T C l j))) C.toList)
    (neg (exchangePolynomial e T B i j))

def exchangePowers (ν : Finset α → ℤ) (i : Fin m) : ℤ :=
  exchangeDifference ν (e.symm i).1 (e.symm i).2.1 (e.symm i).2.2

def exchangeEquations (U : Set (Set (Finset α))) : Set (DifferencePolynomial m m) :=
  {f | ∃ T ∈ U, ∃ B ∈ T, ∃ C ∈ T, ∃ i ∈ B, ∃ j, f = exchangeEquation e T B C i j}

theorem eval_exchangeEquations (U : Set (Set (Finset α))) (ν : Finset α → ℤ)
    (σ : K ≃+* K) (x : Fin m → K) :
    (∀ f ∈ exchangeEquations e U, f.eval (fun l => σ ^ exchangePowers e ν l) x = 0) ↔
      ∀ T ∈ U, SatisfiesExchangeEquations T ν σ (exchangeValues e x) := by
  have he (T : Set (Finset α)) (B C : Finset α) (i j : α) :
      (exchangeEquation e T B C i j).eval (fun l => σ ^ exchangePowers e ν l) x = 0 ↔
      ∑ l ∈ C, exchangeCoefficient T (exchangeValues e x) B i l *
        (σ ^ exchangeDifference ν B i l) (exchangeCoefficient T (exchangeValues e x) C l j) =
          exchangeCoefficient T (exchangeValues e x) B i j := by
    simp only [exchangeEquation, eval, eval_sumList, eval_exchangePolynomial, exchangePowers,
      Equiv.symm_apply_apply, ← sub_eq_add_neg, sub_eq_zero, Finset.sum_map_toList]
  constructor
  · intro h T hT B hb C hc i hi j
    exact (he T B C i j).mp (h _ ⟨T, hT, B, hb, C, hc, i, hi, j, rfl⟩)
  · rintro h _ ⟨T, hT, B, hb, C, hc, i, hi, j, rfl⟩
    exact (he T B C i j).mpr (h T hT B hb C hc i hi j)

theorem exists_finite_matrixCriterion [Fintype α] {p : ℕ} [Fact p.Prime] [CharP K p]
    {M : Matroid α} {ν : Finset α → ℤ} {σ : K ≃+* K} (hσ : ∀ z, σ z = z ^ p)
    (q : ℤ) {c : Finset α → α → α → K} (hc : ∀ B i j, c B i j ≠ 0)
    (h : SatisfiesMatrixCriterion M ν (σ ^ q) c) :
    ∃ (L : Type) (_ : Field L) (_ : Finite L) (_ : CharP L p) (τ : L ≃+* L)
      (b : Finset α → α → α → L), (∀ z, τ z = z ^ p) ∧ (∀ B i j, b B i j ≠ 0) ∧
        SatisfiesMatrixCriterion M ν (τ ^ q) b := by
  let e := Fintype.equivFin (Finset α × α × α)
  let x := fun i => c (e.symm i).1 (e.symm i).2.1 (e.symm i).2.2
  have hx : exchangeValues e x = c := by
    funext B i j
    simp [exchangeValues, x]
  let U := Set.range (initialBases M ν)
  let E := exchangeEquations e U
  have he : ∀ f ∈ E, f.eval (fun i => σ ^ (q * exchangePowers e ν i)) x = 0 := by
    simp only [zpow_mul]
    rw [eval_exchangeEquations, hx]
    exact satisfiesMatrixEquations_iff_exchange.mp (satisfiesMatrixCriterion_iff.mp h)
  let d := Finset.univ.toList.map (fun i =>
    var (m := Fintype.card (Finset α × α × α)) (k := Fintype.card (Finset α × α × α)) i)
  have hd : ∀ f ∈ d, f.eval (fun i => σ ^ (q * exchangePowers e ν i)) x ≠ 0 := by
    intro f hf
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hf
    exact hc _ _ _
  obtain ⟨L, _, _, _, τ, y, hτ, hey, hdy⟩ := frobeniusPowerDescent p _ _
    (fun i => q * exchangePowers e ν i) E d K σ hσ x he hd
  refine ⟨L, inferInstance, inferInstance, inferInstance, τ, exchangeValues e y, hτ, ?_, ?_⟩
  · intro B i j
    exact hdy _ (List.mem_map.mpr ⟨e (B, i, j), by simp, rfl⟩)
  · simp only [zpow_mul] at hey
    exact satisfiesMatrixCriterion_iff.mpr (satisfiesMatrixEquations_iff_exchange.mpr
      ((eval_exchangeEquations e U ν (τ ^ q) y).mp hey))

end B0181
