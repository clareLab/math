module

public import B0047.Five.Star
public import B0170.Statements.Main

@[expose] public section

namespace B0170

open B0047

section Symmetric

variable {L : Type} [Fintype L] [DecidableEq L]

theorem sum_mul_eq_zero_of_compl {t : Finset L → ℝ} (ht : IsSymTable t) (m : Finset L → ℤ)
    (hm : ∀ T : Finset L, T ≠ ∅ → T ≠ Finset.univ → m T + m Tᶜ = 0) :
    ∑ T, (m T : ℝ) * t T = 0 := by
  have e : ∑ T, (m Tᶜ : ℝ) * t T = ∑ T, (m T : ℝ) * t T := by
    have := Equiv.sum_comp (Function.Involutive.toPerm _ compl_involutive)
      fun T : Finset L => (m T : ℝ) * t T
    simp only [Function.Involutive.coe_toPerm] at this
    rw [← this]
    exact Finset.sum_congr rfl fun T _ => by rw [ht.2]
  have h2 : ∑ T, ((m T : ℝ) + m Tᶜ) * t T = 0 := by
    refine Finset.sum_eq_zero fun T _ => ?_
    by_cases h0 : T = ∅
    · rw [h0, ht.1, mul_zero]
    by_cases h1 : T = Finset.univ
    · rw [h1, ← Finset.compl_empty, ht.2, ht.1, mul_zero]
    have := hm T h0 h1
    rw [show (m T : ℝ) + m Tᶜ = ((m T + m Tᶜ : ℤ) : ℝ) by push_cast; ring, this]
    simp
  simp only [add_mul, Finset.sum_add_distrib, e] at h2
  linarith

def evalCoef (a : Finset L → ℤ) (t : Finset L → ℝ) : ℝ := ∑ T, (a T : ℝ) * t T

omit [DecidableEq L] in
theorem evalCoef_smul (c : ℤ) (a : Finset L → ℤ) (t : Finset L → ℝ) :
    evalCoef (fun T => c * a T) t = c * evalCoef a t := by
  simp only [evalCoef, Int.cast_mul, Finset.mul_sum, mul_assoc]

def indicator (A T : Finset L) : ℤ := if T = A then 1 else 0

theorem evalCoef_indicator_comb (l : List (ℤ × Finset L)) (t : Finset L → ℝ) :
    evalCoef (fun T => (l.map fun e => e.1 * indicator e.2 T).sum) t =
      (l.map fun e => (e.1 : ℝ) * t e.2).sum := by
  induction l with
  | nil => simp [evalCoef]
  | cons e l ih =>
    simp only [evalCoef, List.map_cons, List.sum_cons, Int.cast_add, add_mul,
      Finset.sum_add_distrib] at ih ⊢
    rw [ih]
    congr 1
    simp [indicator]

end Symmetric

def pairOf : Fin 10 → Fin 5 × Fin 5 :=
  ![(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)]

def mutualInfoCoef (i j : Fin 5) (T : Finset (Fin 5)) : ℤ :=
  ([(1, {i}), (1, {j}), (-1, {i} ∪ {j})].map fun e : ℤ × Finset (Fin 5) =>
    e.1 * indicator e.2 T).sum

def tripartiteInfoTerms (i j k : Fin 5) : List (ℤ × Finset (Fin 5)) :=
  [(1, {i}), (1, {j}), (1, {k}), (-1, {i} ∪ {j}), (-1, {i} ∪ {k}), (-1, {j} ∪ {k}),
    (1, {i} ∪ {j} ∪ {k})]

def tripartiteInfoCoef (K T : Finset (Fin 5)) : ℤ :=
  if T ⊆ K ∧ T.Nonempty then (-1) ^ (T.card + 1) else 0

def monogamyCoef (x y : Fin 5) (T : Finset (Fin 5)) : ℤ :=
  -tripartiteInfoCoef ({x, y}ᶜ) T

def balanceCoef (x : Fin 5) (T : Finset (Fin 5)) : ℤ :=
  (∑ y, if y = x then 0 else -4 * monogamyCoef x y T) +
    ∑ p, monogamyCoef (pairOf p).1 (pairOf p).2 T

def starTable5 (c : Fin 5 → ℕ) (S : Finset (Fin 5)) : ℕ :=
  min (∑ a ∈ S, c a) (∑ a ∈ Sᶜ, c a)

def pairArms (p : Fin 10) (a : Fin 5) : ℕ :=
  if a = (pairOf p).1 ∨ a = (pairOf p).2 then 1 else 0

def coArms (x a : Fin 5) : ℕ := if a = x then 0 else 1

def heavyArms (x a : Fin 5) : ℕ := if a = x then 2 else 1

abbrev StarTerm := ℤ × (Finset (Fin 5) → ℤ) × (Fin 5 → ℕ)

def pairTerms : List StarTerm :=
  (List.finRange 10).map fun p =>
    (24, mutualInfoCoef (pairOf p).1 (pairOf p).2, pairArms p)

def decompA : List StarTerm :=
  pairTerms ++ (List.finRange 5).map fun x => (-2, balanceCoef x, coArms x)

def decompB (h : Fin 5) : List StarTerm :=
  pairTerms ++ (4, balanceCoef h, heavyArms h) ::
    (List.finRange 5).map fun x => (if x = h then 0 else 24, monogamyCoef x h, coArms x)

def residual (D : List StarTerm) (S T : Finset (Fin 5)) : ℤ :=
  48 * indicator S T - (D.map fun e => e.1 * e.2.1 T * (starTable5 e.2.2 S : ℤ)).sum

theorem residual_decompA : ∀ S T : Finset (Fin 5), T ≠ ∅ → T ≠ Finset.univ →
    residual decompA S T + residual decompA S Tᶜ = 0 := by
  decide +kernel

theorem residual_decompB : ∀ (h : Fin 5) (S T : Finset (Fin 5)), T ≠ ∅ → T ≠ Finset.univ →
    residual (decompB h) S T + residual (decompB h) S Tᶜ = 0 := by
  decide +kernel

theorem tripartiteInfoCoef_eq : ∀ i j k : Fin 5, i ≠ j → i ≠ k → j ≠ k →
    ∀ T, tripartiteInfoCoef {i, j, k} T =
      ((tripartiteInfoTerms i j k).map fun e => e.1 * indicator e.2 T).sum := by
  decide +kernel

def decompTable (D : List StarTerm) (t : Finset (Fin 5) → ℝ) (S : Finset (Fin 5)) : ℝ :=
  (D.map fun e => (e.1 : ℝ) * evalCoef e.2.1 t * (starTable5 e.2.2 S : ℝ)).sum

theorem sum_residual (D : List StarTerm) (t : Finset (Fin 5) → ℝ) (S : Finset (Fin 5)) :
    ∑ T, (residual D S T : ℝ) * t T = 48 * t S - decompTable D t S := by
  have h1 : ∑ T, ((48 * indicator S T : ℤ) : ℝ) * t T = 48 * t S := by
    simp [indicator]
  have h2 : ∀ D : List StarTerm, ∑ T, (((D.map fun e => e.1 * e.2.1 T *
      (starTable5 e.2.2 S : ℤ)).sum : ℤ) : ℝ) * t T = decompTable D t S := by
    intro D
    induction D with
    | nil => simp [decompTable]
    | cons e D ih =>
      simp only [decompTable, List.map_cons, List.sum_cons, Int.cast_add, add_mul,
        Finset.sum_add_distrib] at ih ⊢
      rw [ih, evalCoef, Finset.mul_sum, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun T _ => ?_
      push_cast
      ring
  simp only [residual, Int.cast_sub, sub_mul, Finset.sum_sub_distrib, h1, h2]

theorem decompTable_eq {D : List StarTerm}
    (hD : ∀ S T : Finset (Fin 5), T ≠ ∅ → T ≠ Finset.univ →
      residual D S T + residual D S Tᶜ = 0)
    {t : Finset (Fin 5) → ℝ} (ht : IsSymTable t) : t = fun S => decompTable D t S / 48 := by
  funext S
  have := sum_mul_eq_zero_of_compl ht (residual D S) (hD S)
  rw [sum_residual] at this
  linarith

theorem isMinCutTable_starTable5 (c : Fin 5 → ℕ) :
    IsMinCutTable fun S => (starTable5 c S : ℝ) := by
  convert isMinCutTable_star (fun a => (c a : ℝ)) (fun a => Nat.cast_nonneg _) using 2 with S
  simp [starTable5]

theorem isMinCutTable_decompTable (D : List StarTerm) (t : Finset (Fin 5) → ℝ)
    (hpos : ∀ e ∈ D, 0 ≤ (e.1 : ℝ) * evalCoef e.2.1 t) :
    IsMinCutTable fun S => decompTable D t S / 48 := by
  induction D with
  | nil =>
    have h : (fun S => decompTable [] t S / 48) = 0 := by
      funext S
      simp [decompTable]
    rw [h]
    exact isMinCutTable_zero
  | cons e D ih =>
    have h : (fun S => decompTable (e :: D) t S / 48) =
        ((e.1 : ℝ) * evalCoef e.2.1 t / 48) • (fun S => (starTable5 e.2.2 S : ℝ)) +
          fun S => decompTable D t S / 48 := by
      funext S
      simp only [decompTable, List.map_cons, List.sum_cons, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      ring
    rw [h]
    refine ((isMinCutTable_starTable5 _).smul ?_).add
      (ih fun e' he' => hpos e' (List.mem_cons_of_mem _ he'))
    exact div_nonneg (hpos e List.mem_cons_self) (by norm_num)

section Coefficients

variable {t : Finset (Fin 5) → ℝ}

theorem evalCoef_mutualInfoCoef (i j : Fin 5) :
    evalCoef (mutualInfoCoef i j) t = t {i} + t {j} - t ({i} ∪ {j}) := by
  simp only [evalCoef, mutualInfoCoef, indicator, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Int.cast_add, Int.cast_ite, Int.cast_one, Int.cast_neg,
    Int.cast_zero, add_mul, ite_mul, one_mul, zero_mul, neg_mul, add_zero,
    Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  ring

theorem evalCoef_monogamyCoef_nonneg (hM : SatisfiesMonogamy t) {x y : Fin 5} (hxy : x ≠ y) :
    0 ≤ evalCoef (monogamyCoef x y) t := by
  have hc : ({x, y}ᶜ : Finset (Fin 5)).card = 3 := by
    rw [Finset.card_compl, Finset.card_pair hxy]
    rfl
  obtain ⟨i, j, k, hij, hik, hjk, hK⟩ := Finset.card_eq_three.mp hc
  have e : monogamyCoef x y = fun T =>
      -(((tripartiteInfoTerms i j k).map fun e => e.1 * indicator e.2 T).sum) := by
    funext T
    rw [monogamyCoef, hK, tripartiteInfoCoef_eq i j k hij hik hjk T]
  have e2 := evalCoef_indicator_comb (tripartiteInfoTerms i j k) t
  have e3 : evalCoef (monogamyCoef x y) t =
      -evalCoef (fun T => ((tripartiteInfoTerms i j k).map fun e =>
        e.1 * indicator e.2 T).sum) t := by
    rw [e, show (fun T => -((tripartiteInfoTerms i j k).map fun e =>
        e.1 * indicator e.2 T).sum) = fun T => (-1) * ((tripartiteInfoTerms i j k).map fun e =>
        e.1 * indicator e.2 T).sum from funext fun T => by ring, evalCoef_smul]
    push_cast
    ring
  have hI := hM {i} {j} {k} (Finset.disjoint_singleton.mpr hij)
    (Finset.disjoint_singleton.mpr hik) (Finset.disjoint_singleton.mpr hjk)
  rw [e3, e2]
  simp only [tripartiteInfoTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  simp only [tripartiteInfo] at hI
  push_cast
  linarith

end Coefficients

theorem isMinCutTable_five {t : Finset (Fin 5) → ℝ} (ht : IsSymTable t)
    (hSA : ∀ X Y, t (X ∪ Y) ≤ t X + t Y) (hM : SatisfiesMonogamy t) : IsMinCutTable t := by
  have hpair : ∀ e ∈ pairTerms, 0 ≤ (e.1 : ℝ) * evalCoef e.2.1 t := by
    intro e he
    simp only [pairTerms, List.mem_map, List.mem_finRange, true_and] at he
    obtain ⟨p, rfl⟩ := he
    rw [evalCoef_mutualInfoCoef]
    have := hSA {(pairOf p).1} {(pairOf p).2}
    push_cast
    nlinarith
  by_cases hA : ∀ x, evalCoef (balanceCoef x) t ≤ 0
  · rw [decompTable_eq residual_decompA ht]
    refine isMinCutTable_decompTable _ _ fun e he => ?_
    rcases List.mem_append.mp he with he | he
    · exact hpair e he
    simp only [List.mem_map, List.mem_finRange, true_and] at he
    obtain ⟨x, rfl⟩ := he
    have := hA x
    push_cast
    nlinarith
  · simp only [not_forall, not_le] at hA
    obtain ⟨h, hh⟩ := hA
    rw [decompTable_eq (residual_decompB h) ht]
    refine isMinCutTable_decompTable _ _ fun e he => ?_
    rcases List.mem_append.mp he with he | he
    · exact hpair e he
    rcases List.mem_cons.mp he with rfl | he
    · push_cast
      nlinarith
    simp only [List.mem_map, List.mem_finRange, true_and] at he
    obtain ⟨x, rfl⟩ := he
    by_cases hx : x = h
    · simp [hx]
    · simp only [hx, ↓reduceIte]
      have := evalCoef_monogamyCoef_nonneg hM hx
      push_cast
      nlinarith

end B0170
