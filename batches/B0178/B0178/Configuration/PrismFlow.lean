module

public import B0178.Configuration.PrismEquations

@[expose] public section

noncomputable section

namespace B0178

open PrismPoint

variable {N l : ℕ} {R : Type} [AddCommGroup R]

def prismIntegral (f : Fin (prismSize N) → R) (i : Fin (prismSize N)) : R :=
  ∑ j ∈ Finset.univ.filter (fun j => j.val ≤ i.val), f j

theorem prismIntegral_zero (f : Fin (prismSize N) → R) :
    prismIntegral f (prismZero N) = f (prismZero N) := by
  have he : Finset.univ.filter (fun j : Fin (prismSize N) => j.val ≤ (prismZero N).val) =
      {prismZero N} := by
    ext j
    simp [Fin.ext_iff, prismZero]
  rw [prismIntegral, he, Finset.sum_singleton]

theorem prismIntegral_sub (f : Fin (prismSize N) → R) (hf : ∑ j, f j = 0)
    (i : Fin (prismSize N)) : prismIntegral f i - prismIntegral f (prismPrev i) = f i := by
  by_cases hi : i.val = 0
  · have he : Finset.univ.filter (fun j : Fin (prismSize N) =>
        j.val ≤ (prismPrev i).val) = Finset.univ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, prismPrev_val,
        hi, ↓reduceIte]
      omega
    rw [show prismIntegral f (prismPrev i) = 0 by rw [prismIntegral, he, hf],
      show i = prismZero N from Fin.ext hi, prismIntegral_zero, sub_zero]
  · let T := Finset.univ.filter (fun j : Fin (prismSize N) => j.val ≤ (prismPrev i).val)
    have he : Finset.univ.filter (fun j : Fin (prismSize N) => j.val ≤ i.val) = insert i T := by
      ext j
      simp only [T, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.ext_iff, prismPrev_val, hi, ↓reduceIte]
      omega
    have hn : i ∉ T := by
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, prismPrev_val, hi, ↓reduceIte]
      omega
    rw [prismIntegral, he, Finset.sum_insert hn, prismIntegral, add_sub_cancel_right]

def prismOne (N : ℕ) : Fin (prismSize N) := ⟨1, by unfold prismSize; omega⟩

def prismSign (i : Fin (prismSize N)) (x : R) : R := if i.val % 2 = 0 then x else -x

theorem prismSign_involutive (i : Fin (prismSize N)) (x : R) :
    prismSign i (prismSign i x) = x := by
  unfold prismSign
  split <;> simp

def signedParameter (t : PrismParam N → R) (i : Fin (prismSize N)) : R :=
  if h : ¬ IsMissing N i ∧ i.val ≠ 1 then prismSign i (t (.inl ⟨i, h⟩)) else 0

def prismIncrement (t : PrismParam N → R) (u : R) (c : Fin 2) (i : Fin (prismSize N)) : R :=
  signedParameter t i - (if i = prismOne N then ∑ j, signedParameter t j else 0) +
    if IsMissing N i then (if c = 0 then u else 0) else 0

theorem sum_prismIncrement (t : PrismParam N → R) {u : R} (hu : N • u = 0) (c : Fin 2) :
    ∑ i, prismIncrement t u c i = 0 := by
  simp only [prismIncrement, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sub_self, zero_add]
  rw [← Finset.sum_filter, Finset.sum_const, card_isMissing]
  split <;> simp [hu]

def prismFlow (t : PrismParam N → R) (u : R) : PrismPoint N l → R
  | X1 => u
  | rung i => prismSign i.val (prismIncrement t u 0 i.val)
  | base c => t (.inr c)
  | edge c i =>
    prismIncrement t u c (prismZero N) - t (.inr c) - prismIntegral (prismIncrement t u c) i
  | _ => 0

theorem prismFlow_ofParam (t : PrismParam N → R) (u : R) (q : PrismParam N) :
    prismFlow (l := l) t u (ofParam q) = t q := by
  cases q with
  | inl i =>
    have hn : i.val ≠ prismOne N := fun h => i.property.2 (congrArg Fin.val h)
    simp [ofParam, prismFlow, prismIncrement, signedParameter, hn, i.property.1,
      i.property.2, prismSign_involutive]
  | inr c => rfl

theorem prismFlow_xVertex (t : PrismParam N → R) (u : R) (c : Fin 2) (i : Fin (prismSize N)) :
    prismFlow (l := l) t u (xVertex c i) = prismSign i (prismIncrement t u c i) := by
  by_cases hi : IsMissing N i
  · have hn : i ≠ prismOne N := by
      intro h
      rw [h] at hi
      simp [IsMissing, prismOne] at hi
    have hp : i.val % 2 = 0 := by unfold IsMissing at hi; omega
    simp [xVertex, hi, prismSign, hp, prismIncrement, signedParameter, hn]
    split <;> rfl
  · simp [xVertex, hi, prismFlow, prismIncrement]

theorem prismFlow_transfer (t : PrismParam N → R) (u : R) (c : Fin 2) :
    prismFlow (l := l) t u (base c) + prismFlow (l := l) t u (edge c (prismZero N)) = 0 := by
  rw [prismFlow, prismFlow, prismIntegral_zero]
  abel

theorem satisfiesPrismEquations_prismFlow (t : PrismParam N → R) {u : R} (hu : N • u = 0) :
    SatisfiesPrismEquations (prismFlow (l := l) t u) := by
  intro c i
  have he := prismIntegral_sub _ (sum_prismIncrement t hu c) i
  rw [prismFlow_xVertex, prismSign, prismFlow, prismFlow]
  split <;> rw [← he] <;> abel

end B0178
