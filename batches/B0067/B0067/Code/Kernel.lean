module

public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Data.Fintype.Pi

@[expose] public section

namespace B0067

open Matrix

def IsRowReduction {k : ℕ} {J : Type} [Fintype J] (G : Matrix (Fin k) J (ZMod 3))
    (X : J → Prop) (U V : Matrix (Fin k) (Fin k) (ZMod 3)) (r : ℕ) (p : Fin k → J) : Prop :=
  r ≤ k ∧ (∀ a b, (U * V) a b = if a = b then 1 else 0) ∧
    (∀ a b, (V * U) a b = if a = b then 1 else 0) ∧ (∀ b : Fin k, b.val < r → X (p b)) ∧
    (∀ a b : Fin k, b.val < r → (U * G) a (p b) = if a = b then 1 else 0) ∧
    ∀ a : Fin k, r ≤ a.val → ∀ j, X j → (U * G) a j = 0

instance decIsRowReduction {k : ℕ} {J : Type} [Fintype J] (G : Matrix (Fin k) J (ZMod 3))
    (X : J → Prop) [DecidablePred X] (U V : Matrix (Fin k) (Fin k) (ZMod 3)) (r : ℕ)
    (p : Fin k → J) : Decidable (IsRowReduction G X U V r p) :=
  inferInstanceAs (Decidable (r ≤ k ∧ (∀ a b, (U * V) a b = if a = b then 1 else 0) ∧
    (∀ a b, (V * U) a b = if a = b then 1 else 0) ∧ (∀ b : Fin k, b.val < r → X (p b)) ∧
    (∀ a b : Fin k, b.val < r → (U * G) a (p b) = if a = b then 1 else 0) ∧
    ∀ a : Fin k, r ≤ a.val → ∀ j, X j → (U * G) a j = 0))

theorem card_vanish_below (k r : ℕ) (hr : r ≤ k) :
    (Finset.univ.filter fun μ : Fin k → ZMod 3 => ∀ a : Fin k, a.val < r → μ a = 0).card =
      3 ^ (k - r) := by
  rw [← Fintype.card_subtype]
  let e : {μ : Fin k → ZMod 3 // ∀ a : Fin k, a.val < r → μ a = 0} ≃
      ((a : Fin k) → {c : ZMod 3 // a.val < r → c = 0}) :=
    { toFun := fun μ a => ⟨μ.1 a, μ.2 a⟩
      invFun := fun ν => ⟨fun a => (ν a).1, fun a => (ν a).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h : ∀ a : Fin k,
      Fintype.card {c : ZMod 3 // a.val < r → c = 0} = if a.val < r then 1 else 3 := by
    intro a
    by_cases ha : a.val < r
    · simp only [ha, ↓reduceIte]
      decide
    · simp only [ha, ↓reduceIte]
      decide
  rw [Fintype.card_congr e, Fintype.card_pi, Finset.prod_congr rfl fun a _ => h a,
    Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  congr 1
  have h1 : (Finset.univ.filter fun a : Fin k => a.val < r).card = r := by
    rw [Fin.card_filter_val_lt]
    omega
  have h2 := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun a : Fin k => a.val < r)
  rw [h1, Finset.card_univ, Fintype.card_fin] at h2
  omega

theorem card_vecMul_vanish {k : ℕ} {J : Type} [Fintype J] (G : Matrix (Fin k) J (ZMod 3))
    (X : J → Prop) [DecidablePred X] {U V : Matrix (Fin k) (Fin k) (ZMod 3)} {r : ℕ}
    {p : Fin k → J} (h : IsRowReduction G X U V r p) :
    (Finset.univ.filter fun l : Fin k → ZMod 3 => ∀ j, X j → (l ᵥ* G) j = 0).card =
      3 ^ (k - r) := by
  obtain ⟨hr, hUV, hVU, hp, hpiv, hzero⟩ := h
  have eUV : U * V = 1 := by
    ext a b
    rw [hUV, Matrix.one_apply]
  have eVU : V * U = 1 := by
    ext a b
    rw [hVU, Matrix.one_apply]
  rw [← card_vanish_below k r hr]
  refine Finset.card_nbij' (fun l => l ᵥ* V) (fun μ => μ ᵥ* U) ?_ ?_ ?_ ?_
  · intro l hl
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hl ⊢
    intro b hb
    have hcol : ∀ a, (U * G) a (p b) = if a = b then 1 else 0 := fun a => hpiv a b hb
    have e1 : (l ᵥ* V) ᵥ* (U * G) = l ᵥ* G := by
      rw [← Matrix.vecMul_vecMul, Matrix.vecMul_vecMul l V U, eVU, Matrix.vecMul_one]
    have e2 : ((l ᵥ* V) ᵥ* (U * G)) (p b) = (l ᵥ* V) b := by
      simp [Matrix.vecMul, dotProduct, hcol]
    rw [← e2, e1]
    exact hl _ (hp b hb)
  · intro μ hμ
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hμ ⊢
    intro j hj
    rw [Matrix.vecMul_vecMul]
    simp only [Matrix.vecMul, dotProduct]
    refine Finset.sum_eq_zero fun a _ => ?_
    by_cases ha : a.val < r
    · rw [hμ a ha, zero_mul]
    · rw [hzero a (Nat.le_of_not_lt ha) j hj, mul_zero]
  · intro l _
    simp only
    rw [Matrix.vecMul_vecMul, eVU, Matrix.vecMul_one]
  · intro μ _
    simp only
    rw [Matrix.vecMul_vecMul, eUV, Matrix.vecMul_one]

def IsCodeword {k : ℕ} {J : Type} [Fintype J] (G : Matrix (Fin k) J (ZMod 3))
    (t : J → ZMod 3) : Prop :=
  ∃ l : Fin k → ZMod 3, l ᵥ* G = t

instance decIsCodeword {k : ℕ} {J : Type} [Fintype J] [DecidableEq J]
    (G : Matrix (Fin k) J (ZMod 3)) : DecidablePred (IsCodeword G) := fun t =>
  inferInstanceAs (Decidable (∃ l : Fin k → ZMod 3, l ᵥ* G = t))

theorem isCodeword_zero {k : ℕ} {J : Type} [Fintype J] (G : Matrix (Fin k) J (ZMod 3)) :
    IsCodeword G 0 :=
  ⟨0, Matrix.zero_vecMul G⟩

theorem isCodeword_sub {k : ℕ} {J : Type} [Fintype J] (G : Matrix (Fin k) J (ZMod 3))
    {t t' : J → ZMod 3} (ht : IsCodeword G t) (ht' : IsCodeword G t') : IsCodeword G (t - t') := by
  obtain ⟨l, rfl⟩ := ht
  obtain ⟨l', rfl⟩ := ht'
  exact ⟨l - l', Matrix.sub_vecMul G l l'⟩

theorem vecMul_injective {k r : ℕ} {J : Type} [Fintype J] (G : Matrix (Fin k) J (ZMod 3))
    {U V : Matrix (Fin k) (Fin k) (ZMod 3)} {p : Fin k → J}
    (h : IsRowReduction G (fun _ => True) U V r p) (hr : r = k) :
    Function.Injective fun l : Fin k → ZMod 3 => l ᵥ* G := by
  have hc := card_vecMul_vanish G (fun _ => True) h
  rw [hr, Nat.sub_self, pow_zero] at hc
  have h0 : ∀ m : Fin k → ZMod 3, m ᵥ* G = 0 → m = 0 := by
    intro m hm
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc
    have h1 : m ∈ (Finset.univ.filter fun l : Fin k → ZMod 3 => ∀ j, True → (l ᵥ* G) j = 0) := by
      simp [hm]
    have h2 : (0 : Fin k → ZMod 3) ∈
        (Finset.univ.filter fun l : Fin k → ZMod 3 => ∀ j, True → (l ᵥ* G) j = 0) := by
      simp [Matrix.zero_vecMul]
    rw [ha, Finset.mem_singleton] at h1 h2
    rw [h1, h2]
  intro l l' hll
  have hll' : l ᵥ* G = l' ᵥ* G := hll
  exact sub_eq_zero.mp (h0 (l - l') (by rw [Matrix.sub_vecMul, hll', sub_self]))

theorem card_codeword_vanish {k : ℕ} {J : Type} [Fintype J] [DecidableEq J]
    (G : Matrix (Fin k) J (ZMod 3)) (hG : Function.Injective fun l : Fin k → ZMod 3 => l ᵥ* G)
    (X : J → Prop) [DecidablePred X] :
    (Finset.univ.filter fun t => IsCodeword G t ∧ ∀ j, X j → t j = 0).card =
      (Finset.univ.filter fun l : Fin k → ZMod 3 => ∀ j, X j → (l ᵥ* G) j = 0).card := by
  rw [← Finset.card_image_of_injective
    (Finset.univ.filter fun l : Fin k → ZMod 3 => ∀ j, X j → (l ᵥ* G) j = 0) hG]
  congr 1
  apply Finset.ext
  intro t
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro ⟨⟨l, rfl⟩, ht⟩
    exact ⟨l, ht, rfl⟩
  · rintro ⟨l, hl, rfl⟩
    exact ⟨⟨l, rfl⟩, hl⟩

end B0067
