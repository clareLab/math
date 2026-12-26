module

public import B0046.Lattice
public import Mathlib.Algebra.Ring.Rat
public import Mathlib.Data.Finset.Powerset
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace B0046

variable {n : ℕ}

theorem add_mem_momentSet {k : ℕ} {S : Family n} {y y' : {A : Finset (Fin n) // A.card < k} → ℤ}
    (hy : y ∈ momentSet k S) (hy' : y' ∈ momentSet k S) : y + y' ∈ momentSet k S := by
  obtain ⟨r, hr, hs, rfl⟩ := hy
  obtain ⟨r', hr', hs', rfl⟩ := hy'
  refine ⟨fun U => r U + r' U, hr.add hr', fun U t ht => ?_, rfl⟩
  by_cases h : r U t = 0
  · simp only [Pi.add_apply, h, zero_add] at ht
    exact hs' U t ht
  · exact hs U t h

theorem smul_mem_momentSet {k : ℕ} {S : Family n} {y : {A : Finset (Fin n) // A.card < k} → ℤ}
    (c : ℤ) (hy : y ∈ momentSet k S) : c • y ∈ momentSet k S := by
  obtain ⟨r, hr, hs, rfl⟩ := hy
  refine ⟨fun U t => c * r U t, hr.const_mul c, fun U t ht => hs U t (right_ne_zero_of_mul ht),
    ?_⟩
  funext A
  simp [moment]

def momentSpan (k : ℕ) (S : Family n) : Submodule ℚ ({A : Finset (Fin n) // A.card < k} → ℚ) :=
  Submodule.span ℚ ((fun y A => (y A : ℚ)) '' momentSet k S)

theorem exists_smul_of_mem_momentSpan {k : ℕ} {S : Family n}
    {v : {A : Finset (Fin n) // A.card < k} → ℚ} (hv : v ∈ momentSpan k S) :
    ∃ c : ℤ, c ≠ 0 ∧ ∃ y ∈ momentSet k S, ∀ A, (c : ℚ) * v A = y A := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨y, hy, rfl⟩ := hx
    exact ⟨1, one_ne_zero, y, hy, fun A => by simp⟩
  | zero =>
    refine ⟨1, one_ne_zero, 0, ⟨fun _ _ => 0, fun U W h _ => ?_, fun U t ht => absurd rfl ht, rfl⟩,
      fun A => by simp⟩
    funext u
    simp [marginal]
  | add x x' _ _ ih ih' =>
    obtain ⟨c, hc, y, hy, e⟩ := ih
    obtain ⟨c', hc', y', hy', e'⟩ := ih'
    refine ⟨c * c', mul_ne_zero hc hc', c' • y + c • y',
      add_mem_momentSet (smul_mem_momentSet c' hy) (smul_mem_momentSet c hy'), fun A => ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    linear_combination (c' : ℚ) * e A + (c : ℚ) * e' A
  | smul q x _ ih =>
    obtain ⟨c, hc, y, hy, e⟩ := ih
    refine ⟨c * q.den, mul_ne_zero hc (by exact_mod_cast q.den_nz), q.num • y,
      smul_mem_momentSet q.num hy, fun A => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul]
    push_cast
    linear_combination ((q.den : ℚ) * q) * e A + (y A : ℚ) * Rat.mul_den_eq_num q

theorem momentSpan_lt {k : ℕ} {S S' : Family n} (h : Subfamily S S')
    (hn : ¬ momentSet k S' ⊆ momentSet k S) : momentSpan k S < momentSpan k S' := by
  refine lt_of_le_of_ne (Submodule.span_mono (Set.image_mono fun _ ⟨r, hr, hs, hm⟩ =>
    ⟨r, hr, fun U t ht => h U t (hs U t ht), hm⟩)) fun e => hn fun y hy => ?_
  have hv : (fun A => (y A : ℚ)) ∈ momentSpan k S := e ▸ Submodule.subset_span ⟨y, hy, rfl⟩
  obtain ⟨c, hc, y', hy', e'⟩ := exists_smul_of_mem_momentSpan hv
  have hcy : c • y = y' := funext fun A => by
    simp only [Pi.smul_apply, smul_eq_mul]
    exact_mod_cast e' A
  exact mem_momentSet_of_smul hc (hcy ▸ hy')

theorem card_finset_card_lt (n k : ℕ) :
    Fintype.card {A : Finset (Fin n) // A.card < k} = ∑ j ∈ Finset.range k, n.choose j := by
  classical
  rw [Fintype.card_subtype, Finset.card_eq_sum_card_fiberwise (f := Finset.card)
    (t := Finset.range k) fun A hA => by simpa using hA]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j < k := Finset.mem_range.1 hj
  have e : (Finset.univ.filter fun A : Finset (Fin n) => A.card < k).filter
      (fun A => A.card = j) = Finset.powersetCard j Finset.univ := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
      Finset.subset_univ]
    omega
  rw [e, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

theorem finrank_momentSpan_le (k : ℕ) (S : Family n) :
    Module.finrank ℚ (momentSpan k S) ≤ ∑ j ∈ Finset.range k, n.choose j :=
  (Submodule.finrank_le _).trans (by rw [Module.finrank_fintype_fun_eq_card, card_finset_card_lt])

theorem stable_of_step {k : ℕ} (Φ : Family n → Family n)
    (hsub : ∀ T, Subfamily (Φ T) (integerFilter k T))
    (hfix : ∀ T, (∀ U s, Φ T U s → IntegerExtendable k (Φ T) U s) → Φ (Φ T) = Φ T)
    (S : ℕ → Family n) (hS : ∀ r, S (r + 1) = Φ (S r)) :
    ∀ r, ∑ j ∈ Finset.range k, n.choose j + 1 ≤ r →
      S r = S (∑ j ∈ Finset.range k, n.choose j + 1) := by
  set D := ∑ j ∈ Finset.range k, n.choose j
  have hdec : ∀ r, Subfamily (S (r + 1)) (S r) := fun r U s h => by
    rw [hS] at h
    exact (hsub (S r) U s h).1
  have hstep : ∀ r, S (r + 1 + 1) ≠ S (r + 1) →
      Module.finrank ℚ (momentSpan k (S (r + 1))) <
        Module.finrank ℚ (momentSpan k (S r)) := by
    intro r hne
    apply Submodule.finrank_lt_finrank_of_lt
    apply momentSpan_lt (hdec r)
    intro hL
    apply hne
    rw [hS (r + 1), hS r]
    apply hfix
    intro U s hs
    rw [← hS r] at hs ⊢
    exact integerExtendable_lift hL hs (hsub (S r) U s (hS r ▸ hs)).2
  have hex : ∃ r₀, r₀ ≤ D + 1 ∧ S (r₀ + 1) = S r₀ := by
    by_contra hno
    push Not at hno
    have key : ∀ m, m ≤ D + 1 → Module.finrank ℚ (momentSpan k (S m)) + m ≤
        Module.finrank ℚ (momentSpan k (S 0)) := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        have h1 := hstep m (hno (m + 1) hm)
        have h2 := ih (by omega)
        omega
    have h3 := key (D + 1) le_rfl
    have h4 := finrank_momentSpan_le k (S 0)
    omega
  obtain ⟨r₀, h2, h3⟩ := hex
  have hconst : ∀ r, r₀ ≤ r → S r = S r₀ := by
    intro r hr
    induction r, hr using Nat.le_induction with
    | base => rfl
    | succ m _ ih => rw [hS, ih, ← hS, h3]
  intro r hr
  rw [hconst r (by omega), hconst (D + 1) h2]

end B0046
