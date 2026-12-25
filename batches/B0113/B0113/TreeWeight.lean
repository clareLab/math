module

public import B0113.Moment
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

namespace B0113

open Finset

section Extension

variable {h w t B E : ℕ}

def extensions (t k n : ℕ) (u : Word (Fin h)) : Finset (Word (Fin h)) :=
  univ.filter fun x => ∀ m : Fin h, ¬ (t * k ≤ m.val ∧ m.val < t * (k + n)) → x m = u m

def batchCount (h t k n : ℕ) : ℕ :=
  (univ.filter fun ν : Fin h => t * k ≤ ν.val ∧ ν.val < t * (k + n)).card

def corruptedCount (t B : ℕ) (Λ : (Fin h ⊕ Fin w) × Fin E → Fin h → ZMod 2)
    (G : Finset (Fin h × Address B E)) (σ : Fin h × Word (Fin h) → Word (Fin E))
    (x : Word (Fin h)) : ℕ :=
  (univ.filter fun ν : Fin h => (ν, (queryAddress t B Λ σ ν x : Address B E)) ∈ G).card

def cleanCount (t B : ℕ) (Λ : (Fin h ⊕ Fin w) × Fin E → Fin h → ZMod 2)
    (G : Finset (Fin h × Address B E)) (σ : Fin h × Word (Fin h) → Word (Fin E))
    (x : Word (Fin h)) : ℕ :=
  (univ.filter fun ν : Fin h => (ν, (queryAddress t B Λ σ ν x : Address B E)) ∉ G).card

theorem cleanCount_add_corruptedCount (Λ : (Fin h ⊕ Fin w) × Fin E → Fin h → ZMod 2)
    (G : Finset (Fin h × Address B E)) (σ : Fin h × Word (Fin h) → Word (Fin E))
    (x : Word (Fin h)) : cleanCount t B Λ G σ x + corruptedCount t B Λ G σ x = h := by
  unfold cleanCount corruptedCount
  rw [add_comm, card_filter_add_card_filter_not, card_univ, Fintype.card_fin]

theorem extensions_zero (k : ℕ) (u : Word (Fin h)) : extensions t k 0 u = {u} := by
  ext x
  simp only [extensions, mem_filter, mem_univ, true_and, mem_singleton, Nat.add_zero]
  constructor
  · intro hx
    funext m
    exact hx m fun hm => by omega
  · rintro rfl m _
    rfl

theorem extensions_succ (k n : ℕ) (u : Word (Fin h)) :
    extensions t k (n + 1) u = (univ : Finset (BatchIndex h t k → Bool)).biUnion
      fun γ => extensions t (k + 1) n (setBatch t k u γ) := by
  have e1 : t * (k + (n + 1)) = t * (k + 1) + t * n := by ring
  have e2 : t * (k + 1 + n) = t * (k + 1) + t * n := by ring
  have e3 : t * (k + 1) = t * k + t := by ring
  ext x
  simp only [extensions, mem_filter, mem_univ, true_and, mem_biUnion]
  rw [e1, e2]
  constructor
  · intro hx
    refine ⟨fun i => x i.1, fun m hm => ?_⟩
    simp only [setBatch]
    split_ifs with hb
    · rfl
    · exact hx m (by omega)
  · rintro ⟨γ, hγ⟩ m hm
    rw [hγ m (by omega)]
    simp only [setBatch]
    rw [dite_eq_right (by omega)]

theorem extensions_disjoint {k n : ℕ} (u : Word (Fin h)) {γ γ' : BatchIndex h t k → Bool}
    (hγ : γ ≠ γ') : Disjoint (extensions t (k + 1) n (setBatch t k u γ))
      (extensions t (k + 1) n (setBatch t k u γ')) := by
  rw [disjoint_left]
  intro x hx hx'
  simp only [extensions, mem_filter, mem_univ, true_and] at hx hx'
  obtain ⟨i, hi⟩ : ∃ i, γ i ≠ γ' i := by
    by_contra hc
    push Not at hc
    exact hγ (funext hc)
  have hn : ¬ (t * (k + 1) ≤ i.1.val ∧ i.1.val < t * (k + 1 + n)) := fun hc => by
    have := i.2.2
    omega
  have e1 := hx i.1 hn
  have e2 := hx' i.1 hn
  simp only [setBatch, dite_eq_left i.2] at e1 e2
  exact hi (e1.symm.trans e2)

theorem batchCount_succ (k n : ℕ) :
    batchCount h t k (n + 1) = batchCount h t k 1 + batchCount h t (k + 1) n := by
  unfold batchCount
  rw [← card_union_of_disjoint]
  · congr 1
    ext ν
    simp only [mem_filter, mem_univ, true_and, mem_union]
    have e1 : t * (k + (n + 1)) = t * (k + 1) + t * n := by ring
    have e2 : t * (k + 1 + n) = t * (k + 1) + t * n := by ring
    have e3 : t * (k + 1) = t * k + t := by ring
    rw [e1, e2]
    omega
  · rw [disjoint_left]
    intro ν h1 h2
    simp only [mem_filter, mem_univ, true_and] at h1 h2
    omega

theorem rangeHits_zero (Λ : (Fin h ⊕ Fin w) × Fin E → Fin h → ZMod 2)
    (G : Finset (Fin h × Address B E)) (σ : Fin h × Word (Fin h) → Word (Fin E)) (k : ℕ)
    (x : Word (Fin h)) : rangeHits t B Λ G σ k 0 x = 0 := by
  unfold rangeHits
  rw [card_eq_zero, filter_eq_empty_iff]
  intro ν _ hν
  rw [Nat.add_zero] at hν
  omega

theorem rangeHits_succ (Λ : (Fin h ⊕ Fin w) × Fin E → Fin h → ZMod 2)
    (G : Finset (Fin h × Address B E)) (σ : Fin h × Word (Fin h) → Word (Fin E)) (k n : ℕ)
    (x : Word (Fin h)) : rangeHits t B Λ G σ k (n + 1) x =
      rangeHits t B Λ G σ k 1 x + rangeHits t B Λ G σ (k + 1) n x := by
  unfold rangeHits
  rw [← card_union_of_disjoint]
  · congr 1
    ext ν
    simp only [mem_filter, mem_univ, true_and, mem_union]
    have e1 : t * (k + (n + 1)) = t * (k + 1) + t * n := by ring
    have e2 : t * (k + 1 + n) = t * (k + 1) + t * n := by ring
    have e3 : t * (k + 1) = t * k + t := by ring
    rw [e1, e2]
    constructor
    · rintro ⟨h1, h2, h3⟩
      by_cases h4 : ν.val < t * (k + 1)
      · exact Or.inl ⟨h1, h4, h3⟩
      · exact Or.inr ⟨by omega, h2, h3⟩
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · exact ⟨h1, by omega, h3⟩
      · exact ⟨by omega, h2, h3⟩
  · rw [disjoint_left]
    intro ν h1 h2
    simp only [mem_filter, mem_univ, true_and] at h1 h2
    omega

theorem rangeHits_one_of_agree (Λ : (Fin h ⊕ Fin w) × Fin E → Fin h → ZMod 2)
    (G : Finset (Fin h × Address B E)) (σ : Fin h × Word (Fin h) → Word (Fin E)) (k : ℕ)
    {x u : Word (Fin h)} (hxu : ∀ m : Fin h, m.val < t * k → x m = u m) :
    rangeHits t B Λ G σ k 1 x = rangeHits t B Λ G σ k 1 u := by
  unfold rangeHits
  congr 1
  refine Finset.filter_congr fun ν _ => and_congr_right fun h1 => and_congr_right fun h2 => ?_
  have hga : (queryAddress t B Λ σ ν x : Address B E) = queryAddress t B Λ σ ν u :=
    queryAddress_congr Λ σ ν fun m hm => hxu m (by rw [batchStart_eq h1 h2] at hm; exact hm)
  rw [hga]

theorem pathWeight_mul_eq (Λ : (Fin h ⊕ Fin w) × Fin E → Fin h → ZMod 2)
    (G : Finset (Fin h × Address B E)) (σ : Fin h × Word (Fin h) → Word (Fin E)) (n : ℕ) :
    ∀ k u, pathWeight t B Λ G n k u σ * 2 ^ batchCount h t k n =
      ∑ x ∈ extensions t k n u, (2 : ℝ) ^ rangeHits t B Λ G σ k n x := by
  induction n with
  | zero =>
    intro k u
    have hb : batchCount h t k 0 = 0 := by
      unfold batchCount
      rw [card_eq_zero, filter_eq_empty_iff]
      intro ν _ hν
      rw [Nat.add_zero] at hν
      omega
    rw [extensions_zero, sum_singleton, rangeHits_zero, hb]
    simp [pathWeight]
  | succ n ih =>
    intro k u
    have hcard : (Fintype.card (BatchIndex h t k → Bool) : ℝ) = 2 ^ batchCount h t k 1 := by
      rw [Fintype.card_fun, Fintype.card_bool, card_batchIndex]
      norm_cast
    have hagree : ∀ γ, ∀ x ∈ extensions t (k + 1) n (setBatch t k u γ),
        rangeHits t B Λ G σ k (n + 1) x =
          rangeHits t B Λ G σ k 1 u + rangeHits t B Λ G σ (k + 1) n x := by
      intro γ x hx
      rw [rangeHits_succ, rangeHits_one_of_agree Λ G σ k (u := u)]
      intro m hm
      simp only [extensions, mem_filter, mem_univ, true_and] at hx
      have e3 : t * (k + 1) = t * k + t := by ring
      rw [hx m (fun hm' => by omega)]
      simp only [setBatch]
      rw [dite_eq_right (fun hm' => by omega)]
    have hS : (∑ γ, pathWeight t B Λ G n (k + 1) (setBatch t k u γ) σ) *
        2 ^ batchCount h t (k + 1) n =
        ∑ γ : BatchIndex h t k → Bool, ∑ x ∈ extensions t (k + 1) n (setBatch t k u γ),
          (2 : ℝ) ^ rangeHits t B Λ G σ (k + 1) n x := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun γ _ => ih (k + 1) _
    have hR : ∑ γ : BatchIndex h t k → Bool, ∑ x ∈ extensions t (k + 1) n (setBatch t k u γ),
        (2 : ℝ) ^ rangeHits t B Λ G σ k (n + 1) x =
        2 ^ rangeHits t B Λ G σ k 1 u * ∑ γ : BatchIndex h t k → Bool,
          ∑ x ∈ extensions t (k + 1) n (setBatch t k u γ),
            (2 : ℝ) ^ rangeHits t B Λ G σ (k + 1) n x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun γ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [hagree γ x hx, pow_add]
    rw [extensions_succ, sum_biUnion fun γ _ γ' _ hne => extensions_disjoint u hne, hR, ← hS]
    show 2 ^ rangeHits t B Λ G σ k 1 u *
        ((∑ γ, pathWeight t B Λ G n (k + 1) (setBatch t k u γ) σ) /
          Fintype.card (BatchIndex h t k → Bool)) * 2 ^ batchCount h t k (n + 1) = _
    rw [hcard, batchCount_succ (h := h) (t := t) k n, pow_add]
    have h2 : (2 : ℝ) ^ batchCount h t k 1 ≠ 0 := by positivity
    calc (2 : ℝ) ^ rangeHits t B Λ G σ k 1 u *
          ((∑ γ, pathWeight t B Λ G n (k + 1) (setBatch t k u γ) σ) / 2 ^ batchCount h t k 1) *
            (2 ^ batchCount h t k 1 * 2 ^ batchCount h t (k + 1) n)
        = 2 ^ rangeHits t B Λ G σ k 1 u *
          ((∑ γ, pathWeight t B Λ G n (k + 1) (setBatch t k u γ) σ) / 2 ^ batchCount h t k 1 *
            2 ^ batchCount h t k 1) * 2 ^ batchCount h t (k + 1) n := by ring
      _ = _ := by rw [div_mul_cancel₀ _ h2]; ring

theorem pathWeight_eq_sum (Λ : (Fin h ⊕ Fin w) × Fin E → Fin h → ZMod 2)
    (G : Finset (Fin h × Address B E)) (σ : Fin h × Word (Fin h) → Word (Fin E)) {s : ℕ}
    (hs : h ≤ t * s) (u : Word (Fin h)) :
    pathWeight t B Λ G s 0 u σ = ∑ x, ((2 : ℝ) ^ cleanCount t B Λ G σ x)⁻¹ := by
  have key := pathWeight_mul_eq (t := t) Λ G σ s 0 u
  have hall : ∀ ν : Fin h, t * 0 ≤ ν.val ∧ ν.val < t * (0 + s) := fun ν => by
    have := ν.isLt
    rw [Nat.zero_add]
    exact ⟨by simp, by omega⟩
  have hb : batchCount h t 0 s = h := by
    unfold batchCount
    rw [filter_true_of_mem fun ν _ => hall ν, card_univ, Fintype.card_fin]
  have he : extensions t 0 s u = univ := by
    rw [extensions, filter_true_of_mem]
    intro x _ m hm
    exact absurd (hall m) hm
  have hr : ∀ x, rangeHits t B Λ G σ 0 s x = corruptedCount t B Λ G σ x := by
    intro x
    unfold rangeHits corruptedCount
    congr 1
    exact Finset.filter_congr fun ν _ => by
      simp only [(hall ν).1, (hall ν).2, true_and]
  rw [hb, he] at key
  simp only [hr] at key
  have h2 : (0 : ℝ) < 2 ^ h := by positivity
  rw [← eq_div_iff h2.ne'] at key
  rw [key, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hsum := cleanCount_add_corruptedCount (t := t) Λ G σ x
  have hp : (2 : ℝ) ^ h = 2 ^ cleanCount t B Λ G σ x * 2 ^ corruptedCount t B Λ G σ x := by
    rw [← pow_add, hsum]
  rw [hp]
  have h3 : (0 : ℝ) < 2 ^ corruptedCount t B Λ G σ x := by positivity
  have h4 : (0 : ℝ) < 2 ^ cleanCount t B Λ G σ x := by positivity
  field_simp

end Extension

section Markov

theorem card_mul_pow_le_sum {α : Type} [Fintype α] (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) {T : ℝ}
    (hT : 0 ≤ T) (K : ℕ) :
    ((univ.filter fun a => T < f a).card : ℝ) * T ^ K ≤ ∑ a, f a ^ K := by
  calc ((univ.filter fun a => T < f a).card : ℝ) * T ^ K
      = ∑ a ∈ univ.filter fun a => T < f a, T ^ K := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ a ∈ univ.filter fun a => T < f a, f a ^ K :=
        Finset.sum_le_sum fun a ha => pow_le_pow_left₀ hT (mem_filter.mp ha).2.le K
    _ ≤ ∑ a, f a ^ K := Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        fun a _ _ => pow_nonneg (hf a) K

theorem card_small_finsets_le {α : Type} [Fintype α] [DecidableEq α] (m : ℕ) :
    (univ.filter fun G : Finset α => G.card ≤ m).card ≤ (Fintype.card α + 1) ^ m := by
  let Φ : (Fin m → Option α) → Finset α := fun f => univ.biUnion fun i => (f i).toFinset
  have hsub : (univ.filter fun G : Finset α => G.card ≤ m) ⊆ univ.image Φ := by
    intro G hG
    rw [mem_filter] at hG
    let e := G.equivFin
    refine mem_image.mpr ⟨fun i => if hi : i.val < G.card then some (e.symm ⟨i.val, hi⟩).1
      else none, mem_univ _, ?_⟩
    ext a
    simp only [Φ, mem_biUnion, mem_univ, true_and]
    constructor
    · rintro ⟨i, hi⟩
      by_cases h1 : i.val < G.card
      · simp only [h1, dite_eq_left, Option.toFinset_some, mem_singleton] at hi
        rw [hi]
        exact (e.symm ⟨i.val, h1⟩).2
      · simp [h1] at hi
    · intro ha
      refine ⟨⟨(e ⟨a, ha⟩).val, lt_of_lt_of_le (e ⟨a, ha⟩).isLt hG.2⟩, ?_⟩
      simp only [(e ⟨a, ha⟩).isLt, dite_eq_left, Fin.eta, Equiv.symm_apply_apply,
        Option.toFinset_some, mem_singleton]
  calc _ ≤ (univ.image Φ).card := card_le_card hsub
    _ ≤ (univ : Finset (Fin m → Option α)).card := card_image_le
    _ = (Fintype.card α + 1) ^ m := by
        rw [card_univ, Fintype.card_fun, Fintype.card_option, Fintype.card_fin]

theorem growth_le_two {p : ℝ} (hp : 0 ≤ p) {t s : ℕ} (hs : (2 * t + 4) * s * p ≤ 1 / 2) :
    ((1 + 2 * p) ^ t * (1 + 4 * p)) ^ s ≤ 2 := by
  have h1 : 1 + 2 * p ≤ Real.exp (2 * p) := by linarith [Real.add_one_le_exp (2 * p)]
  have h2 : 1 + 4 * p ≤ Real.exp (4 * p) := by linarith [Real.add_one_le_exp (4 * p)]
  have h0 : (0 : ℝ) ≤ (1 + 2 * p) ^ t * (1 + 4 * p) := by positivity
  have h3 : (1 + 2 * p) ^ t * (1 + 4 * p) ≤ Real.exp (2 * p) ^ t * Real.exp (4 * p) :=
    mul_le_mul (pow_le_pow_left₀ (by linarith) h1 t) h2 (by linarith) (by positivity)
  have h4 : (Real.exp (2 * p) ^ t * Real.exp (4 * p)) ^ s =
      Real.exp ((2 * t + 4) * s * p) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_nat_mul]
    congr 1
    ring
  have h5 : Real.exp ((2 * t + 4) * s * p) ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr hs
  have h6 : Real.exp (1 / 2) ≤ 2 := by
    have := Real.exp_one_lt_d9
    have e : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
      rw [← Real.exp_add]
      norm_num
    nlinarith [Real.exp_pos (1 / 2)]
  calc ((1 + 2 * p) ^ t * (1 + 4 * p)) ^ s ≤ (Real.exp (2 * p) ^ t * Real.exp (4 * p)) ^ s :=
        pow_le_pow_left₀ h0 h3 s
    _ ≤ 2 := by rw [h4]; linarith

end Markov

end B0113
