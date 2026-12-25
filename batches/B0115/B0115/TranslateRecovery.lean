module

public import B0115.Collision

@[expose] public section

namespace B0115

open B0057 B0057.Statements Finset Statements
open scoped BigOperators Classical

variable {p q : ℕ} [hp : Fact p.Prime] [NeZero q]

theorem card_filter_not_eq_mul_expect {α : Type*} [Fintype α] [Nonempty α] (P : α → Prop) :
    ((univ.filter fun a => ¬ P a).card : ℝ) =
      Fintype.card α * 𝔼 a, (if P a then (0 : ℝ) else 1) := by
  have hS : ∑ a : α, (if P a then (0 : ℝ) else 1) = ((univ.filter fun a => ¬ P a).card : ℝ) := by
    rw [sum_ite, sum_const_zero, zero_add, sum_const, nsmul_eq_mul, mul_one]
  have hc : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [Fintype.expect_eq_sum_div_card, hS]
  field_simp

theorem expect_not_linearIndependent_prefix_le (hpq : p ∣ q) {M₀ M n : ℕ} (hM : M₀ ≤ M) :
    𝔼 h : Fin M → Fin n → ZMod q, (if LinearIndependent (ZMod p)
        (fun i => reduceVector p hpq (h (Fin.castLE hM i))) then (0 : ℝ) else 1) ≤
      M₀ * p ^ M₀ / p ^ n := by
  let φ : (Fin M → Fin n → ZMod q) →+ (Fin M₀ → Fin n → ZMod p) :=
    { toFun := fun h i => reduceVector p hpq (h (Fin.castLE hM i))
      map_zero' := by
        funext i j
        simp [reduceVector]
      map_add' := fun h h' => by
        funext i j
        exact map_add (ZMod.castHom hpq (ZMod p)) _ _ }
  have hsurj : Function.Surjective φ := by
    intro v
    refine ⟨fun i j => if hi : i.val < M₀ then ((v ⟨i.val, hi⟩ j).val : ZMod q) else 0, ?_⟩
    funext i j
    have hi : (Fin.castLE hM i).val < M₀ := i.isLt
    simp only [φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, reduceVector, dite_eq_left hi, map_natCast,
      ZMod.natCast_zmod_val]
    rfl
  have e := expect_comp_surjective φ hsurj
    (fun v => if LinearIndependent (ZMod p) v then (0 : ℝ) else 1)
  calc _ = 𝔼 h : Fin M → Fin n → ZMod q,
        (if LinearIndependent (ZMod p) (φ h) then (0 : ℝ) else 1) := rfl
    _ = _ := e
    _ ≤ _ := expect_not_linearIndependent_le p n M₀

variable (R : AffineInvariantFamily q (ResidueTriple p))

theorem card_not_translateRecovery_le {e k : ℕ} (hq : q = p ^ e) (hpq : p ∣ q) (hk : 1 ≤ k)
    (Λ : Set (ZMod q)) {M₀ M n : ℕ} (hM : M₀ ≤ M)
    (hnorm : ∀ d : Fin n → ZMod q, d ≠ 0 → ∃ c ∈ Λ, ∃ d' : Fin n → ZMod q,
      reduceVector p hpq d' ≠ 0 ∧ d = c • d')
    (htest : ∀ (N : ℕ) (σ : Fin N) (S : Finset (Fin N)), σ ∉ S → S.card + 1 = k → ∀ c ∈ Λ,
      ∃ G : (Fin N → ZMod q) → ZMod (p ^ 2),
        (fun t => ((0, 0, G t) : ResidueTriple p)) ∈ R.carrier N ∧
        ∀ T : Finset (Fin N), σ ∉ T →
          G (c • Pi.single σ 1 + ∑ j ∈ T, Pi.single j 1) - G (∑ j ∈ T, Pi.single j 1) =
            if S ⊆ T then (p : ZMod (p ^ 2)) else 0) :
    ((univ.filter fun Vh : R.carrier n × (Fin M → Fin n → ZMod q) => ¬ TranslateRecovery
        (fun x => (AddCircle.toCircle
          (phase p ((Vh.1 : (Fin n → ZMod q) → ResidueTriple p) x)) : ℂ)) Vh.2).card : ℝ) ≤
      ((M₀ : ℝ) * p ^ M₀ / p ^ n + (q : ℝ) ^ (2 * n) / p ^ ((M₀ - 1).choose (k - 1))) *
        (Fintype.card (R.carrier n) * Fintype.card (Fin M → Fin n → ZMod q)) := by
  set C := (M₀ - 1).choose (k - 1) with hC
  set cG := (Fintype.card (R.carrier n) : ℝ) with hcG
  set cH := (Fintype.card (Fin M → Fin n → ZMod q) : ℝ) with hcH
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hX : Fintype.card (Fin n → ZMod q) = q ^ n := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hsub : (univ.filter fun Vh : R.carrier n × (Fin M → Fin n → ZMod q) =>
      ¬ TranslateRecovery (fun x => (AddCircle.toCircle
        (phase p ((Vh.1 : (Fin n → ZMod q) → ResidueTriple p) x)) : ℂ)) Vh.2) ⊆
      (univ.filter fun Vh : R.carrier n × (Fin M → Fin n → ZMod q) => ¬ LinearIndependent (ZMod p)
        (fun i => reduceVector p hpq (Vh.2 (Fin.castLE hM i)))) ∪
      (univ.filter fun Vh : R.carrier n × (Fin M → Fin n → ZMod q) => LinearIndependent (ZMod p)
        (fun i => reduceVector p hpq (Vh.2 (Fin.castLE hM i))) ∧
        ∃ x y : Fin n → ZMod q, x ≠ y ∧ ∀ a : Fin M₀ → ZMod q,
          phase p ((Vh.1 : (Fin n → ZMod q) → ResidueTriple p)
            (x + ∑ i, a i • Vh.2 (Fin.castLE hM i))) =
          phase p ((Vh.1 : (Fin n → ZMod q) → ResidueTriple p)
            (y + ∑ i, a i • Vh.2 (Fin.castLE hM i)))) := by
    intro Vh hVh
    rw [mem_union, mem_filter, mem_filter]
    by_cases hI : LinearIndependent (ZMod p) (fun i => reduceVector p hpq (Vh.2 (Fin.castLE hM i)))
    · right
      refine ⟨mem_univ _, hI, ?_⟩
      by_contra hcoll
      apply (mem_filter.1 hVh).2
      apply translateRecovery_of_injective
      apply injective_translateTable_of_prefix hM
      intro x y hxy
      by_contra hne
      apply hcoll
      refine ⟨x, y, hne, fun a => ?_⟩
      have := congrFun hxy a
      simp only [translateTable] at this
      exact eq_of_coe_toCircle_eq this
    · left
      exact ⟨mem_univ _, hI⟩
  have hA : ((univ.filter fun Vh : R.carrier n × (Fin M → Fin n → ZMod q) =>
      ¬ LinearIndependent (ZMod p)
        (fun i => reduceVector p hpq (Vh.2 (Fin.castLE hM i)))).card : ℝ) ≤
      cG * (cH * (M₀ * p ^ M₀ / p ^ n)) := by
    have e : (univ.filter fun Vh : R.carrier n × (Fin M → Fin n → ZMod q) =>
        ¬ LinearIndependent (ZMod p) (fun i => reduceVector p hpq (Vh.2 (Fin.castLE hM i)))) =
        (univ : Finset (R.carrier n)) ×ˢ (univ.filter fun h : Fin M → Fin n → ZMod q =>
          ¬ LinearIndependent (ZMod p) (fun i => reduceVector p hpq (h (Fin.castLE hM i)))) := by
      ext Vh
      simp
    rw [e, card_product, card_univ, Nat.cast_mul, card_filter_not_eq_mul_expect, ← hcG, ← hcH]
    gcongr
    exact expect_not_linearIndependent_prefix_le hpq hM
  have hper : ∀ h : Fin M → Fin n → ZMod q, ((univ.filter fun V : R.carrier n =>
      LinearIndependent (ZMod p) (fun i => reduceVector p hpq (h (Fin.castLE hM i))) ∧
      ∃ x y : Fin n → ZMod q, x ≠ y ∧ ∀ a : Fin M₀ → ZMod q,
        phase p ((V : (Fin n → ZMod q) → ResidueTriple p) (x + ∑ i, a i • h (Fin.castLE hM i))) =
        phase p ((V : (Fin n → ZMod q) → ResidueTriple p)
          (y + ∑ i, a i • h (Fin.castLE hM i)))).card : ℝ) ≤
      (q : ℝ) ^ (2 * n) * cG / p ^ C := by
    intro h
    by_cases hI : LinearIndependent (ZMod p) (fun i => reduceVector p hpq (h (Fin.castLE hM i)))
    · have hsub' : (univ.filter fun V : R.carrier n =>
          LinearIndependent (ZMod p) (fun i => reduceVector p hpq (h (Fin.castLE hM i))) ∧
          ∃ x y : Fin n → ZMod q, x ≠ y ∧ ∀ a : Fin M₀ → ZMod q,
            phase p ((V : (Fin n → ZMod q) → ResidueTriple p)
              (x + ∑ i, a i • h (Fin.castLE hM i))) =
            phase p ((V : (Fin n → ZMod q) → ResidueTriple p)
              (y + ∑ i, a i • h (Fin.castLE hM i)))) ⊆
          ((univ : Finset ((Fin n → ZMod q) × (Fin n → ZMod q))).filter
            fun xy => xy.1 ≠ xy.2).biUnion fun xy => univ.filter fun V : R.carrier n =>
              ∀ a : Fin M₀ → ZMod q,
                phase p ((V : (Fin n → ZMod q) → ResidueTriple p)
                  (xy.1 + ∑ i, a i • h (Fin.castLE hM i))) =
                phase p ((V : (Fin n → ZMod q) → ResidueTriple p)
                  (xy.2 + ∑ i, a i • h (Fin.castLE hM i))) := by
        intro V hV
        obtain ⟨-, x, y, hxy, hE⟩ := (mem_filter.1 hV).2
        exact mem_biUnion.2 ⟨(x, y), mem_filter.2 ⟨mem_univ _, hxy⟩, mem_filter.2 ⟨mem_univ _, hE⟩⟩
      have hone : ∀ xy ∈ (univ : Finset ((Fin n → ZMod q) × (Fin n → ZMod q))).filter
          (fun xy => xy.1 ≠ xy.2), ((univ.filter fun V : R.carrier n =>
            ∀ a : Fin M₀ → ZMod q,
              phase p ((V : (Fin n → ZMod q) → ResidueTriple p)
                (xy.1 + ∑ i, a i • h (Fin.castLE hM i))) =
              phase p ((V : (Fin n → ZMod q) → ResidueTriple p)
                (xy.2 + ∑ i, a i • h (Fin.castLE hM i)))).card : ℝ) ≤ cG / p ^ C := by
        intro xy hxy
        have h2 := card_phase_eq_mul_le R hq hpq hk Λ hnorm htest
          (fun i => h (Fin.castLE hM i)) hI (mem_filter.1 hxy).2
        simp only [EqOnTranslates] at h2
        rw [le_div_iff₀ (by positivity), hcG, hC]
        norm_cast
      calc _ ≤ ((((univ : Finset ((Fin n → ZMod q) × (Fin n → ZMod q))).filter
              fun xy => xy.1 ≠ xy.2).biUnion fun xy => univ.filter fun V : R.carrier n =>
                ∀ a : Fin M₀ → ZMod q,
                  phase p ((V : (Fin n → ZMod q) → ResidueTriple p)
                    (xy.1 + ∑ i, a i • h (Fin.castLE hM i))) =
                  phase p ((V : (Fin n → ZMod q) → ResidueTriple p)
                    (xy.2 + ∑ i, a i • h (Fin.castLE hM i)))).card : ℝ) := by
            exact_mod_cast card_le_card hsub'
        _ ≤ ∑ xy ∈ (univ : Finset ((Fin n → ZMod q) × (Fin n → ZMod q))).filter
              (fun xy => xy.1 ≠ xy.2), ((univ.filter fun V : R.carrier n =>
                ∀ a : Fin M₀ → ZMod q,
                  phase p ((V : (Fin n → ZMod q) → ResidueTriple p)
                    (xy.1 + ∑ i, a i • h (Fin.castLE hM i))) =
                  phase p ((V : (Fin n → ZMod q) → ResidueTriple p)
                    (xy.2 + ∑ i, a i • h (Fin.castLE hM i)))).card : ℝ) := by
            exact_mod_cast card_biUnion_le
        _ ≤ ∑ _xy ∈ (univ : Finset ((Fin n → ZMod q) × (Fin n → ZMod q))).filter
              (fun xy => xy.1 ≠ xy.2), cG / p ^ C := sum_le_sum hone
        _ ≤ ∑ _xy : (Fin n → ZMod q) × (Fin n → ZMod q), cG / p ^ C :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
        _ = (q : ℝ) ^ (2 * n) * cG / p ^ C := by
            rw [sum_const, card_univ, nsmul_eq_mul, Fintype.card_prod, hX]
            push_cast
            ring
    · have : (univ.filter fun V : R.carrier n =>
          LinearIndependent (ZMod p) (fun i => reduceVector p hpq (h (Fin.castLE hM i))) ∧
          ∃ x y : Fin n → ZMod q, x ≠ y ∧ ∀ a : Fin M₀ → ZMod q,
            phase p ((V : (Fin n → ZMod q) → ResidueTriple p)
              (x + ∑ i, a i • h (Fin.castLE hM i))) =
            phase p ((V : (Fin n → ZMod q) → ResidueTriple p)
              (y + ∑ i, a i • h (Fin.castLE hM i)))) = ∅ :=
        filter_eq_empty_iff.2 fun V _ hV => hI hV.1
      rw [this, card_empty, Nat.cast_zero]
      positivity
  have hB : ((univ.filter fun Vh : R.carrier n × (Fin M → Fin n → ZMod q) =>
      LinearIndependent (ZMod p) (fun i => reduceVector p hpq (Vh.2 (Fin.castLE hM i))) ∧
      ∃ x y : Fin n → ZMod q, x ≠ y ∧ ∀ a : Fin M₀ → ZMod q,
        phase p ((Vh.1 : (Fin n → ZMod q) → ResidueTriple p)
          (x + ∑ i, a i • Vh.2 (Fin.castLE hM i))) =
        phase p ((Vh.1 : (Fin n → ZMod q) → ResidueTriple p)
          (y + ∑ i, a i • Vh.2 (Fin.castLE hM i)))).card : ℝ) ≤
      cH * ((q : ℝ) ^ (2 * n) * cG / p ^ C) := by
    simp only [card_filter, Nat.cast_sum]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    calc _ ≤ ∑ _h : Fin M → Fin n → ZMod q, ((q : ℝ) ^ (2 * n) * cG / p ^ C) := by
          refine sum_le_sum fun h _ => ?_
          have := hper h
          simp only [card_filter, Nat.cast_sum] at this
          exact this
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, hcH]
  calc _ ≤ (((univ.filter fun Vh : R.carrier n × (Fin M → Fin n → ZMod q) =>
          ¬ LinearIndependent (ZMod p)
            (fun i => reduceVector p hpq (Vh.2 (Fin.castLE hM i)))) ∪
        (univ.filter fun Vh : R.carrier n × (Fin M → Fin n → ZMod q) =>
          LinearIndependent (ZMod p) (fun i => reduceVector p hpq (Vh.2 (Fin.castLE hM i))) ∧
          ∃ x y : Fin n → ZMod q, x ≠ y ∧ ∀ a : Fin M₀ → ZMod q,
            phase p ((Vh.1 : (Fin n → ZMod q) → ResidueTriple p)
              (x + ∑ i, a i • Vh.2 (Fin.castLE hM i))) =
            phase p ((Vh.1 : (Fin n → ZMod q) → ResidueTriple p)
              (y + ∑ i, a i • Vh.2 (Fin.castLE hM i))))).card : ℝ) := by
        exact_mod_cast card_le_card hsub
    _ ≤ _ := by exact_mod_cast card_union_le _ _
    _ ≤ cG * (cH * (M₀ * p ^ M₀ / p ^ n)) + cH * ((q : ℝ) ^ (2 * n) * cG / p ^ C) :=
        add_le_add hA hB
    _ = _ := by ring

end B0115
