module

public import B0205.Permutation.PermutationMatrix
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Topology.Algebra.Monoid

@[expose] public noncomputable section

namespace B0205

open B0194 Filter Topology MonoidAlgebra Module
open scoped Classical

universe u v

section Orbits

variable {E G X : Type*} [DivisionRing E] [Group G] [MulAction G X]

abbrev orbitClass (g : G) (x : X) : MulAction.orbitRel.Quotient (Subgroup.zpowers g) X :=
  Quotient.mk (MulAction.orbitRel (Subgroup.zpowers g) X) x

theorem orbitClass_zpow_smul (g : G) (k : ℤ) (x : X) :
    orbitClass g ((g ^ k) • x) = orbitClass g x :=
  Quotient.sound (MulAction.orbitRel_apply.mpr ⟨⟨g ^ k, k, rfl⟩, rfl⟩)

theorem orbitClass_pow_smul (g : G) (k : ℕ) (x : X) :
    orbitClass g ((g ^ k) • x) = orbitClass g x := by
  rw [← zpow_natCast]
  exact orbitClass_zpow_smul g k x

variable [Fintype X]

theorem permArray_minusOne (g : G) (p q : Fin 1 × X) :
    permArray (X := X) (minusOne (E := E) g) p q =
      (if g • q.2 = p.2 then 1 else 0) - (if p.2 = q.2 then 1 else 0) := by
  rw [← representationMatrix_permRep]
  simp [representationMatrix, minusOne, map_sub, permRep_single_apply, Matrix.one_apply]

theorem permRank_minusOne_le (g : G) :
    permRank X (minusOne (E := E) g) ≤ 1 - (orbitCount X g : ℝ) / Fintype.card X := by
  rcases isEmpty_or_nonempty X with hX | hX
  · simp [permRank, Fintype.card_eq_zero]
  let Ω := MulAction.orbitRel.Quotient (Subgroup.zpowers g) X
  have := Fintype.ofFinite Ω
  let S : (Fin 1 × X → E) →ₗ[E] (Ω → E) :=
    { toFun := fun v O => ∑ y, if orbitClass g y = O then v (0, y) else 0
      map_add' := fun v w => by
        funext O
        simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y _ => ?_
        split_ifs <;> simp
      map_smul' := fun a v => by
        funext O
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        split_ifs <;> simp }
  have hS : Function.Surjective S := by
    intro w
    refine ⟨fun q => if q.2 = (orbitClass g q.2).out then w (orbitClass g q.2) else 0, ?_⟩
    funext O
    change (∑ y, if orbitClass g y = O then
      (if y = (orbitClass g y).out then w (orbitClass g y) else 0) else 0) = w O
    have hO : orbitClass g O.out = O := Quotient.out_eq O
    rw [Finset.sum_eq_single O.out]
    · simp [hO]
    · intro y _ hy
      split_ifs with h1 h2
      · exact absurd (h2.trans (by rw [h1])) hy
      · rfl
      · rfl
    · simp
  have hrow (p : Fin 1 × X) : permArray (X := X) (minusOne (E := E) g) p ∈ LinearMap.ker S := by
    rw [LinearMap.mem_ker]
    funext O
    change (∑ y, if orbitClass g y = O then permArray (X := X) (minusOne (E := E) g) p (0, y)
      else 0) = 0
    simp only [permArray_minusOne]
    have h1 : (∑ y, if orbitClass g y = O then (if g • y = p.2 then (1 : E) else 0) else 0) =
        if orbitClass g p.2 = O then 1 else 0 := by
      rw [Finset.sum_eq_single (g⁻¹ • p.2)]
      · have he : orbitClass g (g⁻¹ • p.2) = orbitClass g p.2 := by
          rw [← zpow_neg_one]
          exact orbitClass_zpow_smul g (-1) p.2
        simp [he]
      · intro y _ hy
        have : g • y ≠ p.2 := fun h => hy (by rw [← h, inv_smul_smul])
        simp [this]
      · simp
    have h2 : (∑ y, if orbitClass g y = O then (if p.2 = y then (1 : E) else 0) else 0) =
        if orbitClass g p.2 = O then 1 else 0 := by
      rw [Finset.sum_eq_single p.2]
      · simp
      · intro y _ hy
        simp [Ne.symm hy]
      · simp
    have hs : (∑ y, if orbitClass g y = O then
        ((if g • y = p.2 then (1 : E) else 0) - (if p.2 = y then 1 else 0)) else 0) =
        (∑ y, if orbitClass g y = O then (if g • y = p.2 then (1 : E) else 0) else 0) -
          ∑ y, if orbitClass g y = O then (if p.2 = y then (1 : E) else 0) else 0 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      split_ifs <;> simp
    rw [hs, h1, h2, sub_self]
  have hle : rowRank (permArray (X := X) (minusOne (E := E) g)) ≤ finrank E (LinearMap.ker S) :=
    Submodule.finrank_mono (Submodule.span_le.mpr (Set.range_subset_iff.mpr hrow))
  have hrk := LinearMap.finrank_range_add_finrank_ker S
  rw [LinearMap.range_eq_top.mpr hS, finrank_top, Module.finrank_fintype_fun_eq_card,
    Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin, one_mul] at hrk
  have ho : orbitCount X g = Fintype.card Ω := Nat.card_eq_fintype_card
  have hc : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  unfold permRank
  rw [ho, one_sub_div hc.ne', div_le_div_iff_of_pos_right hc]
  have h1 : (rowRank (permArray (X := X) (minusOne (E := E) g)) : ℝ) ≤
      finrank E (LinearMap.ker S) := by exact_mod_cast hle
  have h2 : (Fintype.card Ω : ℝ) + finrank E (LinearMap.ker S) = Fintype.card X := by
    exact_mod_cast hrk
  linarith

theorem fixedCount_le_orbitCount (g : G) : fixedCount X g ≤ orbitCount X g := by
  have := Fintype.ofFinite (MulAction.orbitRel.Quotient (Subgroup.zpowers g) X)
  rw [orbitCount, Nat.card_eq_fintype_card, ← Finset.card_univ]
  refine Finset.card_le_card_of_injOn (orbitClass g) (fun x _ => Finset.mem_univ _) ?_
  intro x hx y hy hxy
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    at hx hy
  have hm : y ∈ MulAction.orbit (Subgroup.zpowers g) x :=
    MulAction.orbitRel_apply.mp (Quotient.exact hxy.symm)
  obtain ⟨⟨h, hh⟩, rfl⟩ := hm
  have hs : h ∈ MulAction.stabilizer G x :=
    (Subgroup.zpowers_le.mpr (MulAction.mem_stabilizer_iff.mpr hx)) hh
  exact (MulAction.mem_stabilizer_iff.mp hs).symm

theorem orbitCount_div_le (g : G) (k : ℕ) :
    (orbitCount X g : ℝ) / Fintype.card X ≤
      (∑ d ∈ Finset.Icc 1 k, (fixedCount X (g ^ d) : ℝ) / Fintype.card X) + 1 / (k + 1) := by
  rcases isEmpty_or_nonempty X with hX | hX
  · simp only [Fintype.card_eq_zero, Nat.cast_zero, div_zero, Finset.sum_const_zero, zero_add]
    positivity
  let Ω := MulAction.orbitRel.Quotient (Subgroup.zpowers g) X
  have := Fintype.ofFinite Ω
  let fib : X → Finset X := fun x => Finset.univ.filter fun y => orbitClass g y = orbitClass g x
  let P : Finset X := (Finset.Icc 1 k).biUnion fun d => Finset.univ.filter fun x => g ^ d • x = x
  have hfib (x : X) : 1 ≤ (fib x).card :=
    Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have hbig (x : X) (hx : x ∉ P) : k + 1 ≤ (fib x).card := by
    have h := Finset.card_le_card_of_injOn (s := Finset.range (k + 1)) (t := fib x)
      (fun j => g ^ j • x) (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        orbitClass_pow_smul g j x⟩) ?_
    · simpa using h
    have key (i j : ℕ) (hij : i < j) (hj : j ≤ k) (he : g ^ i • x = g ^ j • x) : False := by
      apply hx
      refine Finset.mem_biUnion.mpr ⟨j - i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hp : g ^ j = g ^ i * g ^ (j - i) := by rw [← pow_add, Nat.add_sub_cancel' hij.le]
      rw [hp, mul_smul] at he
      exact (smul_left_cancel_iff _).mp he |>.symm
    intro i hi j hj he
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    rcases lt_trichotomy i j with h | h | h
    · exact (key i j h (by omega) he).elim
    · exact h
    · exact (key j i h (by omega) he.symm).elim
  have hΩ : (Fintype.card Ω : ℝ) = ∑ x, 1 / ((fib x).card : ℝ) := by
    rw [← Finset.sum_fiberwise Finset.univ (orbitClass g) (fun x => 1 / ((fib x).card : ℝ))]
    rw [Finset.card_univ.symm, Finset.cast_card]
    refine Finset.sum_congr rfl fun O _ => ?_
    have hF : ∀ x ∈ Finset.univ.filter (fun x => orbitClass g x = O),
        fib x = Finset.univ.filter (fun y => orbitClass g y = O) := by
      intro x hx
      have hx' := (Finset.mem_filter.mp hx).2
      simp only [fib, hx']
    rw [Finset.sum_congr rfl fun x hx => by rw [hF x hx], Finset.sum_const, nsmul_eq_mul]
    have hne : (Finset.univ.filter (fun y : X => orbitClass g y = O)).Nonempty :=
      ⟨O.out, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Quotient.out_eq O⟩⟩
    have hpos : (0 : ℝ) < (Finset.univ.filter (fun y : X => orbitClass g y = O)).card := by
      exact_mod_cast hne.card_pos
    field_simp
  have hterm (x : X) : 1 / ((fib x).card : ℝ) ≤ (if x ∈ P then 1 else 0) + 1 / (k + 1) := by
    have h1 : (1 : ℝ) ≤ (fib x).card := by exact_mod_cast hfib x
    by_cases hx : x ∈ P
    · simp only [hx, ite_true]
      have : 1 / ((fib x).card : ℝ) ≤ 1 := by
        rw [div_le_one (by linarith)]
        exact h1
      have : (0 : ℝ) ≤ 1 / (k + 1) := by positivity
      linarith
    · simp only [hx, ite_false, zero_add]
      have h2 : ((k : ℝ) + 1) ≤ (fib x).card := by exact_mod_cast hbig x hx
      exact one_div_le_one_div_of_le (by positivity) h2
  have hsum : (Fintype.card Ω : ℝ) ≤ P.card + Fintype.card X * (1 / (k + 1)) := by
    rw [hΩ]
    refine (Finset.sum_le_sum fun x _ => hterm x).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    simp
  have hP : (P.card : ℝ) ≤ ∑ d ∈ Finset.Icc 1 k, (fixedCount X (g ^ d) : ℝ) := by
    exact_mod_cast Finset.card_biUnion_le
  have hc : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have ho : orbitCount X g = Fintype.card Ω := Nat.card_eq_fintype_card
  rw [ho, ← Finset.sum_div, div_le_iff₀ hc, add_mul, div_mul_cancel₀ _ hc.ne']
  nlinarith

end Orbits

theorem farber_necessity : Statements.FarberNecessity.{u, v} := by
  refine ⟨fun G E X _ _ _ _ g => permRank_minusOne_le g, ?_, ?_⟩
  · intro G E I D _ _ _ φ hφ l X _ _ g hg ht
    have hne : (MonoidAlgebra.single g (1 : E) - 1 : MonoidAlgebra E G) ≠ 0 := by
      intro h
      rw [sub_eq_zero, MonoidAlgebra.one_def] at h
      have := congrArg (fun x : MonoidAlgebra E G => x.coeff g) h
      simp [hg] at this
    have hr : rowRank ((minusOne (E := E) g).map φ) = 1 := by
      have hv : (minusOne (E := E) g).map φ 0 ≠ 0 := by
        intro h
        have := congrFun h 0
        simp only [Matrix.map_apply, minusOne, Matrix.of_apply, Pi.zero_apply] at this
        exact hne ((map_eq_zero_iff φ hφ).mp this)
      unfold rowRank
      have hR : Set.range ((minusOne (E := E) g).map φ) = {(minusOne (E := E) g).map φ 0} := by
        ext v
        exact ⟨fun ⟨i, hi⟩ => by rw [← hi, Subsingleton.elim i 0]; rfl, fun h => ⟨0, h.symm⟩⟩
      rw [hR, finrank_span_singleton hv]
    rw [hr, Nat.cast_one] at ht
    have hup : Tendsto (fun i => 1 - permRank (X i) (minusOne (E := E) g)) l (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub ht
    have ho : Tendsto (fun i => (orbitCount (X i) g : ℝ) / Fintype.card (X i)) l (𝓝 0) :=
      squeeze_zero (fun i => by positivity)
        (fun i => by linarith [permRank_minusOne_le (E := E) (X := X i) g]) hup
    refine ⟨ho, squeeze_zero (fun i => by positivity) (fun i => ?_) ho⟩
    exact div_le_div_of_nonneg_right (by exact_mod_cast fixedCount_le_orbitCount g)
      (Nat.cast_nonneg _)
  · intro G I _ htf l X _ _
    constructor
    · intro h g hg
      exact squeeze_zero (fun i => by positivity) (fun i =>
        div_le_div_of_nonneg_right (by exact_mod_cast fixedCount_le_orbitCount g)
          (Nat.cast_nonneg _)) (h g hg)
    · intro h g hg
      have hpow (d : ℕ) (hd : 1 ≤ d) : g ^ d ≠ 1 := fun he =>
        hg (htf g (isOfFinOrder_iff_pow_eq_one.mpr ⟨d, by omega, he⟩))
      refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun i =>
        lt_of_lt_of_le ha (by positivity), fun a ha => ?_⟩
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos ha)
      have hs : Tendsto (fun i => ∑ d ∈ Finset.Icc 1 k,
          (fixedCount (X i) (g ^ d) : ℝ) / Fintype.card (X i)) l (𝓝 0) := by
        simpa using tendsto_finsetSum (Finset.Icc 1 k) fun d hd =>
          h (g ^ d) (hpow d (Finset.mem_Icc.mp hd).1)
      filter_upwards [(tendsto_order.1 hs).2 (a / 2) (half_pos ha)] with i hi
      have := orbitCount_div_le (X := X i) g k
      linarith

end B0205
