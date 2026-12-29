module

public import B0181.Skew.AdditivePolynomial
public import Mathlib.Combinatorics.Matroid.Rank.ENat
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

@[expose] public section

noncomputable section

open B0178

namespace B0181

open Polynomial Module OreLocalization

section Evaluation

variable {k : Type} [Field k] {p : ℕ}

theorem additivePolynomialEval_at_zero (hp : 0 < p) {A : Type} [CommRing A] [Algebra k A]
    (Q : k[X]) : additivePolynomialEval k p Q (0 : A) = 0 := by
  simp [additivePolynomialEval, Polynomial.sum, zero_pow (pow_pos hp _).ne']

theorem additivePolynomialEval_X (Q : k[X]) :
    additivePolynomialEval k p Q (X : k[X]) = additivePolynomial k p k Q := by
  simp [additivePolynomialEval, additivePolynomial, Polynomial.algebraMap_eq]

end Evaluation

theorem algebraicIndepOn_of_isAlgebraic {K L : Type} [Field K] [Field L] [Algebra K L] {d : ℕ}
    {t : Fin d → L} (ht : AlgebraicIndependent K t) {Y : Set L} (hYfin : Y.Finite)
    (hY : Y.encard ≤ d) (halg : ∀ j, IsAlgebraic (Algebra.adjoin K Y) (t j)) :
    AlgebraicIndepOn K id Y ∧ Y.encard = d := by
  have hcl : Set.range t ⊆ (AlgebraicIndependent.matroid K L).closure Y := by
    rintro _ ⟨j, rfl⟩
    rw [AlgebraicIndependent.matroid_closure_eq, SetLike.mem_coe,
      Subalgebra.mem_algebraicClosure]
    exact halg j
  have hind : (AlgebraicIndependent.matroid K L).Indep (Set.range t) :=
    AlgebraicIndependent.matroid_indep_iff.2 ht.to_subtype_range
  have h1 : (Set.range t).encard = d := by
    rw [← Set.image_univ, ht.injective.injOn.encard_image, Set.encard_univ,
      ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  have h3 := ((AlgebraicIndependent.matroid K L).eRk_mono hcl).trans
    ((AlgebraicIndependent.matroid K L).eRk_closure_eq Y).le
  rw [hind.eRk_eq_encard, h1] at h3
  have h4 := (AlgebraicIndependent.matroid K L).eRk_le_encard Y
  have hYd : Y.encard = d := le_antisymm hY (h3.trans h4)
  refine ⟨AlgebraicIndependent.matroid_indep_iff.1
    (((AlgebraicIndependent.matroid K L).indep_iff_eRk_eq_encard_of_finite hYfin).2
      (le_antisymm h4 (hYd ▸ h3))), hYd⟩

variable (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
  (Ω : Type) [Field Ω] [Algebra k Ω] [CharP Ω p]

def rowValue {d : ℕ} (t : Fin d → Ω) : (Fin d → additivePolynomialRing k p Ω) →+ Ω where
  toFun w := ∑ j, (w j : AddMonoid.End Ω) (t j)
  map_zero' := by simp
  map_add' a b := by
    rw [← Finset.sum_add_distrib]
    rfl

variable {k p Ω}

local notation "𝓡" => additivePolynomialRing k p Ω

theorem rowValue_apply {d : ℕ} (t : Fin d → Ω) (w : Fin d → 𝓡) :
    rowValue k p Ω t w = ∑ j, (w j : AddMonoid.End Ω) (t j) :=
  rfl

theorem rowValue_smul {d : ℕ} (t : Fin d → Ω) (h : 𝓡) (w : Fin d → 𝓡) :
    rowValue k p Ω t (h • w) = (h : AddMonoid.End Ω) (rowValue k p Ω t w) := by
  rw [rowValue_apply, rowValue_apply, map_sum]
  rfl

theorem rowValue_single {d : ℕ} (t : Fin d → Ω) (j : Fin d) (h : 𝓡) :
    rowValue k p Ω t (Pi.single j h) = (h : AddMonoid.End Ω) (t j) := by
  rw [rowValue_apply, Finset.sum_eq_single j]
  · simp
  · intro l _ hl
    simp [hl]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

variable [Infinite Ω]

variable (k p Ω) in
abbrev additivePolynomialFractionRing : Type :=
  OreLocalization (nonZeroDivisors (additivePolynomialRing k p Ω)) (additivePolynomialRing k p Ω)

variable (k p Ω) in
abbrev additivePolynomialFractionMap :
    additivePolynomialRing k p Ω →+* additivePolynomialFractionRing k p Ω :=
  numeratorRingHom

local notation "𝓓" => additivePolynomialFractionRing k p Ω
local notation "φ" => additivePolynomialFractionMap k p Ω

theorem additivePolynomialFractionMap_injective : Function.Injective φ :=
  fun a b h => numeratorHom_inj (fun s hs => by
    have h0 : s ≠ 0 := nonZeroDivisors.ne_zero hs
    rw [mem_nonZeroDivisorsLeft_iff]
    intro x hx
    rcases mul_eq_zero.mp hx with h' | h'
    · exact absurd h' h0
    · exact h') h

theorem exists_mul_eq_additivePolynomialFractionMap {ι : Type} [Fintype ι] (x : ι → 𝓓) :
    ∃ s : 𝓡, s ≠ 0 ∧ ∀ i, ∃ r : 𝓡, φ s * x i = φ r := by
  classical
  have key : ∀ T : Finset ι, ∃ s : 𝓡, s ≠ 0 ∧ ∀ i ∈ T, ∃ r : 𝓡, φ s * x i = φ r := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact ⟨1, one_ne_zero, fun i hi => absurd hi (Finset.notMem_empty i)⟩
    | @insert a T _ ih =>
      obtain ⟨s, hs, h⟩ := ih
      obtain ⟨r₀, s₀, he⟩ : ∃ (r₀ : 𝓡) (s₀ : nonZeroDivisors 𝓡), x a = r₀ /ₒ s₀ :=
        OreLocalization.ind (β := fun q => ∃ (r₀ : 𝓡) (s₀ : nonZeroDivisors 𝓡), q = r₀ /ₒ s₀)
          (fun r s => ⟨r, s, rfl⟩) (x a)
      obtain ⟨u, hu⟩ : ∃ u : nonZeroDivisors 𝓡, u = oreDenom (s : 𝓡) s₀ := ⟨_, rfl⟩
      have hore : (u : 𝓡) * s = oreNum (s : 𝓡) s₀ * s₀ := hu ▸ ore_eq (s : 𝓡) s₀
      refine ⟨(u : 𝓡) * s,
        mul_ne_zero (nonZeroDivisors.coe_ne_zero _) hs, fun i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | hi
      · refine ⟨oreNum (s : 𝓡) s₀ * r₀, ?_⟩
        have hc : φ (s₀ : 𝓡) * (r₀ /ₒ s₀) = φ r₀ := by
          change ((s₀ : 𝓡) /ₒ (1 : nonZeroDivisors 𝓡)) * (r₀ /ₒ s₀) = r₀ /ₒ 1
          exact OreLocalization.mul_cancel
        rw [hore, he, map_mul, mul_assoc, hc, ← map_mul]
      · obtain ⟨r, hr⟩ := h i hi
        exact ⟨(u : 𝓡) * r, by rw [map_mul, mul_assoc, hr, ← map_mul]⟩
  obtain ⟨s, hs, h⟩ := key Finset.univ
  exact ⟨s, hs, fun i => h i (Finset.mem_univ i)⟩

omit [Infinite Ω] in
theorem not_algebraicIndependent_rowValue {ι : Type} [Fintype ι] {d : ℕ} (t : Fin d → Ω)
    (w : ι → Fin d → 𝓡) (h : ι → 𝓡) (hrel : ∑ i, h i • w i = 0) {i₀ : ι} (hi₀ : h i₀ ≠ 0) :
    ¬ AlgebraicIndependent k (fun i => rowValue k p Ω t (w i)) := by
  classical
  intro hind
  choose H hH using fun i => exists_additivePolynomial (h i)
  let P : MvPolynomial ι k :=
    ∑ i, Polynomial.aeval (MvPolynomial.X i : MvPolynomial ι k) (additivePolynomial k p k (H i))
  have hterm {B : Type} [CommRing B] [Algebra k B] (z : ι → B) (i : ι) :
      MvPolynomial.aeval z (Polynomial.aeval (MvPolynomial.X i : MvPolynomial ι k)
        (additivePolynomial k p k (H i)))
        = additivePolynomialEval k p (H i) (z i) := by
    rw [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X, aeval_additivePolynomial]
  have hP : MvPolynomial.aeval (fun i => rowValue k p Ω t (w i)) P = 0 := by
    have h0 : ∑ i, (h i : AddMonoid.End Ω) (rowValue k p Ω t (w i)) = 0 := by
      rw [← map_zero (rowValue k p Ω t), ← hrel, map_sum]
      simp only [rowValue_smul]
    rw [← h0]
    simp only [P, map_sum, hterm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hH i]
    rfl
  have hP0 : P = 0 := (algebraicIndependent_iff.mp hind) P hP
  have hz := congrArg
    (MvPolynomial.aeval (fun i => if i = i₀ then (X : k[X]) else 0)) hP0
  simp only [P, map_sum, hterm, map_zero] at hz
  rw [Finset.sum_eq_single i₀ (fun i _ hi => by
      rw [ite_eq_right hi]; exact additivePolynomialEval_at_zero (Fact.out : p.Prime).pos _)
    (fun h' => absurd (Finset.mem_univ i₀) h'), ite_eq_left rfl, additivePolynomialEval_X] at hz
  have hH0 : H i₀ = 0 := by
    by_contra hne
    exact additivePolynomial_ne_zero (A := k) (Fact.out : p.Prime).one_lt hne hz
  apply hi₀
  apply Subtype.ext
  rw [← hH i₀, hH0]
  exact additivePolynomialMap_zero

omit [Infinite Ω] in
theorem isAlgebraic_of_sum_eq_single {d : ℕ} (t : Fin d → Ω) {κ : Type} [Fintype κ]
    (c : κ → 𝓡) (z : κ → Fin d → 𝓡) {s : 𝓡} (hs : s ≠ 0) {j : Fin d}
    (hrow : ∑ x, c x • z x = Pi.single j s) {Y : Set Ω}
    (hY : ∀ x, rowValue k p Ω t (z x) ∈ Y) : IsAlgebraic (Algebra.adjoin k Y) (t j) := by
  have hp := (Fact.out : p.Prime).one_lt
  set A := Algebra.adjoin k Y
  have hmemA (f : 𝓡) {y : Ω} (hy : y ∈ A) : (f : AddMonoid.End Ω) y ∈ A := by
    obtain ⟨Q, hQ⟩ := exists_additivePolynomial f
    rw [← hQ, additivePolynomialMap_apply, additivePolynomialEval, Polynomial.sum]
    exact Subalgebra.sum_mem _ fun n _ =>
      Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (Subalgebra.pow_mem _ hy _)
  have hval := congrArg (rowValue k p Ω t) hrow
  rw [map_sum, rowValue_single] at hval
  simp only [rowValue_smul] at hval
  have hcc : ∑ x, (c x : AddMonoid.End Ω) (rowValue k p Ω t (z x)) ∈ A :=
    Subalgebra.sum_mem _ fun x _ => hmemA _ (Algebra.subset_adjoin (hY x))
  obtain ⟨S, hS⟩ := exists_additivePolynomial s
  have hS0 : S ≠ 0 := by
    rintro rfl
    exact hs (Subtype.ext (by rw [← hS]; exact additivePolynomialMap_zero))
  refine ⟨additivePolynomial k p A S - C ⟨_, hcc⟩,
    additivePolynomial_sub_C_ne_zero hp hS0 _, ?_⟩
  rw [map_sub, aeval_additivePolynomial, aeval_C, ← additivePolynomialMap_apply, hS,
    sub_eq_zero]
  exact hval.symm

def rowEmbedding {d : ℕ} (z : Fin d → 𝓡) : Fin d → 𝓓 :=
  fun j => φ (z j)

theorem rowEmbedding_injective {d : ℕ} : Function.Injective (rowEmbedding (d := d) (k := k)
    (p := p) (Ω := Ω)) :=
  fun _ _ h => funext fun j => additivePolynomialFractionMap_injective (congrFun h j)

theorem rowEmbedding_smul {d : ℕ} (h : 𝓡) (z : Fin d → 𝓡) :
    rowEmbedding (h • z) = φ h • rowEmbedding z :=
  funext fun _ => map_mul _ _ _

theorem rowEmbedding_sum {d : ℕ} {κ : Type} [Fintype κ] (f : κ → Fin d → 𝓡) :
    rowEmbedding (∑ i, f i) = ∑ i, rowEmbedding (f i) :=
  funext fun j => by
    simp only [rowEmbedding, Finset.sum_apply]
    exact map_sum φ _ _

theorem rowEmbedding_single {d : ℕ} (j : Fin d) (s : 𝓡) :
    rowEmbedding (Pi.single j s) = Pi.single j (φ s) := by
  funext l
  by_cases hl : l = j
  · subst hl
    simp [rowEmbedding]
  · simp [rowEmbedding, hl]

theorem algebraicIndependent_rowValue {ι : Type} [Fintype ι] {d : ℕ} {t : Fin d → Ω}
    (ht : AlgebraicIndependent k t) {w : ι → Fin d → 𝓡}
    (hw : LinearIndependent 𝓓 (fun i => rowEmbedding (w i))) :
    AlgebraicIndependent k (fun i => rowValue k p Ω t (w i)) := by
  classical
  have hs : LinearIndepOn 𝓓 id (Set.range fun i => rowEmbedding (w i)) :=
    (linearIndepOn_id_range_iff hw.injective).2 hw
  obtain ⟨b, hbE, hsb, hEb, hb⟩ := exists_linearIndepOn_id_extension hs
    (Set.subset_union_left (t := Set.range fun j => rowEmbedding (Pi.single j (1 : 𝓡))))
  have hbfin : b.Finite := ((Set.finite_range _).union (Set.finite_range _)).subset hbE
  have hbrange : b ⊆ Set.range rowEmbedding := hbE.trans (Set.union_subset
    (Set.range_subset_iff.2 fun i => ⟨w i, rfl⟩) (Set.range_subset_iff.2 fun j => ⟨_, rfl⟩))
  obtain ⟨B₀, hB₀def⟩ : ∃ B₀ : Set (Fin d → 𝓡), B₀ = rowEmbedding ⁻¹' b := ⟨_, rfl⟩
  have hB₀ : rowEmbedding '' B₀ = b := by
    rw [hB₀def]
    exact Set.image_preimage_eq_of_subset hbrange
  have hmemB₀ (z : Fin d → 𝓡) (hz : rowEmbedding z ∈ b) : z ∈ B₀ := by
    rw [hB₀def]
    exact hz
  have hB₀fin : B₀.Finite := by
    rw [hB₀def]
    exact hbfin.preimage rowEmbedding_injective.injOn
  obtain ⟨Y, hYdef⟩ : ∃ Y : Set Ω, Y = rowValue k p Ω t '' B₀ := ⟨_, rfl⟩
  have hYfin : Y.Finite := by
    rw [hYdef]
    exact hB₀fin.image _
  have hcard : b.encard ≤ d := by
    have := hbfin.fintype
    have h1 := LinearIndependent.fintype_card_le_finrank
      (show LinearIndependent 𝓓 (fun x : b => (x : Fin d → 𝓓)) from hb)
    rw [Module.finrank_fin_fun] at h1
    rw [← hbfin.cast_ncard_eq, Set.ncard_eq_toFinset_card', Set.toFinset_card]
    exact_mod_cast h1
  have halg (j : Fin d) : IsAlgebraic (Algebra.adjoin k Y) (t j) := by
    have hj : rowEmbedding (Pi.single j (1 : 𝓡)) ∈ Submodule.span 𝓓 b :=
      hEb (Or.inr ⟨j, rfl⟩)
    have := hbfin.fintype
    obtain ⟨f, hf⟩ := Submodule.mem_span_iff_of_fintype.1 hj
    obtain ⟨s, hs0, hsf⟩ := exists_mul_eq_additivePolynomialFractionMap f
    choose c hc using hsf
    choose z hz using fun x : b => hbrange x.2
    have hrow : rowEmbedding (∑ x : b, c x • z x) = rowEmbedding (Pi.single j s) := by
      rw [rowEmbedding_sum, rowEmbedding_single]
      simp_rw [rowEmbedding_smul, hz, ← hc, mul_smul, ← Finset.smul_sum, hf,
        rowEmbedding_single]
      funext l
      by_cases hl : l = j
      · subst hl
        simp
      · simp [hl]
    refine isAlgebraic_of_sum_eq_single t c z hs0 (rowEmbedding_injective hrow) fun x => ?_
    rw [hYdef]
    exact ⟨z x, hmemB₀ _ (by rw [hz x]; exact x.2), rfl⟩
  have h5 : Y.encard ≤ B₀.encard := by
    rw [hYdef]
    exact Set.encard_image_le _ _
  have h6 : B₀.encard = b.encard := by
    rw [← hB₀, rowEmbedding_injective.injOn.encard_image]
  obtain ⟨hYind, hYd⟩ :=
    algebraicIndepOn_of_isAlgebraic ht hYfin (h5.trans (h6.le.trans hcard)) halg
  have hYB : Y.encard = B₀.encard := le_antisymm h5 (by rw [h6, hYd]; exact hcard)
  have hinjOn : Set.InjOn (rowValue k p Ω t) B₀ := by
    rw [← Set.ncard_image_iff hB₀fin, ← hYdef]
    have := hYB
    rw [← hYfin.cast_ncard_eq, ← hB₀fin.cast_ncard_eq] at this
    exact_mod_cast this
  have hwB (i : ι) : w i ∈ B₀ := by
    apply hmemB₀ (w i)
    apply hsb
    exact ⟨i, rfl⟩
  have hwinj : Function.Injective w := fun a b h => hw.injective (by simp only [h])
  have hfinj : Function.Injective (fun i => rowValue k p Ω t (w i)) :=
    fun a b h => hwinj (hinjOn (hwB a) (hwB b) h)
  have hg (i : ι) : rowValue k p Ω t (w i) ∈ Y := by
    rw [hYdef]
    exact ⟨w i, hwB i, rfl⟩
  have hYind' : AlgebraicIndependent k (fun y : Y => (y : Ω)) := hYind
  exact hYind'.comp (fun i => (⟨rowValue k p Ω t (w i), hg i⟩ : Y))
    (fun a b h => hfinj (congrArg Subtype.val h))

theorem linearIndependent_smul_iff {ι V D : Type} [DivisionRing D] [AddCommGroup V]
    [Module D V] (v : ι → V) {c : ι → D} (hc : ∀ i, c i ≠ 0) :
    LinearIndependent D (fun i => c i • v i) ↔ LinearIndependent D v := by
  let u : ι → Dˣ := fun i => Units.mk0 (c i) (hc i)
  constructor
  · intro h
    convert h.units_smul (fun i => (u i)⁻¹) using 1
    funext i
    show v i = (u i)⁻¹ • (c i • v i)
    rw [Units.smul_def, smul_smul, Units.val_inv_eq_inv_val, Units.val_mk0,
      inv_mul_cancel₀ (hc i), one_smul]
  · intro h
    convert h.units_smul u using 1
    funext i
    rfl

theorem isAlgebraicOver_of_linearIndependent {α : Type} [Finite α] (M : Matroid α) {d : ℕ}
    {t : Fin d → Ω} (ht : AlgebraicIndependent k t) (v : α → Fin d → 𝓓)
    (hv : ∀ I : Set α, M.Indep I ↔ LinearIndependent 𝓓 (fun i : I => v i)) :
    IsAlgebraicOver M k := by
  choose s hs r hr using fun e => exists_mul_eq_additivePolynomialFractionMap (v e)
  refine ⟨Ω, inferInstance, inferInstance, fun e => rowValue k p Ω t (r e), fun I => ?_⟩
  have : Fintype I := Fintype.ofFinite I
  have hrow (i : I) : rowEmbedding (r i) = φ (s i) • v i :=
    funext fun j => (hr i j).symm
  rw [hv I]
  have hs' (i : I) : φ (s i) ≠ 0 := fun h0 =>
    hs i (additivePolynomialFractionMap_injective (h0.trans (map_zero φ).symm))
  rw [← linearIndependent_smul_iff (fun i : I => v i) hs']
  simp_rw [← hrow]
  constructor
  · exact algebraicIndependent_rowValue ht
  · intro h
    by_contra hli
    obtain ⟨g, hg, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.1 hli
    obtain ⟨σ, hσ, hσg⟩ := exists_mul_eq_additivePolynomialFractionMap g
    choose h' hh' using hσg
    refine not_algebraicIndependent_rowValue t (fun i : I => r i) h' ?_ (i₀ := i₀) ?_ h
    · apply _root_.funext
      intro j
      apply additivePolynomialFractionMap_injective
      have := congrArg (fun x => φ σ • x) hg
      simp only [smul_zero, Finset.smul_sum, smul_smul] at this
      have hj := congrFun this j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, rowEmbedding] at hj
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, Pi.zero_apply,
        map_zero, ← hh']
      exact hj
    · intro h0
      apply hi₀
      have := hh' i₀
      rw [h0, map_zero] at this
      exact (mul_eq_zero.mp this).resolve_left (fun h1 =>
        hσ (additivePolynomialFractionMap_injective (h1.trans (map_zero φ).symm)))

end B0181
