module

public import B0198.RamifiedCharacters.Core.RowRectangle
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.Topology.Algebra.OpenSubgroup

@[expose] public section

noncomputable section

namespace B0198.Moment

open B0198.Arithmetic B0198.Twists NumberField

theorem rectangle_error_le {Δ A B x E : ℝ} (hA : 2 ≤ A) (hx : 0 ≤ x) (hE : 4 * x + 2 ≤ E)
    (hB : A ^ E ≤ B) : (Δ * A) ^ x / B ^ (1 / 4 : ℝ) ≤ (|Δ| + 1) ^ x / Real.sqrt A := by
  have hA0 : 0 < A := by linarith
  have hA1 : 1 ≤ A := by linarith
  have hB0 : 0 < B := lt_of_lt_of_le (Real.rpow_pos_of_pos hA0 E) hB
  have h1 : (Δ * A) ^ x ≤ ((|Δ| + 1) * A) ^ x := by
    calc (Δ * A) ^ x ≤ |(Δ * A) ^ x| := le_abs_self _
      _ ≤ |Δ * A| ^ x := Real.abs_rpow_le_abs_rpow _ _
      _ ≤ ((|Δ| + 1) * A) ^ x := by
        apply Real.rpow_le_rpow (abs_nonneg _) _ hx
        rw [abs_mul, abs_of_pos hA0]
        nlinarith [abs_nonneg Δ]
  have h2 : A ^ (x + 1 / 2) ≤ B ^ (1 / 4 : ℝ) := by
    calc A ^ (x + 1 / 2) ≤ A ^ (E * (1 / 4)) :=
          Real.rpow_le_rpow_of_exponent_le hA1 (by linarith)
      _ = (A ^ E) ^ (1 / 4 : ℝ) := Real.rpow_mul hA0.le _ _
      _ ≤ B ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (Real.rpow_nonneg hA0.le _) hB (by norm_num)
  have h3 : ((|Δ| + 1) * A) ^ x = (|Δ| + 1) ^ x * A ^ x :=
    Real.mul_rpow (by positivity) hA0.le
  have h4 : A ^ (x + 1 / 2) = A ^ x * Real.sqrt A := by
    rw [Real.rpow_add hA0, Real.sqrt_eq_rpow]
  have hsq : 0 < Real.sqrt A := Real.sqrt_pos.2 hA0
  have hB4 : 0 < B ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hB0 _
  rw [div_le_div_iff₀ hB4 hsq]
  calc (Δ * A) ^ x * Real.sqrt A ≤ (|Δ| + 1) ^ x * A ^ x * Real.sqrt A := by
        rw [← h3]
        exact mul_le_mul_of_nonneg_right h1 hsq.le
    _ = (|Δ| + 1) ^ x * A ^ (x + 1 / 2) := by
        rw [h4]
        ring
    _ ≤ (|Δ| + 1) ^ x * B ^ (1 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg (by positivity) _)

variable {D : Datum}

theorem row_rectangle_far (hrect : B0198.Moment.Arith.GaloisRectangleDyadic)
    (hrow : Means.RowCharacters) (hbig : B0198.Moment.Arith.IsEnlargedAll) (D : Datum)
    (d : LowDatum D) (g : Gal(D.L/D.F)) (c : ℝ) (hc : 0 < c) :
    ∃ (n : ℕ) (E K : ℝ), 0 ≤ E ∧ 0 < K ∧
    ∀ (lr lc : Residue D d.lattice 1 × ZMod 2 →+ ZMod 2)
      (mr mc : Residue D d.lattice 1 × ZMod 2) (A B : ℝ), 2 ≤ A → A ^ E ≤ B → 2 ≤ B →
    ∀ rows cols : Finset (PrimeIdeal D.F),
      (∀ p ∈ rows, ((2 : 𝓞 D.F) ∉ p.asIdeal ∧ p ∉ enlargedSet D) ∧ primeNorm p ≤ A ∧
        extendedDualAction d (selPhi D.L p) lr = lr ∧ extendedAction d (selPhi D.L p) mr = mr) →
      (∀ q ∈ cols, ((2 : 𝓞 D.F) ∉ q.asIdeal ∧ q ∉ enlargedSet D) ∧ q ∉ rows ∧
        primeNorm q ∈ Set.Icc B (2 * B) ∧
        extendedDualAction d (selPhi D.L q) lc = lc ∧ extendedAction d (selPhi D.L q) mc = mc ∧
        g⁻¹ * selPhi D.L q ∈ (residualField D d.lattice).fixingSubgroup) →
      (∃ k, lc (extendedAction d k mr) + lr (extendedAction d k⁻¹ mc) ≠ 0) →
      (rows.card : ℝ) ≤ c * A → (cols.card : ℝ) ≤ c * B →
    ∀ u v : PrimeIdeal D.F → ℂ, (∀ p ∈ rows, ‖u p‖ ≤ 1) → (∀ q ∈ cols, ‖v q‖ ≤ 1) →
      ‖∑ p ∈ rows, ∑ q ∈ cols, u p * v q *
        (if lc (sectionExtended d p mr (selPhi D.L q)) +
            sectionExtendedDual d p lr (selPhi D.L q) mc = 0 then (1 : ℂ) else -1)‖ ≤
        K * A * B * (1 + Real.log B) ^ n / Real.sqrt A := by
  obtain ⟨n, C₀, Δ, K₀, hC₀, hK₀, h⟩ := row_rectangle hrect hrow hbig D d g c hc
  set x : ℝ := 20 * (n + 1 : ℝ) * (1 + C₀)
  have hx : 0 ≤ x := mul_nonneg (by positivity) (by linarith)
  refine ⟨n, 4 * x + 2, K₀ * (1 + (|Δ| + 1) ^ x), by linarith,
    mul_pos hK₀ (by positivity), ?_⟩
  intro lr lc mr mc A B hA hAB hB rows cols hrows hcols h5 hr hs u v hu hv
  refine (h lr lc mr mc A B hA hB rows cols hrows hcols h5 hr hs u v hu hv).trans ?_
  have hA0 : 0 < A := by linarith
  have hL : 1 ≤ (1 + Real.log B) ^ n :=
    one_le_pow₀ (by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ B)])
  have he := rectangle_error_le (Δ := Δ) hA hx le_rfl hAB
  have hsq : 0 < Real.sqrt A := Real.sqrt_pos.2 hA0
  have hAB0 : 0 ≤ K₀ * A * B := mul_nonneg (mul_nonneg hK₀.le hA0.le) (by linarith)
  have hm : (|Δ| + 1) ^ x ≤ (|Δ| + 1) ^ x * (1 + Real.log B) ^ n :=
    le_mul_of_one_le_right (by positivity) hL
  calc K₀ * A * B * ((1 + Real.log B) ^ n / Real.sqrt A + (Δ * A) ^ x / B ^ (1 / 4 : ℝ))
      ≤ K₀ * A * B * ((1 + Real.log B) ^ n / Real.sqrt A +
          (|Δ| + 1) ^ x * (1 + Real.log B) ^ n / Real.sqrt A) := by
        refine mul_le_mul_of_nonneg_left ?_ hAB0
        have := div_le_div_of_nonneg_right hm hsq.le
        linarith
    _ = K₀ * (1 + (|Δ| + 1) ^ x) * A * B * (1 + Real.log B) ^ n / Real.sqrt A := by ring

theorem far_rectangle (hrect : B0198.Moment.Arith.GaloisRectangleDyadic)
    (hrow : Means.RowCharacters) (hbig : B0198.Moment.Arith.IsEnlargedAll) (D : Datum)
    (d : LowDatum D) (c : ℝ) (hc : 0 < c) :
    ∃ (n : ℕ) (E K : ℝ), 0 ≤ E ∧ 0 < K ∧
    ∀ (lr lc : Residue D d.lattice 1 × ZMod 2 →+ ZMod 2)
      (mr mc : Residue D d.lattice 1 × ZMod 2) (A B : ℝ), 2 ≤ A → A ^ E ≤ B → 2 ≤ B →
    ∀ rows cols : Finset (PrimeIdeal D.F),
      (∀ p ∈ rows, ((2 : 𝓞 D.F) ∉ p.asIdeal ∧ p ∉ enlargedSet D) ∧ primeNorm p ≤ A ∧
        extendedDualAction d (selPhi D.L p) lr = lr ∧ extendedAction d (selPhi D.L p) mr = mr) →
      (∀ q ∈ cols, ((2 : 𝓞 D.F) ∉ q.asIdeal ∧ q ∉ enlargedSet D) ∧ q ∉ rows ∧
        primeNorm q ∈ Set.Icc B (2 * B) ∧
        extendedDualAction d (selPhi D.L q) lc = lc ∧ extendedAction d (selPhi D.L q) mc = mc) →
      (∃ k, lc (extendedAction d k mr) + lr (extendedAction d k⁻¹ mc) ≠ 0) →
      (rows.card : ℝ) ≤ c * A → (cols.card : ℝ) ≤ c * B →
    ∀ u v : PrimeIdeal D.F → ℂ, (∀ p ∈ rows, ‖u p‖ ≤ 1) → (∀ q ∈ cols, ‖v q‖ ≤ 1) →
      ‖∑ p ∈ rows, ∑ q ∈ cols, u p * v q *
        (if lc (sectionExtended d p mr (selPhi D.L q)) +
            sectionExtendedDual d p lr (selPhi D.L q) mc = 0 then (1 : ℂ) else -1)‖ ≤
        K * A * B * (1 + Real.log B) ^ n / Real.sqrt A := by
  classical
  have : IsGalois D.F D.L := {}
  set N := (residualField D d.lattice).fixingSubgroup
  have hNopen : IsOpen (N : Set Gal(D.L/D.F)) :=
    isOpen_fixingSubgroup_residualField (lattice_stable d)
  have : Finite (Gal(D.L/D.F) ⧸ N) := Subgroup.quotient_finite_of_isOpen N hNopen
  have : Fintype (Gal(D.L/D.F) ⧸ N) := Fintype.ofFinite _
  have key := fun x : Gal(D.L/D.F) ⧸ N => row_rectangle_far hrect hrow hbig D d x.out c hc
  choose n E K hE hK h using key
  refine ⟨Finset.univ.sup n, ∑ x, E x, 1 + ∑ x, K x, Finset.sum_nonneg fun x _ => hE x,
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun x _ => (hK x).le), ?_⟩
  intro lr lc mr mc A B hA hAB hB rows cols hrows hcols h5 hr hs u v hu hv
  have hA0 : 0 < A := by linarith
  have hA1 : (1 : ℝ) ≤ A := by linarith
  have hL1 : (1 : ℝ) ≤ 1 + Real.log B := by
    linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ B)]
  have hsq : 0 < Real.sqrt A := Real.sqrt_pos.2 hA0
  set f : PrimeIdeal D.F → PrimeIdeal D.F → ℂ := fun p q => u p * v q *
    (if lc (sectionExtended d p mr (selPhi D.L q)) +
        sectionExtendedDual d p lr (selPhi D.L q) mc = 0 then (1 : ℂ) else -1)
  set col : PrimeIdeal D.F → Gal(D.L/D.F) ⧸ N := fun q => QuotientGroup.mk (selPhi D.L q)
  have hsplit : ∑ p ∈ rows, ∑ q ∈ cols, f p q =
      ∑ x, ∑ p ∈ rows, ∑ q ∈ cols with col q = x, f p q := by
    calc ∑ p ∈ rows, ∑ q ∈ cols, f p q = ∑ p ∈ rows, ∑ x, ∑ q ∈ cols with col q = x, f p q :=
          Finset.sum_congr rfl fun p _ => (Finset.sum_fiberwise cols col _).symm
      _ = ∑ x, ∑ p ∈ rows, ∑ q ∈ cols with col q = x, f p q := Finset.sum_comm
  change ‖∑ p ∈ rows, ∑ q ∈ cols, f p q‖ ≤ _
  rw [hsplit]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ x, ‖∑ p ∈ rows, ∑ q ∈ cols with col q = x, f p q‖
      ≤ ∑ x, K x * A * B * (1 + Real.log B) ^ (Finset.univ.sup n) / Real.sqrt A := by
        refine Finset.sum_le_sum fun x _ => ?_
        have hEx : A ^ E x ≤ B := (Real.rpow_le_rpow_of_exponent_le hA1
          (Finset.single_le_sum (fun y _ => hE y) (Finset.mem_univ x))).trans hAB
        refine (h x lr lc mr mc A B hA hEx hB rows (cols.filter fun q => col q = x)
          hrows (fun q hq => ?_) h5 hr ?_ u v hu
          (fun q hq => hv q (Finset.mem_filter.1 hq).1)).trans ?_
        · obtain ⟨hq, hqx⟩ := Finset.mem_filter.1 hq
          obtain ⟨h1, h2, h3, h4, h6⟩ := hcols q hq
          refine ⟨h1, h2, h3, h4, h6, ?_⟩
          have e : (QuotientGroup.mk x.out : Gal(D.L/D.F) ⧸ N) =
              QuotientGroup.mk (selPhi D.L q) := by
            rw [QuotientGroup.out_eq' x]
            exact hqx.symm
          exact QuotientGroup.eq.1 e
        · exact le_trans (by exact_mod_cast Finset.card_filter_le _ _) hs
        · have hp : (1 + Real.log B) ^ n x ≤ (1 + Real.log B) ^ (Finset.univ.sup n) :=
            pow_le_pow_right₀ hL1 (Finset.le_sup (Finset.mem_univ x))
          have hKAB : 0 ≤ K x * A * B := mul_nonneg (mul_nonneg (hK x).le hA0.le) (by linarith)
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp hKAB) hsq.le
    _ = (∑ x, K x) * A * B * (1 + Real.log B) ^ (Finset.univ.sup n) / Real.sqrt A := by
        rw [← Finset.sum_div, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]
    _ ≤ (1 + ∑ x, K x) * A * B * (1 + Real.log B) ^ (Finset.univ.sup n) / Real.sqrt A := by
        refine div_le_div_of_nonneg_right ?_ hsq.le
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (by linarith) _)
        refine mul_le_mul_of_nonneg_right ?_ (by linarith)
        exact mul_le_mul_of_nonneg_right (by linarith) hA0.le

end B0198.Moment
