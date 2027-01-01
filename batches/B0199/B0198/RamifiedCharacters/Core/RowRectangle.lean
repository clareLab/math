module

public import B0198.RamifiedCharacters.Core.FrobeniusRectangle
public import B0198.RamifiedCharacters.Core.PairReversal
public import B0198.RamifiedCharacters.Core.LowColumns
public import B0198.RamifiedCharacters.Core.LocalColumnLaws
public import B0198.RamifiedCharacters.Core.SupportCounts
public import B0198.RamifiedCharacters.Arithmetic.UnramifiedCohomologyBound
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.Topology.Algebra.OpenSubgroup

@[expose] public section

noncomputable section

namespace B0198.Moment

open B0198.Arithmetic B0198.Twists NumberField

section Primes

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

variable (E) in
def primesLyingOver (B : Finset (PrimeIdeal F)) : Finset (PrimeIdeal E) :=
  (B0198.RamifiedCharacters.finite_primes_above (E := E) B).toFinset

theorem mem_primesLyingOver {B : Finset (PrimeIdeal F)} {P : PrimeIdeal E} :
    P ∈ primesLyingOver E B ↔ ∃ p ∈ B, P.asIdeal.LiesOver p.asIdeal := by
  unfold primesLyingOver
  rw [Set.Finite.mem_toFinset]
  rfl

def primeUnder (P : PrimeIdeal E) : PrimeIdeal F :=
  ⟨P.asIdeal.under (𝓞 F), inferInstance, Ideal.IsIntegral.under_ne_bot _ P.ne_bot⟩

theorem liesOver_primeUnder (P : PrimeIdeal E) :
    P.asIdeal.LiesOver (primeUnder (F := F) P).asIdeal := ⟨rfl⟩

theorem eq_primeUnder {P : PrimeIdeal E} {p : PrimeIdeal F} (h : P.asIdeal.LiesOver p.asIdeal) :
    p = primeUnder P :=
  IsDedekindDomain.HeightOneSpectrum.ext h.over

theorem primeUnder_mem_of_not_mem {B : Finset (PrimeIdeal F)} {P : PrimeIdeal E}
    (hP : P ∉ primesLyingOver E B) : primeUnder P ∉ B :=
  fun h => hP (mem_primesLyingOver.mpr ⟨_, h, liesOver_primeUnder P⟩)

theorem two_mem_primeUnder {P : PrimeIdeal E} (h : (2 : 𝓞 E) ∈ P.asIdeal) :
    (2 : 𝓞 F) ∈ (primeUnder (F := F) P).asIdeal := by
  change (2 : 𝓞 F) ∈ P.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E))
  rw [Ideal.mem_comap, map_ofNat]
  exact h

end Primes

theorem one_add_rpow_ge {A C : ℝ} (hA : 2 ≤ A) :
    max |C| 2 * A ≤ A ^ (1 + Real.log (max |C| 2) / Real.log 2) := by
  set C₁ := max |C| 2
  have hC₁ : 0 < C₁ := lt_of_lt_of_le two_pos (le_max_right _ _)
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have ht : 0 ≤ Real.log C₁ / Real.log 2 :=
    div_nonneg (Real.log_nonneg (le_trans one_le_two (le_max_right _ _))) hl2.le
  have h2 : (2 : ℝ) ^ (Real.log C₁ / Real.log 2) = C₁ := by
    rw [Real.rpow_def_of_pos two_pos, mul_div_cancel₀ _ hl2.ne', Real.exp_log hC₁]
  have hle : C₁ ≤ A ^ (Real.log C₁ / Real.log 2) := by
    exact h2.symm.le.trans (Real.rpow_le_rpow two_pos.le hA ht)
  have hA0 : 0 < A := by linarith
  rw [Real.rpow_add hA0, Real.rpow_one, mul_comm]
  exact mul_le_mul_of_nonneg_left hle hA0.le

theorem mul_pow_le_rpow {C x A : ℝ} (m : ℕ) (hA : 2 ≤ A) (hx0 : 0 ≤ x) (hx : x ≤ A) :
    (C * x) ^ m ≤ A ^ ((m : ℝ) * (1 + Real.log (max |C| 2) / Real.log 2)) := by
  have hA0 : 0 < A := by linarith
  calc (C * x) ^ m ≤ |C * x| ^ m := by
        rw [← abs_pow]
        exact le_abs_self _
    _ = (|C| * x) ^ m := by rw [abs_mul, abs_of_nonneg hx0]
    _ ≤ (max |C| 2 * A) ^ m := by
        gcongr
        exact le_max_left _ _
    _ ≤ (A ^ (1 + Real.log (max |C| 2) / Real.log 2)) ^ m := by
        gcongr
        exact one_add_rpow_ge hA
    _ = _ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hA0.le, mul_comm]

theorem rectangle_bound_nonneg {K₀ A B Δ C₀ : ℝ} {n : ℕ} (hK₀ : 0 < K₀) (hA : 2 ≤ A)
    (hB : 2 ≤ B) (hΔ : 0 ≤ Δ) :
    0 ≤ K₀ * A * B * ((1 + Real.log B) ^ n / Real.sqrt A +
      (Δ * A) ^ (20 * (n + 1 : ℝ) * (1 + C₀)) / B ^ (1 / 4 : ℝ)) := by
  have hl : 0 ≤ Real.log B := Real.log_nonneg (by linarith)
  refine mul_nonneg (mul_nonneg (mul_nonneg hK₀.le (by linarith)) (by linarith))
    (add_nonneg (div_nonneg (pow_nonneg (by linarith) _) (Real.sqrt_nonneg _))
      (div_nonneg (Real.rpow_nonneg (mul_nonneg hΔ (by linarith)) _)
        (Real.rpow_nonneg (by linarith) _)))

variable {D : Datum}

theorem mem_closure_insert_of_mul {G : Type*} [Group G] {N : Subgroup G} {g φ : G}
    (h : g⁻¹ * φ ∈ N) : g ∈ Subgroup.closure (insert φ (N : Set G)) := by
  have hφ : φ ∈ Subgroup.closure (insert φ (N : Set G)) :=
    Subgroup.subset_closure (Set.mem_insert _ _)
  have hn : g⁻¹ * φ ∈ Subgroup.closure (insert φ (N : Set G)) :=
    Subgroup.subset_closure (Set.mem_insert_of_mem _ h)
  have e : g = φ * (g⁻¹ * φ)⁻¹ := by group
  rw [e]
  exact Subgroup.mul_mem _ hφ (Subgroup.inv_mem _ hn)

theorem row_rectangle (hrect : B0198.Moment.Arith.GaloisRectangleDyadic)
    (hrow : Means.RowCharacters) (hbig : B0198.Moment.Arith.IsEnlargedAll) (D : Datum)
    (d : LowDatum D) (g : Gal(D.L/D.F)) (c : ℝ) (hc : 0 < c) :
    ∃ (n : ℕ) (C₀ Δ K₀ : ℝ), 1 ≤ C₀ ∧ 0 < K₀ ∧
    ∀ (lr lc : Residue D d.lattice 1 × ZMod 2 →+ ZMod 2)
      (mr mc : Residue D d.lattice 1 × ZMod 2) (A B : ℝ), 2 ≤ A → 2 ≤ B →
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
        K₀ * A * B * ((1 + Real.log B) ^ n / Real.sqrt A +
          (Δ * A) ^ (20 * (n + 1 : ℝ) * (1 + C₀)) / B ^ (1 / 4 : ℝ)) := by
  classical
  have : IsGalois D.F D.L := {}
  have hT := lattice_stable d
  have hS : D.S ⊆ enlargedSet D := (hbig D).1
  set N := (residualField D d.lattice).fixingSubgroup
  have hNopen : IsOpen (N : Set Gal(D.L/D.F)) := isOpen_fixingSubgroup_residualField hT
  set H := Subgroup.closure (insert g (N : Set Gal(D.L/D.F)))
  have hNH : N ≤ H := fun x hx => Subgroup.subset_closure (Set.mem_insert_of_mem _ hx)
  have hgH : g ∈ H := Subgroup.subset_closure (Set.mem_insert _ _)
  have hHopen : IsOpen (H : Set Gal(D.L/D.F)) := Subgroup.isOpen_mono hNH hNopen
  have hHclosed : IsClosed (H : Set Gal(D.L/D.F)) := Subgroup.isClosed_of_isOpen H hHopen
  set K := IntermediateField.fixedField H
  have hKfix : K.fixingSubgroup = H :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨H, hHclosed⟩
  have hKfin : FiniteDimensional D.F K := by
    refine (InfiniteGalois.isOpen_iff_finite K).1 ?_
    rw [hKfix]
    exact hHopen
  have : NumberField K := NumberField.of_module_finite D.F K
  obtain ⟨K₀, hK₀, hR⟩ := frobenius_rectangle hrect (Module.finrank ℚ K) c hc
  obtain ⟨-, hrow2, C, hC⟩ := hrow D d
  set m := Module.finrank D.F K
  have hm : 1 ≤ m := Module.finrank_pos
  set C₀ := (m : ℝ) * (1 + Real.log (max |C| 2) / Real.log 2)
  have hC₀ : 1 ≤ C₀ := by
    have hl : 0 ≤ Real.log (max |C| 2) / Real.log 2 :=
      div_nonneg (Real.log_nonneg (le_trans one_le_two (le_max_right _ _)))
        (Real.log_pos one_lt_two).le
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    nlinarith
  refine ⟨Module.finrank ℚ K, C₀, absoluteDiscriminant K, K₀, hC₀, hK₀, ?_⟩
  intro lr lc mr mc A B hA hB rows cols hrows hcols h5 hr hs u v hu hv
  rcases cols.eq_empty_or_nonempty with hcol | ⟨q₁, hq₁⟩
  · subst hcol
    simp only [Finset.sum_empty, Finset.sum_const_zero, norm_zero]
    exact rectangle_bound_nonneg hK₀ hA hB (abs_nonneg _)
  obtain ⟨hq₁a, hq₁r, -, hlc₁, hmc₁, hq₁g⟩ := hcols q₁ hq₁
  have hgH₁ : H ≤ Subgroup.closure (insert (selPhi D.L q₁) (N : Set Gal(D.L/D.F))) := by
    refine (Subgroup.closure_le _).2 (Set.insert_subset_iff.2 ⟨mem_closure_insert_of_mul hq₁g,
      fun x hx => Subgroup.subset_closure (Set.mem_insert_of_mem _ hx)⟩)
  have hne : ∀ p ∈ rows, p ≠ q₁ := fun p hp e => hq₁r (e ▸ hp)
  have hdy : ∀ r : PrimeIdeal D.F, (2 : 𝓞 D.F) ∈ r.asIdeal → r ∈ enlargedSet D :=
    fun r h2 => hS (D.dyadic r h2)
  refine hR D.F D.L K le_rfl A B C₀ hA hB hC₀ rows cols
    (fun p h => lc (sectionExtended d p mr h) + sectionExtendedDual d p lr h mc)
    (fun p => primesLyingOver K (insert p (enlargedSet D))) id (fun q => selPhi D.L q)
    (fun p hp => ?_) (fun p hp x hx y hy => ?_) (fun p _ P h2 => ?_)
    (fun p hp P hP Q hQ hl x hx _ => ?_) (fun p hp => ?_) (fun p hp p' hp' hpp' => ?_)
    (Set.injOn_id _) (fun q _ => (selPhi_spec q).1) (fun q hq => ?_) (fun q hq p hp P hP hl => ?_)
    (fun q hq => (hcols q hq).2.2.1) hr hs u v hu hv
  · obtain ⟨hp1, -, hlp, hmp⟩ := hrows p hp
    exact (hrow2 p q₁ lr lc mr mc hp1 hq₁a (hne p hp) hlp hlc₁ hmp hmc₁).1
  · obtain ⟨hp1, -, hlp, hmp⟩ := hrows p hp
    rw [hKfix] at hx hy
    exact (hrow2 p q₁ lr lc mr mc hp1 hq₁a (hne p hp) hlp hlc₁ hmp hmc₁).2.1 x (hgH₁ hx) y
      (hgH₁ hy)
  · exact mem_primesLyingOver.2 ⟨primeUnder P, Finset.mem_insert_of_mem (hdy _
      (two_mem_primeUnder h2)), liesOver_primeUnder P⟩
  · obtain ⟨hp1, -, hlp, hmp⟩ := hrows p hp
    have hr := primeUnder_mem_of_not_mem (F := D.F) hP
    rw [Finset.mem_insert, not_or] at hr
    have hl' : Q.LiesOver (primeUnder (F := D.F) P).asIdeal := by
      have := liesOver_primeUnder (F := D.F) P
      exact Ideal.LiesOver.trans Q P.asIdeal _
    exact (hrow2 p q₁ lr lc mr mc hp1 hq₁a (hne p hp) hlp hlc₁ hmp hmc₁).2.2.2 _
      ⟨fun h2 => hr.2 (hdy _ h2), hr.2⟩ hr.1 Q hQ hl' x hx
  · obtain ⟨hp1, hpA, -, -⟩ := hrows p hp
    refine (hC K p _ hp1 fun P hP => mem_primesLyingOver.1 hP).trans ?_
    exact mul_pow_le_rpow m hA (le_trans zero_le_one (one_le_primeNorm p)) hpA
  · obtain ⟨hp1, -, hlp, hmp⟩ := hrows p hp
    obtain ⟨hp1', -, hlp', hmp'⟩ := hrows p' hp'
    obtain ⟨k, hk⟩ := h5
    obtain ⟨hN, h1, h0⟩ := row_separation hrow hS d hp1 hp1' hq₁a (hne p hp) (hne p' hp') hpp'
      hlp hlp' hlc₁ hmp hmp' hmc₁ k hk
    refine ⟨k * selTau D.L p * k⁻¹, ?_, ?_⟩
    · rw [hKfix]
      exact hNH hN
    · rw [h1, h0]
      exact one_ne_zero
  · rw [hKfix]
    have e : selPhi D.L q = g * (g⁻¹ * selPhi D.L q) := by group
    rw [e]
    exact Subgroup.mul_mem _ hgH (hNH (hcols q hq).2.2.2.2.2)
  · obtain ⟨p₀, hp₀, hl₀⟩ := mem_primesLyingOver.1 hP
    have e : p₀ = q := (eq_primeUnder hl₀).trans (eq_primeUnder (F := D.F) hl).symm
    subst e
    rcases Finset.mem_insert.1 hp₀ with h | h
    · exact (hcols _ hq).2.1 (h ▸ hp)
    · exact (hcols _ hq).1.2 h

end B0198.Moment
