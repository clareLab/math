module

public import B0199.Moment.Main.FibreRectangle
public import B0199.Moment.Main.FrobeniusRectangles
public import B0199.Moment.Main.SmallRankDetection
public import B0199.Moment.Main.LowColumns
public import B0199.Moment.Main.TameGenerator
public import B0198.RamifiedCharacters.Core.RowRectangle
public import B0198.RamifiedCharacters.Core.FarRectangle
public import B0198.RamifiedCharacters.Core.CellRectangle
public import B0198.RamifiedCharacters.Core.CellBounds
public import B0198.RamifiedCharacters.Core.PrimeCounts
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.Topology.Algebra.OpenSubgroup

@[expose] public section

noncomputable section

namespace B0199.Moment.Main

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment NumberField
open scoped Pointwise

variable {D : Datum}

theorem row_separation_p (hrow : Means.RowCharactersP) (hS : D.S ⊆ enlargedSet D)
    (d : LowDatum D) {p p' q : PrimeIdeal D.F}
    {li lj : Residue D d.lattice 1 × ZMod D.p →+ ZMod D.p}
    {mi mj : Residue D d.lattice 1 × ZMod D.p} {γi γj : ZMod D.p}
    (hp : p ∉ enlargedSet D ∧ Ideal.absNorm p.asIdeal ≡ 1 [MOD D.p])
    (hp' : p' ∉ enlargedSet D ∧ Ideal.absNorm p'.asIdeal ≡ 1 [MOD D.p])
    (hq : q ∉ enlargedSet D ∧ Ideal.absNorm q.asIdeal ≡ 1 [MOD D.p])
    (hpq : p ≠ q) (hp'q : p' ≠ q) (hpp' : p ≠ p')
    (hlp : extendedDualAction d (selPhi D p) li = li)
    (hlp' : extendedDualAction d (selPhi D p') li = li)
    (hlq : extendedDualAction d (selPhi D q) lj = lj)
    (hmp : extendedAction d (selPhi D p) mi = mi)
    (hmp' : extendedAction d (selPhi D p') mi = mi)
    (hmq : extendedAction d (selPhi D q) mj = mj) (k : Gal(D.L/D.F))
    (h5 : γi * lj (extendedAction d k mi) +
      γj * (cyclotomicModP D k * li (extendedAction d k⁻¹ mj)) ≠ 0) :
    k * selTau D p * k⁻¹ ∈ (residualField D d.lattice).fixingSubgroup ∧
      γi * lj (sectionExtended d p mi (k * selTau D p * k⁻¹)) +
          γj * sectionExtendedDual d p li (k * selTau D p * k⁻¹) mj ≠ 0 ∧
      γi * lj (sectionExtended d p' mi (k * selTau D p * k⁻¹)) +
          γj * sectionExtendedDual d p' li (k * selTau D p * k⁻¹) mj = 0 := by
  have hT := lattice_stable d
  have hpS : p ∉ D.S := fun h => hp.1 (hS h)
  have hτ := (selTau_spec D p hpS).1
  obtain ⟨hP, hlies⟩ := B0198.RamifiedCharacters.primeAbove_spec (L := D.L) p
  obtain ⟨-, hrow2, -⟩ := hrow D d
  refine ⟨?_, ?_, ?_⟩
  · have hN := inertia_le_residualField hT hpS hτ
    rw [(residualField_spec hT).1] at hN ⊢
    exact (residualKernel_normal d.lattice).conj_mem _ hN k
  · obtain ⟨-, -, hconj, -⟩ := hrow2 p q li lj mi mj γi γj hp hq hpq hlp hlq hmp hmq
    exact fun h0 => h5 ((hconj k).symm.trans h0)
  · obtain ⟨-, -, -, hin⟩ := hrow2 p' q li lj mi mj γi γj hp' hq hp'q hlp' hlq hmp' hmq
    have hl' : (k • primeAbove D.L p).LiesOver p.asIdeal := by
      constructor
      ext x
      rw [Ideal.mem_under, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
      have fix : k⁻¹ • algebraMap (𝓞 D.F) (𝓞 D.L) x = algebraMap (𝓞 D.F) (𝓞 D.L) x :=
        RingOfIntegers.ext ((k⁻¹).commutes x.val)
      rw [fix]
      exact Ideal.mem_of_liesOver (primeAbove D.L p) p.asIdeal x
    refine hin p hp.1 hpp' _ (hP.smul k) hl' _ ?_
    rw [Ideal.inertia_smul]
    exact Subgroup.mem_map.mpr ⟨_, hτ, by simp⟩

theorem fixes_zeta_of_column (hbig : Arith.EnlargedSetSpec) (d : LowDatum D)
    {g : Gal(D.L/D.F)} {q : PrimeIdeal D.F} (hqS : q ∉ enlargedSet D)
    (hqN : Ideal.absNorm q.asIdeal ≡ 1 [MOD D.p])
    (hqg : g⁻¹ * selPhi D q ∈ (residualField D d.lattice).fixingSubgroup) :
    g (zetaL D : D.L) = zetaL D := by
  have hT := lattice_stable d
  have hpq : (D.p : 𝓞 D.F) ∉ q.asIdeal := fun h => hqS ((hbig D).2.1 q h)
  have h1 := frobenius_fixes_root q hpq hqN zeta_pow_p
  have h2 : (g⁻¹ * selPhi D q) (zetaL D : D.L) = zetaL D := by
    have hk : g⁻¹ * selPhi D q ∈ residualKernel d.lattice := (residualField_spec hT).1 ▸ hqg
    exact hk.2
  have h3 : g⁻¹ (zetaL D : D.L) = zetaL D := by
    rw [AlgEquiv.mul_apply, h1] at h2
    exact h2
  calc g (zetaL D : D.L) = g (g⁻¹ (zetaL D : D.L)) := by rw [h3]
    _ = zetaL D := by rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]

theorem row_rectangle_p (hrect : Arith.GaloisRectangleP) (hbig : Arith.EnlargedSetSpec)
    (hrow : Means.RowCharactersP) (D : Datum) (d : LowDatum D) (g : Gal(D.L/D.F)) (c : ℝ)
    (hc : 0 < c) :
    ∃ (n : ℕ) (C₀ Δ K₀ : ℝ), 1 ≤ C₀ ∧ 0 < K₀ ∧
    ∀ (li lj : Residue D d.lattice 1 × ZMod D.p →+ ZMod D.p)
      (mi mj : Residue D d.lattice 1 × ZMod D.p) (γi γj : ZMod D.p) (A B : ℝ), 2 ≤ A → 2 ≤ B →
    ∀ rows cols : Finset (PrimeIdeal D.F),
      (∀ p ∈ rows, (p ∉ enlargedSet D ∧ Ideal.absNorm p.asIdeal ≡ 1 [MOD D.p]) ∧
        primeNorm p ≤ A ∧
        extendedDualAction d (selPhi D p) li = li ∧ extendedAction d (selPhi D p) mi = mi) →
      (∀ q ∈ cols, (q ∉ enlargedSet D ∧ Ideal.absNorm q.asIdeal ≡ 1 [MOD D.p]) ∧ q ∉ rows ∧
        primeNorm q ∈ Set.Icc B (2 * B) ∧
        extendedDualAction d (selPhi D q) lj = lj ∧ extendedAction d (selPhi D q) mj = mj ∧
        g⁻¹ * selPhi D q ∈ (residualField D d.lattice).fixingSubgroup) →
      (∃ k : Gal(D.L/D.F), γi * lj (extendedAction d k mi) +
        γj * (cyclotomicModP D k * li (extendedAction d k⁻¹ mj)) ≠ 0) →
      (rows.card : ℝ) ≤ c * A → (cols.card : ℝ) ≤ c * B →
    ∀ u v : PrimeIdeal D.F → ℂ, (∀ p ∈ rows, ‖u p‖ ≤ 1) → (∀ q ∈ cols, ‖v q‖ ≤ 1) →
      ‖∑ p ∈ rows, ∑ q ∈ cols, u p * v q *
        (ZMod.stdAddChar (γi * lj (sectionExtended d p mi (selPhi D q)) +
          γj * sectionExtendedDual d p li (selPhi D q) mj) : ℂ)‖ ≤
        K₀ * A * B * ((1 + Real.log B) ^ n / Real.sqrt A +
          (Δ * A) ^ (20 * (n + 1 : ℝ) * (1 + C₀)) / B ^ (1 / 4 : ℝ)) := by
  classical
  have : IsGalois D.F D.L := isGalois_closure D
  have hT := lattice_stable d
  have hS : D.S ⊆ enlargedSet D := (hbig D).1
  set N := (residualField D d.lattice).fixingSubgroup
  have hNz : ∀ x ∈ N, x (zetaL D : D.L) = zetaL D := fun x hx => by
    have hx' : x ∈ residualKernel d.lattice := (residualField_spec hT).1 ▸ hx
    exact hx'.2
  by_cases hgz : g (zetaL D : D.L) = zetaL D
  swap
  · refine ⟨0, 1, 0, 1, le_rfl, one_pos, ?_⟩
    intro li lj mi mj γi γj A B hA hB rows cols hrows hcols h5 hr hs u v hu hv
    rcases cols.eq_empty_or_nonempty with hcol | ⟨q, hq⟩
    · subst hcol
      simp only [Finset.sum_empty, Finset.sum_const_zero, norm_zero]
      exact B0198.Moment.rectangle_bound_nonneg one_pos hA hB le_rfl
    · obtain ⟨⟨hqS, hqN⟩, -, -, -, -, hqg⟩ := hcols q hq
      exact absurd (fixes_zeta_of_column hbig d hqS hqN hqg) hgz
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
  have hHz : H ≤ MulAction.stabilizer Gal(D.L/D.F) (zetaL D : D.L) :=
    (Subgroup.closure_le _).2 (Set.insert_subset_iff.2 ⟨MulAction.mem_stabilizer_iff.2 hgz,
      fun x hx => MulAction.mem_stabilizer_iff.2 (hNz x hx)⟩)
  have hζK : (zetaL D : D.L) ∈ K :=
    (IntermediateField.mem_fixedField_iff H _).2 fun x hx => MulAction.mem_stabilizer_iff.1 (hHz hx)
  have hζ : ∃ ζ : K, IsPrimitiveRoot ζ D.p :=
    ⟨⟨_, hζK⟩, IsPrimitiveRoot.of_map_of_injective (f := K.val) isPrimitiveRoot_zeta
      K.val.injective⟩
  obtain ⟨K₀, hK₀, hR⟩ := frobenius_rectangle_p hrect D.p D.odd D.inputs (Module.finrank ℚ K) c hc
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
  intro li lj mi mj γi γj A B hA hB rows cols hrows hcols h5 hr hs u v hu hv
  rcases cols.eq_empty_or_nonempty with hcol | ⟨q₁, hq₁⟩
  · subst hcol
    simp only [Finset.sum_empty, Finset.sum_const_zero, norm_zero]
    exact B0198.Moment.rectangle_bound_nonneg hK₀ hA hB (abs_nonneg _)
  obtain ⟨hq₁a, hq₁r, -, hlj₁, hmj₁, hq₁g⟩ := hcols q₁ hq₁
  have hgH₁ : H ≤ Subgroup.closure (insert (selPhi D q₁) (N : Set Gal(D.L/D.F))) :=
    (Subgroup.closure_le _).2 (Set.insert_subset_iff.2
      ⟨B0198.Moment.mem_closure_insert_of_mul hq₁g,
        fun x hx => Subgroup.subset_closure (Set.mem_insert_of_mem _ hx)⟩)
  have hne : ∀ p ∈ rows, p ≠ q₁ := fun p hp e => hq₁r (e ▸ hp)
  have habove : ∀ r : PrimeIdeal D.F, (D.p : 𝓞 D.F) ∈ r.asIdeal → r ∈ enlargedSet D :=
    fun r h => (hbig D).2.1 r h
  refine hR D.F D.L K le_rfl hζ A B C₀ hA hB hC₀ rows cols
    (fun p h => γi * lj (sectionExtended d p mi h) + γj * sectionExtendedDual d p li h mj)
    (fun p => B0198.Moment.primesLyingOver K (insert p (enlargedSet D))) id
    (fun q => selPhi D q)
    (fun p hp => ?_) (fun p hp x hx y hy => ?_) (fun p _ w hw => ?_)
    (fun p hp w hw Q hQ hl x hx _ => ?_) (fun p hp => ?_) (fun p hp p' hp' hpp' => ?_)
    (Set.injOn_id _) (fun q _ => (selPhi_spec D q).1) (fun q hq => ?_)
    (fun q hq p hp w hw hl => ?_) (fun q hq => (hcols q hq).2.2.1) hr hs u v hu hv
  · obtain ⟨hp1, -, hlp, hmp⟩ := hrows p hp
    exact (hrow2 p q₁ li lj mi mj γi γj hp1 hq₁a (hne p hp) hlp hlj₁ hmp hmj₁).1
  · obtain ⟨hp1, -, hlp, hmp⟩ := hrows p hp
    rw [hKfix] at hx hy
    exact (hrow2 p q₁ li lj mi mj γi γj hp1 hq₁a (hne p hp) hlp hlj₁ hmp hmj₁).2.1 x (hgH₁ hx) y
      (hgH₁ hy)
  · refine B0198.Moment.mem_primesLyingOver.2 ⟨B0198.Moment.primeUnder (F := D.F) w,
      Finset.mem_insert_of_mem (habove _ ?_), B0198.Moment.liesOver_primeUnder w⟩
    change (D.p : 𝓞 D.F) ∈ w.asIdeal.comap (algebraMap (𝓞 D.F) (𝓞 K))
    rw [Ideal.mem_comap, map_natCast]
    exact hw
  · obtain ⟨hp1, -, hlp, hmp⟩ := hrows p hp
    have hr := B0198.Moment.primeUnder_mem_of_not_mem (F := D.F) hw
    rw [Finset.mem_insert, not_or] at hr
    have hl' : Q.LiesOver (B0198.Moment.primeUnder (F := D.F) w).asIdeal := by
      have := B0198.Moment.liesOver_primeUnder (F := D.F) w
      exact Ideal.LiesOver.trans Q w.asIdeal _
    exact (hrow2 p q₁ li lj mi mj γi γj hp1 hq₁a (hne p hp) hlp hlj₁ hmp hmj₁).2.2.2 _ hr.2
      hr.1 Q hQ hl' x hx
  · obtain ⟨hp1, hpA, -, -⟩ := hrows p hp
    refine (hC K p _ hp1 fun P hP => B0198.Moment.mem_primesLyingOver.1 hP).trans ?_
    exact B0198.Moment.mul_pow_le_rpow m hA
      (le_trans zero_le_one (B0198.Moment.one_le_primeNorm p)) hpA
  · obtain ⟨hp1, -, hlp, hmp⟩ := hrows p hp
    obtain ⟨hp1', -, hlp', hmp'⟩ := hrows p' hp'
    obtain ⟨k, hk⟩ := h5
    obtain ⟨hN, h1, h0⟩ := row_separation_p hrow hS d hp1 hp1' hq₁a (hne p hp) (hne p' hp')
      hpp' hlp hlp' hlj₁ hmp hmp' hmj₁ k hk
    refine ⟨k * selTau D p * k⁻¹, ?_, fun e => h1 (e.trans h0)⟩
    rw [hKfix]
    exact hNH hN
  · rw [hKfix]
    have e : selPhi D q = g * (g⁻¹ * selPhi D q) := by group
    rw [e]
    exact Subgroup.mul_mem _ hgH (hNH (hcols q hq).2.2.2.2.2)
  · obtain ⟨p₀, hp₀, hl₀⟩ := B0198.Moment.mem_primesLyingOver.1 hw
    have e : p₀ = q :=
      (B0198.Moment.eq_primeUnder hl₀).trans (B0198.Moment.eq_primeUnder (F := D.F) hl).symm
    subst e
    rcases Finset.mem_insert.1 hp₀ with h | h
    · exact (hcols _ hq).2.1 (h ▸ hp)
    · exact (hcols _ hq).1.1 h

theorem row_rectangle_far_p (hrect : Arith.GaloisRectangleP) (hbig : Arith.EnlargedSetSpec)
    (hrow : Means.RowCharactersP) (D : Datum) (d : LowDatum D) (g : Gal(D.L/D.F)) (c : ℝ)
    (hc : 0 < c) :
    ∃ (n : ℕ) (E K : ℝ), 0 ≤ E ∧ 0 < K ∧
    ∀ (li lj : Residue D d.lattice 1 × ZMod D.p →+ ZMod D.p)
      (mi mj : Residue D d.lattice 1 × ZMod D.p) (γi γj : ZMod D.p) (A B : ℝ), 2 ≤ A →
      A ^ E ≤ B → 2 ≤ B →
    ∀ rows cols : Finset (PrimeIdeal D.F),
      (∀ p ∈ rows, (p ∉ enlargedSet D ∧ Ideal.absNorm p.asIdeal ≡ 1 [MOD D.p]) ∧
        primeNorm p ≤ A ∧
        extendedDualAction d (selPhi D p) li = li ∧ extendedAction d (selPhi D p) mi = mi) →
      (∀ q ∈ cols, (q ∉ enlargedSet D ∧ Ideal.absNorm q.asIdeal ≡ 1 [MOD D.p]) ∧ q ∉ rows ∧
        primeNorm q ∈ Set.Icc B (2 * B) ∧
        extendedDualAction d (selPhi D q) lj = lj ∧ extendedAction d (selPhi D q) mj = mj ∧
        g⁻¹ * selPhi D q ∈ (residualField D d.lattice).fixingSubgroup) →
      (∃ k : Gal(D.L/D.F), γi * lj (extendedAction d k mi) +
        γj * (cyclotomicModP D k * li (extendedAction d k⁻¹ mj)) ≠ 0) →
      (rows.card : ℝ) ≤ c * A → (cols.card : ℝ) ≤ c * B →
    ∀ u v : PrimeIdeal D.F → ℂ, (∀ p ∈ rows, ‖u p‖ ≤ 1) → (∀ q ∈ cols, ‖v q‖ ≤ 1) →
      ‖∑ p ∈ rows, ∑ q ∈ cols, u p * v q *
        (ZMod.stdAddChar (γi * lj (sectionExtended d p mi (selPhi D q)) +
          γj * sectionExtendedDual d p li (selPhi D q) mj) : ℂ)‖ ≤
        K * A * B * (1 + Real.log B) ^ n / Real.sqrt A := by
  obtain ⟨n, C₀, Δ, K₀, hC₀, hK₀, h⟩ := row_rectangle_p hrect hbig hrow D d g c hc
  set x : ℝ := 20 * (n + 1 : ℝ) * (1 + C₀)
  have hx : 0 ≤ x := mul_nonneg (by positivity) (by linarith)
  refine ⟨n, 4 * x + 2, K₀ * (1 + (|Δ| + 1) ^ x), by linarith,
    mul_pos hK₀ (by positivity), ?_⟩
  intro li lj mi mj γi γj A B hA hAB hB rows cols hrows hcols h5 hr hs u v hu hv
  refine (h li lj mi mj γi γj A B hA hB rows cols hrows hcols h5 hr hs u v hu hv).trans ?_
  have hA0 : 0 < A := by linarith
  have hL : 1 ≤ (1 + Real.log B) ^ n :=
    one_le_pow₀ (by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ B)])
  have he := B0198.Moment.rectangle_error_le (Δ := Δ) hA hx le_rfl hAB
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

theorem far_rectangle_p (hrect : Arith.GaloisRectangleP) (hbig : Arith.EnlargedSetSpec)
    (hrow : Means.RowCharactersP) (D : Datum) (d : LowDatum D) (c : ℝ) (hc : 0 < c) :
    ∃ (n : ℕ) (E K : ℝ), 0 ≤ E ∧ 0 < K ∧
    ∀ (li lj : Residue D d.lattice 1 × ZMod D.p →+ ZMod D.p)
      (mi mj : Residue D d.lattice 1 × ZMod D.p) (γi γj : ZMod D.p) (A B : ℝ), 2 ≤ A →
      A ^ E ≤ B → 2 ≤ B →
    ∀ rows cols : Finset (PrimeIdeal D.F),
      (∀ p ∈ rows, (p ∉ enlargedSet D ∧ Ideal.absNorm p.asIdeal ≡ 1 [MOD D.p]) ∧
        primeNorm p ≤ A ∧
        extendedDualAction d (selPhi D p) li = li ∧ extendedAction d (selPhi D p) mi = mi) →
      (∀ q ∈ cols, (q ∉ enlargedSet D ∧ Ideal.absNorm q.asIdeal ≡ 1 [MOD D.p]) ∧ q ∉ rows ∧
        primeNorm q ∈ Set.Icc B (2 * B) ∧
        extendedDualAction d (selPhi D q) lj = lj ∧ extendedAction d (selPhi D q) mj = mj) →
      (∃ k : Gal(D.L/D.F), γi * lj (extendedAction d k mi) +
        γj * (cyclotomicModP D k * li (extendedAction d k⁻¹ mj)) ≠ 0) →
      (rows.card : ℝ) ≤ c * A → (cols.card : ℝ) ≤ c * B →
    ∀ u v : PrimeIdeal D.F → ℂ, (∀ p ∈ rows, ‖u p‖ ≤ 1) → (∀ q ∈ cols, ‖v q‖ ≤ 1) →
      ‖∑ p ∈ rows, ∑ q ∈ cols, u p * v q *
        (ZMod.stdAddChar (γi * lj (sectionExtended d p mi (selPhi D q)) +
          γj * sectionExtendedDual d p li (selPhi D q) mj) : ℂ)‖ ≤
        K * A * B * (1 + Real.log B) ^ n / Real.sqrt A := by
  classical
  have : IsGalois D.F D.L := isGalois_closure D
  set N := (residualField D d.lattice).fixingSubgroup
  have hNopen : IsOpen (N : Set Gal(D.L/D.F)) :=
    isOpen_fixingSubgroup_residualField (lattice_stable d)
  have : Finite (Gal(D.L/D.F) ⧸ N) := Subgroup.quotient_finite_of_isOpen N hNopen
  have : Fintype (Gal(D.L/D.F) ⧸ N) := Fintype.ofFinite _
  have key := fun x : Gal(D.L/D.F) ⧸ N => row_rectangle_far_p hrect hbig hrow D d x.out c hc
  choose n E K hE hK h using key
  refine ⟨Finset.univ.sup n, ∑ x, E x, 1 + ∑ x, K x, Finset.sum_nonneg fun x _ => hE x,
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun x _ => (hK x).le), ?_⟩
  intro li lj mi mj γi γj A B hA hAB hB rows cols hrows hcols h5 hr hs u v hu hv
  have hA0 : 0 < A := by linarith
  have hA1 : (1 : ℝ) ≤ A := by linarith
  have hL1 : (1 : ℝ) ≤ 1 + Real.log B := by
    linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ B)]
  have hsq : 0 < Real.sqrt A := Real.sqrt_pos.2 hA0
  set f : PrimeIdeal D.F → PrimeIdeal D.F → ℂ := fun p q => u p * v q *
    (ZMod.stdAddChar (γi * lj (sectionExtended d p mi (selPhi D q)) +
      γj * sectionExtendedDual d p li (selPhi D q) mj) : ℂ)
  set col : PrimeIdeal D.F → Gal(D.L/D.F) ⧸ N := fun q => QuotientGroup.mk (selPhi D q)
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
        refine (h x li lj mi mj γi γj A B hA hEx hB rows (cols.filter fun q => col q = x)
          hrows (fun q hq => ?_) h5 hr ?_ u v hu
          (fun q hq => hv q (Finset.mem_filter.1 hq).1)).trans ?_
        · obtain ⟨hq, hqx⟩ := Finset.mem_filter.1 hq
          obtain ⟨h1, h2, h3, h4, h6⟩ := hcols q hq
          refine ⟨h1, h2, h3, h4, h6, ?_⟩
          have e : (QuotientGroup.mk x.out : Gal(D.L/D.F) ⧸ N) =
              QuotientGroup.mk (selPhi D q) := by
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

theorem rpow_le_of_log_log {A B E : ℝ} (hA : 1 < A) (hB : 1 < B) (hE : 0 < E)
    (h : Real.log E ≤ Real.log (Real.log B) - Real.log (Real.log A)) : A ^ E ≤ B := by
  have hla : 0 < Real.log A := Real.log_pos hA
  have hlb : 0 < Real.log B := Real.log_pos hB
  have h1 : Real.log (E * Real.log A) ≤ Real.log (Real.log B) := by
    rw [Real.log_mul hE.ne' hla.ne']
    linarith
  have h2 : E * Real.log A ≤ Real.log B := (Real.log_le_log_iff (mul_pos hE hla) hlb).1 h1
  rw [Real.rpow_def_of_pos (by linarith), mul_comm]
  calc Real.exp (E * Real.log A) ≤ Real.exp (Real.log B) := Real.exp_le_exp.2 h2
    _ = B := Real.exp_log (by linarith)

theorem scale_sqrt_le {K A A' B X Y : ℝ} (hK : 0 ≤ K) (hA : 0 < A) (hAA : A ≤ A')
    (hA' : A' ≤ 2 * A) (hB : 0 ≤ B) (hX : 0 ≤ X) (hXY : X ≤ Y) :
    K * A' * B * X / Real.sqrt A' ≤ 2 * K * A * B * Y / Real.sqrt A := by
  have hA'0 : 0 < A' := hA.trans_le hAA
  have hs : Real.sqrt A * Real.sqrt A = A := Real.mul_self_sqrt hA.le
  have e1 : K * A' * B * X / Real.sqrt A' = K * B * X * (A' / Real.sqrt A') := by ring
  have e2 : 2 * K * A * B * Y / Real.sqrt A = 2 * K * B * Y * (A / Real.sqrt A) := by ring
  rw [e1, e2, Real.div_sqrt, Real.div_sqrt]
  have hsq : Real.sqrt A' ≤ 2 * Real.sqrt A :=
    calc Real.sqrt A' ≤ Real.sqrt ((2 * Real.sqrt A) * (2 * Real.sqrt A)) :=
          Real.sqrt_le_sqrt (by nlinarith [hs])
      _ = 2 * Real.sqrt A := Real.sqrt_mul_self (by positivity)
  calc K * B * X * Real.sqrt A' ≤ K * B * Y * (2 * Real.sqrt A) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hXY (mul_nonneg hK hB)) hsq (Real.sqrt_nonneg _)
          (mul_nonneg (mul_nonneg hK hB) (hX.trans hXY))
    _ = 2 * K * B * Y * Real.sqrt A := by ring

theorem cellIndex_nonneg_of_large {F : Type} [Field F] [NumberField F] {H : ℝ}
    {q : PrimeIdeal F} (hq : IsLargePrime H q) : 0 ≤ cellIndex H q :=
  Int.floor_nonneg.2 (div_nonneg (Real.log_nonneg ((one_le_div (Real.exp_pos _)).2 hq.le))
    (log_cellBase_pos H).le)

theorem cellStart_le {F : Type} [Field F] [NumberField F] (H : ℝ) (q : PrimeIdeal F) :
    Real.exp (Real.log (Real.log H) ^ 8) *
      (1 + Real.exp (-Real.log (Real.log H) ^ 2)) ^ cellIndex H q ≤ primeNorm q :=
  B0198.Moment.mul_zpow_floor_le (zero_lt_one.trans_le (B0198.Moment.one_le_primeNorm q))
    (Real.exp_pos _) (by linarith [Real.exp_pos (-Real.log (Real.log H) ^ 2)])

theorem le_cellEnd {F : Type} [Field F] [NumberField F] (H : ℝ) (q : PrimeIdeal F) :
    primeNorm q ≤ Real.exp (Real.log (Real.log H) ^ 8) *
      (1 + Real.exp (-Real.log (Real.log H) ^ 2)) ^ (cellIndex H q + 1) :=
  B0198.Moment.le_mul_zpow_floor (zero_lt_one.trans_le (B0198.Moment.one_le_primeNorm q))
    (Real.exp_pos _) (by linarith [Real.exp_pos (-Real.log (Real.log H) ^ 2)])

theorem fibreRectangleConditional : FibreRectangleConditional := by
  intro hrect hbig _ _ hrow D d
  obtain ⟨c₀, hc₀, hcount⟩ := B0198.Moment.exists_card_primes_le (F := D.F)
  obtain ⟨n, E, K, hE, hK, hR⟩ := far_rectangle_p hrect hbig hrow D d (2 * c₀) (by positivity)
  refine ⟨2 * n, E, 2 * K, hE, by positivity, ?_⟩
  intro H hb li lj mi mj γi γj R Q c₁ c₂ u v hfar hRc hQc _ hW hu hv
  set Z := Real.exp (Real.log (Real.log H) ^ 8) with hZdef
  set θ := 1 + Real.exp (-Real.log (Real.log H) ^ 2) with hθdef
  have hZ0 : 0 < Z := Real.exp_pos _
  have hZ2 : 2 ≤ Z := B0198.Moment.two_le_exp_one.trans (Real.exp_le_exp.2 (one_le_pow₀ hb))
  have hθ1 : 1 < θ := by linarith [Real.exp_pos (-Real.log (Real.log H) ^ 2)]
  have hθ2 : θ ≤ 2 := by
    have : Real.exp (-Real.log (Real.log H) ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg (Real.log (Real.log H))])
    linarith
  have hθ0 : θ ≠ 0 := by linarith
  have hP : 0 ≤ (1 + Real.log H) ^ (2 * n) := (even_two_mul n).pow_nonneg _
  have hRHS : 0 ≤ 2 * K * (Z * θ ^ c₁) * (Z * θ ^ c₂) * (1 + Real.log H) ^ (2 * n) /
      Real.sqrt (Z * θ ^ c₁) := by
    have h1 : 0 < θ ^ c₁ := zpow_pos (by linarith) _
    have h2 : 0 < θ ^ c₂ := zpow_pos (by linarith) _
    exact div_nonneg (mul_nonneg (by positivity) hP) (Real.sqrt_nonneg _)
  rcases R.eq_empty_or_nonempty with hR0 | ⟨p₀, hp₀⟩
  · rw [hR0, Finset.sum_empty, norm_zero]
    exact hRHS
  rcases Q.eq_empty_or_nonempty with hQ0 | ⟨q₀, hq₀⟩
  · simp only [hQ0, Finset.sum_empty, Finset.sum_const_zero, norm_zero]
    exact hRHS
  obtain ⟨-, -, hp₀L, hp₀c, -, -⟩ := hRc p₀ hp₀
  obtain ⟨-, -, hq₀L, hq₀c, hq₀H, -, -⟩ := hQc q₀ hq₀
  have hc₁ : 0 ≤ c₁ := hp₀c ▸ cellIndex_nonneg_of_large hp₀L
  have hc₂ : 0 ≤ c₂ := hq₀c ▸ cellIndex_nonneg_of_large hq₀L
  have hZA : Z ≤ Z * θ ^ c₁ := le_mul_of_one_le_right hZ0.le (one_le_zpow₀ hθ1.le hc₁)
  have hZB : Z ≤ Z * θ ^ c₂ := le_mul_of_one_le_right hZ0.le (one_le_zpow₀ hθ1.le hc₂)
  have hA2 : 2 ≤ Z * θ ^ c₁ := hZ2.trans hZA
  have hB2 : 2 ≤ Z * θ ^ c₂ := hZ2.trans hZB
  have hA0 : 0 < Z * θ ^ c₁ := by linarith
  have hAe : Z * θ ^ (c₁ + 1) = Z * θ ^ c₁ * θ := by rw [zpow_add_one₀ hθ0, mul_assoc]
  have hBe : Z * θ ^ (c₂ + 1) = Z * θ ^ c₂ * θ := by rw [zpow_add_one₀ hθ0, mul_assoc]
  have hAA : Z * θ ^ c₁ ≤ Z * θ ^ (c₁ + 1) := by rw [hAe]; nlinarith
  have hA'2 : Z * θ ^ (c₁ + 1) ≤ 2 * (Z * θ ^ c₁) := by rw [hAe]; nlinarith
  have hfar' : (Z * θ ^ c₁) ^ (2 * (E + 1)) ≤ Z * θ ^ c₂ :=
    rpow_le_of_log_log (by linarith) (by linarith) (by linarith) hfar
  have hAB : (Z * θ ^ (c₁ + 1)) ^ E ≤ Z * θ ^ c₂ := by
    have hsq : Z * θ ^ (c₁ + 1) ≤ (Z * θ ^ c₁) ^ (2 : ℝ) := by
      rw [hAe, Real.rpow_two]
      nlinarith
    calc (Z * θ ^ (c₁ + 1)) ^ E ≤ ((Z * θ ^ c₁) ^ (2 : ℝ)) ^ E :=
          Real.rpow_le_rpow (by linarith) hsq hE
      _ = (Z * θ ^ c₁) ^ (2 * E) := (Real.rpow_mul hA0.le 2 E).symm
      _ ≤ (Z * θ ^ c₁) ^ (2 * (E + 1)) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ ≤ Z * θ ^ c₂ := hfar'
  have hcc : c₁ ≠ c₂ := by
    intro e
    rw [e, sub_self] at hfar
    have : 0 < Real.log (2 * (E + 1)) := Real.log_pos (by linarith)
    linarith
  have hrows : ∀ p ∈ R, (p ∉ enlargedSet D ∧ Ideal.absNorm p.asIdeal ≡ 1 [MOD D.p]) ∧
      primeNorm p ≤ Z * θ ^ (c₁ + 1) ∧
      extendedDualAction d (selPhi D p) li = li ∧ extendedAction d (selPhi D p) mi = mi := by
    intro p hp
    obtain ⟨h1, h2, -, h4, h5, h6⟩ := hRc p hp
    refine ⟨⟨h1, h2⟩, ?_, h5, h6⟩
    have := le_cellEnd H p
    rwa [h4] at this
  have hcols : ∀ q ∈ Q, (q ∉ enlargedSet D ∧ Ideal.absNorm q.asIdeal ≡ 1 [MOD D.p]) ∧
      q ∉ R ∧ primeNorm q ∈ Set.Icc (Z * θ ^ c₂) (2 * (Z * θ ^ c₂)) ∧
      extendedDualAction d (selPhi D q) lj = lj ∧ extendedAction d (selPhi D q) mj = mj := by
    intro q hq
    obtain ⟨h1, h2, -, h4, -, h6, h7⟩ := hQc q hq
    refine ⟨⟨h1, h2⟩, fun hqR => hcc ((hRc q hqR).2.2.2.1.symm.trans h4), ⟨?_, ?_⟩, h6, h7⟩
    · have := cellStart_le H q
      rwa [h4] at this
    · have := le_cellEnd H q
      rw [h4, hBe] at this
      refine this.trans ?_
      nlinarith
  have hcard : ∀ (S : Finset (PrimeIdeal D.F)) (Y : ℝ), 1 ≤ Y → (∀ p ∈ S, primeNorm p ≤ Y) →
      (S.card : ℝ) ≤ c₀ * Y := fun S Y hY h =>
    (B0198.Moment.card_le_ncard_primes S Y h).trans (hcount Y hY)
  have hr : (R.card : ℝ) ≤ 2 * c₀ * (Z * θ ^ (c₁ + 1)) := by
    refine (hcard R _ (by linarith) fun p hp => (hrows p hp).2.1).trans ?_
    nlinarith
  have hs : (Q.card : ℝ) ≤ 2 * c₀ * (Z * θ ^ c₂) := by
    have := hcard Q (2 * (Z * θ ^ c₂)) (by linarith) fun q hq => ((hcols q hq).2.2.1).2
    linarith
  have hmain := hR li lj mi mj γi γj _ _ (hA2.trans hAA) hAB hB2 R Q hrows hcols hW hr hs u v
    (fun p _ => hu p) (fun q _ => hv q)
  refine hmain.trans ?_
  have hlog : (1 + Real.log (Z * θ ^ c₂)) ^ n ≤ (1 + Real.log H) ^ (2 * n) := by
    have h1 := cellStart_le H q₀
    rw [hq₀c] at h1
    have h0 : 1 ≤ 1 + Real.log (Z * θ ^ c₂) := by
      linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ Z * θ ^ c₂)]
    refine (pow_le_pow_right₀ h0 (by omega : n ≤ 2 * n)).trans
      (pow_le_pow_left₀ (by linarith) ?_ _)
    linarith [Real.log_le_log (by linarith) (h1.trans hq₀H)]
  exact scale_sqrt_le hK.le hA0 hAA hA'2 (by linarith)
    (pow_nonneg (by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ Z * θ ^ c₂)]) n) hlog

end B0199.Moment.Main
