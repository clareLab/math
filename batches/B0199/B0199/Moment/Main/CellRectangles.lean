module

public import B0199.Moment.Main.PairConditions
public import B0198.RamifiedCharacters.Core.RecordFibres

@[expose] public section

noncomputable section

namespace B0199.Moment.Main

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment NumberField Filter Topology

variable {D : Datum}

open scoped Classical

def rowValue (d : LowDatum D) (γ : ZMod D.p × ZMod D.p)
    (lp lq : Residue D d.lattice 1 × ZMod D.p →+ ZMod D.p)
    (mp mq : Residue D d.lattice 1 × ZMod D.p) (p : PrimeIdeal D.F) (h : Gal(D.L/D.F)) :
    ZMod D.p :=
  γ.1 * lq (sectionExtended d p mp h) + γ.2 * sectionExtendedDual d p lp h mq

def pairOffset (d : LowDatum D) (lp : Residue D d.lattice 1 × ZMod D.p →+ ZMod D.p)
    (mq : Residue D d.lattice 1 × ZMod D.p) (p q : PrimeIdeal D.F) : ZMod D.p :=
  lp (sectionExtended d q mq (selPhi D p)) - sectionExtendedDual d p lp (selPhi D q) mq

def pairWeight (d : LowDatum D) (H Dstar : ℝ) (Ks : List (IntermediateField D.F D.L))
    (Is : List (ℝ → ℝ × ℝ)) (C₀ w : ℝ) (a : PrimeIdeal D.F → Residue D d.lattice 1 → Prop)
    (g : PrimeIdeal D.F →₀ ZMod D.p) (zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod D.p)
    (t : (↥g.support → Residue D d.lattice 1) × Residue D d.lattice 1 × Residue D d.lattice 1)
    (t' : (↥g.support → (Residue D d.lattice 1 →+ ZMod D.p)) ×
      (Residue D d.lattice 1 →+ ZMod D.p) × (Residue D d.lattice 1 →+ ZMod D.p))
    (γ : ZMod D.p × ZMod D.p) (p q : PrimeIdeal D.F) : ℂ :=
  if PairCondition d H Dstar Ks Is C₀ w a g zS t t' γ p q then
    (ZMod.stdAddChar (phaseConst d g zS t.1 t'.1 +
        γ.2 * pairOffset d (dualLift d t.2.1 t'.2.1) (t.2.2, 1) p q) : ℂ) /
      ((∏ x ∈ g.support.filter (fun x => IsLargePrime H x), (kernelCard d x : ℝ) : ℝ) : ℂ)
  else 0

def rowWeight (d : LowDatum D) (g : PrimeIdeal D.F →₀ ZMod D.p)
    (zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod D.p)
    (s : ↥g.support → Residue D d.lattice 1)
    (l : ↥g.support → (Residue D d.lattice 1 →+ ZMod D.p)) (p : PrimeIdeal D.F) (c : ZMod D.p)
    (sp : Residue D d.lattice 1) (lp : Residue D d.lattice 1 →+ ZMod D.p) : ℂ :=
  (ZMod.stdAddChar (phaseRow d g zS s l p c sp lp) : ℂ) / (kernelCard d p : ℂ)

theorem norm_stdAddChar (x : ZMod D.p) : ‖(ZMod.stdAddChar x : ℂ)‖ = 1 := by
  rw [ZMod.stdAddChar_apply]
  simp

theorem one_le_kernelCard (d : LowDatum D) (p : PrimeIdeal D.F) : (1 : ℝ) ≤ kernelCard d p := by
  exact_mod_cast kernelCard_pos d p

theorem norm_rowWeight_le (d : LowDatum D) (g : PrimeIdeal D.F →₀ ZMod D.p)
    (zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod D.p)
    (s : ↥g.support → Residue D d.lattice 1)
    (l : ↥g.support → (Residue D d.lattice 1 →+ ZMod D.p)) (p : PrimeIdeal D.F) (c : ZMod D.p)
    (sp : Residue D d.lattice 1) (lp : Residue D d.lattice 1 →+ ZMod D.p) :
    ‖rowWeight d g zS s l p c sp lp‖ ≤ 1 := by
  have h1 := one_le_kernelCard d p
  unfold rowWeight
  rw [norm_div, norm_stdAddChar, Complex.norm_natCast]
  exact (div_le_one (by linarith)).2 h1

theorem prod_largePosition_eq (d : LowDatum D) (H : ℝ) (P : Finset (PrimeIdeal D.F)) :
    ∏ i : LargePosition H P, (kernelCard d i.1.1 : ℝ) =
      ∏ x ∈ P.filter (fun x => IsLargePrime H x), (kernelCard d x : ℝ) := by
  exact B0198.Moment.prod_subtype_subtype P {x | IsLargePrime H x} (fun x => (kernelCard d x : ℝ))

set_option linter.deprecated false in
theorem prod_largePosition_pair (d : LowDatum D) (H : ℝ) {g : PrimeIdeal D.F →₀ ZMod D.p}
    {p q : PrimeIdeal D.F} {γ : ZMod D.p × ZMod D.p} (h1 : γ.1 ≠ 0) (h2 : γ.2 ≠ 0)
    (hp : p ∉ g.support) (hq : q ∉ g.support) (hpq : p ≠ q) (hpL : IsLargePrime H p)
    (hqL : IsLargePrime H q) :
    ∏ i : LargePosition H (pairUpdate g p q γ).support, (kernelCard d i.1.1 : ℝ) =
      kernelCard d p * kernelCard d q *
        ∏ x ∈ g.support.filter (fun x => IsLargePrime H x), (kernelCard d x : ℝ) := by
  have hq' : q ∉ g.support.filter (fun x => IsLargePrime H x) :=
    fun h => hq (Finset.mem_filter.1 h).1
  have hp' : p ∉ insert q (g.support.filter (fun x => IsLargePrime H x)) := by
    rw [Finset.mem_insert, Finset.mem_filter]
    rintro (h | ⟨h, -⟩)
    · exact hpq h
    · exact hp h
  rw [prod_largePosition_eq, support_pairUpdate h1 h2, Finset.filter_insert,
    Finset.filter_insert, if_pos hpL, if_pos hqL, Finset.prod_insert hp', Finset.prod_insert hq',
    mul_assoc]

set_option linter.deprecated false in
theorem pairDeletionTerm_eq_re (d : LowDatum D) {H Dstar : ℝ}
    {Ks : List (IntermediateField D.F D.L)} {Is : List (ℝ → ℝ × ℝ)} {C₀ w : ℝ}
    {a : PrimeIdeal D.F → Residue D d.lattice 1 → Prop} {g : PrimeIdeal D.F →₀ ZMod D.p}
    {zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod D.p}
    {t : (↥g.support → Residue D d.lattice 1) × Residue D d.lattice 1 × Residue D d.lattice 1}
    {t' : (↥g.support → (Residue D d.lattice 1 →+ ZMod D.p)) ×
      (Residue D d.lattice 1 →+ ZMod D.p) × (Residue D d.lattice 1 →+ ZMod D.p)}
    {γ : ZMod D.p × ZMod D.p} {p q : PrimeIdeal D.F} (hpL : IsLargePrime H p)
    (hqL : IsLargePrime H q) :
    pairDeletionTerm d H Dstar Ks Is C₀ w a g zS t t' γ p q =
      (pairWeight d H Dstar Ks Is C₀ w a g zS t t' γ p q *
        (rowWeight d g zS t.1 t'.1 p γ.1 t.2.1 t'.2.1 *
          rowWeight d g zS t.1 t'.1 q γ.2 t.2.2 t'.2.2 *
          (ZMod.stdAddChar (rowValue d γ (dualLift d t.2.1 t'.2.1) (dualLift d t.2.2 t'.2.2)
            (t.2.1, 1) (t.2.2, 1) p (selPhi D q)) : ℂ))).re := by
  unfold pairDeletionTerm
  split_ifs with h hm hc
  · rw [pairWeight, if_pos ⟨h, hm, hc⟩, phase_pairUpdate d h zS t t',
      prod_largePosition_pair d H h.2.2.2.1 h.2.2.2.2 h.1 h.2.1 h.2.2.1 hpL hqL,
      crossTerm_eq, crossTerm_eq]
    have e : (ZMod.stdAddChar (phaseConst d g zS t.1 t'.1 +
        phaseRow d g zS t.1 t'.1 p γ.1 t.2.1 t'.2.1 +
        phaseRow d g zS t.1 t'.1 q γ.2 t.2.2 t'.2.2 +
        γ.2 * dualLift d t.2.1 t'.2.1 (sectionExtended d q (t.2.2, 1) (selPhi D p)) +
        γ.1 * dualLift d t.2.2 t'.2.2 (sectionExtended d p (t.2.1, 1) (selPhi D q))) : ℂ) =
        (ZMod.stdAddChar (phaseConst d g zS t.1 t'.1 +
          γ.2 * pairOffset d (dualLift d t.2.1 t'.2.1) (t.2.2, 1) p q) : ℂ) *
        (ZMod.stdAddChar (phaseRow d g zS t.1 t'.1 p γ.1 t.2.1 t'.2.1) : ℂ) *
        (ZMod.stdAddChar (phaseRow d g zS t.1 t'.1 q γ.2 t.2.2 t'.2.2) : ℂ) *
        (ZMod.stdAddChar (rowValue d γ (dualLift d t.2.1 t'.2.1) (dualLift d t.2.2 t'.2.2)
          (t.2.1, 1) (t.2.2, 1) p (selPhi D q)) : ℂ) := by
      rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
      congr 1
      unfold pairOffset rowValue
      ring
    rw [e, ← Complex.div_ofReal_re]
    congr 1
    unfold rowWeight
    push_cast
    ring
  · rw [pairWeight, if_neg (fun hP => hc hP.2.2), zero_div, zero_mul, Complex.zero_re]
  · rw [pairWeight, if_neg (fun hP => hm hP.2.1), zero_mul, Complex.zero_re]
  · rw [pairWeight, if_neg (fun hP => h hP.1), zero_mul, Complex.zero_re]

set_option linter.deprecated false in
theorem isPairRow_of_pairCondition (d : LowDatum D) {H Dstar : ℝ}
    {Ks : List (IntermediateField D.F D.L)} {Is : List (ℝ → ℝ × ℝ)} {C₀ w : ℝ}
    {a : PrimeIdeal D.F → Residue D d.lattice 1 → Prop} {g : PrimeIdeal D.F →₀ ZMod D.p}
    {zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod D.p}
    {t : (↥g.support → Residue D d.lattice 1) × Residue D d.lattice 1 × Residue D d.lattice 1}
    {t' : (↥g.support → (Residue D d.lattice 1 →+ ZMod D.p)) ×
      (Residue D d.lattice 1 →+ ZMod D.p) × (Residue D d.lattice 1 →+ ZMod D.p)}
    {γ : ZMod D.p × ZMod D.p} {p q : PrimeIdeal D.F} (hpL : IsLargePrime H p)
    (hqL : IsLargePrime H q) (h : PairCondition d H Dstar Ks Is C₀ w a g zS t t' γ p q) :
    IsPairRow d a g.support t.2.1 t'.2.1 p ∧ IsPairRow d a g.support t.2.2 t'.2.2 q := by
  obtain ⟨⟨hp, hq, hpq, h1, h2⟩, ⟨hlow, -⟩, hfull, hfilt, hzero, -⟩ := h
  have hS0 : (pairUpdate g p q γ).support = insert p (insert q g.support) :=
    support_pairUpdate h1 h2
  have hpm : p ∈ (pairUpdate g p q γ).support := by rw [hS0]; exact Finset.mem_insert_self _ _
  have hqm : q ∈ (pairUpdate g p q γ).support := by
    rw [hS0]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  rw [shapeEquiv_symm_eq] at hfull hfilt hzero
  simp only [fullLabels, smallLabels, Set.mem_ofPred_eq] at hfull
  simp only [labelFilter, Set.mem_ofPred_eq] at hfilt
  rw [zeroExtendedDualTuples, Fintype.mem_piFinset] at hzero
  have cp := hfull.1.1 ⟨p, hpm⟩
  have cq := hfull.1.1 ⟨q, hqm⟩
  have fp := hfilt ⟨p, hpm⟩ hpL
  have fq := hfilt ⟨q, hqm⟩ hqL
  have zp := (Finset.mem_filter.1 (hzero ⟨p, hpm⟩)).2
  have zq := (Finset.mem_filter.1 (hzero ⟨q, hqm⟩)).2
  simp only [extendPair_left, extendPair_right _ hpq] at cp cq fp fq zp zq
  rw [if_pos hpL] at zp
  rw [if_pos hqL] at zq
  exact ⟨⟨hp, hlow.1 p hpm, cp, fp, zp⟩, ⟨hq, hlow.1 q hqm, cq, fq, zq⟩⟩

theorem fixes_of_isPairRow (hbig : Arith.EnlargedSetSpec) (d : LowDatum D)
    {a : PrimeIdeal D.F → Residue D d.lattice 1 → Prop} {U : Finset (PrimeIdeal D.F)}
    {s : Residue D d.lattice 1} {l : Residue D d.lattice 1 →+ ZMod D.p} {p : PrimeIdeal D.F}
    (h : IsPairRow d a U s l p) :
    extendedDualAction d (selPhi D p) (dualLift d s l) = dualLift d s l ∧
      extendedAction d (selPhi D p) (s, 1) = (s, 1) := by
  obtain ⟨-, ⟨hpS, hN⟩, hcol, -, hann⟩ := h
  have hpp : (D.p : 𝓞 D.F) ∉ p.asIdeal := fun h' => hpS ((hbig D).2.1 p h')
  refine ⟨extendedDualAction_dualLift d hpp hN hcol fun x => ?_, extendedAction_label d hcol⟩
  exact (mem_annFinset.1 hann) _ ⟨x, rfl⟩

theorem pairOffset_congr (hsec : Local.SectionFamiliesP) (hrow : Means.RowCharactersP)
    (d : LowDatum D) {lp : Residue D d.lattice 1 × ZMod D.p →+ ZMod D.p}
    {mq : Residue D d.lattice 1 × ZMod D.p} {p q p' q' : PrimeIdeal D.F}
    (hp : Arith.IsAllowed D.p (enlargedSet D) p) (hp' : Arith.IsAllowed D.p (enlargedSet D) p')
    (hq : Arith.IsAllowed D.p (enlargedSet D) q) (hq' : Arith.IsAllowed D.p (enlargedSet D) q')
    (hpq : p ≠ q) (hpq' : p ≠ q') (hp'q : p' ≠ q) (hp'q' : p' ≠ q')
    (hlp : extendedDualAction d (selPhi D p) lp = lp)
    (hlp' : extendedDualAction d (selPhi D p') lp = lp)
    (hmq : extendedAction d (selPhi D q) mq = mq) (hmq' : extendedAction d (selPhi D q') mq = mq)
    (hop : oldRecord (extendedDualActionEnd d) (sectionExtendedDual d p lp) =
      oldRecord (extendedDualActionEnd d) (sectionExtendedDual d p' lp))
    (hoq : oldRecord (extendedActionEnd d) (sectionExtended d q mq) =
      oldRecord (extendedActionEnd d) (sectionExtended d q' mq)) :
    pairOffset d lp mq p q = pairOffset d lp mq p' q' := by
  have hR := hsec D d
  obtain ⟨hrow1, -, -⟩ := hrow D d
  have hD : ∀ x : PrimeIdeal D.F, Arith.IsAllowed D.p (enlargedSet D) x →
      extendedDualAction d (selPhi D x) lp = lp →
      IsLocallyConstant (sectionExtendedDual d x lp) ∧ ∀ g h, sectionExtendedDual d x lp (g * h) =
        sectionExtendedDual d x lp g + extendedDualAction d g (sectionExtendedDual d x lp h) :=
    fun x hx hl => ⟨(hR.2.2.2.1 x hx.1 hx.2 lp hl).1, (hR.2.2.2.1 x hx.1 hx.2 lp hl).2.1⟩
  have hE : ∀ x : PrimeIdeal D.F, Arith.IsAllowed D.p (enlargedSet D) x →
      extendedAction d (selPhi D x) mq = mq →
      IsLocallyConstant (sectionExtended d x mq) ∧ ∀ g h, sectionExtended d x mq (g * h) =
        sectionExtended d x mq g + extendedAction d g (sectionExtended d x mq h) :=
    fun x hx hl => ⟨(hR.2.2.1 x hx.1 hx.2 mq hl).1, (hR.2.2.1 x hx.1 hx.2 mq hl).2.1⟩
  obtain ⟨cp1, cp2⟩ := hD p hp hlp
  obtain ⟨cp1', cp2'⟩ := hD p' hp' hlp'
  obtain ⟨cq1, cq2⟩ := hE q hq hmq
  obtain ⟨cq1', cq2'⟩ := hE q' hq' hmq'
  have hφ : ∀ r : PrimeIdeal D.F, selPhi D r ∈ frobLifts D r := fun r => ⟨0, by
    rw [pow_zero, mul_one]⟩
  exact hrow1 p q p' q' lp lp mq mq hp hq hp' hq' hpq hpq' hp'q hp'q' hlp hlp' hmq hmq'
    (fun v hv => ⟨0, fun g hg => by
      rw [eq_of_oldRecord (act := extendedDualAction d) (fun v g x => rfl) cp1 cp2 cp1' cp2' hop
        hv g hg, sub_self, extendedDualAction_zero, sub_self]⟩)
    (fun v hv => ⟨0, fun g hg => by
      rw [eq_of_oldRecord (act := extendedAction d) (fun v g x => rfl) cq1 cq2 cq1' cq2' hoq
        hv g hg, sub_self, extendedAction_zero, sub_self]⟩)
    (selPhi D p) (hφ p) (selPhi D q) (hφ q) (selPhi D p') (hφ p') (selPhi D q') (hφ q')

set_option linter.deprecated false in
theorem cellStart_mul_le_of_regularSet {F L : Type} [Field F] [NumberField F] [Field L]
    [Algebra F L] {Ks : List (IntermediateField F L)} {Is : List (ℝ → ℝ × ℝ)} {C₀ w H : ℝ}
    {U : Finset (PrimeIdeal F)} {p q : PrimeIdeal F} (hp : p ∉ U) (hq : q ∉ U) (hpq : p ≠ q)
    (hpL : IsLargePrime H p) (hqL : IsLargePrime H q)
    (h : RegularSet Ks Is C₀ w H ↑(insert p (insert q U))) :
    Real.exp (Real.log (Real.log H) ^ 8) *
        (1 + Real.exp (-Real.log (Real.log H) ^ 2)) ^ cellIndex H p *
      (Real.exp (Real.log (Real.log H) ^ 8) *
        (1 + Real.exp (-Real.log (Real.log H) ^ 2)) ^ cellIndex H q) * Arith.setNorm U ≤ H := by
  rw [regularSet_iff] at h
  have h5 := h.2.2.2.2.1
  set Z := Real.exp (Real.log (Real.log H) ^ 8) with hZ
  set θ := 1 + Real.exp (-Real.log (Real.log H) ^ 2) with hθ
  have hθ1 : 1 ≤ θ := by linarith [Real.exp_pos (-Real.log (Real.log H) ^ 2)]
  have hZ0 : 0 < Z := Real.exp_pos _
  simp only [Finset.mem_coe] at h5
  rw [← Finset.coe_filter (fun x => Z < primeNorm x) (insert p (insert q U)),
    ← Finset.coe_filter (fun x => primeNorm x ≤ Z) (insert p (insert q U)),
    finprod_mem_coe_finset, finprod_mem_coe_finset] at h5
  have hq' : q ∉ U.filter (fun x => Z < primeNorm x) := fun h => hq (Finset.mem_filter.1 h).1
  have hp' : p ∉ insert q (U.filter (fun x => Z < primeNorm x)) := by
    rw [Finset.mem_insert, Finset.mem_filter]
    rintro (h | ⟨h, -⟩)
    · exact hpq h
    · exact hp h
  have hpL' : Z < primeNorm p := hpL
  have hqL' : Z < primeNorm q := hqL
  rw [Finset.filter_insert, Finset.filter_insert, if_pos hpL', if_pos hqL',
    Finset.prod_insert hp', Finset.prod_insert hq', Finset.filter_insert, Finset.filter_insert,
    if_neg (not_le.2 hpL'), if_neg (not_le.2 hqL')] at h5
  refine le_trans ?_ h5
  have hsplit : Arith.setNorm U = (∏ x ∈ U.filter (fun x => Z < primeNorm x), primeNorm x) *
      ∏ x ∈ U.filter (fun x => primeNorm x ≤ Z), primeNorm x := by
    unfold Arith.setNorm
    rw [← Finset.prod_filter_mul_prod_filter_not U (fun x => Z < primeNorm x)]
    congr 1
    exact Finset.prod_congr (Finset.filter_congr fun x _ => not_lt) fun _ _ => rfl
  have hN0 : ∀ x : PrimeIdeal F, 0 ≤ primeNorm x :=
    fun x => zero_le_one.trans (B0198.Moment.one_le_primeNorm x)
  have hlarge : (∏ x ∈ U.filter (fun x => Z < primeNorm x), primeNorm x) ≤
      ∏ x ∈ U.filter (fun x => Z < primeNorm x), Z * θ ^ (cellIndex H x + 1) :=
    Finset.prod_le_prod₀ (fun x _ => hN0 x) fun x _ => le_cellEnd H x
  have hsmall0 : 0 ≤ ∏ x ∈ U.filter (fun x => primeNorm x ≤ Z), primeNorm x :=
    Finset.prod_nonneg fun x _ => hN0 x
  have hcp : Z * θ ^ cellIndex H p ≤ Z * θ ^ (cellIndex H p + 1) :=
    mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ hθ1 (by omega)) hZ0.le
  have hcq : Z * θ ^ cellIndex H q ≤ Z * θ ^ (cellIndex H q + 1) :=
    mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ hθ1 (by omega)) hZ0.le
  have hpos : ∀ c : ℤ, 0 ≤ Z * θ ^ c := fun c => mul_nonneg hZ0.le (zpow_nonneg (by linarith) c)
  rw [hsplit]
  calc Z * θ ^ cellIndex H p * (Z * θ ^ cellIndex H q) *
        ((∏ x ∈ U.filter (fun x => Z < primeNorm x), primeNorm x) *
          ∏ x ∈ U.filter (fun x => primeNorm x ≤ Z), primeNorm x)
      = Z * θ ^ cellIndex H p * (Z * θ ^ cellIndex H q) *
          (∏ x ∈ U.filter (fun x => Z < primeNorm x), primeNorm x) *
          ∏ x ∈ U.filter (fun x => primeNorm x ≤ Z), primeNorm x := by ring
    _ ≤ Z * θ ^ (cellIndex H p + 1) * (Z * θ ^ (cellIndex H q + 1) *
          ∏ x ∈ U.filter (fun x => Z < primeNorm x), Z * θ ^ (cellIndex H x + 1)) *
        ∏ x ∈ U.filter (fun x => primeNorm x ≤ Z), primeNorm x := by
        refine mul_le_mul_of_nonneg_right ?_ hsmall0
        calc Z * θ ^ cellIndex H p * (Z * θ ^ cellIndex H q) *
              (∏ x ∈ U.filter (fun x => Z < primeNorm x), primeNorm x)
            ≤ Z * θ ^ (cellIndex H p + 1) * (Z * θ ^ (cellIndex H q + 1)) *
              ∏ x ∈ U.filter (fun x => Z < primeNorm x), Z * θ ^ (cellIndex H x + 1) :=
              mul_le_mul (mul_le_mul hcp hcq (hpos _) (hpos _)) hlarge
                (Finset.prod_nonneg fun x _ => hN0 x) (mul_nonneg (hpos _) (hpos _))
          _ = _ := by ring

theorem total_bound {K C A B Z X H N : ℝ} (hK : 0 ≤ K) (hC : 0 ≤ C) (hZ : 0 < Z)
    (hZA : Z ≤ A) (hB : 0 ≤ B) (hX : 0 ≤ X) (hN : 0 < N) (hAB : A * B * N ≤ H) :
    C * (K * A * B * X / Real.sqrt A) ≤ K * C * (H / N) * X / Real.sqrt Z := by
  have hA : 0 < A := hZ.trans_le hZA
  have hAB' : A * B ≤ H / N := (le_div_iff₀ hN).2 hAB
  have hsq : Real.sqrt Z ≤ Real.sqrt A := Real.sqrt_le_sqrt hZA
  have hsZ : 0 < Real.sqrt Z := Real.sqrt_pos.2 hZ
  have hHN : 0 ≤ H / N := (mul_nonneg hA.le hB).trans hAB'
  calc C * (K * A * B * X / Real.sqrt A) = C * K * (A * B) * X / Real.sqrt A := by ring
    _ ≤ C * K * (H / N) * X / Real.sqrt A :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hAB' (mul_nonneg hC hK)) hX) (Real.sqrt_nonneg _)
    _ ≤ C * K * (H / N) * X / Real.sqrt Z :=
        div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg (mul_nonneg hC hK) hHN) hX) hsZ hsq
    _ = K * C * (H / N) * X / Real.sqrt Z := by ring

end B0199.Moment.Main
