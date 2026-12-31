module

public import B0198.RamifiedCharacters.Core.CellRectangle

@[expose] public section

noncomputable section

namespace B0198.Moment

open B0198.Arithmetic B0198.Twists NumberField

theorem one_le_natCast_of_bOf {X : ℕ} (hb : 0 < bOf X) : (1 : ℝ) ≤ X := by
  rcases Nat.lt_or_ge X 1 with h | h
  · have hX : X = 0 := by omega
    subst hX
    simp [bOf] at hb
  · exact_mod_cast h

theorem cell_power_bound {K A B Z X P : ℝ} {n : ℕ} (hK : 0 < K) (hZ : 0 < Z) (hZA : Z ≤ A)
    (hB : 1 ≤ B) (hBX : B ≤ X) (hAB : A * B ≤ X / P) :
    K * A * B * (1 + Real.log B) ^ n / Real.sqrt A ≤
      K * (X / P) * (1 + Real.log X) ^ n / Real.sqrt Z := by
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  have hLB : 0 ≤ 1 + Real.log B := by linarith [Real.log_nonneg hB]
  have hL : (1 + Real.log B) ^ n ≤ (1 + Real.log X) ^ n :=
    pow_le_pow_left₀ hLB (by linarith [Real.log_le_log hB0 hBX]) n
  have hXP : 0 ≤ X / P := (mul_nonneg (hZ.le.trans hZA) hB0.le).trans hAB
  have hsq : Real.sqrt Z ≤ Real.sqrt A := Real.sqrt_le_sqrt hZA
  calc K * A * B * (1 + Real.log B) ^ n / Real.sqrt A
      = K * (A * B) * (1 + Real.log B) ^ n / Real.sqrt A := by ring
    _ ≤ K * (X / P) * (1 + Real.log X) ^ n / Real.sqrt A :=
        div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hAB hK.le) hL
          (pow_nonneg hLB n) (mul_nonneg hK.le hXP)) (Real.sqrt_nonneg _)
    _ ≤ K * (X / P) * (1 + Real.log X) ^ n / Real.sqrt Z :=
        div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg hK.le hXP)
          (pow_nonneg (hLB.trans (by linarith [Real.log_le_log hB0 hBX])) n))
          (Real.sqrt_pos.2 hZ) hsq

variable {D : Datum}

open scoped Classical in
theorem exists_cell_rectangle (hrect : B0198.Moment.Arith.GaloisRectangleDyadic)
    (hrow : Means.RowCharacters) (hbig : B0198.Moment.Arith.IsEnlargedAll)
    (hsec : Local.SectionFamilies) (D : Datum) (hS : IsEnlargedSet D (enlargedSet D))
    (d : LowDatum D) :
    ∃ (n : ℕ) (E K Cc : ℝ), 0 ≤ E ∧ 0 < K ∧ 0 ≤ Cc ∧
    ∀ (X : ℕ) (Dstar : ℝ), Real.log (2 * (E + 1)) ≤ Dstar → 1 ≤ bOf X →
    ∀ (U : Finset (PrimeIdeal D.F)) (zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod 2)
      (t : (↥U → Residue D d.lattice 1 × ZMod 2) × (Residue D d.lattice 1 × ZMod 2) ×
        (Residue D d.lattice 1 × ZMod 2))
      (t' : (↥U → (Residue D d.lattice 1 →+ ZMod 2)) × (Residue D d.lattice 1 →+ ZMod 2) ×
        (Residue D d.lattice 1 →+ ZMod 2)) (P : Finset (PrimeIdeal D.F)),
      (∀ p ∈ P, primeNorm p ≤ X) → ∀ cp cq : ℤ,
      |∑ p ∈ pairRows d X U t.2.1 t'.2.1 P cp, ∑ q ∈ pairRows d X U t.2.2 t'.2.2 P cq,
          pairDeletionTerm d X Dstar U zS t t' p q| ≤
        (recordValues d U).card * (recordValues d U).card * Cc *
          (K * (X / ∏ x ∈ U, primeNorm x) * (1 + Real.log X) ^ n /
            Real.sqrt (Real.exp (bOf X ^ 8))) := by
  let : Fintype (Residue D d.lattice 1 × ZMod 2 →+ ZMod 2) :=
    @Fintype.ofFinite _ finite_addMonoidHom
  obtain ⟨c₀, hc₀, hcount⟩ := exists_card_primes_le (F := D.F)
  obtain ⟨n, E, K, hE, hK, hR⟩ := coloured_pair_rectangle hrect hrow hbig D d (2 * c₀)
    (by positivity)
  choose Cd hCd κd hκd using fun l => exists_dualSection_separation hsec d l
  choose Cs hCs κs hκs using fun m => exists_section_separation hsec d m
  have hCc : (0 : ℝ) ≤ (∑ l, (Nat.card (Cd l) : ℝ)) * ∑ m, (Nat.card (Cs m) : ℝ) :=
    mul_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
      (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
  refine ⟨n, E, K, _, hE, hK, hCc, ?_⟩
  intro X Dstar hDs hb U zS t t' P hP cp cq
  have hb0 : 0 < bOf X := by linarith
  have hX1 : (1 : ℝ) ≤ X := one_le_natCast_of_bOf hb0
  have hZ0 : 0 < Real.exp (bOf X ^ 8) := Real.exp_pos _
  have hZe : Real.exp 1 ≤ Real.exp (bOf X ^ 8) := exp_one_le_cellStart hb
  have hZ2 : 2 ≤ Real.exp (bOf X ^ 8) := two_le_exp_one.trans hZe
  have hρ1 : 1 < 1 + Real.exp (-bOf X) := one_lt_cellBase hb0
  have hρ2 : 1 + Real.exp (-bOf X) ≤ 2 := cellBase_le_two hb0.le
  have hρ0 : (1 + Real.exp (-bOf X)) ≠ 0 := by linarith
  have hPU : 0 < ∏ x ∈ U, primeNorm x :=
    Finset.prod_pos fun x _ => zero_lt_one.trans_le (one_le_primeNorm x)
  have hRHS : (0 : ℝ) ≤ (recordValues d U).card * (recordValues d U).card *
      ((∑ l, (Nat.card (Cd l) : ℝ)) * ∑ m, (Nat.card (Cs m) : ℝ)) *
        (K * (X / ∏ x ∈ U, primeNorm x) * (1 + Real.log X) ^ n /
          Real.sqrt (Real.exp (bOf X ^ 8))) :=
    mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hCc)
      (div_nonneg (mul_nonneg (mul_nonneg hK.le (div_nonneg (by linarith) hPU.le))
        (pow_nonneg (by linarith [Real.log_nonneg hX1]) n)) (Real.sqrt_nonneg _))
  by_cases hz : ∀ p ∈ pairRows d X U t.2.1 t'.2.1 P cp, ∀ q ∈ pairRows d X U t.2.2 t'.2.2 P cq,
      pairDeletionTerm d X Dstar U zS t t' p q = 0
  · rw [Finset.sum_eq_zero fun p hp => Finset.sum_eq_zero fun q hq => hz p hp q hq, abs_zero]
    exact hRHS
  obtain ⟨p₀, hp₀, q₀, hq₀, hne⟩ : ∃ p ∈ pairRows d X U t.2.1 t'.2.1 P cp,
      ∃ q ∈ pairRows d X U t.2.2 t'.2.2 P cq, pairDeletionTerm d X Dstar U zS t t' p q ≠ 0 := by
    by_contra hc
    exact hz fun p hp q hq => by
      by_contra h
      exact hc ⟨p, hp, q, hq, h⟩
  obtain ⟨h₀, hreg₀, hfirst₀⟩ := pairDeletionTerm_ne_zero hne
  obtain ⟨-, -, hfar, σ, hσ⟩ := offendingOn_insertPair h₀.1 h₀.2.1 h₀.2.2 hfirst₀.2.1
  obtain ⟨-, -, -, hp₀Z, hp₀c, -, -⟩ := mem_pairRows.1 hp₀
  obtain ⟨hq₀P, -, -, hq₀Z, hq₀c, -, -⟩ := mem_pairRows.1 hq₀
  have hkey := hfirst₀.1
  rw [cellLogLog_of_large hp₀Z, cellLogLog_of_large hq₀Z, hp₀c, hq₀c] at hkey
  have hfar' : Dstar ≤
      Real.log (Real.log (Real.exp (bOf X ^ 8) * (1 + Real.exp (-bOf X)) ^ cq)) -
        Real.log (Real.log (Real.exp (bOf X ^ 8) * (1 + Real.exp (-bOf X)) ^ cp)) := by
    unfold IsFar at hfar
    rw [cellLogLog_of_large hp₀Z, cellLogLog_of_large hq₀Z, hp₀c, hq₀c, abs_sub_comm,
      abs_of_pos (sub_pos.2 hkey)] at hfar
    exact hfar
  have hcpq : cp ≠ cq := fun e => by
    rw [e] at hkey
    exact lt_irrefl _ hkey
  have hcp0 : 0 ≤ cp := hp₀c ▸ cellIndex_nonneg hb0 hp₀Z
  have hcq0 : 0 ≤ cq := hq₀c ▸ cellIndex_nonneg hb0 hq₀Z
  have hZA : Real.exp (bOf X ^ 8) ≤ Real.exp (bOf X ^ 8) * (1 + Real.exp (-bOf X)) ^ (cp + 1) :=
    cellStart_ge hb0 (by linarith)
  have hA2 : 2 ≤ Real.exp (bOf X ^ 8) * (1 + Real.exp (-bOf X)) ^ (cp + 1) := hZ2.trans hZA
  have hB2 : 2 ≤ Real.exp (bOf X ^ 8) * (1 + Real.exp (-bOf X)) ^ cq :=
    hZ2.trans (cellStart_ge hb0 hcq0)
  have hAB : (Real.exp (bOf X ^ 8) * (1 + Real.exp (-bOf X)) ^ (cp + 1)) ^ E ≤
      Real.exp (bOf X ^ 8) * (1 + Real.exp (-bOf X)) ^ cq := by
    have hA : Real.exp (bOf X ^ 8) * (1 + Real.exp (-bOf X)) ^ (cp + 1) =
        Real.exp (bOf X ^ 8) * (1 + Real.exp (-bOf X)) ^ cp * (1 + Real.exp (-bOf X)) := by
      rw [zpow_add_one₀ hρ0, mul_assoc]
    have h1 := rpow_le_of_far (hZe.trans (cellStart_ge hb0 hcp0)) hρ1
      (hρ2.trans two_le_exp_one) (by linarith) (by linarith : (0 : ℝ) < E + 1) (hDs.trans hfar')
    rw [← hA] at h1
    exact (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)).trans h1
  have hprod := cellEnd_mul_prod_le hb0 h₀.1 h₀.2.1 h₀.2.2 hp₀Z hq₀Z hreg₀
  rw [hp₀c, hq₀c] at hprod
  have hABX : Real.exp (bOf X ^ 8) * (1 + Real.exp (-bOf X)) ^ (cp + 1) *
      (Real.exp (bOf X ^ 8) * (1 + Real.exp (-bOf X)) ^ cq) ≤ X / ∏ x ∈ U, primeNorm x := by
    rw [le_div_iff₀ hPU]
    refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ hρ1.le (by linarith)) hZ0.le)
      (by linarith)) hPU.le) hprod
  have hBX : Real.exp (bOf X ^ 8) * (1 + Real.exp (-bOf X)) ^ cq ≤ X := by
    have h1 := cellStart_le_primeNorm hb0 q₀
    rw [hq₀c] at h1
    exact h1.trans (hP q₀ hq₀P)
  have hrowfacts : ∀ p ∈ pairRows d X U t.2.1 t'.2.1 P cp,
      ((2 : 𝓞 D.F) ∉ p.asIdeal ∧ p ∉ enlargedSet D) ∧
        primeNorm p ≤ Real.exp (bOf X ^ 8) * (1 + Real.exp (-bOf X)) ^ (cp + 1) ∧
        extendedDualAction d (selPhi D.L p) (dualLift d t.2.1.1 t'.2.1) =
          dualLift d t.2.1.1 t'.2.1 ∧ extendedAction d (selPhi D.L p) t.2.1 = t.2.1 := by
    intro p hp
    obtain ⟨-, -, hpS, -, hpc, hlp, hdp⟩ := mem_pairRows.1 hp
    obtain ⟨h1, h2⟩ := fixes_of_rows hlp hdp
    refine ⟨⟨two_not_mem_of_not_mem_enlargedSet hS hpS, hpS⟩, ?_, h1, h2⟩
    have h3 := primeNorm_le_cellEnd hb0 p
    rw [hpc] at h3
    exact h3
  have hcolfacts : ∀ q ∈ pairRows d X U t.2.2 t'.2.2 P cq,
      ((2 : 𝓞 D.F) ∉ q.asIdeal ∧ q ∉ enlargedSet D) ∧ q ∉ pairRows d X U t.2.1 t'.2.1 P cp ∧
        primeNorm q ∈ Set.Icc (Real.exp (bOf X ^ 8) * (1 + Real.exp (-bOf X)) ^ cq)
          (2 * (Real.exp (bOf X ^ 8) * (1 + Real.exp (-bOf X)) ^ cq)) ∧
        extendedDualAction d (selPhi D.L q) (dualLift d t.2.2.1 t'.2.2) =
          dualLift d t.2.2.1 t'.2.2 ∧ extendedAction d (selPhi D.L q) t.2.2 = t.2.2 := by
    intro q hq
    obtain ⟨-, -, hqS, -, hqc, hlq, hdq⟩ := mem_pairRows.1 hq
    obtain ⟨h1, h2⟩ := fixes_of_rows hlq hdq
    refine ⟨⟨two_not_mem_of_not_mem_enlargedSet hS hqS, hqS⟩, fun hq' => ?_, ⟨?_, ?_⟩, h1, h2⟩
    · obtain ⟨-, -, -, -, hqc', -, -⟩ := mem_pairRows.1 hq'
      exact hcpq (hqc'.symm.trans hqc)
    · have h3 := cellStart_le_primeNorm hb0 q
      rw [hqc] at h3
      exact h3
    · have h3 := primeNorm_le_cellEnd hb0 q
      rw [hqc, zpow_add_one₀ hρ0, ← mul_assoc] at h3
      refine h3.trans ?_
      rw [mul_comm 2]
      exact mul_le_mul_of_nonneg_left hρ2 (by linarith)
  have hfib : ∀ r r',
      ‖∑ p ∈ pairRows d X U t.2.1 t'.2.1 P cp with pairRecord d U t.2.1 p = r,
        ∑ q ∈ pairRows d X U t.2.2 t'.2.2 P cq with pairRecord d U t.2.2 q = r',
          (rowFactor d zS U t.1 t'.1 t.2.1 t'.2.1 p : ℂ) *
            (rowFactor d zS U t.1 t'.1 t.2.2 t'.2.2 q : ℂ) *
            (if dualLift d t.2.1.1 t'.2.1 (sectionExtended d q t.2.2 (selPhi D.L p)) +
                dualLift d t.2.2.1 t'.2.2 (sectionExtended d p t.2.1 (selPhi D.L q)) = 0 then
              (1 : ℂ) else -1)‖ ≤
        ((∑ l, (Nat.card (Cd l) : ℝ)) * ∑ m, (Nat.card (Cs m) : ℝ)) *
          (K * (Real.exp (bOf X ^ 8) * (1 + Real.exp (-bOf X)) ^ (cp + 1)) *
            (Real.exp (bOf X ^ 8) * (1 + Real.exp (-bOf X)) ^ cq) *
            (1 + Real.log (Real.exp (bOf X ^ 8) * (1 + Real.exp (-bOf X)) ^ cq)) ^ n /
            Real.sqrt (Real.exp (bOf X ^ 8) * (1 + Real.exp (-bOf X)) ^ (cp + 1))) := by
    intro r r'
    let : Fintype (Cd (dualLift d t.2.1.1 t'.2.1)) := @Fintype.ofFinite _ (hCd _)
    let : Fintype (Cs t.2.2) := @Fintype.ofFinite _ (hCs _)
    have hbd := hR (κd (dualLift d t.2.1.1 t'.2.1)) (κs t.2.2) Finset.univ Finset.univ
      (dualLift d t.2.1.1 t'.2.1) (dualLift d t.2.2.1 t'.2.2) t.2.1 t.2.2 _ _ hA2 hAB hB2
      ((pairRows d X U t.2.1 t'.2.1 P cp).filter fun p => pairRecord d U t.2.1 p = r)
      ((pairRows d X U t.2.2 t'.2.2 P cq).filter fun q => pairRecord d U t.2.2 q = r')
      (fun p hp => hrowfacts p (Finset.mem_filter.1 hp).1)
      (fun q hq => by
        obtain ⟨h1, h2, h3, h4, h5⟩ := hcolfacts q (Finset.mem_filter.1 hq).1
        exact ⟨h1, fun hm => h2 (Finset.mem_filter.1 hm).1, h3, h4, h5⟩)
      (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
      (fun p hp p' hp' e => by
        obtain ⟨ha, -, hf1, -⟩ := hrowfacts p (Finset.mem_filter.1 hp).1
        obtain ⟨ha', -, hf1', -⟩ := hrowfacts p' (Finset.mem_filter.1 hp').1
        exact hκd _ p p' ha ha' hf1 hf1' e)
      (fun q hq q' hq' e => by
        obtain ⟨ha, -, -, -, hf2⟩ := hcolfacts q (Finset.mem_filter.1 hq).1
        obtain ⟨ha', -, -, -, hf2'⟩ := hcolfacts q' (Finset.mem_filter.1 hq').1
        exact hκs _ q q' ha ha' hf2 hf2' e)
      ⟨σ, hσ⟩
      ((card_le_ncard_primes _ _ fun p hp =>
        (hrowfacts p (Finset.mem_filter.1 hp).1).2.1).trans
        ((hcount _ (by linarith)).trans (by nlinarith)))
      ((card_le_ncard_primes _ _ fun q hq =>
        ((hcolfacts q (Finset.mem_filter.1 hq).1).2.2.1).2).trans
        ((hcount _ (by linarith)).trans (by nlinarith)))
      (fun p => (rowFactor d zS U t.1 t'.1 t.2.1 t'.2.1 p : ℂ))
      (fun q => (rowFactor d zS U t.1 t'.1 t.2.2 t'.2.2 q : ℂ))
      (fun p _ => by rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_rowFactor_le ..)
      (fun q _ => by rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_rowFactor_le ..)
    refine hbd.trans (mul_le_mul_of_nonneg_right ?_ ?_)
    · have e1 : ((Finset.univ : Finset (Cd (dualLift d t.2.1.1 t'.2.1))).card : ℝ) ≤
          ∑ l, (Nat.card (Cd l) : ℝ) := by
        rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
        exact Finset.single_le_sum (f := fun l => (Nat.card (Cd l) : ℝ))
          (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ _)
      have e2 : ((Finset.univ : Finset (Cs t.2.2)).card : ℝ) ≤
          ∑ m, (Nat.card (Cs m) : ℝ) := by
        rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
        exact Finset.single_le_sum (f := fun m => (Nat.card (Cs m) : ℝ))
          (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ _)
      exact mul_le_mul e1 e2 (Nat.cast_nonneg _)
        (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
    · exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hK.le (by linarith)) (by linarith))
        (pow_nonneg (by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤
          Real.exp (bOf X ^ 8) * (1 + Real.exp (-bOf X)) ^ cq)]) n)) (Real.sqrt_nonneg _)
  have hsum : ∑ p ∈ pairRows d X U t.2.1 t'.2.1 P cp, ∑ q ∈ pairRows d X U t.2.2 t'.2.2 P cq,
      pairDeletionTerm d X Dstar U zS t t' p q =
      ∑ p ∈ pairRows d X U t.2.1 t'.2.1 P cp, ∑ q ∈ pairRows d X U t.2.2 t'.2.2 P cq,
        pairWeight d X Dstar U zS t t' p q *
          (rowFactor d zS U t.1 t'.1 t.2.1 t'.2.1 p * rowFactor d zS U t.1 t'.1 t.2.2 t'.2.2 q *
            (if dualLift d t.2.1.1 t'.2.1 (sectionExtended d q t.2.2 (selPhi D.L p)) +
                dualLift d t.2.2.1 t'.2.2 (sectionExtended d p t.2.1 (selPhi D.L q)) = 0 then
              (1 : ℝ) else -1)) := by
    refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hq => ?_
    obtain ⟨-, hpU, -, hpZ, hpc, hlp, hdp⟩ := mem_pairRows.1 hp
    obtain ⟨-, hqU, -, hqZ, hqc, hlq, hdq⟩ := mem_pairRows.1 hq
    have hpq : p ≠ q := fun e => hcpq (by rw [← hpc, ← hqc, e])
    exact pairDeletionTerm_eq_mul d X Dstar U zS t t' hpU hqU hpq hpZ hqZ hlp hlq hdp hdq
  have hJ : ∀ p ∈ pairRows d X U t.2.1 t'.2.1 P cp, ∀ p' ∈ pairRows d X U t.2.1 t'.2.1 P cp,
      ∀ q ∈ pairRows d X U t.2.2 t'.2.2 P cq, ∀ q' ∈ pairRows d X U t.2.2 t'.2.2 P cq,
      pairRecord d U t.2.1 p = pairRecord d U t.2.1 p' →
      pairRecord d U t.2.2 q = pairRecord d U t.2.2 q' →
      (pairWeight d X Dstar U zS t t' p q : ℂ) = (pairWeight d X Dstar U zS t t' p' q' : ℂ) := by
    intro p hp p' hp' q hq q' hq' hf hg
    obtain ⟨-, hpU, hpS, hpZ, hpc, -, -⟩ := mem_pairRows.1 hp
    obtain ⟨-, hp'U, hp'S, hp'Z, hp'c, -, -⟩ := mem_pairRows.1 hp'
    obtain ⟨-, hqU, hqS, hqZ, hqc, -, -⟩ := mem_pairRows.1 hq
    obtain ⟨-, hq'U, hq'S, hq'Z, hq'c, -, -⟩ := mem_pairRows.1 hq'
    have hpq : p ≠ q := fun e => hcpq (by rw [← hpc, ← hqc, e])
    have hpq' : p' ≠ q' := fun e => hcpq (by rw [← hp'c, ← hq'c, e])
    exact congrArg (fun x : ℝ => (x : ℂ)) (pairWeight_congr d hS X Dstar U zS t t' hpU hqU hpq
      hp'U hq'U hpq' hpS hqS hp'S hq'S hpZ hqZ hp'Z hq'Z (hp'c.trans hpc.symm)
      (hq'c.trans hqc.symm)
      (fun K hK => ⟨(split_iff_of_pairRecord hf hK).symm, (split_iff_of_pairRecord hg hK).symm⟩)
      (fun d' _ => ⟨referenceSplit_iff_of_pairRecord hf d', referenceSplit_iff_of_pairRecord hg d',
        fun s x hx => ⟨sectionV_eq_of_pairRecord hf d' s ⟨x, hx⟩,
          sectionV_eq_of_pairRecord hg d' s ⟨x, hx⟩⟩⟩)
      (sectionExtended_eq_of_pairRecord hf) (sectionExtended_eq_of_pairRecord hg))
  have hmain := norm_sum_le_of_records (pairRows d X U t.2.1 t'.2.1 P cp)
    (pairRows d X U t.2.2 t'.2.2 P cq) (recordValues d U) (recordValues d U)
    (pairRecord d U t.2.1) (pairRecord d U t.2.2) (fun p _ => pairRecord_mem d U _ p)
    (fun q _ => pairRecord_mem d U _ q)
    (fun p q => (pairWeight d X Dstar U zS t t' p q : ℂ))
    (fun p q => (rowFactor d zS U t.1 t'.1 t.2.1 t'.2.1 p : ℂ) *
      (rowFactor d zS U t.1 t'.1 t.2.2 t'.2.2 q : ℂ) *
      (if dualLift d t.2.1.1 t'.2.1 (sectionExtended d q t.2.2 (selPhi D.L p)) +
          dualLift d t.2.2.1 t'.2.2 (sectionExtended d p t.2.1 (selPhi D.L q)) = 0 then
        (1 : ℂ) else -1)) hJ
    (fun p _ q _ => by rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_pairWeight_le ..) _ hfib
  rw [hsum, ← Real.norm_eq_abs, ← Complex.norm_real]
  push_cast [ofReal_sign]
  refine hmain.trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_left (cell_power_bound hK hZ0 hZA (by linarith) hBX hABX)
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hCc)

end B0198.Moment
