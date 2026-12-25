module

public import B0127.Complexity.FinDimCheck
public import B0127.Complexity.FinDimModular
public import B0127.Complexity.FinDimSign

@[expose] public section

namespace B0127

open B0060.Statements Polynomial
open scoped Matrix

namespace Statements.StructCode

variable (c : StructCode)

theorem exists_finDimTest_of_modular {orac : Bool} {N : ℕ} (hN : 1 ≤ N) {g₀ g₀' : Gen}
    (hg₀ : c.IsGenCode g₀) (hg₀' : c.IsGenCode g₀') {r₀ c₀ : Fin N} {m : ℚ[X]} {l r : ℚ}
    {P : Gen → Matrix (Fin N) (Fin N) ℚ[X]} {w : ℚ[X]} (hlr : m.eval l * m.eval r < 0)
    (hP0 : ∀ g, ¬ c.IsGenCode g → P g = 0)
    (hPt : ∀ g, (AdjoinRoot.mk m).mapMatrix (P g)ᵀ = (AdjoinRoot.mk m).mapMatrix (P g))
    (hPrel : ∀ d, c.ValidDesc orac d →
      (AdjoinRoot.mk m).mapMatrix (signedEval P (c.relPoly d)) = 0)
    (hPw : AdjoinRoot.mk m (w * signedEval P (commPoly g₀ g₀') r₀ c₀) = 1) :
    ∃ X : FinDimCert, c.finDimTest orac X = true := by
  classical
  obtain ⟨mZ, cm, mc, a, b, d, hcm, hmZ, hmc, hd, hsign⟩ := exists_signCheck hlr
  let ψZ : ℤ[X] →+* ℚ[X] := mapRingHom (Int.castRingHom ℚ)
  have hψ : ∀ q : ℤ[X], ψZ q = q.map (Int.castRingHom ℚ) := fun q => rfl
  have hψinj : Function.Injective ψZ := map_injective _ Int.cast_injective
  have hψinjM : ∀ {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℤ[X]),
      ψZ.mapMatrix A = ψZ.mapMatrix B → A = B := fun A B h =>
    Matrix.ext fun i j => hψinj (congrFun (congrFun h i) j)
  let L := c.genCodes.length
  obtain ⟨δ, hδ, hδlift⟩ := exists_nat_mul_lifts
    (Finset.univ : Finset (Option (Fin L × Fin N × Fin N)))
    fun o => Option.elim o w fun q => P (c.genCodes.get q.1) q.2.1 q.2.2
  have hH : ∀ g, ∃ H : Matrix (Fin N) (Fin N) ℤ[X], ψZ.mapMatrix H = (δ : ℚ[X]) • P g := by
    intro g
    by_cases hg : c.IsGenCode g
    · have hk := c.genIndex_lt hg
      choose Q hQ using fun i j => hδlift (some (⟨c.genIndex g, hk⟩, i, j)) (Finset.mem_univ _)
      refine ⟨Matrix.of fun i j => Q i j, ?_⟩
      ext i j
      have h1 := hQ i j
      simp only [Option.elim, List.get_eq_getElem, c.getElem_genIndex hg] at h1
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, hψ, h1, Matrix.smul_apply,
        smul_eq_mul]
    · exact ⟨0, by rw [hP0 g hg, smul_zero, map_zero]⟩
  choose Hint hHint using hH
  obtain ⟨wZ, hwZ⟩ := hδlift none (Finset.mem_univ _)
  simp only [Option.elim] at hwZ
  choose Hc hHc using fun g => PolyCode.exists_val (Hint g)
  have henv : ∀ g, PolyCode.val N (X : ℤ[X]) (c.envP (c.genCodes.map Hc) g) = Hint g := fun g => by
    by_cases hg : c.IsGenCode g
    · rw [c.envP_map Hc hg, hHc]
    · rw [c.envP_of_not hg, PolyCode.val_nil]
      apply hψinjM
      rw [hHint, hP0 g hg, smul_zero, map_zero]
  have hΔ0 : ((2 * δ : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (show 2 * δ ≠ 0 by omega)
  have hΔinv : ((2 * δ : ℕ) : ℚ[X]) * C (((2 * δ : ℕ) : ℚ)⁻¹) = 1 := by
    rw [← C_eq_natCast, ← C_mul, mul_inv_cancel₀ hΔ0, C_1]
  have hkey : ∀ p : Poly Gen, (AdjoinRoot.mk m).mapMatrix (ψZ.mapMatrix (PolyCode.val N (X : ℤ[X])
      (c.relCode N (2 * δ) (c.genCodes.map Hc) p))) =
        (AdjoinRoot.mk m ((2 * δ : ℕ) : ℚ[X])) ^ MatCode.deg p •
          (AdjoinRoot.mk m).mapMatrix (signedEval P p) := by
    intro p
    rw [PolyCode.map_val, coe_mapRingHom, map_X, relCode,
      PolyCode.val_polyCode hΔinv _ p fun t ht => MatCode.le_deg ht, mapMatrix_smul, map_pow,
      map_signedEval, map_signedEval]
    congr 2
    funext g
    have h1 : PolyCode.val N (X : ℚ[X]) (c.hermEnvP (c.genCodes.map Hc) g) =
        (δ : ℚ[X]) • P g + ((δ : ℚ[X]) • P g)ᵀ := by
      rw [hermEnvP, ← map_X (Int.castRingHom ℚ), ← coe_mapRingHom, ← PolyCode.map_val,
        PolyCode.val_herm, henv, map_add, mapMatrix_transpose, hHint]
    rw [h1, mapMatrix_smul, map_add, mapMatrix_transpose, mapMatrix_smul, Matrix.transpose_smul,
      ← mapMatrix_transpose, hPt g, ← add_smul, smul_smul, ← map_add, ← map_mul]
    have h2 : C (((2 * δ : ℕ) : ℚ)⁻¹) * ((δ : ℚ[X]) + (δ : ℚ[X])) = 1 := by
      rw [mul_comm, ← hΔinv]
      push_cast
      ring
    rw [h2, map_one, one_smul]
  have hdivE : ∀ dd, c.ValidDesc orac dd → ∀ i j, m ∣ ψZ (PolyCode.val N (X : ℤ[X])
      (c.relCode N (2 * δ) (c.genCodes.map Hc) (c.relPoly dd)) i j) := by
    intro dd hdd i j
    apply AdjoinRoot.mk_eq_zero.mp
    have h1 := congrFun (congrFun (hkey (c.relPoly dd)) i) j
    rw [hPrel dd hdd, smul_zero] at h1
    exact h1
  let Cc := PolyCode.val N (X : ℤ[X]) (c.relCode N (2 * δ) (c.genCodes.map Hc) (commPoly g₀ g₀'))
  let e : ℕ := (2 * δ) ^ 4 * δ
  have hdivC : m ∣ ψZ (Cc r₀ c₀ * wZ - (e : ℤ[X])) := by
    apply AdjoinRoot.mk_eq_zero.mp
    have h1 := congrFun (congrFun (hkey (commPoly g₀ g₀')) r₀) c₀
    have hdeg : MatCode.deg (commPoly g₀ g₀') = 4 := rfl
    rw [hdeg] at h1
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at h1
    rw [map_sub, map_mul, map_sub, map_mul, h1, hψ wZ, hwZ, map_mul, map_natCast, map_natCast,
      map_natCast]
    rw [map_mul] at hPw
    simp only [e]
    push_cast
    simp only [map_mul, map_pow, map_natCast, map_ofNat]
    linear_combination ((2 * (δ : AdjoinRoot m)) ^ 4 * (δ : AdjoinRoot m)) * hPw
  choose qE hqE using hdivE
  obtain ⟨qC, hqC⟩ := hdivC
  let len := (c.descList orac).length
  let fam : Option (Fin len × Fin N × Fin N) → ℚ[X] := fun o => Option.elim o qC fun q =>
    qE ((c.descList orac).get q.1) (validDesc_of_mem_descList (List.get_mem _ _)) q.2.1 q.2.2
  obtain ⟨K, hK, hKlift⟩ := exists_nat_mul_lifts Finset.univ fam
  choose Qz hQz using fun o => hKlift o (Finset.mem_univ o)
  have hQz' : ∀ o, ψZ (Qz o) = (K : ℚ[X]) * fam o := hQz
  choose Qc hQc using fun i : Fin len => PolyCode.exists_val (Matrix.of fun a' b' =>
    Qz (some (i, a', b')))
  choose Wc hWc using PolyCode.exists_val (N := 1) (Matrix.of fun _ _ => wZ)
  choose QWc hQWc using PolyCode.exists_val (N := 1) (Matrix.of fun _ _ => Qz none)
  have hmZ' : ψZ mZ = (cm : ℚ[X]) * m := hmZ
  refine ⟨((N, δ, cm * K, e), (a, b, d), (g₀, g₀', r₀, c₀), mc, c.genCodes.map Hc,
    (List.finRange len).map Qc, Wc, QWc), ?_⟩
  simp only [finDimTest, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hN, by omega⟩, Nat.mul_pos hcm hK⟩, Nat.mul_pos (pow_pos (by omega) 4) hδ⟩,
    hd⟩, hsign⟩,
    (c.isGenCodeB_iff _).mpr hg₀⟩, (c.isGenCodeB_iff _).mpr hg₀'⟩, r₀.isLt⟩, c₀.isLt⟩,
    fun i hi => ?_⟩, ?_⟩
  · rw [PolyCode.eqv_iff, PolyCode.val_rep, PolyCode.val_scal, hmc,
      List.getD_eq_getElem ((List.finRange len).map Qc) [] (by simpa using hi),
      List.getElem_map, List.getElem_finRange,
      hQc, List.getD_eq_getElem (c.descList orac) default hi]
    apply hψinjM
    refine Matrix.ext fun a' b' => ?_
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply, map_mul, map_natCast]
    rw [hqE _ (validDesc_of_mem_descList (List.getElem_mem hi)), hmZ', hQz']
    simp only [fam, Option.elim, List.get_eq_getElem, Fin.cast_mk]
    push_cast
    ring
  · rw [commCheckP, PolyCode.eqv_iff]
    refine Matrix.ext fun i j => ?_
    have hi : i = 0 := Subsingleton.elim _ _
    have hj : j = 0 := Subsingleton.elim _ _
    subst hi hj
    have hent := PolyCode.val_entry (z := (X : ℤ[X])) (r₀ : ℕ) (c₀ : ℕ) r₀.isLt c₀.isLt
      (c.relCode N (2 * δ) (c.genCodes.map Hc) (commPoly g₀ g₀')) 0 0
    rw [PolyCode.val_rep, PolyCode.val_scal, hmc, PolyCode.val_append, PolyCode.val_mul,
      PolyCode.val_sign, PolyCode.val_rep, PolyCode.val_one, hWc, hQWc]
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_one,
      Matrix.of_apply, Matrix.one_apply_eq, smul_eq_mul, hent, Fin.eta]
    apply hψinj
    have h1 : ψZ (Cc r₀ c₀ * wZ - (e : ℤ[X])) = m * qC := hqC
    simp only [map_mul, map_add, map_neg, map_natCast, map_one, map_pow] at h1 ⊢
    rw [hmZ', hQz' none]
    simp only [fam, Option.elim]
    rw [map_sub, map_mul, map_natCast] at h1
    push_cast
    linear_combination ((cm : ℚ[X]) * K) * h1

end Statements.StructCode

end B0127
