module

public import B0127.Complexity.Approximation
public import B0127.Complexity.FinDimCheck
public import B0127.Gadget.FiniteDimensional
public import B0127.Halting.Perfect
public import B0127.RealAlgebra.SignChange

@[expose] public section

namespace B0127

open B0060 B0060.Statements FreeStarAlgebra Polynomial
open scoped Matrix ComplexOrder

universe u

namespace PolyCode

theorem exists_root_of_signCheck {m : PolyCode} {a b : ℕ × ℕ} {d : ℕ}
    (h : signCheck m a b d = true) (hd : 0 < d) : ∃ α : ℝ, sval α m = 0 := by
  have hA := sval_eq_sgnPart m (fun t ht => le_expBound ht) a.1 a.2 d hd
  have hB := sval_eq_sgnPart m (fun t ht => le_expBound ht) b.1 b.2 d hd
  set A := sval ((-1 : ℝ) ^ a.1 * a.2 / d) m
  set B := sval ((-1 : ℝ) ^ b.1 * b.2 / d) m
  have hp : (0 : ℝ) < (d : ℝ) ^ expBound m := by positivity
  have hAB : A * B < 0 := by
    simp only [signCheck, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hA' : (d : ℝ) ^ expBound m * A < 0 := by
        rw [hA, sub_neg]
        exact_mod_cast h1
      have hB' : 0 < (d : ℝ) ^ expBound m * B := by
        rw [hB, sub_pos]
        exact_mod_cast h2
      exact mul_neg_of_neg_of_pos (neg_of_mul_neg_right hA' hp.le) (pos_of_mul_pos_right hB' hp.le)
    · have hA' : 0 < (d : ℝ) ^ expBound m * A := by
        rw [hA, sub_pos]
        exact_mod_cast h1
      have hB' : (d : ℝ) ^ expBound m * B < 0 := by
        rw [hB, sub_neg]
        exact_mod_cast h2
      exact mul_neg_of_pos_of_neg (pos_of_mul_pos_right hA' hp.le) (neg_of_mul_neg_right hB' hp.le)
  have he : ∀ z : ℝ, (sval (X : ℝ[X]) m).eval z = sval z m := fun z => by
    rw [← coe_evalRingHom, map_sval, coe_evalRingHom, eval_X]
  have hAB2 : (sval (X : ℝ[X]) m).eval ((-1 : ℝ) ^ a.1 * a.2 / d) *
      (sval (X : ℝ[X]) m).eval ((-1 : ℝ) ^ b.1 * b.2 / d) < 0 := by
    rw [he, he]
    exact hAB
  obtain ⟨α, hα⟩ := exists_root_of_eval_mul_neg hAB2
  exact ⟨α, by rw [← he]; exact hα⟩

theorem val_ofReal_conjTranspose {N : ℕ} (α : ℝ) (M : PolyCode) :
    (val N (α : ℂ) M)ᴴ = (val N (α : ℂ) M)ᵀ := by
  have h := map_val (N := N) (z := (α : ℂ)) (starRingEnd ℂ) M
  rw [Complex.conj_ofReal] at h
  rw [Matrix.conjTranspose, Matrix.transpose_map]
  congr 1

theorem val_herm_conjTranspose {N : ℕ} (α : ℝ) (M : PolyCode) :
    (val N (α : ℂ) (herm M))ᴴ = val N (α : ℂ) (herm M) := by
  rw [val_ofReal_conjTranspose, val_herm, Matrix.transpose_add, Matrix.transpose_transpose,
    add_comm]

end PolyCode

namespace Statements.StructCode

variable (c : StructCode)

theorem val_relCode {N Δ : ℕ} (hΔ : 0 < Δ) (z : ℂ) (Hs : List PolyCode) (p : Poly Gen)
    (hp : ∀ t ∈ p, t.1 = 0 ∨ t.1 = 2) :
    PolyCode.val N z (c.relCode N Δ Hs p) = (Δ : ℂ) ^ MatCode.deg p •
      polyEval (fun g => (Δ : ℂ)⁻¹ • PolyCode.val N z (c.hermEnvP Hs g)) p := by
  have hΔ' : (Δ : ℂ) * (Δ : ℂ)⁻¹ = 1 := mul_inv_cancel₀ (by exact_mod_cast hΔ.ne')
  rw [relCode, PolyCode.val_polyCode hΔ' _ p fun t ht => MatCode.le_deg ht,
    polyEval_eq_signedEval _ p hp]

theorem not_hasGadget_finDim_of_test {orac : Bool} {X : FinDimCert}
    (h : c.finDimTest orac X = true) : ¬ HasGadget finDimModel.{u} orac c.toStruct := by
  classical
  obtain ⟨⟨N, δ, κ, e⟩, ⟨a, b, d⟩, ⟨g₀, g₀', r₀, c₀⟩, m, Hs, Qs, W, QW⟩ := X
  simp only [finDimTest, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hN, hδ⟩, hκ⟩, he⟩, hd⟩, hsign⟩, hg₀⟩, hg₀'⟩, hr₀⟩, hc₀⟩, hrel⟩, hcomm⟩ := h
  rw [isGenCodeB_iff] at hg₀ hg₀'
  obtain ⟨α, hα⟩ := PolyCode.exists_root_of_signCheck hsign hd
  have hmz : PolyCode.sval (α : ℂ) m = 0 := by
    rw [← Complex.ofRealHom_eq_coe, ← PolyCode.map_sval, hα, map_zero]
  have hΔ : 0 < 2 * δ := by omega
  obtain ⟨Y, hY⟩ : ∃ Y : Gen → Matrix (Fin N) (Fin N) ℂ, ∀ g, Y g =
      ((2 * δ : ℕ) : ℂ)⁻¹ • PolyCode.val N (α : ℂ) (c.hermEnvP Hs g) := ⟨_, fun g => rfl⟩
  have hYsa : ∀ g, (Y g)ᴴ = Y g := fun g => by
    rw [hY, Matrix.conjTranspose_smul, hermEnvP, PolyCode.val_herm_conjTranspose, star_inv₀,
      Complex.star_def, Complex.conj_natCast]
  have hY0 : ∀ g, ¬ c.IsGenCode g → Y g = 0 := fun g hg => by
    rw [hY, hermEnvP, c.envP_of_not hg]
    simp [PolyCode.herm, PolyCode.transpose, PolyCode.val_nil]
  have hval : ∀ p : Poly Gen, (∀ t ∈ p, t.1 = 0 ∨ t.1 = 2) →
      PolyCode.val N (α : ℂ) (c.relCode N (2 * δ) Hs p) =
        ((2 * δ : ℕ) : ℂ) ^ MatCode.deg p • polyEval Y p := fun p hp =>
    by rw [c.val_relCode hΔ _ Hs p hp, funext hY]
  have hκ' : ((κ : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show κ ≠ 0 by omega)
  have hΔ' : ((2 * δ : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hΔ.ne'
  have hrelY : ∀ dd, c.ValidDesc orac dd → polyEval Y (c.relPoly dd) = 0 := by
    intro dd hdd
    by_cases hmem : dd ∈ c.descList orac
    · obtain ⟨i, hi, hdi⟩ := List.getElem_of_mem hmem
      have h1 := PolyCode.val_eq_of_eqv (α : ℂ) (hrel i hi)
      rw [PolyCode.val_rep, PolyCode.val_scal, hmz, zero_smul, List.getD_eq_getElem _ _ hi, hdi,
        hval _ (relPoly_coeff c dd)] at h1
      have h2 := (smul_eq_zero.mp h1).resolve_left hκ'
      exact (smul_eq_zero.mp h2).resolve_left (pow_ne_zero _ hΔ')
    · obtain ⟨g, rfl, hg⟩ : ∃ g, dd = .inl g ∧ ¬ c.IsGenCode g := by
        by_contra hne
        push Not at hne
        exact hmem (mem_descList hdd hne)
      simp [relPoly, polyEval, hY0 g hg]
  let π : FreeStarAlgebra Gen →⋆ₐ[ℂ] Mat N := lift (fun g => toM.symm (Y g)) fun g => by
    rw [← map_star, Matrix.star_eq_conjTranspose, hYsa]
  have hπg : ∀ g, π (gen g) = toM.symm (Y g) := lift_gen _ _
  have hπp : ∀ p : Poly Gen, π p.val = toM.symm (polyEval Y p) := fun p => by
    rw [map_val_eq_polyEval, map_polyEval toM.symm]
    simp only [hπg]
  let π' := (liftMatrix.{u} N).comp π
  have hinj : Function.Injective (liftMatrix.{u} N) := by
    intro A B hAB
    have h1 := congrArg (Matrix.reindex Equiv.ulift Equiv.ulift) hAB
    exact h1
  have hrel' : ∀ ρ ∈ c.relations orac, π' ρ = 0 := by
    rintro ρ ⟨dd, hdd, rfl⟩
    show liftMatrix.{u} N (π (c.relPoly dd).val) = 0
    rw [hπp, hrelY dd hdd, map_zero, map_zero]
  have hq := c.isQHom_qHomOf π' hrel'
  intro hG
  have hcl := classical_of_hasGadget_finDim hG (Fin c.size × Fin c.size) _
    (finDimModel_liftMatrix.{u} (show 0 < N by omega)) _ hq
  have e1 : c.qHomOf π' (c.decodeElt g₀.1) ⟨g₀.2, hg₀.2⟩ = π' (gen g₀) := by
    show π' (gen (c.encodeElt (c.decodeElt g₀.1), g₀.2)) = π' (gen g₀)
    rw [hg₀.1.encodeElt_decodeElt]
  have e2 : c.qHomOf π' (c.decodeElt g₀'.1) ⟨g₀'.2, hg₀'.2⟩ = π' (gen g₀') := by
    show π' (gen (c.encodeElt (c.decodeElt g₀'.1), g₀'.2)) = π' (gen g₀')
    rw [hg₀'.1.encodeElt_decodeElt]
  have h3 := (hcl (c.decodeElt g₀.1) ⟨g₀.2, hg₀.2⟩ (c.decodeElt g₀'.1) ⟨g₀'.2, hg₀'.2⟩).eq
  rw [e1, e2] at h3
  rw [StarAlgHom.comp_apply, StarAlgHom.comp_apply] at h3
  have h4' : π (gen g₀) * π (gen g₀') = π (gen g₀') * π (gen g₀) := by
    apply hinj
    rw [map_mul, map_mul]
    exact h3
  have h4 : π (gen g₀ * gen g₀' - gen g₀' * gen g₀) = 0 := by
    rw [map_sub, map_mul, map_mul, h4', sub_self]
  rw [← val_commPoly, hπp, EmbeddingLike.map_eq_zero_iff] at h4
  have hC : PolyCode.val N (α : ℂ) (c.relCode N (2 * δ) Hs (commPoly g₀ g₀')) = 0 := by
    rw [hval _ (commPoly_coeff g₀ g₀'), h4, smul_zero]
  have hent : PolyCode.val 1 (α : ℂ)
      (PolyCode.entry r₀ c₀ (c.relCode N (2 * δ) Hs (commPoly g₀ g₀'))) = 0 := by
    ext i j
    rw [PolyCode.val_entry r₀ c₀ hr₀ hc₀, hC]
    rfl
  have h5 := PolyCode.val_eq_of_eqv (α : ℂ) hcomm
  rw [PolyCode.val_rep, PolyCode.val_scal, hmz, zero_smul, PolyCode.val_append, PolyCode.val_mul,
    hent, zero_mul, zero_add, PolyCode.val_sign, PolyCode.val_rep, PolyCode.val_one] at h5
  have h6 := congrFun (congrFun h5 0) 0
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, Matrix.zero_apply, smul_eq_mul,
    mul_one, pow_one] at h6
  have he' : ((e : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show e ≠ 0 by omega)
  have h7 : ((κ : ℕ) : ℂ) * (-1 * (e : ℂ)) ≠ 0 :=
    mul_ne_zero hκ' (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) he')
  exact h7 h6

end Statements.StructCode

end B0127
