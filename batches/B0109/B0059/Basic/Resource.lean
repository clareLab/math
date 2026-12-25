module

public import B0059.Basic.LOCC
public import B0059.Basic.PhaseStates

@[expose] public section

namespace B0059

open Matrix Statements
open scoped Kronecker

noncomputable section

section Lift

variable {ι κ : Type} [Fintype ι] [DecidableEq κ]

def lift (i : ι → κ) (v : ι → ℂ) : κ → ℂ := fun y => ∑ u, if i u = y then v u else 0

theorem lift_apply_of_injective {i : ι → κ} (hi : Function.Injective i) (v : ι → ℂ) (u : ι) :
    lift i v (i u) = v u := by
  rw [lift, Finset.sum_eq_single u]
  · simp
  · intro b _ hb
    exact ite_eq_right (fun h => hb (hi h))
  · simp

theorem lift_apply_of_not_mem {i : ι → κ} (v : ι → ℂ) {y : κ} (hy : ∀ u, i u ≠ y) :
    lift i v y = 0 :=
  Finset.sum_eq_zero fun u _ => ite_eq_right (hy u)

theorem sqNorm_lift [Fintype κ] {i : ι → κ} (hi : Function.Injective i) (v : ι → ℂ) :
    sqNorm (lift i v) = sqNorm v := by
  classical
  rw [sqNorm, sqNorm, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.image i)),
    Finset.sum_image fun x _ y _ h => hi h]
  · exact Finset.sum_congr rfl fun u _ => by rw [lift_apply_of_injective hi]
  · intro y _ hy
    rw [lift_apply_of_not_mem v fun u hu => hy (Finset.mem_image.mpr ⟨u, Finset.mem_univ u, hu⟩)]
    simp

end Lift

theorem ad_smul_left {ι κ : Type} [Fintype ι] (z : ℂ) (M : Matrix κ ι ℂ) (X : Matrix ι ι ℂ) :
    Ad (z • M) X = (star z * z) • Ad M X := by
  simp only [Ad, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

theorem traceAnc_smul {A B A' B' : Type} [Fintype A'] [Fintype B'] (z : ℂ)
    (Y : Matrix ((A × A') × (B × B')) ((A × A') × (B × B')) ℂ) :
    traceAnc (z • Y) = z • traceAnc Y := by
  ext p q
  simp only [traceAnc, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]

section Resource

variable {A B A' B' ι : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [DecidableEq A'] [DecidableEq B'] [Fintype ι] [DecidableEq ι]

def resVec (iA : ι → A') (iB : ι → B') (i : A') (j : B') : ℂ :=
  (Real.sqrt (Fintype.card ι) : ℂ)⁻¹ * ∑ u, if iA u = i ∧ iB u = j then 1 else 0

omit [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] in
theorem resVec_apply {iA : ι → A'} {iB : ι → B'} (hiA : Function.Injective iA)
    (hiB : Function.Injective iB) (u v : ι) :
    resVec iA iB (iA u) (iB v) = (Real.sqrt (Fintype.card ι) : ℂ)⁻¹ * if u = v then 1 else 0 := by
  rw [resVec]
  congr 1
  rw [Finset.sum_eq_single u]
  · simp [hiB.eq_iff]
  · intro w _ hw
    exact ite_eq_right (fun h => hw (hiA h.1))
  · simp

omit [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [DecidableEq ι] in
theorem resVec_of_not_mem_left (iA : ι → A') (iB : ι → B') {i : A'} (hi : ∀ u, iA u ≠ i)
    (j : B') : resVec iA iB i j = 0 := by
  rw [resVec, Finset.sum_eq_zero fun u _ => ite_eq_right fun h => hi u h.1, mul_zero]

omit [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [DecidableEq ι] in
theorem resVec_of_not_mem_right (iA : ι → A') (iB : ι → B') (i : A') {j : B'}
    (hj : ∀ u, iB u ≠ j) : resVec iA iB i j = 0 := by
  rw [resVec, Finset.sum_eq_zero fun u _ => ite_eq_right fun h => hj u h.2, mul_zero]

omit [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] in
theorem resource_entry [Nonempty ι] {iA : ι → A'} {iB : ι → B'} (hiA : Function.Injective iA)
    (hiB : Function.Injective iB) (i i' : A') (j j' : B') :
    resVec iA iB i j * star (resVec iA iB i' j') =
      ∑ t : PhaseIdx ι, (phaseCoef t : ℂ) *
        (lift iA (phaseLeft t) i * star (lift iA (phaseLeft t) i')) *
          (lift iB (phaseRight t) j * star (lift iB (phaseRight t) j')) := by
  by_cases h1 : ∃ u, iA u = i
  · by_cases h2 : ∃ u, iA u = i'
    · by_cases h3 : ∃ u, iB u = j
      · by_cases h4 : ∃ u, iB u = j'
        · obtain ⟨u, rfl⟩ := h1
          obtain ⟨u', rfl⟩ := h2
          obtain ⟨v, rfl⟩ := h3
          obtain ⟨v', rfl⟩ := h4
          simp only [lift_apply_of_injective hiA, lift_apply_of_injective hiB]
          rw [phase_decomposition, resVec_apply hiA hiB, resVec_apply hiA hiB]
          have hs : (Real.sqrt (Fintype.card ι) : ℂ)⁻¹ * star (Real.sqrt (Fintype.card ι) : ℂ)⁻¹ =
              ((Fintype.card ι : ℂ))⁻¹ := by
            rw [star_inv₀, star_ofReal', ← mul_inv, ← Complex.ofReal_mul,
              Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
          by_cases huv : u = v
          · by_cases huv' : u' = v'
            · rw [ite_eq_left huv, ite_eq_left huv', ite_eq_left ⟨huv, huv'⟩, mul_one, hs]
            · rw [ite_eq_right huv', ite_eq_right (show ¬(u = v ∧ u' = v') from fun h => huv' h.2),
                mul_zero, star_zero, mul_zero]
          · rw [ite_eq_right huv, ite_eq_right (show ¬(u = v ∧ u' = v') from fun h => huv h.1),
              mul_zero, zero_mul]
        · rw [resVec_of_not_mem_right iA iB i' fun u hu => h4 ⟨u, hu⟩, star_zero, mul_zero]
          refine (Finset.sum_eq_zero fun t _ => ?_).symm
          rw [lift_apply_of_not_mem _ fun u hu => h4 ⟨u, hu⟩, star_zero, mul_zero, mul_zero]
      · rw [resVec_of_not_mem_right iA iB i fun u hu => h3 ⟨u, hu⟩, zero_mul]
        refine (Finset.sum_eq_zero fun t _ => ?_).symm
        rw [lift_apply_of_not_mem _ fun u hu => h3 ⟨u, hu⟩, zero_mul, mul_zero]
    · rw [resVec_of_not_mem_left iA iB (fun u hu => h2 ⟨u, hu⟩) j', star_zero, mul_zero]
      refine (Finset.sum_eq_zero fun t _ => ?_).symm
      rw [lift_apply_of_not_mem _ fun u hu => h2 ⟨u, hu⟩, star_zero, mul_zero, mul_zero, zero_mul]
  · rw [resVec_of_not_mem_left iA iB (fun u hu => h1 ⟨u, hu⟩) j, zero_mul]
    refine (Finset.sum_eq_zero fun t _ => ?_).symm
    rw [lift_apply_of_not_mem _ fun u hu => h1 ⟨u, hu⟩, zero_mul, mul_zero, zero_mul]

variable (A B) in
def resMat (iA : ι → A') (iB : ι → B') : Matrix ((A × A') × (B × B')) (A × B) ℂ :=
  fun z w => if z.1.1 = w.1 ∧ z.2.1 = w.2 then resVec iA iB z.1.2 z.2.2 else 0

variable (A B) in
def outMat (oA : A') (oB : B') : Matrix ((A × A') × (B × B')) (A × B) ℂ :=
  fun z w => if z = ((w.1, oA), (w.2, oB)) then 1 else 0

omit [DecidableEq ι] in
theorem resMat_mul {κ : Type} (iA : ι → A') (iB : ι → B') (Z : Matrix (A × B) κ ℂ)
    (z : (A × A') × (B × B')) (s : κ) :
    (resMat A B iA iB * Z) z s = resVec iA iB z.1.2 z.2.2 * Z (z.1.1, z.2.1) s := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (z.1.1, z.2.1)]
  · simp [resMat]
  · intro w _ hw
    simp only [resMat]
    rw [ite_eq_right, zero_mul]
    rintro ⟨h1, h2⟩
    exact hw (Prod.ext h1.symm h2.symm)
  · simp

omit [DecidableEq ι] in
theorem mul_resMat_conj {κ : Type} (iA : ι → A') (iB : ι → B') (Y : Matrix κ (A × B) ℂ)
    (u : κ) (z : (A × A') × (B × B')) :
    (Y * (resMat A B iA iB)ᴴ) u z =
      star (resVec iA iB z.1.2 z.2.2) * Y u (z.1.1, z.2.1) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (z.1.1, z.2.1)]
  · simp only [conjTranspose_apply, resMat, and_self, ite_true]
    ring
  · intro w _ hw
    simp only [conjTranspose_apply, resMat]
    rw [ite_eq_right, star_zero, mul_zero]
    rintro ⟨h1, h2⟩
    exact hw (Prod.ext h1.symm h2.symm)
  · simp

omit [DecidableEq ι] in
theorem ad_resMat_apply (iA : ι → A') (iB : ι → B') (X : Matrix (A × B) (A × B) ℂ)
    (z z' : (A × A') × (B × B')) :
    Ad (resMat A B iA iB) X z z' = X (z.1.1, z.2.1) (z'.1.1, z'.2.1) *
      (resVec iA iB z.1.2 z.2.2 * star (resVec iA iB z'.1.2 z'.2.2)) := by
  rw [Ad, mul_resMat_conj, resMat_mul]
  ring

theorem ad_resMat_decomp [Nonempty ι] {iA : ι → A'} {iB : ι → B'}
    (hiA : Function.Injective iA) (hiB : Function.Injective iB) (X : Matrix (A × B) (A × B) ℂ) :
    Ad (resMat A B iA iB) X = ∑ t : PhaseIdx ι,
      (phaseCoef t : ℂ) • embedAnc X (lift iA (phaseLeft t)) (lift iB (phaseRight t)) := by
  ext z z'
  rw [ad_resMat_apply, resource_entry hiA hiB, Matrix.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [Matrix.smul_apply, smul_eq_mul, embedAnc]
  ring

omit [Fintype A] [Fintype B] [DecidableEq ι] in
theorem resMat_eq (iA : ι → A') (iB : ι → B') (y : (A × A') × (B × B')) (w : A × B) :
    resMat A B iA iB y w =
      (Real.sqrt (Fintype.card ι) : ℂ)⁻¹ *
        ∑ u, if ((w.1, iA u), (w.2, iB u)) = y then 1 else 0 := by
  simp only [resMat, resVec]
  by_cases h : y.1.1 = w.1 ∧ y.2.1 = w.2
  · rw [ite_eq_left h]
    congr 1
    refine Finset.sum_congr rfl fun u _ => ?_
    have e : (((w.1, iA u), (w.2, iB u)) = y) ↔ (iA u = y.1.2 ∧ iB u = y.2.2) := by
      constructor
      · rintro rfl
        exact ⟨rfl, rfl⟩
      · rintro ⟨h1, h2⟩
        exact Prod.ext (Prod.ext h.1.symm h1) (Prod.ext h.2.symm h2)
    by_cases hu : iA u = y.1.2 ∧ iB u = y.2.2
    · rw [ite_eq_left hu, ite_eq_left (e.mpr hu)]
    · rw [ite_eq_right hu, ite_eq_right (fun h' => hu (e.mp h'))]
  · rw [ite_eq_right h]
    refine (mul_eq_zero_of_right _ (Finset.sum_eq_zero fun u _ => ite_eq_right ?_)).symm
    rintro rfl
    exact h ⟨rfl, rfl⟩

omit [DecidableEq ι] in
theorem kron_mul_resMat [Fintype A'] [Fintype B'] (iA : ι → A') (iB : ι → B')
    (krausA : Matrix (A × A') (A × A') ℂ) (krausB : Matrix (B × B') (B × B') ℂ)
    (ζ : (A × A') × (B × B')) (w : A × B) :
    ((krausA ⊗ₖ krausB) * resMat A B iA iB) ζ w =
      (Real.sqrt (Fintype.card ι) : ℂ)⁻¹ *
        ∑ u, krausA ζ.1 (w.1, iA u) * krausB ζ.2 (w.2, iB u) := by
  rw [Matrix.mul_apply]
  simp only [resMat_eq, Finset.mul_sum, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ite_true, kroneckerMap_apply]
  ring

theorem outMat_mul {κ : Type} (oA : A') (oB : B') (Z : Matrix (A × B) κ ℂ)
    (z : (A × A') × (B × B')) (s : κ) :
    (outMat A B oA oB * Z) z s =
      if z.1.2 = oA ∧ z.2.2 = oB then Z (z.1.1, z.2.1) s else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (z.1.1, z.2.1)]
  · simp only [outMat]
    by_cases h : z.1.2 = oA ∧ z.2.2 = oB
    · have hz : z = ((z.1.1, oA), (z.2.1, oB)) := Prod.ext (Prod.ext rfl h.1) (Prod.ext rfl h.2)
      rw [ite_eq_left hz, ite_eq_left h, one_mul]
    · have hz : ¬(z = ((z.1.1, oA), (z.2.1, oB))) := fun hz => h ⟨by rw [hz], by rw [hz]⟩
      rw [ite_eq_right hz, ite_eq_right h, zero_mul]
  · intro w _ hw
    simp only [outMat]
    rw [ite_eq_right, zero_mul]
    intro hz
    apply hw
    subst hz
    rfl
  · simp

theorem mul_outMat_conj {κ : Type} (oA : A') (oB : B') (Z : Matrix κ (A × B) ℂ)
    (u : κ) (z : (A × A') × (B × B')) :
    (Z * (outMat A B oA oB)ᴴ) u z =
      if z.1.2 = oA ∧ z.2.2 = oB then Z u (z.1.1, z.2.1) else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (z.1.1, z.2.1)]
  · simp only [conjTranspose_apply, outMat]
    by_cases h : z.1.2 = oA ∧ z.2.2 = oB
    · have hz : z = ((z.1.1, oA), (z.2.1, oB)) := Prod.ext (Prod.ext rfl h.1) (Prod.ext rfl h.2)
      rw [ite_eq_left hz, ite_eq_left h, star_one, mul_one]
    · have hz : ¬(z = ((z.1.1, oA), (z.2.1, oB))) := fun hz => h ⟨by rw [hz], by rw [hz]⟩
      rw [ite_eq_right hz, ite_eq_right h, star_zero, mul_zero]
  · intro w _ hw
    simp only [conjTranspose_apply, outMat]
    rw [ite_eq_right, star_zero, mul_zero]
    intro hz
    apply hw
    subst hz
    rfl
  · simp

theorem ad_outMat_apply (oA : A') (oB : B') (Y : Matrix (A × B) (A × B) ℂ)
    (z z' : (A × A') × (B × B')) :
    Ad (outMat A B oA oB) Y z z' = if z'.1.2 = oA ∧ z'.2.2 = oB then
      (if z.1.2 = oA ∧ z.2.2 = oB then Y (z.1.1, z.2.1) (z'.1.1, z'.2.1) else 0) else 0 := by
  rw [Ad, mul_outMat_conj, outMat_mul]

theorem traceAnc_ad_outMat [Fintype A'] [Fintype B'] (oA : A') (oB : B')
    (Y : Matrix (A × B) (A × B) ℂ) : traceAnc (Ad (outMat A B oA oB) Y) = Y := by
  ext p q
  simp only [traceAnc, ad_outMat_apply]
  rw [Finset.sum_eq_single oA]
  · rw [Finset.sum_eq_single oB]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  · intro i _ hi
    simp [hi]
  · simp

theorem resource_decomposition [Fintype A'] [Fintype B'] [Nonempty ι] {R : Type} [Fintype R]
    (Λ : Op ((A × A') × (B × B'))) (hΛ : IsLOCC Λ)
    (krausA : R → Matrix (A × A') (A × A') ℂ) (krausB : R → Matrix (B × B') (B × B') ℂ)
    (hK : ∀ X, Λ X = ∑ ρ, Ad (krausA ρ ⊗ₖ krausB ρ) X) (iA : ι → A') (iB : ι → B')
    (hiA : Function.Injective iA) (hiB : Function.Injective iB) (oA : A') (oB : B')
    (U : Matrix (A × B) (A × B) ℂ) (c : R → ℂ) (hc : ∑ ρ, ‖c ρ‖ ^ 2 = 1)
    (hrec : ∀ ρ x y ξA ξB, (Real.sqrt (Fintype.card ι) : ℂ)⁻¹ *
        ∑ u, krausA ρ ξA (x, iA u) * krausB ρ ξB (y, iB u) =
      c ρ * U (ξA.1, ξB.1) (x, y) * (if ξA.2 = oA ∧ ξB.2 = oB then 1 else 0)) :
    ∃ (m : ℕ) (c' : Fin m → ℝ) (Λ' : Fin m → Op (A × B)),
      (∀ t, IsLOCCChannel (Λ' t)) ∧ (∀ X, U * X * Uᴴ = ∑ t, (c' t : ℂ) • Λ' t X) ∧
      ∑ t, |c' t| = 2 * Fintype.card ι - 1 := by
  have hKW : ∀ ρ, (krausA ρ ⊗ₖ krausB ρ) * resMat A B iA iB = c ρ • (outMat A B oA oB * U) := by
    intro ρ
    ext ζ w
    rw [kron_mul_resMat, hrec, Matrix.smul_apply, outMat_mul, smul_eq_mul]
    by_cases h : ζ.1.2 = oA ∧ ζ.2.2 = oB
    · rw [ite_eq_left h, ite_eq_left h, mul_one]
    · rw [ite_eq_right h, ite_eq_right h, mul_zero, mul_zero]
  have hc' : ∑ ρ, star (c ρ) * c ρ = 1 := by
    simp only [star_mul_self_eq]
    rw [← Complex.ofReal_sum, hc, Complex.ofReal_one]
  have hΛW : ∀ X, Λ (Ad (resMat A B iA iB) X) = Ad (outMat A B oA oB) (Ad U X) := by
    intro X
    rw [hK]
    simp only [ad_ad, hKW, ad_smul_left]
    rw [← Finset.sum_smul, hc', one_smul]
  have hlin : ∀ (a : PhaseIdx ι → ℂ) (Y : PhaseIdx ι → Matrix ((A × A') × (B × B'))
      ((A × A') × (B × B')) ℂ), Λ (∑ t, a t • Y t) = ∑ t, a t • Λ (Y t) := by
    intro a Y
    simp only [hK, ad_sum, ad_smul, Finset.smul_sum]
    exact Finset.sum_comm
  have hmain : ∀ X, U * X * Uᴴ = ∑ t : PhaseIdx ι, (phaseCoef t : ℂ) •
      traceAnc (Λ (embedAnc X (lift iA (phaseLeft t)) (lift iB (phaseRight t)))) := by
    intro X
    have h1 : U * X * Uᴴ = traceAnc (Ad (outMat A B oA oB) (Ad U X)) :=
      (traceAnc_ad_outMat oA oB _).symm
    rw [h1, ← hΛW, ad_resMat_decomp hiA hiB, hlin, traceAnc_sum]
    simp only [traceAnc_smul]
  refine ⟨Fintype.card (PhaseIdx ι), fun k => phaseCoef ((Fintype.equivFin (PhaseIdx ι)).symm k),
    fun k X => traceAnc (Λ (embedAnc X
      (lift iA (phaseLeft ((Fintype.equivFin (PhaseIdx ι)).symm k)))
      (lift iB (phaseRight ((Fintype.equivFin (PhaseIdx ι)).symm k))))),
    fun k => isLOCCChannel_of hΛ _ _ (by rw [sqNorm_lift hiA, sqNorm_phaseLeft])
      (by rw [sqNorm_lift hiB, sqNorm_phaseRight]), fun X => ?_, ?_⟩
  · rw [hmain X]
    exact Fintype.sum_equiv (Fintype.equivFin (PhaseIdx ι)) _ _ fun t => by
      simp only [Equiv.symm_apply_apply]
  · rw [← sum_abs_phaseCoef]
    exact Fintype.sum_equiv (Fintype.equivFin (PhaseIdx ι)).symm _ _ fun _ => rfl

end Resource

end

end B0059
