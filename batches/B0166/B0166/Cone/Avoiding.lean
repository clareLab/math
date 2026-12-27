module

public import B0166.Cone.Functions

@[expose] public section

noncomputable section

namespace B0166

open MvPolynomial Finset Module

variable {F E : Type*} [Field F] [AddCommGroup E] [Module F E]

def quotientCoordinates {M : Type*} [AddCommGroup M] [Module F M] [FiniteDimensional F M]
    (U : Submodule F M) :
    M →ₗ[F] (Fin (finrank F (M ⧸ U)) → F) :=
  (Module.finBasis F (M ⧸ U)).equivFun.toLinearMap ∘ₗ U.mkQ

theorem quotientCoordinates_eq_zero {M : Type*} [AddCommGroup M] [Module F M]
    [FiniteDimensional F M] (U : Submodule F M) (x : M) :
    quotientCoordinates U x = 0 ↔ x ∈ U := by
  simp [quotientCoordinates, Submodule.Quotient.mk_eq_zero]

theorem quotientCoordinates_surjective {M : Type*} [AddCommGroup M] [Module F M]
    [FiniteDimensional F M] (U : Submodule F M) :
    Function.Surjective (quotientCoordinates U) := by
  intro t
  obtain ⟨c, hc⟩ := Submodule.mkQ_surjective U ((Module.finBasis F (M ⧸ U)).equivFun.symm t)
  refine ⟨c, ?_⟩
  show (Module.finBasis F (M ⧸ U)).equivFun (U.mkQ c) = t
  rw [hc, LinearEquiv.apply_symm_apply]

theorem finrank_add_le_of_cone [IsAlgClosed F] [FiniteDimensional F E] {X : Set E}
    (hX : IsCone F X) (U : Submodule F E) {B : Type*} [AddCommGroup B] [Module F B]
    [FiniteDimensional F B] (G : E → B) {d : ℕ} (hd : 1 ≤ d) (hG : IsHomogeneousMap F G d)
    (W : Submodule F B) (hXU : ∀ x ∈ X, x ∈ U → G x ∈ W → x = 0)
    {C : Type*} [AddCommGroup C] [Module F C] [FiniteDimensional F C] (H : E → C) {e : ℕ}
    (hH : IsHomogeneousMap F H e) (C₀ K₀ : Submodule F C) (hK : K₀ ≤ C₀)
    (hs : ∀ c ∈ C₀, ∃ x ∈ X, c - H x ∈ K₀) :
    finrank F C₀ + finrank F U + finrank F W ≤ finrank F K₀ + finrank F E + finrank F B := by
  classical
  obtain ⟨s, φ, dφ, hφ, hXφ⟩ := hX
  let b := Module.finBasis F E
  choose pφ hpφ hpφx using fun i => exists_polynomial_of_mem b (hφ i)
  let ψ1 := quotientCoordinates U
  let ψ2 := quotientCoordinates W
  have h1 : ∀ j, (fun x => ψ1 x j) ∈ homogeneousFunctions F E 1 := fun j =>
    dual_mem_homogeneousFunctions ((LinearMap.proj j).comp ψ1)
  have h2 : ∀ j, (fun x => ψ2 (G x) j) ∈ homogeneousFunctions F E d := fun j =>
    hG ((LinearMap.proj j).comp ψ2)
  choose p1 hp1 hp1x using fun j => exists_polynomial_of_mem b (h1 j)
  choose p2 hp2 hp2x using fun j => exists_polynomial_of_mem b (h2 j)
  let K₀' := K₀.comap C₀.subtype
  let π0 : C₀ →ₗ[F] _ := quotientCoordinates K₀'
  obtain ⟨π, hπ⟩ := LinearMap.exists_extend π0
  have hπ' : ∀ c : C₀, π c = π0 c := fun c => by rw [← hπ]; rfl
  have h3 : ∀ i, (fun x => π (H x) i) ∈ homogeneousFunctions F E e := fun i =>
    hH ((LinearMap.proj i).comp π)
  choose p3 hp3 hp3x using fun i => exists_polynomial_of_mem b (h3 i)
  have hq1 := Submodule.finrank_quotient_add_finrank U
  have hq2 := Submodule.finrank_quotient_add_finrank W
  have hq3 := Submodule.finrank_quotient_add_finrank K₀'
  have hq4 : finrank F K₀' = finrank F K₀ := (Submodule.comapSubtypeEquivOfLe hK).finrank_eq
  have hk : finrank F (C₀ ⧸ K₀') ≤ finrank F (E ⧸ U) + finrank F (B ⧸ W) := by
    by_contra hlt
    push Not at hlt
    let Eset : Finset (MvPolynomial (Fin (finrank F E)) F) := univ.image pφ
    have hE : ∀ q ∈ Eset, ∃ k, q.IsHomogeneous k := by
      intro q hq
      obtain ⟨i, -, rfl⟩ := mem_image.mp hq
      exact ⟨_, hpφ i⟩
    have hzs : ∀ y, y ∈ zeroSet Eset ↔ b.equivFun.symm y ∈ X := by
      intro y
      rw [hXφ]
      simp only [zeroSet, Set.mem_ofPred_eq, Eset, mem_image, mem_univ, true_and,
        forall_exists_index, forall_apply_eq_imp_iff]
      refine forall_congr' fun i => ?_
      rw [hpφx i, LinearEquiv.apply_symm_apply]
    let f := Fin.append p1 p2
    let deg : Fin (finrank F (E ⧸ U) + finrank F (B ⧸ W)) → ℕ :=
      Fin.append (fun _ => 1) (fun _ => d)
    have hf : ∀ j, (f j).IsHomogeneous (deg j) := by
      intro j
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · simpa [f, deg] using hp1 j
      · simpa [f, deg] using hp2 j
    have hdeg : ∀ j, 1 ≤ deg j := by
      intro j
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · simp [deg]
      · simpa [deg] using hd
    have H0 : ∀ y ∈ zeroSet Eset, (∀ j, eval y (f j) = 0) → y = 0 := by
      intro y hy hyf
      have hxX := (hzs y).mp hy
      have hxU : b.equivFun.symm y ∈ U := by
        rw [← quotientCoordinates_eq_zero]
        funext j
        have := hyf (Fin.castAdd _ j)
        simp only [f, Fin.append_left] at this
        rw [Pi.zero_apply, show quotientCoordinates U (b.equivFun.symm y) j =
          ψ1 (b.equivFun.symm y) j from rfl, hp1x j, LinearEquiv.apply_symm_apply]
        exact this
      have hxW : G (b.equivFun.symm y) ∈ W := by
        rw [← quotientCoordinates_eq_zero]
        funext j
        have := hyf (Fin.natAdd _ j)
        simp only [f, Fin.append_right] at this
        rw [Pi.zero_apply, show quotientCoordinates W (G (b.equivFun.symm y)) j =
          ψ2 (G (b.equivFun.symm y)) j from rfl, hp2x j, LinearEquiv.apply_symm_apply]
        exact this
      have := hXU _ hxX hxU hxW
      rw [← LinearEquiv.apply_symm_apply b.equivFun y, this, map_zero]
    let hh : Fin (finrank F (E ⧸ U) + finrank F (B ⧸ W) + 1) → MvPolynomial (Fin (finrank F E)) F :=
      fun i => p3 ⟨i, by omega⟩
    obtain ⟨P, hP, hPx⟩ := exists_polynomial_relation Eset hE f deg hf hdeg H0 hh
    apply hP
    refine MvPolynomial.funext fun z => ?_
    rw [map_zero]
    let t : Fin (finrank F (C₀ ⧸ K₀')) → F := fun i =>
      if h : (i : ℕ) < finrank F (E ⧸ U) + finrank F (B ⧸ W) + 1 then z ⟨i, h⟩ else 0
    obtain ⟨c, hc⟩ := quotientCoordinates_surjective K₀' t
    obtain ⟨x, hx, hxK⟩ := hs c c.2
    have hπx : π (H x) = t := by
      have h0 : π (c - H x) = 0 := by
        rw [show (c : C) - H x = ((⟨c - H x, hK hxK⟩ : C₀) : C) from rfl, hπ',
          quotientCoordinates_eq_zero]
        exact hxK
      rw [map_sub, sub_eq_zero, hπ'] at h0
      rw [← h0]
      exact hc
    have hy : b.equivFun x ∈ zeroSet Eset := by
      rw [hzs, LinearEquiv.symm_apply_apply]
      exact hx
    have := hPx _ hy
    have hz : (fun i => eval (b.equivFun x) (hh i)) = z := by
      funext i
      simp only [hh]
      rw [← hp3x, hπx]
      simp only [t]
      rw [dite_eq_left i.isLt]
    rwa [hz] at this
  omega

theorem exists_spanning_good [IsAlgClosed F] {B : Type*} [AddCommGroup B] [Module F B]
    [FiniteDimensional F B] {X : Set E} (hX0 : (0 : E) ∈ X)
    (hXs : ∀ x ∈ X, ∀ c : F, c • x ∈ X) (G : E → B) {d : ℕ} (hd : 1 ≤ d)
    (hGs : ∀ (c : F) x, G (c • x) = c ^ d • G x) (W : Submodule F B)
    (K : Submodule F B) (hKW : K ≤ W) (hK : ∀ x ∈ X, G x ∈ K → x = 0) :
    ∃ K' : Submodule F B, K ≤ K' ∧ K' ≤ W ∧ (∀ x ∈ X, G x ∈ K' → x = 0) ∧
      ∀ w ∈ W, ∃ x ∈ X, w - G x ∈ K' := by
  induction h : finrank F W - finrank F K using Nat.strong_induction_on generalizing K with
  | _ k ih =>
  by_cases hsp : ∀ w ∈ W, ∃ x ∈ X, w - G x ∈ K
  · exact ⟨K, le_rfl, hKW, hK, hsp⟩
  push Not at hsp
  obtain ⟨w, hw, hwx⟩ := hsp
  have hG0 : G 0 = 0 := by
    have := hGs 0 0
    rwa [zero_smul, zero_pow (by omega : d ≠ 0), zero_smul] at this
  have hwK : w ∉ K := by
    have := hwx 0 hX0
    rwa [hG0, sub_zero] at this
  let K₂ := K ⊔ Submodule.span F {w}
  have hK₂W : K₂ ≤ W := sup_le hKW ((Submodule.span_singleton_le_iff_mem _ _).mpr hw)
  have hgood : ∀ x ∈ X, G x ∈ K₂ → x = 0 := by
    intro x hx hGx
    obtain ⟨κ, hκ, v, hv, hsum⟩ := Submodule.mem_sup.mp hGx
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hv
    by_cases ha : a = 0
    · apply hK x hx
      rw [← hsum, ha, zero_smul, add_zero]
      exact hκ
    · exfalso
      obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq a⁻¹ (by omega : 0 < d)
      apply hwx (c • x) (hXs x hx c)
      rw [hGs, hc, ← hsum, smul_add, smul_smul, inv_mul_cancel₀ ha, one_smul,
        sub_add_cancel_right]
      exact K.neg_mem (K.smul_mem _ hκ)
  have hlt : finrank F K < finrank F K₂ := by
    refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne le_sup_left fun he => hwK ?_)
    rw [he]
    exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self w)
  have hle : finrank F K₂ ≤ finrank F W := Submodule.finrank_mono hK₂W
  obtain ⟨K', h1, h2, h3, h4⟩ := ih (finrank F W - finrank F K₂) (by omega) K₂ hK₂W hgood rfl
  exact ⟨K', le_sup_left.trans h1, h2, h3, h4⟩

theorem exists_maximum_avoiding [IsAlgClosed F] [FiniteDimensional F E] {X : Set E}
    (hX : IsCone F X) (hX0 : (0 : E) ∈ X) (V : Submodule F E)
    (hV : ∀ x ∈ X, x ∈ V → x = 0) :
    ∃ V' : Submodule F E, V ≤ V' ∧ (∀ x ∈ X, x ∈ V' → x = 0) ∧ (∀ w, ∃ x ∈ X, w - x ∈ V') ∧
      ∀ U : Submodule F E, (∀ x ∈ X, x ∈ U → x = 0) → finrank F U ≤ finrank F V' := by
  obtain ⟨V', h1, -, h3, h4⟩ := exists_spanning_good hX0 (fun x hx c => hX.smul_mem hx c) id
    le_rfl (fun c x => by simp) ⊤ V le_top hV
  refine ⟨V', h1, h3, fun w => h4 w Submodule.mem_top, fun U hU => ?_⟩
  have := finrank_add_le_of_cone hX U (fun _ => (0 : E)) le_rfl (isHomogeneousMap_zero 1) ⊤
    (fun x hx hxU _ => hU x hx hxU) id (isHomogeneousMap_linear LinearMap.id) ⊤ V' le_top
    (fun c _ => h4 c Submodule.mem_top)
  rw [finrank_top] at this
  omega

end B0166
