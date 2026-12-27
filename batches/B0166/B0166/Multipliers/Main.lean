module

public import B0166.Multipliers.Forms
public import B0166.Cone.ShortLength

@[expose] public section

noncomputable section

namespace B0166

open MvPolynomial Finset Module

def IsZariskiOpen (F : Type*) [Field F] {E : Type*} [AddCommGroup E] [Module F E]
    (G : Set E) : Prop :=
  ∃ (d : ℕ) (b : E ≃ₗ[F] (Fin d → F)),
    ∀ u ∈ G, ∃ f : MvPolynomial (Fin d) F,
      MvPolynomial.eval (b u) f ≠ 0 ∧ ∀ z : E, MvPolynomial.eval (b z) f ≠ 0 → z ∈ G

def multiplierSet {F A : Type*} [Field F] [AddCommGroup A] [Module F A]
    (μ : BilinearProduct F A) (V : Submodule F A) (n : ℕ) : Set V :=
  {u | ∀ i : ℕ, 1 ≤ i → i < n → ∀ x : V, x ≠ 0 →
    μ (power μ (n - i) u.val) (power μ i x.val) ≠ 0}

def productSpan {F A : Type*} [Field F] [AddCommGroup A] [Module F A]
    (μ : BilinearProduct F A) (V : Submodule F A) (n i : ℕ) (u : V) : Submodule F A :=
  Submodule.span F (Set.range fun x : V => μ (power μ (n - i) u.val) (power μ i x.val))

variable {F A : Type*} [Field F] [AddCommGroup A] [Module F A] (μ : BilinearProduct F A)
  (V : Submodule F A) [FiniteDimensional F V]

theorem basisVec_zero : basisVec V (0 : Fin (finrank F V) → F) = 0 := by
  simp [basisVec]

theorem good_iff (a b : ℕ) (z : Fin (finrank F V) → F) :
    (∀ y, (∀ j, eval y (map (eval z) (outerForm μ V a b j)) = 0) → y = 0) ↔
      ∀ x ∈ V, x ≠ 0 → μ (power μ (a + 1) (basisVec V z)) (power μ (b + 1) x) ≠ 0 := by
  constructor
  · intro h x hx hx0 hzero
    have hxy : basisVec V ((Module.finBasis F V).equivFun ⟨x, hx⟩) = x := by
      rw [basisVec_equivFun]
    have hy := h ((Module.finBasis F V).equivFun ⟨x, hx⟩) fun j => by
      rw [outerForm_eval, hxy, hzero, map_zero]
    apply hx0
    rw [← hxy, hy, basisVec_zero]
  · intro h y hy
    by_contra hy0
    have hx0 : basisVec V y ≠ 0 := fun h0 => hy0 (basisVec_eq_zero V h0)
    apply h _ (basisVec_mem V y) hx0
    exact (mixedCoord_eq_zero μ V a b (mixed_mem μ V a b z y)).mp fun j => by
      rw [← outerForm_eval]
      exact hy j

theorem genericMultipliers :
    ∀ (F : Type) [Field F] [IsAlgClosed F] (A : Type) [AddCommGroup A] [Module F A]
      (μ : BilinearProduct F A), IsAssociativeProduct μ →
      ∀ (V : Submodule F A) [FiniteDimensional F V] (n : ℕ), 2 ≤ n → NonzeroPowers μ n V →
        (multiplierSet μ V n).Nonempty ∧ IsZariskiOpen F (multiplierSet μ V n) ∧
        ∀ u ∈ multiplierSet μ V n, ∀ i : ℕ, 1 ≤ i → i < n →
          finrank F V ≤ finrank F (productSpan μ V n i u) := by
  intro F _ _ A _ _ μ hassoc V _ n hn hV
  classical
  let b := Module.finBasis F V
  have hmem : ∀ u : V, u ∈ multiplierSet μ V n ↔ ∀ i ∈ Ico 1 n, ∀ y,
      (∀ j, eval y (map (eval (b.equivFun u)) (outerForm μ V (n - i - 1) (i - 1) j)) = 0) →
        y = 0 := by
    intro u
    simp only [multiplierSet, Set.mem_ofPred_eq, mem_Ico]
    constructor
    · intro h i hi
      rw [good_iff, basisVec_equivFun]
      intro x hx hx0
      have := h i hi.1 hi.2 ⟨x, hx⟩ (fun h0 => hx0 (congrArg Subtype.val h0))
      rwa [show n - i - 1 + 1 = n - i by omega, show i - 1 + 1 = i by omega]
    · intro h i hi1 hin x hx0
      have := (good_iff μ V (n - i - 1) (i - 1) _).mp (h i ⟨hi1, hin⟩) x.val x.2
        (fun h0 => hx0 (Subtype.ext h0))
      rwa [basisVec_equivFun, show n - i - 1 + 1 = n - i by omega,
        show i - 1 + 1 = i by omega] at this
  refine ⟨?_, ?_, ?_⟩
  · have hcert : ∀ i ∈ Ico 1 n, ∃ p : MvPolynomial (Fin (finrank F V)) F, p ≠ 0 ∧
        ∀ z, eval z p ≠ 0 → ∀ y,
          (∀ j, eval y (map (eval z) (outerForm μ V (n - i - 1) (i - 1) j)) = 0) → y = 0 := by
      intro i hi
      rw [mem_Ico] at hi
      let E := univ.image (jointForm μ V (n - i - 1) (i - 1))
      have hE : ∀ e ∈ E, ∃ k, e.IsHomogeneous k := by
        intro e he
        obtain ⟨j, -, rfl⟩ := mem_image.mp he
        exact ⟨_, jointForm_homogeneous μ V _ _ j⟩
      have hzs : ∀ z y, Fin.append z y ∈ zeroSet E ↔
          μ (power μ (n - i - 1 + 1) (basisVec V z)) (power μ (i - 1 + 1) (basisVec V y)) = 0 := by
        intro z y
        rw [← mixedCoord_eq_zero μ V _ _ (mixed_mem μ V _ _ z y)]
        simp only [zeroSet, Set.mem_ofPred_eq, E, mem_image, mem_univ, true_and,
          forall_exists_index, forall_apply_eq_imp_iff, jointForm_eval]
      have hsc : ∀ z y : Fin (finrank F V) → F, Fin.append z y ∈ zeroSet E → ∀ t : F,
          Fin.append z (t • y) ∈ zeroSet E := by
        intro z y hzy t
        rw [hzs] at hzy ⊢
        rw [basisVec_smul, power_smul μ (by omega), map_smul, hzy, smul_zero]
      have hdg : ∀ z : Fin (finrank F V) → F, Fin.append z z ∈ zeroSet E → z = 0 := by
        intro z hz
        rw [hzs] at hz
        have hpow : power μ n (basisVec V z) = 0 := by
          rw [show n = (n - i - 1 + 1) + (i - 1 + 1) by omega,
            power_add_assoc μ hassoc (by omega) (by omega)]
          exact hz
        by_contra hz0
        exact hV _ (basisVec_mem V z) (fun h0 => hz0 (basisVec_eq_zero V h0)) hpow
      obtain ⟨p, hp0, hp⟩ := diagonal_certificate E hE hsc hdg
      refine ⟨p, hp0, fun z hz y hy => hp z hz y ?_⟩
      rw [hzs]
      exact (mixedCoord_eq_zero μ V _ _ (mixed_mem μ V _ _ z y)).mp fun j => by
        rw [← outerForm_eval]
        exact hy j
    choose! p hp0 hp using hcert
    have hpp : ∏ i ∈ Ico 1 n, p i ≠ 0 := prod_ne_zero_iff.mpr fun i hi => hp0 i hi
    obtain ⟨z, hz⟩ : ∃ z, eval z (∏ i ∈ Ico 1 n, p i) ≠ 0 := by
      by_contra hno
      push Not at hno
      exact hpp (MvPolynomial.funext fun z => by rw [hno z, map_zero])
    refine ⟨b.equivFun.symm z, (hmem _).mpr fun i hi => ?_⟩
    rw [LinearEquiv.apply_symm_apply]
    rw [map_prod, prod_ne_zero_iff] at hz
    exact hp i hi z (hz i hi)
  · refine ⟨finrank F V, b.equivFun, fun u hu => ?_⟩
    have hgood := (hmem u).mp hu
    have hq : ∀ i ∈ Ico 1 n, ∃ q : MvPolynomial (Fin (finrank F V)) F,
        eval (b.equivFun u) q ≠ 0 ∧ ∀ z, eval z q ≠ 0 → ∀ y,
          (∀ j, eval y (map (eval z) (outerForm μ V (n - i - 1) (i - 1) j)) = 0) → y = 0 :=
      fun i hi => forms_open (by omega) (outerForm μ V (n - i - 1) (i - 1))
        (outerForm_homogeneous μ V _ _) (b.equivFun u) (hgood i hi)
    choose! q hq0 hq using hq
    refine ⟨∏ i ∈ Ico 1 n, q i, ?_, fun z hz => (hmem z).mpr fun i hi => ?_⟩
    · rw [map_prod, prod_ne_zero_iff]
      exact fun i hi => hq0 i hi
    · rw [map_prod, prod_ne_zero_iff] at hz
      exact hq i hi _ (hz i hi)
  · intro u hu i hi1 hin
    let L := μ (power μ (n - i) u.val)
    have hspan : productSpan μ V n i u ≤ Submodule.span F (Set.range fun w :
        Fin (i - 1 + 1) → Fin (finrank F V) =>
          L (wordProductOf μ (fun k => ((Module.finBasis F V) k : A)) w)) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨x, rfl⟩
      have := power_mem_span_words μ V L (i - 1) x.val x.2
      have e : power μ i x.val = power μ (i - 1 + 1) x.val := by rw [show i - 1 + 1 = i by omega]
      show L (power μ i x.val) ∈ _
      rw [e]
      exact this
    have : FiniteDimensional F (Submodule.span F (Set.range fun w :
        Fin (i - 1 + 1) → Fin (finrank F V) =>
          L (wordProductOf μ (fun k => ((Module.finBasis F V) k : A)) w))) :=
      FiniteDimensional.span_of_finite F (Set.finite_range _)
    have : FiniteDimensional F (productSpan μ V n i u) := Submodule.finiteDimensional_of_le hspan
    refine finrank_le_of_power_map_submodule μ V (productSpan μ V n i u) L (i - 1)
      (fun v hv => ?_) (fun v hv h0 => ?_)
    · rw [show i - 1 + 1 = i by omega]
      exact Submodule.subset_span ⟨⟨v, hv⟩, rfl⟩
    · rw [show i - 1 + 1 = i by omega] at h0
      by_contra hv0
      exact hu i hi1 hin ⟨v, hv⟩ (fun h => hv0 (congrArg Subtype.val h)) h0

end B0166
