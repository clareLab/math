module

public import B0081.Torus.ClassFormula
public import B0081.Burnside.SymmetricPower
public import B0081.Monic.Integrality
public import B0081.Variety.Filtration
public import B0081.Burnside.Ideal
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.PrincipalIdealDomain

@[expose] public noncomputable section

namespace B0081

universe u

open Polynomial Finset MulAction

open scoped Classical

section Noetherian

variable (Γ : Type*) [Group Γ]

instance [Finite Γ] : Finite (Subgroup Γ) :=
  Finite.of_injective (fun H : Subgroup Γ ↦ (H : Set Γ)) SetLike.coe_injective

instance isNoetherian_burnsideRing [Finite Γ] : IsNoetherian ℤ (burnsideRing Γ) :=
  isNoetherian_of_injective ((burnsideRing Γ).subtype.toAddMonoidHom.toIntLinearMap)
    Subtype.val_injective

end Noetherian

section Coefficients

variable {Γ : Type u} [Group Γ] {S T : Type u} [MulAction Γ S] [Fintype S]
  [MulAction Γ T] [Fintype T]

variable (Γ S) in
def symmetricPowerClass (m : ℕ) : burnsideRing Γ := burnsideClass Γ (monomialsOfDegree S m)

theorem symmetricPowerClass_zero : symmetricPowerClass Γ S 0 = 1 :=
  burnsideClass_unique Γ _

theorem symmetricPowerClass_one : symmetricPowerClass Γ S 1 = burnsideClass Γ S :=
  (burnsideClass_congr Γ monomialsOfDegreeOneEquiv monomialsOfDegreeOneEquiv_smul).symm

variable [Fintype Γ]

variable (Γ S) in
def orbitCoefficient (i : ℕ) : burnsideRing Γ :=
  (reflect (Fintype.card S) (orbitClass (⊤ : Subgroup Γ) (∅ : Finset S))).coeff i

theorem markHom_orbitCoefficient (K : Subgroup Γ) (i : ℕ) :
    markHom K (orbitCoefficient Γ S i) =
      (reflect (Fintype.card S) (orbitPolynomial K (univ : Finset S))).coeff i := by
  rw [orbitCoefficient, coeff_reflect, coeff_reflect, ← orbitClass_top_map_markHom K, coeff_map]

theorem sum_orbitCoefficient_mul (m : ℕ) :
    ∑ i ∈ range (m + 1), orbitCoefficient Γ S i * symmetricPowerClass Γ S (m - i) =
      if m = 0 then 1 else 0 := by
  refine eq_of_markHom_eq fun K ↦ ?_
  rw [map_sum, apply_ite (markHom K), map_one, map_zero]
  simp only [map_mul, markHom_orbitCoefficient]
  simp only [symmetricPowerClass, markHom_apply, coe_burnsideClass]
  exact sum_coeff_reflect_mul_marks K m

theorem orbitCoefficient_zero : orbitCoefficient Γ S 0 = 1 := by
  have := sum_orbitCoefficient_mul (Γ := Γ) (S := S) 0
  simpa [symmetricPowerClass_zero] using this

theorem orbitCoefficient_eq {m : ℕ} (hm : m ≠ 0) : orbitCoefficient Γ S m =
    -∑ i ∈ range m, orbitCoefficient Γ S i * symmetricPowerClass Γ S (m - i) := by
  have := sum_orbitCoefficient_mul (Γ := Γ) (S := S) m
  rw [sum_range_succ, Nat.sub_self, symmetricPowerClass_zero, mul_one, ite_eq_right hm] at this
  linear_combination this

theorem orbitCoefficient_one : orbitCoefficient Γ S 1 = -burnsideClass Γ S := by
  rw [orbitCoefficient_eq one_ne_zero, sum_range_one, orbitCoefficient_zero, one_mul,
    Nat.sub_zero, symmetricPowerClass_one]

theorem orbitCoefficient_sub_mem (h : IsomorphicPermutationModules ℤ Γ S T) (m : ℕ) :
    orbitCoefficient Γ S m - orbitCoefficient Γ T m ∈ integralDifferences Γ := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  rcases eq_or_ne m 0 with rfl | hm
  · rw [orbitCoefficient_zero, orbitCoefficient_zero, sub_self]
    exact zero_mem _
  rw [orbitCoefficient_eq hm, orbitCoefficient_eq hm, neg_sub_neg, ← sum_sub_distrib]
  refine sum_mem fun i hi ↦ ?_
  have hσ := sub_mem_integralDifferences Γ
    (isomorphicPermutationModules_monomialsOfDegree h (m - i))
  have e : orbitCoefficient Γ T i * symmetricPowerClass Γ T (m - i) -
      orbitCoefficient Γ S i * symmetricPowerClass Γ S (m - i) =
      -((orbitCoefficient Γ S i - orbitCoefficient Γ T i) * symmetricPowerClass Γ S (m - i) +
        orbitCoefficient Γ T i * (burnsideClass Γ (monomialsOfDegree S (m - i)) -
          burnsideClass Γ (monomialsOfDegree T (m - i)))) := by
    simp only [symmetricPowerClass]
    ring
  rw [e]
  exact neg_mem (add_mem (Ideal.mul_mem_right _ _ (ih i (mem_range.mp hi)))
    (Ideal.mul_mem_left _ _ hσ))

theorem coeff_orbitClass {j : ℕ} (hj : j ≤ Fintype.card S) :
    (orbitClass (⊤ : Subgroup Γ) (∅ : Finset S)).coeff j =
      orbitCoefficient Γ S (Fintype.card S - j) := by
  rw [orbitCoefficient, coeff_reflect, revAt_le (Nat.sub_le _ _), Nat.sub_sub_self hj]

theorem coeff_orbitClass_eq_zero {j : ℕ} (hj : Fintype.card S < j) :
    (orbitClass (⊤ : Subgroup Γ) (∅ : Finset S)).coeff j = 0 := by
  refine eq_of_markHom_eq fun K ↦ ?_
  have hK : IsStable K (univ : Finset S) := fun _ _ s _ ↦ mem_univ _
  rw [map_zero, ← coeff_map, orbitClass_top_map_markHom]
  exact coeff_eq_zero_of_natDegree_lt
    ((natDegree_orbitPolynomial_le K univ hK).trans_lt (by rwa [card_univ]))

end Coefficients

section Relation

variable (k D : Type u) [Field k] [Field D] [Algebra k D] [FiniteDimensional k D] [IsGalois k D]

def realizedDifferences : Submodule ℤ (GrothendieckRing k) :=
  ((integralDifferences (D ≃ₐ[k] D)).restrictScalars ℤ).map
    (realization k D).toAddMonoidHom.toIntLinearMap

theorem realizedDifferences_fg : (realizedDifferences k D).FG :=
  (IsNoetherian.noetherian _).map _

variable [Fintype (D ≃ₐ[k] D)]

theorem lefschetzClass_pow_mul_mem {S T : Type u} [Fintype S] [Fintype T]
    [MulAction (D ≃ₐ[k] D) S] [MulAction (D ≃ₐ[k] D) T]
    (h : IsomorphicPermutationModules ℤ (D ≃ₐ[k] D) S T) :
    lefschetzClass k ^ (Fintype.card S - 1) *
      realization k D (burnsideClass _ S - burnsideClass _ T) ∈
        Submodule.span ℤ {x | ∃ w ∈ realizedDifferences k D, ∃ j < Fintype.card S - 1,
          x = lefschetzClass k ^ j * w} := by
  set N := Fintype.card S with hN
  have hNT : Fintype.card T = N := (card_eq_of_isomorphicPermutationModules h).symm
  rcases Nat.eq_zero_or_pos N with h0 | hpos
  · have : IsEmpty S := Fintype.card_eq_zero_iff.mp h0
    have : IsEmpty T := Fintype.card_eq_zero_iff.mp (hNT.trans h0)
    rw [burnsideClass_empty, burnsideClass_empty, sub_self, map_zero, mul_zero]
    exact zero_mem _
  set p := orbitClass (⊤ : Subgroup (D ≃ₐ[k] D)) (∅ : Finset T) -
    orbitClass (⊤ : Subgroup (D ≃ₐ[k] D)) (∅ : Finset S) with hp
  have hcoeff : ∀ j < N, p.coeff j = orbitCoefficient _ T (N - j) - orbitCoefficient _ S (N - j) :=
    fun j hj ↦ by
      rw [hp, coeff_sub, coeff_orbitClass hj.le, coeff_orbitClass (hNT ▸ hj.le), hNT]
  have hdeg : p.natDegree < N := by
    rw [Nat.lt_iff_le_pred hpos, natDegree_le_iff_coeff_eq_zero]
    intro j hj
    have hj' : N - 1 < j := by simpa [Nat.pred_eq_sub_one] using hj
    rcases Nat.lt_or_ge N j with hNj | hNj
    · have hT : Fintype.card T < j := by rw [hNT]; exact hNj
      have hS : Fintype.card S < j := by rw [← hN]; exact hNj
      rw [hp, coeff_sub, coeff_orbitClass_eq_zero hT, coeff_orbitClass_eq_zero hS, sub_zero]
    · have hjN : j = N := by omega
      have hT : j ≤ Fintype.card T := by rw [hNT]; omega
      have hS : j ≤ Fintype.card S := by rw [← hN]; omega
      rw [hp, coeff_sub, coeff_orbitClass hT, coeff_orbitClass hS, hNT, ← hN, hjN, Nat.sub_self,
        orbitCoefficient_zero, orbitCoefficient_zero, sub_self]
  have hτ : realizationEval k D p = 0 := by
    rw [hp, map_sub, realizationEval_orbitClass_eq h, sub_self]
  rw [realizationEval, coe_eval₂RingHom, eval₂_eq_sum_range' _ hdeg,
    show N = N - 1 + 1 by omega, sum_range_succ] at hτ
  have htop : p.coeff (N - 1) = burnsideClass _ S - burnsideClass _ T := by
    rw [hcoeff _ (by omega), show N - (N - 1) = 1 by omega, orbitCoefficient_one,
      orbitCoefficient_one]
    ring
  rw [htop] at hτ
  have hrw : lefschetzClass k ^ (N - 1) * realization k D (burnsideClass _ S - burnsideClass _ T) =
      -∑ j ∈ range (N - 1), realization k D (p.coeff j) * lefschetzClass k ^ j := by
    linear_combination hτ
  rw [hrw]
  refine neg_mem (sum_mem fun j hj ↦ Submodule.subset_span ⟨_, ⟨p.coeff j, ?_, rfl⟩, j,
    mem_range.mp hj, mul_comm _ _⟩)
  rw [hcoeff j (by have := mem_range.mp hj; omega)]
  exact orbitCoefficient_sub_mem h.symm _

theorem exists_monic_mul_realizedDifferences :
    ∃ p : ℤ[X], p.Monic ∧ ∀ v ∈ realizedDifferences k D, aeval (lefschetzClass k) p * v = 0 := by
  refine exists_monic_of_forall_mem_span _ _ (realizedDifferences_fg k D) fun v hv ↦ ?_
  obtain ⟨y, ⟨X, Y, _, _, _, _, h, rfl⟩, rfl⟩ := hv
  exact ⟨Fintype.card X - 1, lefschetzClass_pow_mul_mem k D h⟩

end Relation

theorem exists_monic_forall_integralDifferences (k D : Type u) [Field k] [Field D] [Algebra k D]
    [FiniteDimensional k D] [IsGalois k D] :
    ∃ Δ : ℤ[X], Δ.Monic ∧ ∀ y ∈ integralDifferences (D ≃ₐ[k] D),
      aeval (lefschetzClass k) Δ * realization k D y = 0 ∧
        ∀ d, algebraMap _ (LocalizedGrothendieckRing k) (realization k D y) ∈
          dimensionFiltration k d := by
  let := Fintype.ofFinite (D ≃ₐ[k] D)
  obtain ⟨Δ, hΔ, hv⟩ := exists_monic_mul_realizedDifferences k D
  refine ⟨Δ, hΔ, fun y hy ↦ ?_⟩
  have h := hv (realization k D y) ⟨y, hy, rfl⟩
  refine ⟨h, mem_dimensionFiltration_of_monic ?_ hΔ h⟩
  obtain ⟨X, Y, _, _, _, _, rfl⟩ := exists_eq_burnsideClass_sub _ y
  rw [realization_sub]
  exact sub_mem (specClass_mem_zeroDimensionalClasses _) (specClass_mem_zeroDimensionalClasses _)

theorem monic_relation : Statements.MonicRelation.{u} := by
  intro k D _ _ _ _ _ S T _ _ _ _ h u
  obtain ⟨Δ, hΔ, hv⟩ := exists_monic_forall_integralDifferences k D
  have h' := hv _ (sub_mem_integralDifferences _ h)
  rw [realization_sub] at h'
  exact ⟨⟨Δ, hΔ, h'.1⟩, h'.2⟩

end B0081
