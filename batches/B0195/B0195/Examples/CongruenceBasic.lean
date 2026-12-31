module

public import B0195.Linear.IntegerGeneration
public import B0195.Statements.Main
public import GroupApproximation.PropertyT.IntegralColumnPlaneClosure

@[expose] public section

namespace B0195

open Matrix B0174 GroupApproximation
open scoped MatrixGroups

theorem isFinitelyGeneratedRing_integers : IsFinitelyGeneratedRing ℤ := by
  refine ⟨∅, ?_⟩
  rw [Subring.eq_top_iff']
  intro x
  exact intCast_mem (Subring.closure ((∅ : Finset ℤ) : Set ℤ)) x

theorem det_eq_one_of_mem_elementaryGroup {g : (Matrix (Fin 3) (Fin 3) ℤ)ˣ}
    (hg : g ∈ elementaryGroup (Fin 3) ℤ) : (g : Matrix (Fin 3) (Fin 3) ℤ).det = 1 := by
  have hle : elementaryGroup (Fin 3) ℤ ≤ (Matrix.GeneralLinearGroup.det).ker := by
    refine Subgroup.closure_le _ |>.2 ?_
    rintro _ ⟨i, j, h, a, rfl⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker]
    apply Units.ext
    change (1 + Matrix.single i j a).det = 1
    exact Matrix.det_transvection_of_ne i j h a
  have := hle hg
  rw [MonoidHom.mem_ker] at this
  exact congrArg Units.val this

noncomputable def elementaryToSpecialLinear : elementaryGroup (Fin 3) ℤ →* SL(3, ℤ) where
  toFun g := ⟨((g : (Matrix (Fin 3) (Fin 3) ℤ)ˣ) : Matrix (Fin 3) (Fin 3) ℤ),
    det_eq_one_of_mem_elementaryGroup g.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem elementaryToSpecialLinear_surjective :
    Function.Surjective elementaryToSpecialLinear := by
  rw [← MonoidHom.range_eq_top, eq_top_iff, ← elementarySubgroup_int_eq_top]
  refine Subgroup.closure_le _ |>.2 ?_
  rintro _ ⟨⟨i, j, t⟩, rfl⟩
  by_cases hij : i = j
  · simp only [elementarySL, hij, ↓reduceDIte]
    exact Subgroup.one_mem _
  · refine ⟨⟨elementaryUnit i j hij t, elementaryUnit_mem i j hij t⟩, ?_⟩
    apply Subtype.ext
    change 1 + Matrix.single i j t = _
    rw [coe_elementarySL hij]
    rfl

theorem specialLinear_hasKazhdanPropertyT : HasKazhdanPropertyT.{0, 0} SL(3, ℤ) :=
  HasKazhdanPropertyT.of_surjective elementaryToSpecialLinear
    elementaryToSpecialLinear_surjective
    (IntegralColumnPlaneClosure.finitelyGeneratedRingGeneralRankElementaryPropertyT ℤ
      isFinitelyGeneratedRing_integers 3 le_rfl)

theorem map_specialLinear_apply (m : ℕ) (g : SL(3, ℤ)) (i j : Fin 3) :
    ((Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod m)) g : SL(3, ZMod m)) :
      Matrix (Fin 3) (Fin 3) (ZMod m)) i j = (g.1 i j : ZMod m) :=
  rfl

theorem mem_principalCongruenceSubgroup (m : ℕ) (g : SL(3, ℤ)) :
    g ∈ principalCongruenceSubgroup 3 m ↔
      ∀ i j, (m : ℤ) ∣ g.1 i j - (1 : Matrix (Fin 3) (Fin 3) ℤ) i j := by
  rw [principalCongruenceSubgroup, MonoidHom.mem_ker]
  constructor
  · intro h i j
    have := congrArg (fun x : SL(3, ZMod m) => (x : Matrix (Fin 3) (Fin 3) (ZMod m)) i j) h
    simp only [map_specialLinear_apply, Matrix.SpecialLinearGroup.coe_one] at this
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, this]
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  · intro h
    apply Subtype.ext
    ext i j
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (h i j)
    rw [Int.cast_sub, sub_eq_zero] at this
    rw [map_specialLinear_apply, Matrix.SpecialLinearGroup.coe_one, this]
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

theorem principalCongruenceSubgroup_le {m m' : ℕ} (h : m ∣ m') :
    principalCongruenceSubgroup 3 m' ≤ principalCongruenceSubgroup 3 m := fun g hg =>
  (mem_principalCongruenceSubgroup m g).2 fun i j =>
    (Int.natCast_dvd_natCast.2 h).trans ((mem_principalCongruenceSubgroup m' g).1 hg i j)

theorem finiteIndex_principalCongruenceSubgroup (m : ℕ) [NeZero m] :
    (principalCongruenceSubgroup 3 m).FiniteIndex := by
  unfold principalCongruenceSubgroup
  infer_instance

theorem eq_zero_of_forall_pow_dvd {x : ℤ} (h : ∀ j : ℕ, (3 : ℤ) ^ (j + 1) ∣ x) : x = 0 := by
  refine Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (h x.natAbs) ?_
  rw [Int.natAbs_pow]
  have : x.natAbs < 3 ^ x.natAbs := Nat.lt_pow_self (by norm_num)
  calc x.natAbs < 3 ^ x.natAbs := this
    _ ≤ 3 ^ (x.natAbs + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _)
    _ = (3 : ℤ).natAbs ^ (x.natAbs + 1) := rfl

theorem iInf_principalCongruenceSubgroup :
    ⨅ j : ℕ, principalCongruenceSubgroup 3 (3 ^ (j + 1)) = ⊥ := by
  refine le_bot_iff.1 fun g hg => ?_
  rw [Subgroup.mem_bot]
  apply Subtype.ext
  ext a b
  have hdiv : ∀ j : ℕ, (3 : ℤ) ^ (j + 1) ∣ g.1 a b - (1 : Matrix (Fin 3) (Fin 3) ℤ) a b := by
    intro j
    have := (mem_principalCongruenceSubgroup _ g).1 (Subgroup.mem_iInf.1 hg j) a b
    exact_mod_cast this
  have := eq_zero_of_forall_pow_dvd hdiv
  rw [sub_eq_zero] at this
  rw [this]
  rfl

theorem elementarySL_mem_principalCongruenceSubgroup (m : ℕ) (i j : Fin 3) {t : ℤ}
    (ht : (m : ℤ) ∣ t) : elementarySL i j t ∈ principalCongruenceSubgroup 3 m := by
  by_cases hij : i = j
  · simp only [elementarySL, hij, ↓reduceDIte]
    exact Subgroup.one_mem _
  · refine (mem_principalCongruenceSubgroup m _).2 fun a b => ?_
    rw [elementarySL_apply hij, Matrix.one_apply]
    split_ifs <;> simp_all

theorem sup_principalCongruenceSubgroup_eq_top (j : ℕ) :
    principalCongruenceSubgroup 3 2 ⊔ principalCongruenceSubgroup 3 (3 ^ (j + 1)) = ⊤ := by
  rw [eq_top_iff, ← elementarySubgroup_int_eq_top]
  refine Subgroup.closure_le _ |>.2 ?_
  rintro _ ⟨⟨a, b, t⟩, rfl⟩
  by_cases hab : a = b
  · simp only [elementarySL, hab, ↓reduceDIte]
    exact Subgroup.one_mem _
  have hsplit : elementarySL a b t =
      elementarySL a b (t * (1 + 3 ^ (j + 1))) * elementarySL a b (-(t * 3 ^ (j + 1))) := by
    rw [elementarySL_add hab]
    congr 1
    ring
  show elementarySL a b t ∈ _
  rw [hsplit]
  refine Subgroup.mul_mem_sup (elementarySL_mem_principalCongruenceSubgroup 2 a b ?_)
    (elementarySL_mem_principalCongruenceSubgroup _ a b ?_)
  · have : (2 : ℤ) ∣ 1 + 3 ^ (j + 1) := by
      have h3 : Odd ((3 : ℤ) ^ (j + 1)) := Odd.pow (by decide)
      obtain ⟨k, hk⟩ := h3
      exact ⟨k + 1, by rw [hk]; ring⟩
    exact_mod_cast (Dvd.dvd.mul_left this t)
  · push_cast
    exact Dvd.dvd.neg_right (Dvd.intro_left _ rfl)

end B0195
