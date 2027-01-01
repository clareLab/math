module

public import B0198.Moment.Cube.GroupRingComponents
public import B0198.Moment.Cube.PrefixExpansion
public import Mathlib.Tactic.Module

@[expose] public section

noncomputable section

namespace B0198.Moment.Cube

open B0198.Arithmetic B0198.Twists B0198.Moment NumberField B0198.RamifiedCharacters

variable {D : Datum} {T : Set (Space D.n)} {k : ℕ}

section Signs

variable {M : Type} [AddCommGroup M]

theorem evaluationAtSigns_add (δ : Fin k → Bool) (t t' : (Fin k → ZMod 2) → M) :
    evaluationAtSigns δ (fun e => t e + t' e) = evaluationAtSigns δ t + evaluationAtSigns δ t' := by
  unfold evaluationAtSigns
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun e _ => smul_add _ _ _

theorem evaluationAtSigns_sub (δ : Fin k → Bool) (t t' : (Fin k → ZMod 2) → M) :
    evaluationAtSigns δ (fun e => t e - t' e) = evaluationAtSigns δ t - evaluationAtSigns δ t' := by
  unfold evaluationAtSigns
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun e _ => smul_sub _ _ _

theorem evaluationAtSigns_zsmul (δ : Fin k → Bool) (z : ℤ) (t : (Fin k → ZMod 2) → M) :
    evaluationAtSigns δ (fun e => z • t e) = z • evaluationAtSigns δ t := by
  unfold evaluationAtSigns
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun e _ => smul_comm _ _ _

theorem evaluationAtSigns_map {N : Type} [AddCommGroup N] (φ : M →+ N) (δ : Fin k → Bool)
    (t : (Fin k → ZMod 2) → M) :
    evaluationAtSigns δ (fun e => φ (t e)) = φ (evaluationAtSigns δ t) := by
  unfold evaluationAtSigns
  rw [map_sum]
  exact Finset.sum_congr rfl fun e _ => (map_zsmul φ _ _).symm

end Signs

def sliceSum {n : ℕ} (x : Local.GroupRing D T k n) (e : Fin k → ZMod 2) : Residue D T n :=
  x (e, 0, 0) + x (e, 1, 0) + x (e, 0, 1) + x (e, 1, 1)

def sliceA {n : ℕ} (x : Local.GroupRing D T k n) (e : Fin k → ZMod 2) : Residue D T n :=
  x (e, 1, 0) + x (e, 1, 1)

def sliceB {n : ℕ} (x : Local.GroupRing D T k n) (e : Fin k → ZMod 2) : Residue D T n :=
  x (e, 0, 1) + x (e, 1, 1)

def sliceAB {n : ℕ} (x : Local.GroupRing D T k n) (e : Fin k → ZMod 2) : Residue D T n :=
  x (e, 1, 1)

theorem components_eq_slices {n : ℕ} (x : Local.GroupRing D T k n) :
    Local.components x = (fun e => residueMap D T n 2 (sliceSum x e),
      fun e => residueMap D T n 2 (sliceA x e), fun e => residueMap D T n 2 (sliceB x e),
      fun e => residueMap D T n 2 (sliceAB x e)) := rfl

theorem prefixSign_eq_characterSign (δ : Fin k → Bool) (e : Fin k → ZMod 2) :
    prefixSign δ e = characterSign δ e := rfl

theorem sum_binary_eq {M : Type} [AddCommMonoid M] (f : ZMod 2 → M) : ∑ x, f x = f 0 + f 1 := by
  have hu : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [hu, Finset.sum_insert (by decide), Finset.sum_singleton]

def endpointWeight (a b : Bool) : ℤ × ℤ × ℤ :=
  (if a then 2 else 0, if b then 2 else 0, if a && b then 4 else 0)

theorem specialization_slices {n : ℕ} (δ : Fin k → Bool) (a b : Bool)
    (x : Local.GroupRing D T k n) :
    Local.specialization (δ, a, b) x = evaluationAtSigns δ (fun e => sliceSum x e -
      (endpointWeight a b).1 • sliceA x e - (endpointWeight a b).2.1 • sliceB x e +
        (endpointWeight a b).2.2 • sliceAB x e) := by
  unfold Local.specialization evaluationAtSigns
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Fintype.sum_prod_type, sum_binary_eq, sum_binary_eq, sum_binary_eq]
  simp only [cornerSign_split, prefixSign_eq_characterSign, ← smul_smul]
  cases a <;> cases b <;>
    simp [binarySign, endpointWeight, sliceSum, sliceA, sliceB, sliceAB] <;> module

theorem pow_smul_residue (N : ℕ) (x : Residue D T N) : 2 ^ N • x = 0 := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  change 2 ^ N • toResidue D T N y = 0
  have e : 2 ^ N • toResidue D T N y = toResidue D T N (2 ^ N • y) :=
    (QuotientAddGroup.mk_nsmul _ _ _).symm
  rw [e]
  exact (mem_scaled_iff N _).mpr ⟨y, y.2, by rw [AddSubgroup.coe_nsmul]⟩

theorem powerMultiples_self_eq_zero {N : ℕ} {x : Residue D T N}
    (hx : x ∈ powerMultiples (Residue D T N) N) : x = 0 := by
  obtain ⟨y, rfl⟩ := mem_powerMultiples.mp hx
  exact pow_smul_residue N y

theorem neg_two_pow_mul (a r : ℕ) :
    ((-2 : ℤ) ^ a * 2 ^ r = 2 ^ (a + r)) ∨ ((-2 : ℤ) ^ a * 2 ^ r = -2 ^ (a + r)) := by
  rw [show (-2 : ℤ) = -1 * 2 by norm_num, mul_pow, pow_add]
  rcases neg_one_pow_eq_or ℤ a with h | h <;> rw [h]
  · left
    ring
  · right
    ring

theorem zsmul_pow_eq_zero {N m : ℕ} (hm : N ≤ m) (s : ℤ) (hs : s = 2 ^ m ∨ s = -2 ^ m)
    (x : Residue D T N) : s • x = 0 := by
  have h : ((2 : ℤ) ^ m) • x = 0 := by
    rw [show m = N + (m - N) by omega, pow_add, mul_comm, ← smul_smul]
    have e : ((2 : ℤ) ^ N) • x = 2 ^ N • x := by
      rw [← natCast_zsmul]
      push_cast
      rfl
    rw [e, pow_smul_residue, smul_zero]
  rcases hs with rfl | rfl
  · exact h
  · rw [neg_smul, h, neg_zero]

theorem exists_coefficient {N n m : ℕ} (hN : N ≤ n) (s : ℤ) (hs : s = 2 ^ m ∨ s = -2 ^ m)
    {x : Residue D T N} (hx : x ∈ powerMultiples (Residue D T N) m) :
    ∃ y : Residue D T n, residueMap D T n N (s • y) = x := by
  obtain ⟨u, rfl⟩ := (mem_powerMultiples_iff_mk x).mp hx
  have key : residueMap D T n N (((2 : ℤ) ^ m) • toResidue D T n u) =
      toResidue D T N (2 ^ m • u) := by
    have e : ((2 : ℤ) ^ m) • toResidue D T n u = toResidue D T n (2 ^ m • u) := by
      unfold toResidue
      rw [QuotientAddGroup.mk_nsmul, ← natCast_zsmul]
      push_cast
      rfl
    rw [e, residueMap_mk hN]
  rcases hs with rfl | rfl
  · exact ⟨_, key⟩
  · refine ⟨-toResidue D T n u, ?_⟩
    rw [neg_smul, zsmul_neg, neg_neg]
    exact key

open scoped Classical in
def coefficientChoice (N n r : ℕ) (b : (Fin k → Bool) → Residue D T N)
    (w : Finset (Fin k) → Residue D T n) (I : Finset (Fin k)) : Residue D T n :=
  if I.card + r < N then
    (if h : ∃ y : Residue D T n,
        residueMap D T n N ((((-2 : ℤ) ^ I.card) * 2 ^ r) • y) = cornerDifference b I then
      h.choose else 0)
  else w I

theorem coefficientChoice_spec {N n r : ℕ} (hN : N ≤ n) (b : (Fin k → Bool) → Residue D T N)
    (w : Finset (Fin k) → Residue D T n)
    (hb : ∀ I, cornerDifference b I ∈ powerMultiples (Residue D T N) (min (I.card + r) N))
    (I : Finset (Fin k)) :
    residueMap D T n N ((((-2 : ℤ) ^ I.card) * 2 ^ r) • coefficientChoice N n r b w I) =
      cornerDifference b I := by
  unfold coefficientChoice
  by_cases hI : I.card + r < N
  · have hex : ∃ y : Residue D T n,
        residueMap D T n N ((((-2 : ℤ) ^ I.card) * 2 ^ r) • y) = cornerDifference b I := by
      have hb' := hb I
      rw [min_eq_left hI.le] at hb'
      exact exists_coefficient hN _ (neg_two_pow_mul I.card r) hb'
    rw [ite_eq_left hI, dite_eq_left hex]
    exact hex.choose_spec
  · rw [ite_eq_right hI]
    have hb' := hb I
    rw [min_eq_right (by omega)] at hb'
    rw [powerMultiples_self_eq_zero hb']
    change residueMapHom hN _ = 0
    rw [map_zsmul]
    exact zsmul_pow_eq_zero (by omega) _ (neg_two_pow_mul I.card r) _

def prefixInterpolant (N n r : ℕ) (b : (Fin k → Bool) → Residue D T N)
    (w : Finset (Fin k) → Residue D T n) : (Fin k → ZMod 2) → Residue D T n :=
  expansion (coefficientChoice N n r b w)

theorem prefixInterpolant_spec {N n r : ℕ} (hN : N ≤ n) (b : (Fin k → Bool) → Residue D T N)
    (w : Finset (Fin k) → Residue D T n)
    (hb : ∀ I, cornerDifference b I ∈ powerMultiples (Residue D T N) (min (I.card + r) N))
    (δ : Fin k → Bool) :
    residueMap D T n N ((2 ^ r : ℤ) • evaluationAtSigns δ (prefixInterpolant N n r b w)) = b δ :=
  interpolation (residueMapHom (D := D) (T := T) hN) r _ b (coefficientChoice_spec hN b w hb) δ

theorem monomialCoefficient_prefixInterpolant (N n r : ℕ) (b : (Fin k → Bool) → Residue D T N)
    (w : Finset (Fin k) → Residue D T n) (I : Finset (Fin k)) :
    monomialCoefficient I (prefixInterpolant N n r b w) = coefficientChoice N n r b w I :=
  monomialCoefficient_expansion _ I

def cornerFamilies {N : ℕ} (c : Local.Corner k → Residue D T N) :
    ((Fin k → Bool) → Residue D T N) × ((Fin k → Bool) → Residue D T N) ×
      ((Fin k → Bool) → Residue D T N) × ((Fin k → Bool) → Residue D T N) :=
  (fun δ => c (δ, false, false), fun δ => c (δ, false, false) - c (δ, true, false),
    fun δ => c (δ, false, false) - c (δ, false, true),
    fun δ => c (δ, true, true) - c (δ, true, false) - c (δ, false, true) + c (δ, false, false))

def assemble {n : ℕ} (F Y Z W : (Fin k → ZMod 2) → Residue D T n) : Local.GroupRing D T k n :=
  fun x => if x.2.1 = 1 then (if x.2.2 = 1 then W x.1 else Y x.1 - W x.1)
    else (if x.2.2 = 1 then Z x.1 - W x.1 else F x.1 - Y x.1 - Z x.1 + W x.1)

theorem slices_assemble {n : ℕ} (F Y Z W : (Fin k → ZMod 2) → Residue D T n) :
    sliceSum (assemble F Y Z W) = F ∧ sliceA (assemble F Y Z W) = Y ∧
      sliceB (assemble F Y Z W) = Z ∧ sliceAB (assemble F Y Z W) = W := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  refine ⟨funext fun e => ?_, funext fun e => ?_, funext fun e => ?_, funext fun e => ?_⟩
  · simp [sliceSum, assemble, h10.symm]
    abel
  all_goals simp [sliceA, sliceB, sliceAB, assemble, h10.symm]

def cubeInterpolant (N n : ℕ) (c : Local.Corner k → Residue D T N)
    (wY wZ wW : Finset (Fin k) → Residue D T n) : Local.GroupRing D T k n :=
  assemble (prefixInterpolant N n 0 (cornerFamilies c).1 0)
    (prefixInterpolant N n 1 (cornerFamilies c).2.1 wY)
    (prefixInterpolant N n 1 (cornerFamilies c).2.2.1 wZ)
    (prefixInterpolant N n 2 (cornerFamilies c).2.2.2 wW)

def CornerDivisibility {N : ℕ} (c : Local.Corner k → Residue D T N) : Prop :=
  (∀ I, cornerDifference (cornerFamilies c).1 I ∈
    powerMultiples (Residue D T N) (min (I.card + 0) N)) ∧
  (∀ I, cornerDifference (cornerFamilies c).2.1 I ∈
    powerMultiples (Residue D T N) (min (I.card + 1) N)) ∧
  (∀ I, cornerDifference (cornerFamilies c).2.2.1 I ∈
    powerMultiples (Residue D T N) (min (I.card + 1) N)) ∧
  ∀ I, cornerDifference (cornerFamilies c).2.2.2 I ∈
    powerMultiples (Residue D T N) (min (I.card + 2) N)

theorem specialization_cubeInterpolant {N n : ℕ} (hN : N ≤ n) (c : Local.Corner k → Residue D T N)
    (wY wZ wW : Finset (Fin k) → Residue D T n) (hc : CornerDivisibility c)
    (ε : Local.Corner k) :
    residueMap D T n N (Local.specialization ε (cubeInterpolant N n c wY wZ wW)) = c ε := by
  obtain ⟨δ, a, b⟩ := ε
  obtain ⟨s1, s2, s3, s4⟩ := slices_assemble (prefixInterpolant N n 0 (cornerFamilies c).1 0)
    (prefixInterpolant N n 1 (cornerFamilies c).2.1 wY)
    (prefixInterpolant N n 1 (cornerFamilies c).2.2.1 wZ)
    (prefixInterpolant N n 2 (cornerFamilies c).2.2.2 wW)
  have hF := prefixInterpolant_spec hN _ (0 : Finset (Fin k) → Residue D T n) hc.1 δ
  have hY := prefixInterpolant_spec hN _ wY hc.2.1 δ
  have hZ := prefixInterpolant_spec hN _ wZ hc.2.2.1 δ
  have hW := prefixInterpolant_spec hN _ wW hc.2.2.2 δ
  rw [pow_zero, one_smul] at hF
  unfold cubeInterpolant
  rw [specialization_slices, s1, s2, s3, s4]
  change residueMapHom hN _ = _
  change residueMapHom hN _ = _ at hF hY hZ hW
  simp only [evaluationAtSigns_add, evaluationAtSigns_sub, evaluationAtSigns_zsmul, map_add,
    map_sub, map_zsmul] at hY hZ hW ⊢
  rw [hF]
  rw [pow_one] at hY hZ
  rw [show ((2 : ℤ) ^ 2) = 4 by norm_num] at hW
  simp only [cornerFamilies] at hY hZ hW ⊢
  cases a <;> cases b <;> simp only [endpointWeight, Bool.false_eq_true, ↓reduceIte,
    Bool.and_false, Bool.and_true, zero_zsmul, sub_zero, add_zero]
  · rw [hZ]
    abel
  · rw [hY]
    abel
  · rw [hY, hZ, hW]
    abel

theorem cancel_pow {N n m : ℕ} (hN : N ≤ n) {x : Residue D T n}
    (h : residueMap D T n N (((2 : ℤ) ^ m) • x) = 0) :
    x ∈ powerMultiples (Residue D T n) (N - m) := by
  by_cases hm : N ≤ m
  · rw [show N - m = 0 by omega]
    exact mem_powerMultiples_zero x
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective x
  have e : ((2 : ℤ) ^ m) • (QuotientAddGroup.mk u : Residue D T n) =
      toResidue D T n (2 ^ m • u) := by
    unfold toResidue
    rw [QuotientAddGroup.mk_nsmul, ← natCast_zsmul]
    push_cast
    rfl
  rw [e, residueMap_mk hN, mem_scaled_iff] at h
  obtain ⟨w, hw, hw'⟩ := h
  have hu : (u : Space D.n) = 2 ^ (N - m) • w := by
    apply pow_nsmul_cancel (r := m)
    rw [smul_smul, ← pow_add, show m + (N - m) = N by omega, hw', AddSubgroup.coe_nsmul]
  refine (mem_powerMultiples_iff_mk _).mpr ⟨⟨w, hw⟩, ?_⟩
  change toResidue D T n u = _
  congr 1
  apply Subtype.ext
  rw [AddSubgroup.coe_nsmul, hu]

theorem monomialCoefficient_mem_of_evaluations {N n r : ℕ} (hN : N ≤ n)
    (t : (Fin k → ZMod 2) → Residue D T n)
    (ht : ∀ δ, residueMap D T n N (((2 : ℤ) ^ r) • evaluationAtSigns δ t) = 0)
    (I : Finset (Fin k)) :
    monomialCoefficient I t ∈ powerMultiples (Residue D T n) (N - (r + I.card)) := by
  refine cancel_pow hN ?_
  have h1 : residueMapHom (T := T) hN (((2 : ℤ) ^ r) •
      (((-2 : ℤ) ^ I.card) • monomialCoefficient I t)) = 0 := by
    rw [monomialCoefficient_eq_sum, Finset.smul_sum, map_sum]
    refine Finset.sum_eq_zero fun J _ => ?_
    rw [smul_comm, map_zsmul]
    change _ • residueMap D T n N _ = 0
    rw [ht, smul_zero]
  rw [smul_smul, mul_comm] at h1
  change residueMapHom hN _ = 0
  rw [add_comm r, pow_add]
  rcases neg_two_pow_mul I.card r with h | h
  · rw [← pow_add, ← h]
    exact h1
  · rw [h, neg_smul, map_neg, neg_eq_zero, pow_add] at h1
    exact h1

theorem slice_coefficients {N n : ℕ} (hN : N ≤ n) (U : Local.GroupRing D T k n)
    (hU : ∀ ε, residueMap D T n N (Local.specialization ε U) = 0) (I : Finset (Fin k)) :
    monomialCoefficient I (sliceSum U) ∈ powerMultiples (Residue D T n) (N - (0 + I.card)) ∧
    monomialCoefficient I (sliceA U) ∈ powerMultiples (Residue D T n) (N - (1 + I.card)) ∧
    monomialCoefficient I (sliceB U) ∈ powerMultiples (Residue D T n) (N - (1 + I.card)) ∧
    monomialCoefficient I (sliceAB U) ∈ powerMultiples (Residue D T n) (N - (2 + I.card)) := by
  have sp : ∀ δ a b, residueMapHom (T := T) hN (Local.specialization (δ, a, b) U) = 0 :=
    fun δ a b => hU (δ, a, b)
  simp only [specialization_slices, evaluationAtSigns_add, evaluationAtSigns_sub,
    evaluationAtSigns_zsmul, map_add, map_sub, map_zsmul, endpointWeight] at sp
  have e0 : ∀ δ, residueMapHom (T := T) hN (evaluationAtSigns δ (sliceSum U)) = 0 := by
    intro δ
    simpa using sp δ false false
  have eA : ∀ δ, residueMapHom (T := T) hN (((2 : ℤ) ^ 1) • evaluationAtSigns δ (sliceA U)) =
      0 := by
    intro δ
    have h := sp δ true false
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_false, zero_zsmul, sub_zero, add_zero,
      e0 δ, zero_sub, neg_eq_zero] at h
    rw [map_zsmul, pow_one]
    exact h
  have eB : ∀ δ, residueMapHom (T := T) hN (((2 : ℤ) ^ 1) • evaluationAtSigns δ (sliceB U)) =
      0 := by
    intro δ
    have h := sp δ false true
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, zero_zsmul, sub_zero, add_zero,
      e0 δ, zero_sub, neg_eq_zero] at h
    rw [map_zsmul, pow_one]
    exact h
  have eAB : ∀ δ, residueMapHom (T := T) hN (((2 : ℤ) ^ 2) • evaluationAtSigns δ (sliceAB U)) =
      0 := by
    intro δ
    have h := sp δ true true
    have hA := eA δ
    have hB := eB δ
    rw [map_zsmul, pow_one] at hA hB
    simp only [↓reduceIte, Bool.and_self, e0 δ, hA, hB, sub_zero, zero_add] at h
    rw [map_zsmul]
    norm_num
    exact h
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine monomialCoefficient_mem_of_evaluations hN _ (fun δ => ?_) I
    rw [pow_zero, one_smul]
    exact e0 δ
  · exact monomialCoefficient_mem_of_evaluations hN _ eA I
  · exact monomialCoefficient_mem_of_evaluations hN _ eB I
  · exact monomialCoefficient_mem_of_evaluations hN _ eAB I

end B0198.Moment.Cube
