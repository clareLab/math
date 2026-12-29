module

public import B0183.ProP.FiniteLift
public import B0176.Series.Map
public import B0183.Series.Truncation
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Congruence.Hom

@[expose] public section

open B0176 B0176.Series

noncomputable section

namespace B0183

open MonoidAlgebra

universe u v w

namespace Series

variable {B : Type u} {X : Type w}

theorem coeff_finsetSum [Ring B] {ι : Type v} (s : Finset ι) (F : ι → Series B X)
    (w : List X) : (∑ i ∈ s, F i).coeff w = ∑ i ∈ s, (F i).coeff w := by
  let φ : Series B X →+ B :=
    { toFun := fun f => f.coeff w
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact map_sum φ F s

open scoped Classical in
theorem coeff_letter_mul [Ring B] (x : X) (f : Series B X) (y : X) (v : List X) :
    (letter x * f).coeff (y :: v) = if y = x then f.coeff v else 0 := by
  rw [B0176.Series.coeff_mul, Finset.sum_eq_single 1]
  · by_cases hy : y = x
    · simp [letter, hy]
    · simp [letter, hy]
  · intro i hi hi1
    have hne : (y :: v).take i ≠ [x] := fun h => hi1 (by
      have h1 := congrArg List.length h
      have hi' := Finset.mem_range.mp hi
      simp only [List.length_take, List.length_cons, List.length_nil] at h1 hi'
      omega)
    simp [letter, hne]
  · intro h
    exact absurd (Finset.mem_range.mpr (by simp)) h

open scoped Classical in
theorem coeff_prod_letter [Ring B] (w v : List X) :
    ((w.map letter).prod : Series B X).coeff v = if v = w then 1 else 0 := by
  induction w generalizing v with
  | nil =>
    rw [List.map_nil, List.prod_nil, coeff_one]
    cases v <;> simp
  | cons x w ih =>
    rw [List.map_cons, List.prod_cons]
    cases v with
    | nil =>
      rw [coeff_letter_mul_nil]
      simp
    | cons y v =>
      rw [coeff_letter_mul, ih]
      by_cases hy : y = x <;> simp [hy]

theorem map_letter [Ring B] {B' : Type v} [Ring B'] (φ : B →+* B') (x : X) :
    map φ (letter x : Series B X) = letter x := by
  ext w
  rw [coeff_map]
  simp only [letter]
  split_ifs <;> simp

theorem restrict_letter_of_mem [Ring B] {J : Finset X} {x : X} (hx : x ∈ J) :
    restrict J (letter x : Series B X) = letter ⟨x, hx⟩ := by
  classical
  ext v
  show (letter x : Series B X).coeff (v.map Subtype.val) = (letter ⟨x, hx⟩ : Series B J).coeff v
  have hiff : v.map Subtype.val = [x] ↔ v = [⟨x, hx⟩] := by
    rw [List.map_eq_singleton_iff]
    constructor
    · rintro ⟨a, rfl, rfl⟩
      rfl
    · rintro rfl
      exact ⟨_, rfl, rfl⟩
  by_cases hv : v = [⟨x, hx⟩]
  · simp [letter, hv]
  · simp only [letter]
    exact (ite_eq_right (mt hiff.mp hv)).trans (ite_eq_right hv).symm

theorem restrict_letter_of_not_mem [Ring B] {J : Finset X} {x : X} (hx : x ∉ J) :
    restrict J (letter x : Series B X) = 0 := by
  classical
  ext v
  show (letter x : Series B X).coeff (v.map Subtype.val) = 0
  have hne : v.map Subtype.val ≠ [x] := fun h => by
    obtain ⟨a, -, ha⟩ := List.mem_map.mp (show x ∈ v.map Subtype.val by rw [h]; simp)
    exact hx (ha ▸ a.2)
  simp only [letter]
  exact ite_eq_right hne

theorem restrict_C [Ring B] (J : Finset X) (b : B) : restrict J (C b : Series B X) = C b := by
  ext v
  show (C b : Series B X).coeff (v.map Subtype.val) = (C b : Series B J).coeff v
  rw [coeff_C, coeff_C, List.length_map]

variable [CommRing B]

def constantRingHom : B →+* Series B X where
  toFun := C
  map_one' := by
    ext w
    rw [coeff_C, coeff_one]
  map_mul' a b := by
    ext w
    rw [coeff_mul_C, coeff_C, coeff_C]
    split_ifs <;> simp
  map_zero' := by
    ext w
    rw [coeff_C, B0176.Series.coeff_zero, ite_self]
  map_add' a b := by
    ext w
    rw [B0176.Series.coeff_add, coeff_C, coeff_C, coeff_C]
    split_ifs <;> simp

theorem constantRingHom_apply (b : B) : (constantRingHom b : Series B X) = C b := rfl

theorem coeff_eq_of_rel {n : ℕ} {f g : Series B X} (hfg : (lengthIdeal B X n).ringCon f g)
    (w : List X) (hw : w.length < n) : f.coeff w = g.coeff w :=
  truncate_eq_iff.mp ((RingCon.eq _).mpr hfg) w hw

def truncatedConstantCoeff {n : ℕ} (hn : 1 ≤ n) : Truncated B X n →+* B :=
  (lengthIdeal B X n).ringCon.lift constantCoeff (by
    intro f g hfg
    exact (RingCon.ker_apply _).mpr (coeff_eq_of_rel hfg [] (by rw [List.length_nil]; omega)))

theorem truncatedConstantCoeff_truncate {n : ℕ} (hn : 1 ≤ n) (f : Series B X) :
    truncatedConstantCoeff hn (truncate n f) = f.coeff [] := rfl

def truncatedMap {B' : Type v} [CommRing B'] (φ : B →+* B') (n : ℕ) :
    Truncated B X n →+* Truncated B' X n :=
  (lengthIdeal B X n).ringCon.lift ((truncate n).comp (mapRingHom φ)) (by
    intro f g hfg
    refine (RingCon.ker_apply _).mpr ?_
    show truncate n (map φ f) = truncate n (map φ g)
    exact truncate_eq_iff.mpr fun w hw => by rw [coeff_map, coeff_map, coeff_eq_of_rel hfg w hw])

theorem truncatedMap_truncate {B' : Type v} [CommRing B'] (φ : B →+* B') (n : ℕ)
    (f : Series B X) : truncatedMap φ n (truncate n f) = truncate n (map φ f) := rfl

variable (B X) in
def unipotentUnits {n : ℕ} (hn : 1 ≤ n) : Subgroup (Truncated B X n)ˣ :=
  (Units.map (truncatedConstantCoeff (B := B) (X := X) hn).toMonoidHom).ker

theorem isPGroup_unipotentUnits [Finite B] [Finite X] {p m : ℕ} [Fact p.Prime]
    (hp : ((p ^ m : ℕ) : B) = 0) {n : ℕ} (hn : 1 ≤ n) : IsPGroup p (unipotentUnits B X hn) := by
  have : Finite (Truncated B X n) := finite_truncated n
  let c := truncatedConstantCoeff (B := B) (X := X) hn
  let K := c.toAddMonoidHom.ker
  have hmem : ∀ u : unipotentUnits B X hn, c ((u : (Truncated B X n)ˣ) : Truncated B X n) = 1 :=
    fun u => by
      have h1 : Units.map c.toMonoidHom (u : (Truncated B X n)ˣ) = 1 := u.2
      rw [Units.ext_iff] at h1
      exact h1
  have hunit : ∀ a : K, IsUnit (1 + (a : Truncated B X n)) := fun a => by
    obtain ⟨f, hf⟩ := truncate_surjective n (a : Truncated B X n)
    have h0 : f.coeff [] = 0 := by
      have h1 := a.2
      rw [AddMonoidHom.mem_ker, ← hf] at h1
      exact h1
    rw [← hf]
    exact isUnit_one_add_truncate h0
  let e : unipotentUnits B X hn ≃ K :=
    { toFun := fun u => ⟨((u : (Truncated B X n)ˣ) : Truncated B X n) - 1, by
        rw [AddMonoidHom.mem_ker]
        show c (_ - 1) = 0
        rw [map_sub, map_one, hmem u, sub_self]⟩
      invFun := fun a => ⟨(hunit a).unit, by
        refine MonoidHom.mem_ker.mpr (Units.ext ?_)
        show c (1 + (a : Truncated B X n)) = 1
        rw [map_add, map_one, show c a = 0 from a.2, add_zero]⟩
      left_inv := fun u => by
        apply Subtype.ext
        apply Units.ext
        show 1 + (((u : (Truncated B X n)ˣ) : Truncated B X n) - 1) = _
        rw [add_sub_cancel]
      right_inv := fun a => by
        apply Subtype.ext
        show 1 + (a : Truncated B X n) - 1 = a
        rw [add_sub_cancel_left] }
  have hchar : ((p ^ m : ℕ) : Truncated B X n) = 0 := by
    rw [← map_natCast ((truncate n).comp (constantRingHom (X := X))) (p ^ m), hp, map_zero]
  have hK : IsPGroup p (Multiplicative K) := fun g => ⟨m, by
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, toAdd_one]
    apply Subtype.ext
    show (p ^ m) • ((Multiplicative.toAdd g : K) : Truncated B X n) = 0
    rw [nsmul_eq_mul, hchar, zero_mul]⟩
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hK
  exact IsPGroup.of_card ((Nat.card_congr e).trans hk)

end Series

section Magnus

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] {p : ℕ} [Fact p.Prime] {X : Type w}
  {R : Type u} [CommRing R] (I : Ideal R) [IsAdicComplete I R] (hp : (p : R) ∈ I)
  (hG : IsProPGroup p G) (b : FreeProPBasis p G X)

def truncatedProjection (h n : ℕ) (J : Finset X) :
    Series R X →+* Series.Truncated (R ⧸ I ^ h) J n :=
  (Series.truncate n).comp ((Series.mapRingHom (Ideal.Quotient.mk (I ^ h))).comp
    (Series.restrictRingHom J))

theorem exists_quotientSeriesEval_ker_le (h n : ℕ) (hn : 1 ≤ n) (J : Finset X) :
    ∃ U : OpenNormalSubgroup G, ∀ f : Series R X, quotientSeriesEval I hp hG b U f = 0 →
      ∀ w : List X, w.length < n → (∀ x ∈ w, x ∈ J) → f.coeff w ∈ I ^ h := by
  classical
  have : NeZero (p ^ h) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  let P := Series.unipotentUnits (ZMod (p ^ h)) J hn
  have hP : IsPGroup p P :=
    Series.isPGroup_unipotentUnits (m := h) (by rw [ZMod.natCast_self]) hn
  have : Finite (Series.Truncated (ZMod (p ^ h)) J n) := Series.finite_truncated n
  have hletter : ∀ y : J, (Series.letter y : Series (ZMod (p ^ h)) J).coeff [] = 0 :=
    fun y => by simp [Series.letter]
  let gen : J → P := fun y => ⟨(Series.isUnit_one_add_truncate (hletter y)).unit, by
    refine MonoidHom.mem_ker.mpr (Units.ext ?_)
    show Series.truncatedConstantCoeff hn (1 + Series.truncate n (Series.letter y)) = 1
    rw [map_add, map_one, Series.truncatedConstantCoeff_truncate, hletter, add_zero]⟩
  let v : X → P := fun x => if hx : x ∈ J then gen ⟨x, hx⟩ else 1
  have hv : {x | v x ≠ 1}.Finite := J.finite_toSet.subset fun x hx => by
    by_contra hxJ
    exact hx (by simp [v, show x ∉ J from hxJ])
  obtain ⟨φ, ⟨ho, hφ⟩, -⟩ := b.existsUnique_hom hP v hv
  let U : OpenNormalSubgroup G :=
    { toSubgroup := φ.ker
      isOpen' := ho
      isNormal' := inferInstance }
  refine ⟨U, ?_⟩
  have hchar : ((p ^ h : ℕ) : R ⧸ I ^ h) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk (I ^ h)), Ideal.Quotient.eq_zero_iff_mem, Nat.cast_pow]
    exact Ideal.pow_mem_pow hp h
  let κ : ZMod (p ^ h) →+* R ⧸ I ^ h := ZMod.castHom (ringChar.dvd hchar) (R ⧸ I ^ h)
  let κT := Series.truncatedMap (X := J) κ n
  let χ : GroupQuotient U →* Series.Truncated (R ⧸ I ^ h) J n :=
    κT.toMonoidHom.comp ((Units.coeHom _).comp (P.subtype.comp (QuotientGroup.kerLift φ)))
  let ρ : R →+* Series.Truncated (R ⧸ I ^ h) J n :=
    (Series.truncate n).comp (Series.constantRingHom.comp (Ideal.Quotient.mk (I ^ h)))
  have hcomm : ∀ r c, Commute (ρ r) (χ c) := fun r c => by
    obtain ⟨f, hf⟩ := Series.truncate_surjective n (χ c)
    rw [← hf]
    show Series.truncate n (Series.C _) * Series.truncate n f =
      Series.truncate n f * Series.truncate n (Series.C _)
    rw [← map_mul, ← map_mul, Series.C_mul_comm]
  let ψ := MonoidAlgebra.liftNCRingHom ρ χ hcomm
  let π := truncatedProjection (R := R) I h n J
  have hψsmul : ∀ (r : R) (z : MonoidAlgebra R (GroupQuotient U)), ψ (r • z) = ρ r * ψ z := by
    intro r z
    rw [Algebra.smul_def, map_mul]
    congr 1
    show ψ (single 1 r) = ρ r
    rw [liftNCRingHom_single, map_one, mul_one]
  have hψI : ∀ z ∈ Series.adicLevel (S := MonoidAlgebra R (GroupQuotient U)) I h, ψ z = 0 := by
    intro z hz
    refine Submodule.smul_induction_on hz (fun r hr t _ => ?_) (fun a c ha hc => ?_)
    · rw [hψsmul]
      have h0 : Ideal.Quotient.mk (I ^ h) r = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hr
      simp only [ρ, RingHom.comp_apply, h0, map_zero, zero_mul]
    · rw [map_add, ha, hc, add_zero]
  have hρC : ∀ r : R, π (Series.C r) = ρ r := fun r => by
    show Series.truncate n (Series.map _ (Series.restrict J (Series.C r))) = _
    rw [Series.restrict_C, Series.map_C]
    rfl
  have hgen : ∀ x, ψ (single (QuotientGroup.mk (b.generators x) : GroupQuotient U) 1 - 1) =
      π (Series.letter x) := by
    intro x
    have hχ : χ (QuotientGroup.mk (b.generators x)) =
        κT ((v x : (Series.Truncated (ZMod (p ^ h)) J n)ˣ) : Series.Truncated _ J n) := by
      show κT (((φ (b.generators x) : P) : (Series.Truncated (ZMod (p ^ h)) J n)ˣ) :
        Series.Truncated _ J n) = _
      rw [hφ]
    rw [map_sub, map_one, liftNCRingHom_single, map_one, one_mul, hχ]
    by_cases hx : x ∈ J
    · rw [show v x = gen ⟨x, hx⟩ by simp [v, hx]]
      show κT (1 + Series.truncate n (Series.letter ⟨x, hx⟩)) - 1 =
        Series.truncate n (Series.map _ (Series.restrict J (Series.letter x)))
      rw [map_add, map_one, add_sub_cancel_left, Series.truncatedMap_truncate, Series.map_letter,
        Series.restrict_letter_of_mem hx, Series.map_letter]
    · rw [show v x = 1 by simp [v, hx]]
      show κT 1 - 1 = Series.truncate n (Series.map _ (Series.restrict J (Series.letter x)))
      rw [map_one, sub_self, Series.restrict_letter_of_not_mem hx, ← Series.mapRingHom_apply,
        map_zero, map_zero]
  have hmain : ∀ f : Series R X, ψ (quotientSeriesEval I hp hG b U f) = π f := by
    intro f
    set y := (quotientFamily I hp hG b U).withSupport J
    have hy : quotientSeriesEval I hp hG b U f = y.eval f :=
      ((quotientFamily I hp hG b U).eval_withSupport J f).symm
    set N := max (y.bound h) n
    have h1 : ψ (y.eval f) = ψ (y.partialSum N f) := by
      rw [← sub_eq_zero, ← map_sub]
      exact hψI _ (y.eval_sub_partialSum_mem (le_max_left _ _) f)
    let F : Series R X := ∑ m ∈ Finset.range N, ∑ w ∈ Series.words y.support m,
      Series.C (f.coeff w) * (w.map Series.letter).prod
    have hcomp : ∀ x, ψ (y.elem x) = π (Series.letter x) := hgen
    have h2 : ψ (y.partialSum N f) = π F := by
      simp only [Series.NilpotentFamily.partialSum, Series.NilpotentFamily.term, F, map_sum]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun w _ => ?_
      rw [hψsmul, map_mul, hρC, map_list_prod, map_list_prod, List.map_map, List.map_map]
      congr 2
      exact List.map_congr_left fun x _ => hcomp x
    have hF : ∀ w : List X, w.length < n → (∀ x ∈ w, x ∈ J) → F.coeff w = f.coeff w := by
      intro w hw hJ
      have hS : (∀ x ∈ w, x ∈ y.support) ↔ True :=
        iff_true_intro fun x hx => Finset.mem_union_right _ (hJ x hx)
      have hN : w.length < N := lt_of_lt_of_le hw (le_max_right _ _)
      simp only [F, Series.coeff_finsetSum, Series.coeff_C_mul, Series.coeff_prod_letter,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Series.mem_words, hS, and_true,
        Finset.mem_range, hN, ↓reduceIte]
    have h3 : π f = π F := by
      show Series.truncate n _ = Series.truncate n _
      refine Series.truncate_eq_iff.mpr fun u hu => ?_
      show Ideal.Quotient.mk _ (f.coeff (u.map Subtype.val)) =
        Ideal.Quotient.mk _ (F.coeff (u.map Subtype.val))
      rw [hF _ (by rw [List.length_map]; exact hu) fun x hx => by
        obtain ⟨a, -, rfl⟩ := List.mem_map.mp hx
        exact a.2]
    rw [hy, h1, h2, h3]
  intro f hf w hw hJ
  have h0 : π f = π 0 := by rw [← hmain, hf, map_zero, map_zero]
  have h0'' : Series.truncate n (Series.map (Ideal.Quotient.mk (I ^ h)) (Series.restrict J f)) =
      Series.truncate n (Series.map (Ideal.Quotient.mk (I ^ h)) (Series.restrict J 0)) := h0
  have h0' := Series.truncate_eq_iff.mp h0'' (w.attachWith (· ∈ J) hJ)
    (by rw [List.length_attachWith]; exact hw)
  have hw' : (w.attachWith (· ∈ J) hJ).map Subtype.val = w := List.unattach_attachWith
  have h4 : (Series.map (Ideal.Quotient.mk (I ^ h)) (Series.restrict J f)).coeff
      (w.attachWith (· ∈ J) hJ) = Ideal.Quotient.mk (I ^ h) (f.coeff w) := by
    rw [Series.coeff_map]
    show Ideal.Quotient.mk _ (f.coeff ((w.attachWith (· ∈ J) hJ).map Subtype.val)) = _
    rw [hw']
  have h5 : (Series.map (Ideal.Quotient.mk (I ^ h)) (Series.restrict J (0 : Series R X))).coeff
      (w.attachWith (· ∈ J) hJ) = 0 := by
    rw [Series.coeff_map]
    show Ideal.Quotient.mk _
      ((0 : Series R X).coeff ((w.attachWith (· ∈ J) hJ).map Subtype.val)) = 0
    rw [Series.coeff_zero, map_zero]
  rw [h4, h5] at h0'
  exact Ideal.Quotient.eq_zero_iff_mem.mp h0'

end Magnus

end B0183
