module

public import B0205.Crossed.CyclicSection
public import B0194.Rank.LaurentMonomial
public import B0194.Rank.RegularEmbedding

@[expose] public noncomputable section

namespace B0205

open B0194 Matrix
open scoped Classical

variable {E : Type*} {G : Type*} {R : Type*} {U : Type*} [DivisionRing E] [Group G] [Ring R]
  [Ring U]

namespace CrossedProduct

inductive LaurentEvaluation (C : CrossedProduct E G R) (φ : R →+* U) {H : Subgroup G}
    (χ : H →* Multiplicative ℤ) : U → (ℤ → U) → Prop
  | monomial (g : H) (a : E) :
      LaurentEvaluation C φ χ (φ (C.ι a * C.u g))
        (fun i => if i = (χ g).toAdd then φ (C.ι a * C.u g) else 0)
  | add {x y : U} {X Y : ℤ → U} :
      LaurentEvaluation C φ χ x X → LaurentEvaluation C φ χ y Y →
      LaurentEvaluation C φ χ (x + y) (X + Y)
  | mul {x y : U} {X Y : ℤ → U} (a b : ℕ) :
      LaurentEvaluation C φ χ x X → LaurentEvaluation C φ χ y Y →
      (∀ i : ℤ, i < -(a : ℤ) → X i = 0) → (∀ i : ℤ, i < -(b : ℤ) → Y i = 0) →
      LaurentEvaluation C φ χ (x * y) (laurentProduct X Y a b)
  | inv {x y : U} {X Y : ℤ → U} (a b : ℕ) :
      LaurentEvaluation C φ χ x X → x * y = 1 → y * x = 1 →
      (∀ i : ℤ, i < -(a : ℤ) → X i = 0) → (∀ i : ℤ, i < -(b : ℤ) → Y i = 0) →
      (∀ d : ℤ, laurentProduct X Y a b d = if d = 0 then 1 else 0) →
      LaurentEvaluation C φ χ y Y

variable {C : CrossedProduct E G R} {φ : R →+* U} {H : Subgroup G} {χ : H →* Multiplicative ℤ}
  {x y : U} {X Y : ℤ → U}

namespace LaurentEvaluation

theorem approximation (p : SylvesterRank U) (hx : C.LaurentEvaluation φ χ x X)
    (f : ∀ n : ℕ, C.subDivisionClosure φ H →+* Mat U (n + 1) (n + 1))
    (hf : ∀ n (g : H) (a : E) (y : C.subDivisionClosure φ H), y.val = φ (C.ι a * C.u g) →
      ∀ i j, f n y i j = if cyclicExponent n (χ g) * cyclicIndex n j = cyclicIndex n i
        then y.val else 0) :
    ∃ y : C.subDivisionClosure φ H, y.val = x ∧
      HasToeplitzApproximation p (fun n => f n y) X := by
  induction hx with
  | monomial g a =>
    let y : C.subDivisionClosure φ H :=
      ⟨φ (C.ι a * C.u g), le_divisionClosure _
        ⟨⟨C.ι a * C.u g, C.isSupportedIn_homogeneous g.2 a⟩, rfl⟩⟩
    exact ⟨y, rfl, ((χ g).toAdd.natAbs : ℝ), fun n =>
      rank_cyclicSection p (χ g).toAdd y.val n (f n y) (hf n g a y rfl)⟩
  | add _ _ ih ih' =>
    obtain ⟨z, rfl, hz⟩ := ih
    obtain ⟨w, rfl, hw⟩ := ih'
    refine ⟨z + w, rfl, ?_⟩
    simp only [map_add]
    exact hz.add hw
  | mul a b _ _ hX hY ih ih' =>
    obtain ⟨z, rfl, hz⟩ := ih
    obtain ⟨w, rfl, hw⟩ := ih'
    refine ⟨z * w, rfl, ?_⟩
    simp only [map_mul]
    exact hz.mul hw a b hX hY
  | @inv x y X Y a b _ hxy hyx hX hY hZ ih =>
    obtain ⟨z, rfl, hz⟩ := ih
    let w : C.subDivisionClosure φ H :=
      ⟨y, inv_mem_divisionClosure _ z.property hxy hyx⟩
    have hw : w * z = 1 := Subtype.ext hyx
    exact ⟨w, rfl, hz.inv (fun n => by rw [← map_mul, hw, map_one]) a b hX hY hZ⟩

theorem rank (p : SylvesterRank U)
    (hz : ∀ n (A : Mat U n n), p.rank A = 0 → A = 0)
    (hu : ∀ n (A : Mat U n n), p.rank A = n → IsUnit A)
    {r : SylvesterRank R}
    (hr : ∀ m n (A : Mat R m n), r.rank A = p.rank (A.map φ))
    (h : C.CyclicInvariant r χ) (hx : C.LaurentEvaluation φ χ x X) :
    (X = 0 → x = 0) ∧ ∀ d : ℤ, (∀ i, i < d → X i = 0) →
      p.scalarRank (X d) ≤ p.scalarRank x ∧ (IsUnit (X d) → IsUnit x) := by
  choose f hf he using fun n => h.exists_cyclic_sections φ p hz hu hr n
  obtain ⟨y, rfl, hy⟩ := hx.approximation p f hf
  have hm := fun n => he n y
  constructor
  · intro hX
    subst X
    have hh := hz 1 (Matrix.of fun _ _ => y.val) (hy.zero hm)
    exact congrArg (fun A => A 0 0) hh
  intro d hd
  have hl := hy.lower hm d hd
  refine ⟨hl, fun hunit => ?_⟩
  rw [SylvesterRank.scalarRank_eq_one hunit] at hl
  have ht := p.rank_le_width (Matrix.of fun (_ _ : Fin 1) => y.val)
  apply isUnit_of_scalar_matrix
  apply hu
  rw [Nat.cast_one] at ht ⊢
  exact le_antisymm ht hl

theorem boundedBelow (h : C.LaurentEvaluation φ χ x X) :
    ∃ a : ℕ, ∀ i : ℤ, i < -(a : ℤ) → X i = 0 := by
  induction h with
  | monomial g a =>
    exact ⟨(χ g).toAdd.natAbs, fun _ hi => ite_eq_right (by omega)⟩
  | add _ _ h h' =>
    obtain ⟨a, ha⟩ := h
    obtain ⟨b, hb⟩ := h'
    refine ⟨a + b, fun i hi => ?_⟩
    rw [Pi.add_apply, ha i (by omega), hb i (by omega), zero_add]
  | mul a b _ _ _ _ _ _ =>
    refine ⟨a + b, fun i hi => ?_⟩
    have he : Finset.Icc (-(b : ℤ)) (i + a) = ∅ := Finset.Icc_eq_empty (by omega)
    simp only [laurentProduct, he, Finset.sum_empty]
  | inv _ b _ _ _ _ hY _ _ => exact ⟨b, hY⟩

theorem exists_leading (h : C.LaurentEvaluation φ χ x X) (hn : X ≠ 0) :
    ∃ d : ℤ, X d ≠ 0 ∧ ∀ i, i < d → X i = 0 := by
  obtain ⟨a, ha⟩ := h.boundedBelow
  have he : ∃ n : ℕ, X ((n : ℤ) - a) ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
    change X i ≠ 0 at hi
    have hl : -(a : ℤ) ≤ i := le_of_not_gt fun hlt => hi (ha i hlt)
    exact ⟨(i + a).toNat, by rwa [show ((i + a).toNat : ℤ) - a = i by omega]⟩
  refine ⟨(Nat.find he : ℤ) - a, Nat.find_spec he, fun i hi => ?_⟩
  by_cases hl : i < -(a : ℤ)
  · exact ha i hl
  by_contra hn'
  have hu : Nat.find he ≤ (i + a).toNat :=
    Nat.find_min' he (by rwa [show ((i + a).toNat : ℤ) - a = i by omega])
  omega

theorem inverse_of_leading_unit (h : C.LaurentEvaluation φ χ x X) (d : ℤ)
    (hd : ∀ i, i < d → X i = 0) (u : Uˣ) (hu : X d = u) (hxy : x * y = 1) (hyx : y * x = 1) :
    ∃ Y : ℤ → U, C.LaurentEvaluation φ χ y Y ∧ (∀ i, i < -d → Y i = 0) ∧
      Y (-d) = ↑u⁻¹ ∧ ∀ S : Subring U, (∀ i, X i ∈ S) → (↑u⁻¹ : U) ∈ S → ∀ i, Y i ∈ S := by
  obtain ⟨Y, hl, he, hm, _, hs⟩ := exists_laurentInverse X d hd u hu
  exact ⟨Y, h.inv d.natAbs d.natAbs hxy hyx (fun i hi => hd i (by omega))
    (fun i hi => hl i (by omega)) hm, hl, he, hs⟩

section Rank

variable (p : SylvesterRank U)
  (hz : ∀ n (A : Mat U n n), p.rank A = 0 → A = 0)
  (hu : ∀ n (A : Mat U n n), p.rank A = n → IsUnit A)
  {r : SylvesterRank R}
  (hr : ∀ m n (A : Mat R m n), r.rank A = p.rank (A.map φ))
  (hc : C.CyclicInvariant r χ)

include hz hu hr hc in
theorem exists_nonunit_coefficient (h : C.LaurentEvaluation φ χ x X)
    (hx : x ≠ 0) (hn : ¬ IsUnit x) :
    ∃ d : ℤ, X d ≠ 0 ∧ ¬ IsUnit (X d) ∧ (∀ i, i < d → X i = 0) ∧
      p.scalarRank (X d) ≤ p.scalarRank x := by
  obtain ⟨h0, hh⟩ := h.rank p hz hu hr hc
  obtain ⟨d, hd, hl⟩ := h.exists_leading (mt h0 hx)
  exact ⟨d, hd, mt (hh d hl).2 hn, hl, (hh d hl).1⟩

include hz hu hr hc in
theorem exists_inverse (h : C.LaurentEvaluation φ χ x X) (hx : x ≠ 0)
    (hs : ∀ i, X i ≠ 0 → IsUnit (X i)) :
    ∃ (y : U) (Y : ℤ → U), x * y = 1 ∧ y * x = 1 ∧ C.LaurentEvaluation φ χ y Y ∧
      ∀ S : Subring U, (∀ i, X i ∈ S) → ∀ i, Y i ∈ divisionClosure S := by
  obtain ⟨h0, hh⟩ := h.rank p hz hu hr hc
  obtain ⟨d, hd, hl⟩ := h.exists_leading (mt h0 hx)
  obtain ⟨y, hxy, hyx⟩ := isUnit_iff_exists.mp ((hh d hl).2 (hs d hd))
  obtain ⟨u, hdu⟩ := hs d hd
  obtain ⟨Y, hY, _, _, hS⟩ := h.inverse_of_leading_unit d hl u hdu.symm hxy hyx
  refine ⟨y, Y, hxy, hyx, hY, fun S hX => hS _ (fun i => le_divisionClosure S (hX i)) ?_⟩
  have hm : (u : U) ∈ divisionClosure S := hdu.symm ▸ le_divisionClosure S (hX d)
  exact inv_mem_divisionClosure S hm u.val_inv u.inv_val

end Rank

theorem neg (hx : C.LaurentEvaluation φ χ x X) : C.LaurentEvaluation φ χ (-x) (-X) := by
  obtain ⟨b, hb⟩ := hx.boundedBelow
  have hn : C.LaurentEvaluation φ χ (-1) (fun i => if i = 0 then -1 else 0) := by
    simpa [C.u_one] using (LaurentEvaluation.monomial (C := C) (φ := φ) (χ := χ) (1 : H) (-1 : E))
  have hh : C.LaurentEvaluation φ χ (-1 * x)
      (laurentProduct (fun i => if i = 0 then -1 else 0) X 0 b) :=
    hn.mul 0 b hx (fun i hi => ite_eq_right (by omega)) hb
  rwa [neg_one_mul, laurentProduct_neg_one X b hb] at hh

theorem sub (hx : C.LaurentEvaluation φ χ x X) (hy : C.LaurentEvaluation φ χ y Y) :
    C.LaurentEvaluation φ χ (x - y) (X - Y) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact hx.add hy.neg

section Rank

variable (p : SylvesterRank U)
  (hz : ∀ n (A : Mat U n n), p.rank A = 0 → A = 0)
  (hu : ∀ n (A : Mat U n n), p.rank A = n → IsUnit A)
  {r : SylvesterRank R}
  (hr : ∀ m n (A : Mat R m n), r.rank A = p.rank (A.map φ))
  (hc : C.CyclicInvariant r χ)

include hz hu hr hc in
theorem zero_iff (hx : C.LaurentEvaluation φ χ x X) : x = 0 ↔ X = 0 := by
  obtain ⟨h0, hh⟩ := hx.rank p hz hu hr hc
  refine ⟨fun he => ?_, h0⟩
  by_contra hn
  obtain ⟨d, hd, hl⟩ := hx.exists_leading hn
  have h := (hh d hl).1
  rw [he, SylvesterRank.scalarRank_zero] at h
  have ht := hz 1 (Matrix.of fun _ _ => X d) (le_antisymm h (p.rank_nonneg _))
  exact hd (congrArg (fun A => A 0 0) ht)

include hz hu hr hc in
theorem eq_iff (hx : C.LaurentEvaluation φ χ x X) (hy : C.LaurentEvaluation φ χ y Y) :
    x = y ↔ X = Y := by
  simpa only [sub_eq_zero] using (hx.sub hy).zero_iff p hz hu hr hc

end Rank

theorem mul_constant (hx : C.LaurentEvaluation φ χ x (laurentMonomial 0 x))
    (hy : C.LaurentEvaluation φ χ y Y) :
    C.LaurentEvaluation φ χ (x * y) (fun i => x * Y i) := by
  obtain ⟨b, hb⟩ := hy.boundedBelow
  rw [← laurentProduct_constant x Y b hb]
  exact hx.mul 0 b hy (fun i hi => ite_eq_right (by omega)) hb

theorem inv_constant (hx : C.LaurentEvaluation φ χ x (laurentMonomial 0 x))
    (hxy : x * y = 1) (hyx : y * x = 1) :
    C.LaurentEvaluation φ χ y (laurentMonomial 0 y) := by
  have hb : ∀ i : ℤ, i < -((0 : ℕ) : ℤ) → laurentMonomial 0 y i = 0 :=
    fun i hi => ite_eq_right (by omega)
  refine hx.inv 0 0 hxy hyx (fun i hi => ite_eq_right (by omega)) hb fun d => ?_
  rw [laurentProduct_constant x _ 0 hb]
  simp [laurentMonomial, mul_ite, hxy]

end LaurentEvaluation

end CrossedProduct

end B0205
