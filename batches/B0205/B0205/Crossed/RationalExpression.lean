module

public import B0205.Crossed.HomogeneousUnits
public import B0194.Rank.MultisetRank
public import B0194.Rank.DivisionClosure

@[expose] public noncomputable section

namespace B0205

open B0194 (Weight divisionClosure)

variable {E : Type*} {G : Type*} {R : Type*} {U : Type*} [DivisionRing E] [Group G] [Ring R]
  [Ring U]

namespace CrossedProduct

variable (C : CrossedProduct E G R) (φ : R →+* U)

def homogeneousValue : C.homogeneousUnits →* U :=
  (Units.coeHom U).comp ((Units.map φ.toMonoidHom).comp C.homogeneousUnits.subtype)

theorem homogeneousValue_apply (t : C.homogeneousUnits) :
    C.homogeneousValue φ t = φ ((t : Rˣ) : R) :=
  rfl

def unitOfDegree (g : G) : C.homogeneousUnits :=
  C.homogeneousUnitOf one_ne_zero g

theorem degree_unitOfDegree (g : G) : C.degree (C.unitOfDegree g) = g :=
  C.degree_homogeneousUnitOf one_ne_zero g

inductive RationalExpression : Bool → G → Set G → Weight → U → Prop
  | monomial (t : C.homogeneousUnits) :
      RationalExpression false (C.degree t) ∅ 0 (C.homogeneousValue φ t)
  | inverse {S T : Set G} {c w : Weight} {g : G} {x y z : U} :
      RationalExpression true 1 S c x → x * y = 1 → y * x = 1 →
      RationalExpression false g T w z →
      RationalExpression false g (S ∪ T) ({B0194.Weight.degree c} + w) (y * z)
  | term {S : Set G} {w : Weight} {g : G} {x : U} :
      RationalExpression false g S w x →
      RationalExpression true g (insert g S) {B0194.Weight.degree w} x
  | add {S T : Set G} {c d : Weight} {g h : G} {x y : U} :
      RationalExpression true g S c x → RationalExpression true h T d y →
      RationalExpression true g (S ∪ T) (c + d) (x + y)

def Word (w : Weight) (x : U) : Prop :=
  ∃ g S, C.RationalExpression φ false g S w x

def RationalSum (c : Weight) (x : U) : Prop :=
  ∃ g S, C.RationalExpression φ true g S c x

variable {C φ} {k : Bool} {g : G} {S : Set G} {a b c d : Weight} {x y : U}

namespace RationalExpression

theorem finite (h : C.RationalExpression φ k g S a x) : S.Finite := by
  induction h with
  | monomial => exact Set.finite_empty
  | inverse _ _ _ _ ih ij => exact ih.union ij
  | term _ ih => exact ih.insert _
  | add _ _ ih ij => exact ih.union ij

theorem head_mem (h : C.RationalExpression φ k g S a x) : k = true → g ∈ S := by
  induction h with
  | monomial | inverse => simp
  | term => exact fun _ => Set.mem_insert _ _
  | add _ _ ih _ => exact fun _ => Or.inl (ih rfl)

theorem nonempty (h : C.RationalExpression φ k g S a x) : k = true → a ≠ 0 := by
  induction h with
  | monomial | inverse => simp
  | term => simp
  | add _ _ ih _ =>
    intro _ he
    have hc := congrArg Multiset.card he
    rw [Multiset.card_add, Multiset.card_zero] at hc
    exact ih rfl (Multiset.card_eq_zero.mp (by omega))

theorem translate (h : C.RationalExpression φ k g S a x) (l r : C.homogeneousUnits) :
    ∃ T, C.RationalExpression φ k (C.degree l * g * C.degree r) T a
      (C.homogeneousValue φ l * x * C.homogeneousValue φ r) := by
  induction h generalizing l r with
  | monomial t =>
    have hm := RationalExpression.monomial (C := C) (φ := φ) (l * t * r)
    rw [map_mul, map_mul, map_mul, map_mul] at hm
    exact ⟨_, hm⟩
  | @inverse S T c w g x y z _ hxy hyx _ ih ij =>
    obtain ⟨S', hs⟩ := ih l l⁻¹
    simp only [mul_one, map_inv, mul_inv_cancel] at hs
    obtain ⟨T', ht⟩ := ij l r
    let f := C.homogeneousValue φ
    have hl : f l⁻¹ * f l = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    have hr : f l * f l⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    have hm (p q : U) :
        f l * p * f l⁻¹ * (f l * q * f l⁻¹) = f l * (p * q) * f l⁻¹ := by
      simp only [mul_assoc]
      rw [← mul_assoc (f l⁻¹) (f l), hl, one_mul]
    have he : f l * (y * z) * f r = f l * y * f l⁻¹ * (f l * z * f r) := by
      simp only [mul_assoc]
      rw [← mul_assoc (f l⁻¹) (f l), hl, one_mul]
    change ∃ V, C.RationalExpression φ false (C.degree l * g * C.degree r) V _
      (f l * (y * z) * f r)
    rw [he]
    exact ⟨_, .inverse hs ((hm x y).trans (by rw [hxy, mul_one, hr]))
      ((hm y x).trans (by rw [hyx, mul_one, hr])) ht⟩
  | term _ ih =>
    obtain ⟨T, ht⟩ := ih l r
    exact ⟨_, ht.term⟩
  | add _ _ ih ij =>
    obtain ⟨T, ht⟩ := ih l r
    obtain ⟨S, hs⟩ := ij l r
    rw [mul_add, add_mul]
    exact ⟨_, ht.add hs⟩

theorem normalize (h : C.RationalExpression φ k g S a x) :
    ∃ T, C.RationalExpression φ k 1 T a
      (x * C.homogeneousValue φ (C.unitOfDegree g)⁻¹) := by
  have h1 := h.translate 1 (C.unitOfDegree g)⁻¹
  simpa only [map_one, one_mul, map_inv, degree_unitOfDegree, mul_inv_cancel] using h1

end RationalExpression

theorem Word.term (h : C.Word φ a x) : C.RationalSum φ {B0194.Weight.degree a} x := by
  obtain ⟨_, _, h⟩ := h
  exact ⟨_, _, h.term⟩

theorem Word.one (C : CrossedProduct E G R) (φ : R →+* U) : C.Word φ 0 1 := by
  rw [← (C.homogeneousValue φ).map_one]
  exact ⟨_, _, .monomial _⟩

theorem Word.mul (hx : C.Word φ a x) (hy : C.Word φ b y) : C.Word φ (a + b) (x * y) := by
  obtain ⟨g, S, h⟩ := hx
  suffices ∀ {k g S a x}, C.RationalExpression φ k g S a x → k = false →
      C.Word φ (a + b) (x * y) from this h rfl
  intro k g S a x he
  induction he with
  | monomial t =>
    obtain ⟨_, _, h⟩ := hy
    obtain ⟨_, hh⟩ := h.translate t 1
    simp only [map_one, mul_one] at hh
    rw [zero_add]
    exact fun _ => ⟨_, _, hh⟩
  | inverse hp hq hr _ _ ih =>
    obtain ⟨_, _, hh⟩ := ih rfl
    rw [add_assoc, mul_assoc]
    exact fun _ => ⟨_, _, .inverse hp hq hr hh⟩
  | term | add => simp

theorem RationalSum.add (hx : C.RationalSum φ a x) (hy : C.RationalSum φ b y) :
    C.RationalSum φ (a + b) (x + y) := by
  obtain ⟨_, _, h⟩ := hx
  obtain ⟨_, _, h'⟩ := hy
  exact ⟨_, _, h.add h'⟩

theorem RationalSum.inverse (hx : C.RationalSum φ a x) (hxy : x * y = 1) (hyx : y * x = 1) :
    C.Word φ {B0194.Weight.degree a} y := by
  obtain ⟨g, _, h⟩ := hx
  obtain ⟨S, hs⟩ := h.normalize
  let f := C.homogeneousValue φ
  let w := C.unitOfDegree g
  have hl : f w⁻¹ * f w = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  have hr : f w * f w⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have hu : x * f w⁻¹ * (f w * y) = 1 := by
    rw [mul_assoc, ← mul_assoc (f w⁻¹), hl, one_mul, hxy]
  have hv : f w * y * (x * f w⁻¹) = 1 := by
    rw [mul_assoc, ← mul_assoc y, hyx, one_mul, hr]
  obtain ⟨_, _, ho⟩ := Word.one C φ
  have hw : C.Word φ {B0194.Weight.degree a} (f w * y) := by
    have ht := hs.inverse hu hv ho
    rw [add_zero, mul_one] at ht
    exact ⟨_, _, ht⟩
  have hh := Word.mul (a := 0) (x := f w⁻¹) ⟨_, _, .monomial _⟩ hw
  rwa [zero_add, ← mul_assoc, hl, one_mul] at hh

end CrossedProduct

end B0205
