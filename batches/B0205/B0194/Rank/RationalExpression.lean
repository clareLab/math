module

public import B0194.Rank.MultisetRank
public import B0194.Rank.DivisionClosure

@[expose] public noncomputable section

namespace B0194

open MonoidAlgebra

variable {G E U : Type*} [Group G] [DivisionRing E] [Ring U]
  (φ : MonoidAlgebra E G →+* U)

def homogeneousUnit : G × Eˣ →* U where
  toFun t := φ (single t.1 t.2.val)
  map_one' := by simp [← MonoidAlgebra.one_def]
  map_mul' x y := by simp [← map_mul, single_mul_single]

inductive RationalExpression : Bool → G → Set G → Weight → U → Prop
  | monomial (t : G × Eˣ) :
      RationalExpression false t.1 ∅ 0 (homogeneousUnit φ t)
  | inverse {S T : Set G} {c w : Weight} {g : G} {x y z : U} :
      RationalExpression true 1 S c x → x * y = 1 → y * x = 1 →
      RationalExpression false g T w z →
      RationalExpression false g (S ∪ T) ({Weight.degree c} + w) (y * z)
  | term {S : Set G} {w : Weight} {g : G} {x : U} :
      RationalExpression false g S w x →
      RationalExpression true g (insert g S) {Weight.degree w} x
  | add {S T : Set G} {c d : Weight} {g h : G} {x y : U} :
      RationalExpression true g S c x → RationalExpression true h T d y →
      RationalExpression true g (S ∪ T) (c + d) (x + y)

def Word (w : Weight) (x : U) : Prop :=
  ∃ g S, RationalExpression φ false g S w x

def RationalSum (c : Weight) (x : U) : Prop :=
  ∃ g S, RationalExpression φ true g S c x

variable {φ} {k : Bool} {g : G} {S : Set G} {a b c d : Weight} {x y : U}

namespace RationalExpression

theorem finite (h : RationalExpression φ k g S a x) : S.Finite := by
  induction h with
  | monomial => exact Set.finite_empty
  | inverse _ _ _ _ ih ij => exact ih.union ij
  | term _ ih => exact ih.insert _
  | add _ _ ih ij => exact ih.union ij

theorem head_mem (h : RationalExpression φ k g S a x) : k = true → g ∈ S := by
  induction h with
  | monomial | inverse => simp
  | term => exact fun _ => Set.mem_insert _ _
  | add _ _ ih _ => exact fun _ => Or.inl (ih rfl)

theorem nonempty (h : RationalExpression φ k g S a x) : k = true → a ≠ 0 := by
  induction h with
  | monomial | inverse => simp
  | term => simp
  | add _ _ ih _ =>
    intro _ he
    have hc := congrArg Multiset.card he
    rw [Multiset.card_add, Multiset.card_zero] at hc
    exact ih rfl (Multiset.card_eq_zero.mp (by omega))

theorem translate (h : RationalExpression φ k g S a x) (l r : G × Eˣ) :
    ∃ T, RationalExpression φ k (l.1 * g * r.1) T a
      (homogeneousUnit φ l * x * homogeneousUnit φ r) := by
  induction h generalizing l r with
  | monomial t =>
    rw [← map_mul, ← map_mul]
    exact ⟨_, .monomial (l * t * r)⟩
  | @inverse S T c w g x y z _ hxy hyx _ ih ij =>
    obtain ⟨S', hs⟩ := ih l l⁻¹
    simp only [mul_one, show (l⁻¹).1 = l.1⁻¹ from rfl, mul_inv_cancel] at hs
    obtain ⟨T', ht⟩ := ij l r
    let f := homogeneousUnit φ
    have hl : f l⁻¹ * f l = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    have hr : f l * f l⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    have hm (p q : U) :
        f l * p * f l⁻¹ * (f l * q * f l⁻¹) = f l * (p * q) * f l⁻¹ := by
      simp only [mul_assoc]
      rw [← mul_assoc (f l⁻¹) (f l), hl, one_mul]
    have he : f l * (y * z) * f r = f l * y * f l⁻¹ * (f l * z * f r) := by
      simp only [mul_assoc]
      rw [← mul_assoc (f l⁻¹) (f l), hl, one_mul]
    change ∃ V, RationalExpression φ false (l.1 * g * r.1) V _ (f l * (y * z) * f r)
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

theorem normalize (h : RationalExpression φ k g S a x) :
    ∃ T, RationalExpression φ k 1 T a (x * homogeneousUnit φ (g⁻¹, 1)) := by
  simpa using h.translate 1 (g⁻¹, 1)

end RationalExpression

theorem Word.term (h : Word φ a x) : RationalSum φ {Weight.degree a} x := by
  obtain ⟨_, _, h⟩ := h
  exact ⟨_, _, h.term⟩

theorem Word.one (φ : MonoidAlgebra E G →+* U) : Word φ 0 1 := by
  rw [← (homogeneousUnit φ).map_one]
  exact ⟨_, _, .monomial _⟩

theorem Word.mul (hx : Word φ a x) (hy : Word φ b y) : Word φ (a + b) (x * y) := by
  obtain ⟨g, S, h⟩ := hx
  suffices ∀ {k g S a x}, RationalExpression φ k g S a x → k = false →
      Word φ (a + b) (x * y) from this h rfl
  intro k g S a x he
  induction he with
  | monomial t =>
    obtain ⟨_, _, h⟩ := hy
    obtain ⟨_, hh⟩ := h.translate t 1
    rw [map_one, mul_one] at hh
    rw [zero_add]
    exact fun _ => ⟨_, _, hh⟩
  | inverse hp hq hr _ _ ih =>
    obtain ⟨_, _, hh⟩ := ih rfl
    rw [add_assoc, mul_assoc]
    exact fun _ => ⟨_, _, .inverse hp hq hr hh⟩
  | term | add => simp

theorem RationalSum.add (hx : RationalSum φ a x) (hy : RationalSum φ b y) :
    RationalSum φ (a + b) (x + y) := by
  obtain ⟨_, _, h⟩ := hx
  obtain ⟨_, _, h'⟩ := hy
  exact ⟨_, _, h.add h'⟩

theorem RationalSum.inverse (hx : RationalSum φ a x) (hxy : x * y = 1) (hyx : y * x = 1) :
    Word φ {Weight.degree a} y := by
  obtain ⟨g, _, h⟩ := hx
  obtain ⟨S, hs⟩ := h.normalize
  let f := homogeneousUnit φ
  have hl : f (g⁻¹, 1) * f (g, 1) = 1 := by
    rw [← map_mul, show (g⁻¹, (1 : Eˣ)) * (g, 1) = 1 by ext <;> simp, map_one]
  have hr : f (g, 1) * f (g⁻¹, 1) = 1 := by
    rw [← map_mul, show (g, (1 : Eˣ)) * (g⁻¹, 1) = 1 by ext <;> simp, map_one]
  have hu : x * f (g⁻¹, 1) * (f (g, 1) * y) = 1 := by
    rw [mul_assoc, ← mul_assoc (f (g⁻¹, 1)), hl, one_mul, hxy]
  have hv : f (g, 1) * y * (x * f (g⁻¹, 1)) = 1 := by
    rw [mul_assoc, ← mul_assoc y, hyx, one_mul, hr]
  obtain ⟨_, _, ho⟩ := Word.one φ
  have hw : Word φ {Weight.degree a} (f (g, 1) * y) := by
    have ht := hs.inverse hu hv ho
    rw [add_zero, mul_one] at ht
    exact ⟨_, _, ht⟩
  have hh := Word.mul (a := 0) (x := f (g⁻¹, 1)) ⟨_, _, .monomial _⟩ hw
  rwa [zero_add, ← mul_assoc, hl, one_mul] at hh

end B0194
