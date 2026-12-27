module

public import B0166.Product.Power
public import Mathlib.Algebra.Algebra.Unitization
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Algebra.CharP.Lemmas

@[expose] public section

noncomputable section

namespace B0166

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

def ProductRing (μ : BilinearProduct R A) (_ : IsCommAssocProduct μ) : Type _ := A

namespace ProductRing

instance instAddCommGroup (μ : BilinearProduct R A) (h : IsCommAssocProduct μ) :
    AddCommGroup (ProductRing μ h) :=
  inferInstanceAs (AddCommGroup A)

instance instModule (μ : BilinearProduct R A) (h : IsCommAssocProduct μ) :
    Module R (ProductRing μ h) :=
  inferInstanceAs (Module R A)

instance instNonUnitalCommRing (μ : BilinearProduct R A) (h : IsCommAssocProduct μ) :
    NonUnitalCommRing (ProductRing μ h) :=
  { instAddCommGroup μ h with
    mul := fun x y => (μ x y : A)
    left_distrib := fun a b c => (μ a).map_add b c
    right_distrib := fun a b c => LinearMap.map_add₂ μ a b c
    zero_mul := fun a => LinearMap.map_zero₂ μ a
    mul_zero := fun a => (μ a).map_zero
    mul_assoc := h.1
    mul_comm := h.2 }

instance instIsScalarTower (μ : BilinearProduct R A) (h : IsCommAssocProduct μ) :
    IsScalarTower R (ProductRing μ h) (ProductRing μ h) :=
  ⟨fun r x y => LinearMap.map_smul₂ μ r x y⟩

instance instSMulCommClass (μ : BilinearProduct R A) (h : IsCommAssocProduct μ) :
    SMulCommClass R (ProductRing μ h) (ProductRing μ h) :=
  ⟨fun r x y => ((μ x).map_smul r y).symm⟩

end ProductRing

variable (μ : BilinearProduct R A) (h : IsCommAssocProduct μ)
include h

def toUnitization (x : A) : Unitization R (ProductRing μ h) :=
  Unitization.inr (R := R) (A := ProductRing μ h) x

theorem toUnitization_mul (x y : A) :
    toUnitization μ h (μ x y) = toUnitization μ h x * toUnitization μ h y :=
  Unitization.inr_mul (R := R) (A := ProductRing μ h) x y

theorem toUnitization_add (x y : A) :
    toUnitization μ h (x + y) = toUnitization μ h x + toUnitization μ h y :=
  Unitization.inr_add (R := R) (A := ProductRing μ h) x y

theorem toUnitization_smul (c : R) (x : A) :
    toUnitization μ h (c • x) = c • toUnitization μ h x :=
  Unitization.inr_smul (R := R) (A := ProductRing μ h) c x

theorem toUnitization_zero : toUnitization μ h 0 = 0 :=
  Unitization.inr_zero (R := R) (A := ProductRing μ h)

theorem toUnitization_injective : Function.Injective (toUnitization μ h) :=
  Unitization.inr_injective (R := R) (A := ProductRing μ h)

theorem toUnitization_snd (x : A) : (toUnitization μ h x).snd = x := rfl

theorem toUnitization_fst (x : A) : (toUnitization μ h x).fst = 0 := rfl

theorem toUnitization_pow {n : ℕ} (hn : 1 ≤ n) (x : A) :
    toUnitization μ h x ^ n = toUnitization μ h (power μ n x) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn'
    · simp [power_one]
    · rw [pow_succ', ih hn', power_succ μ hn', toUnitization_mul]

theorem eq_of_toUnitization (x y : A) (hxy : toUnitization μ h x = toUnitization μ h y) :
    x = y :=
  toUnitization_injective μ h hxy

theorem power_add {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (x : A) :
    power μ (a + b) x = μ (power μ a x) (power μ b x) := by
  apply toUnitization_injective μ h
  rw [toUnitization_mul, ← toUnitization_pow μ h ha, ← toUnitization_pow μ h hb,
    ← toUnitization_pow μ h (by omega), pow_add]

theorem power_mul {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (x : A) :
    power μ (a * b) x = power μ b (power μ a x) := by
  have hab : 1 ≤ a * b := Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (by omega) (by omega))
  apply toUnitization_injective μ h
  rw [← toUnitization_pow μ h hb, ← toUnitization_pow μ h ha, ← toUnitization_pow μ h hab,
    pow_mul]

theorem power_product {n : ℕ} (hn : 1 ≤ n) (x y : A) :
    power μ n (μ x y) = μ (power μ n x) (power μ n y) := by
  apply toUnitization_injective μ h
  rw [toUnitization_mul, ← toUnitization_pow μ h hn, ← toUnitization_pow μ h hn,
    ← toUnitization_pow μ h hn, toUnitization_mul, mul_pow]

instance charP_unitization (p : ℕ) [CharP R p] : CharP (Unitization R (ProductRing μ h)) p :=
  charP_of_injective_algebraMap (Unitization.inl_injective (R := R) (A := ProductRing μ h)) p

theorem power_add_char (p : ℕ) [hp : Fact p.Prime] [CharP R p] (a : ℕ) (x y : A) :
    power μ (p ^ a) (x + y) = power μ (p ^ a) x + power μ (p ^ a) y := by
  have h1 : 1 ≤ p ^ a := Nat.one_le_pow _ _ hp.out.pos
  apply toUnitization_injective μ h
  rw [toUnitization_add, ← toUnitization_pow μ h h1, ← toUnitization_pow μ h h1,
    ← toUnitization_pow μ h h1, toUnitization_add, add_pow_char_pow]

end B0166
