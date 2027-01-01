module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset

@[expose] public section

noncomputable section

namespace B0198.Sums

open Filter Topology Finset
open scoped BigOperators ComplexConjugate

def rectangle {I J : Type*} [Fintype I] (s : Finset J) (f : I → J → ℂ)
    (u : I → ℂ) (v : J → ℂ) :=
  ∑ j ∈ s, v j * ∑ i, u i * f i j

structure Axis where
  carrier : Type
  [finite : Fintype carrier]
  [inhabited : Nonempty carrier]

attribute [instance] Axis.finite Axis.inhabited

def Points : List Axis → Type
  | [] => Unit
  | i :: l => i.carrier × Points l

instance pointsFinite : (l : List Axis) → Fintype (Points l)
  | [] => inferInstanceAs (Fintype Unit)
  | i :: l =>
    letI := pointsFinite l
    inferInstanceAs (Fintype (i.carrier × Points l))

instance pointsNonempty : (l : List Axis) → Nonempty (Points l)
  | [] => ⟨()⟩
  | i :: l =>
    letI := pointsNonempty l
    inferInstanceAs (Nonempty (i.carrier × Points l))

def join {i : Axis} {l : List Axis} (a : i.carrier) (x : Points l) : Points (i :: l) :=
  (a, x)

def difference : (l : List Axis) → (Points l → ℂ) → Points l → Points l → ℂ
  | [], f, x, _ => f x
  | _ :: l, f, (a, x), (b, y) =>
    difference l (fun z => f (join a z) * conj (f (join b z))) x y

def corners : (l : List Axis) → (Points l → Prop) → Points l → Points l → Prop
  | [], P, x, _ => P x
  | _ :: l, P, (a, x), (b, y) =>
    corners l (fun z => P (join a z)) x y ∧ corners l (fun z => P (join b z)) x y

def faces : (l : List Axis) → (Points l → Prop) → Points l → Points l → Prop
  | [], _, _, _ => True
  | _ :: l, P, (a, x), (b, y) =>
    faces l (fun z => P (join a z)) x y ∧ corners l (fun z => P (join b z)) x y

def apart : (l : List Axis) → Points l → Points l → Prop
  | [], _, _ => True
  | _ :: l, (a, x), (b, y) => a ≠ b ∧ apart l x y

def inverseSize (A : Type) [Fintype A] : ℝ := (Fintype.card A : ℝ)⁻¹

def inverseSizeSum (l : List Axis) : ℝ := (l.map fun i => inverseSize i.carrier).sum

variable {A B : Type}

def factors : (l : List Axis) → (Points l → A → B → ℂ) → Prop
  | [], w => ∃ (u : A → ℂ) (v : B → ℂ), (∀ a, ‖u a‖ ≤ 1) ∧ (∀ b, ‖v b‖ ≤ 1) ∧
      ∀ a b, w () a b = u a * v b
  | i :: l, w => ∃ (g : Points l → A → B → ℂ) (h : i.carrier → Points l → A → B → ℂ),
      (∀ x a b, ‖g x a b‖ ≤ 1) ∧ (∀ t, factors l (h t)) ∧
      ∀ t x a b, w (join t x) a b = g x a b * h t x a b

def boundary (l : List Axis) (P : Points l → A → B → Prop) (x y : Points l)
    (a b : A) (c d : B) : Prop :=
  faces l (fun z => P z a c) x y ∧
  corners l (fun z => P z b c ∧ P z a d ∧ P z b d) x y

def box (F : A → B → ℂ) (a b : A) (c d : B) : ℂ :=
  F a c * conj (F b c) * conj (F a d * conj (F b d))

def derivative (l : List Axis) (F : Points l → A → B → ℂ) (x y : Points l)
    (a : A) (b : B) : ℂ := difference l (fun z => F z a b) x y

variable [Fintype A] [Fintype B]

def mean (l : List Axis) (F : Points l → A → B → ℂ) := 𝔼 x, 𝔼 a, 𝔼 b, F x a b

def majorant (F : A → B → ℂ) (K : ℝ) : Prop :=
  ∀ (u : A → ℂ) (v : B → ℂ), (∀ a, ‖u a‖ ≤ 1) → (∀ b, ‖v b‖ ≤ 1) →
    ‖𝔼 a, 𝔼 b, u a * v b * F a b‖ ≤ K

def indicator (P : Prop) : ℝ := by classical exact if P then 1 else 0

def upperBound (f : ℕ → ℝ) (c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ X in atTop, f X ≤ c + ε

def moment {Ω : ℕ → Type} [∀ X, Fintype (Ω X)] (r : ∀ X, Ω X → ℕ) (h X : ℕ) :=
  𝔼 x, (r X x : ℝ) ^ h

def mass {Ω : ℕ → Type} [∀ X, Fintype (Ω X)] (P : ∀ X, Ω X → Prop) (X : ℕ) :=
  𝔼 x, indicator (P X x)

def vanishes {Ω : ℕ → Type} [∀ X, Fintype (Ω X)] (r : ∀ X, Ω X → ℕ) : Prop :=
  ∀ h : ℕ, 0 < h → Tendsto (moment r h) atTop (𝓝 0)

namespace Statements

def Rectangle : Prop :=
  ∀ (I T : Type) [Fintype I] [Fintype T] (s : Finset T) (f : I → T → ℂ)
    (W : T → ℝ) (U V L J : ℝ), (Fintype.card I : ℝ) ≤ U → (s.card : ℝ) ≤ V →
    0 ≤ L → 0 ≤ J → (∀ t, 0 ≤ W t) → (∀ t ∈ s, 1 ≤ W t) →
    (∀ i, ∑ t, W t * ‖f i t‖ ^ 2 ≤ L) →
    (∀ i j, i ≠ j → ‖∑ t, (W t : ℂ) * (f i t * conj (f j t))‖ ≤ J) →
    ∀ (u : I → ℂ) (v : T → ℂ), (∀ i, ‖u i‖ ≤ 1) → (∀ t ∈ s, ‖v t‖ ≤ 1) →
      ‖rectangle s f u v‖ ^ 2 ≤ V * (U * L + U ^ 2 * J)

def RepeatedRows : Prop :=
  ∀ (I T : Type) [Fintype I] (s : Finset T) (C : ℕ) [NeZero C] (t : I → Fin C)
    (f : Fin C → T → ℂ), (∀ i j, j ∈ s → ‖f i j‖ = 1) →
    ∃ (u : I → ℂ) (v : T → ℂ), (∀ i, ‖u i‖ ≤ 1) ∧ (∀ j, ‖v j‖ ≤ 1) ∧
      (Fintype.card I : ℝ) * s.card / C ≤ ‖rectangle s (fun i => f (t i)) u v‖

def Differencing : Prop :=
  ∀ (l : List Axis) (A B : Type) [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (F w : Points l → A → B → ℂ) (K : Points l → Points l → ℝ), factors l w →
    (∀ x y, majorant (derivative l F x y) (K x y)) →
      ‖mean l (fun x a b => w x a b * F x a b)‖ ^ (2 ^ l.length) ≤ 𝔼 x, 𝔼 y, K x y

def ColouredCubes : Prop :=
  ∀ (l : List Axis) (A B C E : Type) [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    [Fintype C] [Fintype E] [Nonempty C] [Nonempty E]
    (D : Points l → A → B → ℂ) (P : Points l → A → B → Prop)
    (c : Points l → Points l → A → C) (d : Points l → Points l → B → E)
    (H : Points l → Points l → A → B → ℂ)
    (u : Points l → Points l → A → B → A → ℂ)
    (v : Points l → Points l → A → B → B → ℂ)
    (K : Points l → Points l → Points l → ℝ),
    (∀ x a b, ‖D x a b‖ ≤ 1) → (∀ x a b, ¬ P x a b → D x a b = 0) →
    (∀ y x a b, ‖H y x a b‖ ≤ 1) →
    (∀ y x r s a, ‖u y x r s a‖ ≤ 1) → (∀ y x r s b, ‖v y x r s b‖ ≤ 1) →
    (∀ x y a r b s, apart l x y → a ≠ r → b ≠ s →
      c x y a = c x y r → d x y b = d x y s → boundary l P x y a r b s → P x a b) →
    (∀ x y a r b s, apart l x y → a ≠ r → b ≠ s →
      c x y a = c x y r → d x y b = d x y s → boundary l P x y a r b s → P x a b →
      box (derivative l D x y) a r b s = u y x r s a * v y x r s b * H y x a b) →
    (∀ y x z, 0 ≤ K y x z) →
    (∀ y x z, apart l x y → apart l z y → apart l x z →
      majorant (derivative l (H y) x z) (K y x z)) →
    ∃ T : ℝ, 0 ≤ T ∧
      ‖mean l D‖ ^ (2 ^ (l.length + 2)) ≤ (Fintype.card (C × E) : ℝ) ^ 3 *
        (T + inverseSizeSum l + inverseSize A + inverseSize B) ∧
      T ^ (2 ^ l.length) ≤ (𝔼 y, 𝔼 x, 𝔼 z, K y x z) + 3 * inverseSizeSum l

def Truncation : Prop :=
  ∀ d n : ℕ, (n = 0 ∨ ∃ i ≤ d, n = 2 ^ i) →
    indicator (0 < n) = 1 - ∏ i : Fin (d + 1), (1 - (n : ℝ) / 2 ^ i.val) ∧
    ∀ (T : Type) [Fintype T] (p : T → Prop), Fintype.card T ≤ 2 ^ d →
      (n : ℝ) = ∑ t, indicator (p t) →
      let w := fun (i : Fin (d + 1)) (t : Option T) =>
        t.elim (1 : ℝ) fun _ => -(1 / 2 ^ i.val)
      indicator (0 < n) = 1 - ∑ f : Fin (d + 1) → Option T,
        ∏ i, w i (f i) * (f i).elim 1 (fun t => indicator (p t)) ∧
      1 + (∑ f : Fin (d + 1) → Option T, |∏ i, w i (f i)|) ≤
        1 + (1 + (2 : ℝ) ^ d) ^ (d + 1)

def SuccessiveTruncation : Prop :=
  ∀ (f : ℕ → ℝ) (M : ℕ → ℕ → ℕ → ℝ) (C : ℝ), (∀ X, 0 ≤ f X) →
    (∀ R ≥ 1, ∀ X, M R 8 X ≤ (R : ℝ) ^ 2) →
    (∀ R ≥ 1, ∀ j ≥ 8, upperBound (fun X => M R (j + 3) X - M R j X / 2) 0) →
    (∀ R ≥ 1, ∀ j ≥ 8, upperBound (fun X => f X - M R j X) (C / R)) →
    (∀ R : ℕ, 1 ≤ R → ∀ l : ℕ, upperBound f (C / R + (R : ℝ) ^ 2 / 2 ^ l)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ R : ℕ, 1 ≤ R ∧ C / R < ε / 2 ∧
      ∀ᶠ l : ℕ in atTop, C / R + (R : ℝ) ^ 2 / 2 ^ l < ε ∧
        ∃ N : ℕ, ∀ X ≥ N, f X < ε) ∧ Tendsto f atTop (𝓝 0)

def RestrictedMoments : Prop :=
  ∀ (Ω : ℕ → Type) [∀ X, Fintype (Ω X)] (P G : ∀ X, Ω X → Prop)
    (r : ∀ X, Ω X → ℕ) (b : ℕ → ℝ) (h : ℕ),
    Tendsto (mass P) atTop (𝓝 0) → Tendsto b atTop atTop →
    (∃ C : ℝ, ∀ᶠ X in atTop, mass (fun n x => ¬ G n x) X * b X ^ (2*h+1) ≤ C) →
    (∃ C : ℝ, ∀ᶠ X in atTop,
      (𝔼 x, (1 + (r X x : ℝ)) ^ (2*h)) ≤ C * (1 + b X) ^ (2*h)) →
    (∃ C : ℝ, ∀ᶠ X in atTop,
      (𝔼 x, (2 : ℝ) ^ r X x * indicator (G X x ∧ P X x)) ≤ C) →
    Tendsto (fun X => 𝔼 x, (1 + (r X x : ℝ)) ^ h * indicator (P X x)) atTop (𝓝 0)

def ParityMoments : Prop :=
  ∀ (Ω : ℕ → Type) [∀ X, Fintype (Ω X)] [∀ X, Nonempty (Ω X)]
    (r : ∀ X, Ω X → ℕ) (P : ∀ X, Ω X → Prop) (ρ : ℝ),
    vanishes (fun X x => r X x - 1) → Tendsto (mass P) atTop (𝓝 ρ) →
    Tendsto (mass (fun X x => ¬ (P X x ↔ Odd (r X x)))) atTop (𝓝 0) →
    Tendsto (mass (fun X x => (r X x : ℝ) = indicator (P X x))) atTop (𝓝 1) ∧
    Tendsto (mass (fun X x => r X x = 0)) atTop (𝓝 (1 - ρ)) ∧
    Tendsto (mass (fun X x => r X x = 1)) atTop (𝓝 ρ) ∧
    Tendsto (mass (fun X x => 2 ≤ r X x)) atTop (𝓝 0) ∧
    ∀ h : ℕ, 0 < h → Tendsto (moment r h) atTop (𝓝 ρ)

def Subfamily : Prop :=
  ∀ (Ω : ℕ → Type) [∀ X, Fintype (Ω X)] (s : ∀ X, Finset (Ω X))
    (f : ∀ X, Ω X → ℝ), (∀ X x, 0 ≤ f X x) →
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ X in atTop, c ≤ (s X).card / (Fintype.card (Ω X) : ℝ)) →
    Tendsto (fun X => 𝔼 x, f X x) atTop (𝓝 0) →
    Tendsto (fun X => 𝔼 x ∈ s X, f X x) atTop (𝓝 0)

def FiniteLists : Prop :=
  ∀ (Ω : ℕ → Type) [∀ X, Fintype (Ω X)] [∀ X, Nonempty (Ω X)] (I : Type) [Fintype I]
    (r : I → ∀ X, Ω X → ℕ), (∀ i, vanishes (r i)) →
    vanishes (fun X x => ∑ i, r i X x) ∧
    Tendsto (mass (fun X x => ∀ i, r i X x = 0)) atTop (𝓝 1)

end Statements
end B0198.Sums
end
