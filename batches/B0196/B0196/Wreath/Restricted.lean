module

public import B0196.Statements.Main
public import Mathlib.Algebra.Group.Pi.Lemmas
public import Mathlib.Data.Finset.NoncommProd

@[expose] public section

namespace B0196

open Statements

noncomputable section

namespace restrictedWreath

variable {A : Type*} [Group A]

theorem mem_iff (g : A ≀ᵣ Multiplicative ℤ) :
    g ∈ restrictedWreath A ↔ (Function.mulSupport g.left).Finite := Iff.rfl

@[ext]
theorem ext {g h : restrictedWreath A}
    (hl : (g : A ≀ᵣ Multiplicative ℤ).left = (h : A ≀ᵣ Multiplicative ℤ).left)
    (hr : (g : A ≀ᵣ Multiplicative ℤ).right = (h : A ≀ᵣ Multiplicative ℤ).right) : g = h :=
  Subtype.ext (RegularWreathProduct.ext hl hr)

@[simp]
theorem mul_left (g h : restrictedWreath A) :
    ((g * h : restrictedWreath A) : A ≀ᵣ Multiplicative ℤ).left =
      fun x => (g : A ≀ᵣ Multiplicative ℤ).left x *
        (h : A ≀ᵣ Multiplicative ℤ).left ((g : A ≀ᵣ Multiplicative ℤ).right⁻¹ * x) :=
  rfl

@[simp]
theorem mul_right (g h : restrictedWreath A) :
    ((g * h : restrictedWreath A) : A ≀ᵣ Multiplicative ℤ).right =
      (g : A ≀ᵣ Multiplicative ℤ).right * (h : A ≀ᵣ Multiplicative ℤ).right :=
  rfl

@[simp]
theorem one_left : ((1 : restrictedWreath A) : A ≀ᵣ Multiplicative ℤ).left = 1 := rfl

@[simp]
theorem one_right : ((1 : restrictedWreath A) : A ≀ᵣ Multiplicative ℤ).right = 1 := rfl

@[simp]
theorem inv_left (g : restrictedWreath A) :
    ((g⁻¹ : restrictedWreath A) : A ≀ᵣ Multiplicative ℤ).left =
      fun x => ((g : A ≀ᵣ Multiplicative ℤ).left ((g : A ≀ᵣ Multiplicative ℤ).right * x))⁻¹ :=
  rfl

@[simp]
theorem inv_right (g : restrictedWreath A) :
    ((g⁻¹ : restrictedWreath A) : A ≀ᵣ Multiplicative ℤ).right =
      (g : A ≀ᵣ Multiplicative ℤ).right⁻¹ :=
  rfl

def single (k : Multiplicative ℤ) : A →* restrictedWreath A where
  toFun a := ⟨⟨Pi.mulSingle k a, 1⟩,
    (Set.finite_singleton k).subset (Pi.mulSupport_mulSingle_subset)⟩
  map_one' := by
    ext x
    · simp
    · rfl
  map_mul' a b := by
    ext x
    · simp [Pi.mulSingle_mul]
    · simp

@[simp]
theorem single_left (k : Multiplicative ℤ) (a : A) :
    ((single k a : restrictedWreath A) : A ≀ᵣ Multiplicative ℤ).left = Pi.mulSingle k a := rfl

@[simp]
theorem single_right (k : Multiplicative ℤ) (a : A) :
    ((single k a : restrictedWreath A) : A ≀ᵣ Multiplicative ℤ).right = 1 := rfl

theorem single_injective (k : Multiplicative ℤ) : Function.Injective (single (A := A) k) := by
  intro a b h
  have hh := congrFun (congrArg (fun g : restrictedWreath A => (g : A ≀ᵣ _).left) h) k
  simpa using hh

def shiftHom : Multiplicative ℤ →* restrictedWreath A :=
  (RegularWreathProduct.inl (D := A)).codRestrict (restrictedWreath A)
    (fun q => by simp [mem_iff, RegularWreathProduct.left_inl])

@[simp]
theorem shiftHom_left (q : Multiplicative ℤ) :
    ((shiftHom q : restrictedWreath A) : A ≀ᵣ Multiplicative ℤ).left = 1 := rfl

@[simp]
theorem shiftHom_right (q : Multiplicative ℤ) :
    ((shiftHom q : restrictedWreath A) : A ≀ᵣ Multiplicative ℤ).right = q := rfl

def shift : restrictedWreath A := shiftHom (Multiplicative.ofAdd 1)

theorem shift_zpow (m : ℤ) :
    (shift : restrictedWreath A) ^ m = shiftHom (Multiplicative.ofAdd m) := by
  rw [shift, ← map_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_one]

theorem shiftHom_conj (q k : Multiplicative ℤ) (a : A) :
    shiftHom q * single k a * (shiftHom q)⁻¹ = single (q * k) a := by
  ext x
  · simp only [mul_left, inv_left, shiftHom_left, single_left, mul_right,
      shiftHom_right, single_right, Pi.one_apply, one_mul, mul_one, inv_one]
    by_cases hx : x = q * k
    · subst hx
      simp
    · have hx' : q⁻¹ * x ≠ k := fun h => hx (by rw [← h, mul_inv_cancel_left])
      rw [Pi.mulSingle_eq_of_ne hx', Pi.mulSingle_eq_of_ne hx]
  · simp

theorem commute_single {k l : Multiplicative ℤ} (h : k ≠ l) (a b : A) :
    Commute (single k a) (single l b) := by
  ext x
  · simp only [mul_left, single_left, single_right, inv_one, one_mul]
    by_cases hk : x = k
    · subst hk
      simp [Pi.mulSingle_eq_of_ne h]
    · by_cases hl : x = l
      · subst hl
        simp [Pi.mulSingle_eq_of_ne hk]
      · simp [Pi.mulSingle_eq_of_ne hk, Pi.mulSingle_eq_of_ne hl]
  · simp

theorem pairwise_commute_single (S : Finset (Multiplicative ℤ)) (f : Multiplicative ℤ → A) :
    (S : Set (Multiplicative ℤ)).Pairwise
      (fun k l => Commute (single k (f k)) (single l (f l))) :=
  fun _ _ _ _ h => commute_single h _ _

def baseProduct (S : Finset (Multiplicative ℤ)) (f : Multiplicative ℤ → A) :
    restrictedWreath A :=
  S.noncommProd (fun k => single k (f k)) (pairwise_commute_single S f)

theorem baseProduct_right (S : Finset (Multiplicative ℤ)) (f : Multiplicative ℤ → A) :
    ((baseProduct S f : restrictedWreath A) : A ≀ᵣ Multiplicative ℤ).right = 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [baseProduct]
  | insert k S hk ih =>
    have hp : baseProduct (insert k S) f = single k (f k) * baseProduct S f :=
      Finset.noncommProd_insert_of_notMem _ _ _ _ hk
    rw [hp, mul_right, ih]
    simp

theorem baseProduct_left [DecidableEq (Multiplicative ℤ)] (S : Finset (Multiplicative ℤ))
    (f : Multiplicative ℤ → A) :
    ((baseProduct S f : restrictedWreath A) : A ≀ᵣ Multiplicative ℤ).left =
      fun x => if x ∈ S then f x else 1 := by
  induction S using Finset.induction_on with
  | empty =>
    funext x
    simp [baseProduct]
  | insert k S hk ih =>
    have hp : baseProduct (insert k S) f = single k (f k) * baseProduct S f :=
      Finset.noncommProd_insert_of_notMem _ _ _ _ hk
    rw [hp]
    funext x
    simp only [mul_left, single_left, single_right, inv_one, one_mul, ih, Finset.mem_insert]
    by_cases hx : x = k
    · subst hx
      simp [hk]
    · simp [hx]

def support (g : restrictedWreath A) : Finset (Multiplicative ℤ) :=
  ((mem_iff _).mp g.2).toFinset

theorem mem_support (g : restrictedWreath A) (x : Multiplicative ℤ) :
    x ∈ support g ↔ (g : A ≀ᵣ Multiplicative ℤ).left x ≠ 1 := by
  rw [support, Set.Finite.mem_toFinset]
  exact Iff.rfl

theorem eq_baseProduct_mul (g : restrictedWreath A) (S : Finset (Multiplicative ℤ))
    (hS : support g ⊆ S) :
    g = baseProduct S (g : A ≀ᵣ Multiplicative ℤ).left *
      shiftHom (g : A ≀ᵣ Multiplicative ℤ).right := by
  classical
  ext x
  · simp only [mul_left, shiftHom_left, Pi.one_apply, mul_one, baseProduct_left]
    split_ifs with hx
    · rfl
    · by_contra hne
      exact hx (hS ((mem_support g x).mpr hne))
  · simp [baseProduct_right]

theorem closure_single_shift :
    Subgroup.closure (Set.range (single (A := A) 1) ∪ {shift}) = ⊤ := by
  refine eq_top_iff.mpr fun g _ => ?_
  set K := Subgroup.closure (Set.range (single (A := A) 1) ∪ {shift})
  have hs : shift ∈ K := Subgroup.subset_closure (Or.inr rfl)
  have hq (q : Multiplicative ℤ) : shiftHom q ∈ K := by
    have := K.zpow_mem hs (Multiplicative.toAdd q)
    rwa [shift_zpow] at this
  have hk (k : Multiplicative ℤ) (a : A) : single k a ∈ K := by
    have h1 : single 1 a ∈ K := Subgroup.subset_closure (Or.inl ⟨a, rfl⟩)
    have := K.mul_mem (K.mul_mem (hq k) h1) (K.inv_mem (hq k))
    rwa [shiftHom_conj, mul_one] at this
  rw [eq_baseProduct_mul g (support g) le_rfl]
  exact K.mul_mem (Subgroup.noncommProd_mem K _ fun k _ => hk k _) (hq _)

end restrictedWreath

end

end B0196
