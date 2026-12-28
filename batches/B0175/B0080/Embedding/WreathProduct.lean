module

public import B0080.Statements.Main
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.RegularWreathProduct

@[expose] public section

namespace B0080

noncomputable section

open Multiplicative

open scoped commutatorElement

variable (F : Type*) [Group F]

def constDiagonal : F →* F ≀ᵣ Multiplicative ℤ where
  toFun f := ⟨fun _ => f, 1⟩
  map_one' := rfl
  map_mul' f g := by ext <;> simp

def shift : F ≀ᵣ Multiplicative ℤ :=
  RegularWreathProduct.inl (ofAdd (1 : ℤ))

def powerSequence (s : F) : F ≀ᵣ Multiplicative ℤ :=
  ⟨fun t => s ^ toAdd t, 1⟩

variable {F}

theorem constDiagonal_left (f : F) (t : Multiplicative ℤ) : (constDiagonal F f).left t = f :=
  rfl

theorem constDiagonal_right (f : F) : (constDiagonal F f).right = 1 :=
  rfl

theorem constDiagonal_injective : Function.Injective (constDiagonal F) := fun _ _ h =>
  congrArg (fun w : F ≀ᵣ Multiplicative ℤ => w.left 1) h

theorem commutator_powerSequence_shift (s : F) :
    ⁅powerSequence F s, shift F⁆ = constDiagonal F s := by
  rw [commutatorElement_def]
  ext t
  · simp [powerSequence, shift, constDiagonal]
    group
  · simp [powerSequence, shift, constDiagonal]

open Classical in
def generatingSet (S : Finset F) : Finset (F ≀ᵣ Multiplicative ℤ) :=
  insert (shift F) (S.image (powerSequence F))

def wreathSubgroup (S : Finset F) : Subgroup (F ≀ᵣ Multiplicative ℤ) :=
  Subgroup.closure (generatingSet S : Set (F ≀ᵣ Multiplicative ℤ))

instance (S : Finset F) : Group.FG (wreathSubgroup S) := by
  unfold wreathSubgroup
  infer_instance

theorem shift_mem (S : Finset F) : shift F ∈ wreathSubgroup S :=
  Subgroup.subset_closure (by simp [generatingSet])

theorem powerSequence_mem {S : Finset F} {s : F} (hs : s ∈ S) :
    powerSequence F s ∈ wreathSubgroup S := by
  apply Subgroup.subset_closure
  simp only [generatingSet, Finset.coe_insert, Finset.coe_image]
  exact Set.mem_insert_of_mem _ ⟨s, hs, rfl⟩

theorem constDiagonal_mem {S : Finset F} (hS : Subgroup.closure (S : Set F) = ⊤) (f : F) :
    constDiagonal F f ∈ wreathSubgroup S := by
  have h : Subgroup.closure (S : Set F) ≤ (wreathSubgroup S).comap (constDiagonal F) := by
    rw [Subgroup.closure_le]
    intro s hs
    rw [SetLike.mem_coe, Subgroup.mem_comap, ← commutator_powerSequence_shift,
      commutatorElement_def]
    have hb := powerSequence_mem (F := F) hs
    have hx := shift_mem S
    exact mul_mem (mul_mem (mul_mem hb hx) (inv_mem hb)) (inv_mem hx)
  exact h (by rw [hS]; exact Subgroup.mem_top f)

def diagonalEmbedding {S : Finset F} (hS : Subgroup.closure (S : Set F) = ⊤) :
    F →* wreathSubgroup S :=
  (constDiagonal F).codRestrict (wreathSubgroup S) (constDiagonal_mem hS)

theorem diagonalEmbedding_val {S : Finset F} (hS : Subgroup.closure (S : Set F) = ⊤) (f : F) :
    (diagonalEmbedding hS f : F ≀ᵣ Multiplicative ℤ) = constDiagonal F f :=
  rfl

theorem diagonalEmbedding_injective {S : Finset F} (hS : Subgroup.closure (S : Set F) = ⊤) :
    Function.Injective (diagonalEmbedding hS) := fun _ _ h =>
  constDiagonal_injective (congrArg Subtype.val h)

theorem diagonalEmbedding_mem_commutator {S : Finset F} (hS : Subgroup.closure (S : Set F) = ⊤)
    (f : F) : diagonalEmbedding hS f ∈ commutator (wreathSubgroup S) := by
  have h : Subgroup.closure (S : Set F) ≤
      (commutator (wreathSubgroup S)).comap (diagonalEmbedding hS) := by
    rw [Subgroup.closure_le]
    intro s hs
    rw [SetLike.mem_coe, Subgroup.mem_comap]
    have he : diagonalEmbedding hS s =
        ⁅(⟨powerSequence F s, powerSequence_mem hs⟩ : wreathSubgroup S),
          ⟨shift F, shift_mem S⟩⁆ := by
      apply Subtype.ext
      rw [diagonalEmbedding_val, ← commutator_powerSequence_shift, commutatorElement_def,
        commutatorElement_def]
      rfl
    rw [he, commutator_def]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  exact h (by rw [hS]; exact Subgroup.mem_top f)

theorem dvd_sub_val {q : ℕ} [NeZero q] (a : ℤ) (b : ZMod q) (h : (a : ZMod q) = b) :
    (q : ℤ) ∣ a - (b.val : ℤ) := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.natCast_zmod_val, h, sub_self]

variable (F)

def periodicSubgroup (N : Subgroup F) [N.Normal] (q : ℕ) : Subgroup (F ≀ᵣ Multiplicative ℤ) where
  carrier := {w | ∀ t₁ t₂ : Multiplicative ℤ, (q : ℤ) ∣ toAdd t₁ - toAdd t₂ →
    ((w.left t₁ : F) : F ⧸ N) = ((w.left t₂ : F) : F ⧸ N)}
  mul_mem' := by
    intro w₁ w₂ h₁ h₂ t₁ t₂ ht
    simp only [RegularWreathProduct.mul_left, Pi.mul_apply, QuotientGroup.mk_mul]
    rw [h₁ t₁ t₂ ht, h₂ (w₁.right⁻¹ * t₁) (w₁.right⁻¹ * t₂)
      (by rw [toAdd_mul, toAdd_mul, add_sub_add_left_eq_sub]; exact ht)]
  one_mem' := by
    intro t₁ t₂ _
    rfl
  inv_mem' := by
    intro w h t₁ t₂ ht
    simp only [RegularWreathProduct.inv_left, Pi.inv_apply, QuotientGroup.mk_inv]
    rw [h (w.right * t₁) (w.right * t₂)
      (by rw [toAdd_mul, toAdd_mul, add_sub_add_left_eq_sub]; exact ht)]

def reduction (N : Subgroup F) [N.Normal] (q : ℕ) [NeZero q] :
    periodicSubgroup F N q →* (F ⧸ N) ≀ᵣ Multiplicative (ZMod q) where
  toFun w := ⟨fun τ => ((w.1.left (ofAdd ((toAdd τ).val : ℤ)) : F) : F ⧸ N),
    ofAdd ((toAdd w.1.right : ℤ) : ZMod q)⟩
  map_one' := by
    ext τ
    · simp
    · simp
  map_mul' w₁ w₂ := by
    ext τ
    · simp only [Subgroup.coe_mul, RegularWreathProduct.mul_left, Pi.mul_apply,
        QuotientGroup.mk_mul]
      congr 1
      apply w₂.2
      apply dvd_sub_val
      simp [toAdd_mul]
    · simp [toAdd_mul]

variable {F}

theorem reduction_eq_one_iff (N : Subgroup F) [N.Normal] (q : ℕ) [NeZero q]
    (w : periodicSubgroup F N q) :
    reduction F N q w = 1 ↔ (q : ℤ) ∣ toAdd w.1.right ∧ ∀ t, w.1.left t ∈ N := by
  constructor
  · intro h
    have hl := congrArg RegularWreathProduct.left h
    have hr := congrArg RegularWreathProduct.right h
    refine ⟨?_, fun t => ?_⟩
    · have hr' : ((toAdd w.1.right : ℤ) : ZMod q) = 0 := congrArg toAdd hr
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hr'
    · have h1 := congrFun hl (ofAdd ((toAdd t : ℤ) : ZMod q))
      have h2 : ((w.1.left t : F) : F ⧸ N) =
          ((w.1.left (ofAdd (((toAdd t : ℤ) : ZMod q).val : ℤ)) : F) : F ⧸ N) :=
        w.2 _ _ (dvd_sub_val _ _ rfl)
      rw [← QuotientGroup.eq_one_iff, h2]
      exact h1
  · rintro ⟨hr, hl⟩
    ext τ
    · show ((w.1.left _ : F) : F ⧸ N) = 1
      exact (QuotientGroup.eq_one_iff _).mpr (hl _)
    · show ofAdd ((toAdd w.1.right : ℤ) : ZMod q) = ofAdd 0
      rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hr]

end

end B0080
