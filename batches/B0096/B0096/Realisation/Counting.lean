module

public import B0096.Homology.Ordered
public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Tactic.Continuity
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Std.Tactic.BVDecide.Normalize.Prop

@[expose] public section

namespace B0096

noncomputable section

open Module Finsupp

section Counting

variable (k : Type) [Field k] {X Y X' Y' : Type} {m : ℕ} (t : X → Fin m → Y)

def coboundary : (Y → k) →ₗ[k] X → k where
  toFun c x := ∑ i, (-1) ^ i.val * c (t x i)
  map_add' _ _ := by ext; simp [mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := by ext; simp [Finset.mul_sum, mul_left_comm]

theorem coboundary_apply (c : Y → k) (x : X) :
    coboundary k t c x = ∑ i, (-1) ^ i.val * c (t x i) := rfl

def cocycles : Submodule k (Y → k) := LinearMap.ker (coboundary k t)

variable {k t} in
theorem mem_cocycles {c : Y → k} :
    c ∈ cocycles k t ↔ ∀ x, ∑ i, (-1) ^ i.val * c (t x i) = 0 := funext_iff

variable {k} in
theorem mem_cocycles_three {t : X → Fin 3 → Y} {c : Y → k} :
    c ∈ cocycles k t ↔ ∀ x, c (t x 0) + c (t x 2) = c (t x 1) := by
  refine mem_cocycles.trans (forall_congr' fun x => .trans (Eq.congr_left ?_) sub_eq_zero)
  simp [Fin.sum_univ_three]
  ring

variable [Fintype X]

def cyclesOf : Submodule k (X → k) where
  carrier := {f | ∀ c, ∑ x, f x * coboundary k t c x = 0}
  add_mem' {f g} hf hg c := by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hf c, hg c, add_zero]
  zero_mem' c := by simp
  smul_mem' a f hf c := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hf c, mul_zero]

variable {k t} in
theorem mem_cyclesOf {f : X → k} :
    f ∈ cyclesOf k t ↔ ∀ c, ∑ x, f x * coboundary k t c x = 0 := Iff.rfl

theorem finrank_cyclesOf [Finite Y] :
    (finrank k (cyclesOf k t) : ℤ) = finrank k (cocycles k t) + Nat.card X - Nat.card Y := by
  classical
  have := Fintype.ofFinite Y
  let D : Matrix X Y k := Matrix.of fun x y => ∑ i, if t x i = y then (-1) ^ i.val else 0
  have hδ (c : Y → k) : coboundary k t c = D.mulVec c := by
    funext x
    simp only [coboundary_apply, Matrix.mulVec, dotProduct, D, Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [ite_mul]
  have hcyc : cyclesOf k t = LinearMap.ker D.transpose.mulVecLin := by
    ext f
    rw [mem_cyclesOf, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_transpose]
    simp only [hδ]
    constructor
    · intro h
      funext y
      have := h (Pi.single y 1)
      change dotProduct f (D.mulVec (Pi.single y 1)) = 0 at this
      rw [Matrix.dotProduct_mulVec, dotProduct_single, mul_one] at this
      exact this
    · intro h c
      change dotProduct f (D.mulVec c) = 0
      rw [Matrix.dotProduct_mulVec, h, zero_dotProduct]
  have hcoc : cocycles k t = LinearMap.ker D.mulVecLin := by
    ext c
    rw [cocycles, LinearMap.mem_ker, LinearMap.mem_ker, Matrix.mulVecLin_apply, ← hδ]
  have h1 := (D.transpose.mulVecLin).finrank_range_add_finrank_ker
  have h2 := (D.mulVecLin).finrank_range_add_finrank_ker
  have hrank := Matrix.rank_transpose D
  rw [Matrix.rank, Matrix.rank] at hrank
  rw [finrank_pi] at h1 h2
  rw [hcyc, hcoc, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  omega

theorem finrank_cyclesOf_congr [Fintype X'] {t' : X' → Fin m → Y'} (e : X' ≃ X) {j : Y → Y'}
    (hj : j.Injective) (h : ∀ x i, t' x i = j (t (e x) i)) :
    finrank k (cyclesOf k t) = finrank k (cyclesOf k t') := by
  suffices same : cyclesOf k t =
      (cyclesOf k t').comap (LinearEquiv.funCongrLeft k k e).toLinearMap by
    rw [same, (LinearEquiv.ofSubmodule' _ _).finrank_eq]
  ext f
  rw [Submodule.mem_comap, mem_cyclesOf, mem_cyclesOf, (hj.surjective_comp_right (γ := k)).forall]
  simp [h, ← e.sum_comp, coboundary_apply]

end Counting

section Faces

variable (k : Type) [Field k] {V : Type} {S : ∀ n : ℕ, Set (Fin (n + 1) → V)}
  (hS : IsFaceClosed S) [∀ n, Fintype (S n)] (n : ℕ)

abbrev simplexFaces (σ : S (n + 1)) (i : Fin (n + 2)) : S n := simplexFace hS i σ

theorem finrank_ker_orderedBoundary :
    finrank k (LinearMap.ker (orderedBoundary (k := k) hS n)) =
      finrank k (cyclesOf k (simplexFaces hS n)) := by
  classical
  suffices same : LinearMap.ker (orderedBoundary (k := k) hS n) =
      (cyclesOf k (simplexFaces hS n)).comap (Finsupp.linearEquivFunOnFinite k k _).toLinearMap by
    rw [same, (LinearEquiv.ofSubmodule' _ _).finrank_eq]
  ext f
  have adjoint (c) : ∑ σ, f σ * coboundary k (simplexFaces hS n) c σ =
      Finsupp.linearCombination k c (orderedBoundary hS n f) := by
    rw [orderedBoundary, Finsupp.apply_linearCombination, Finsupp.linearCombination_apply,
      Finsupp.sum_fintype] <;> simp [coboundary_apply, Finset.mul_sum, mul_comm]
  simp only [Submodule.mem_comap, mem_cyclesOf, LinearEquiv.coe_coe,
    Finsupp.linearEquivFunOnFinite_apply, adjoint]
  refine ⟨fun h c => by rw [LinearMap.mem_ker.1 h, map_zero], fun h => Finsupp.ext fun τ => ?_⟩
  simpa using h (Pi.single τ 1)

theorem betti_eq_cyclesOf :
    (betti (C := fun n => S n →₀ k) (orderedBoundary hS) (n + 1) : ℤ) =
      finrank k (cyclesOf k (simplexFaces hS n)) +
        finrank k (cyclesOf k (simplexFaces hS (n + 1))) - Nat.card (S (n + 1 + 1)) := by
  have quotient := betti_add_finrank_range (isComplex_orderedBoundary (k := k) hS) (n + 1)
  have chains := (orderedBoundary (k := k) hS (n + 1)).finrank_range_add_finrank_ker
  rw [cycles_succ, finrank_ker_orderedBoundary] at quotient
  rw [finrank_ker_orderedBoundary, finrank_finsupp_self, ← Nat.card_eq_fintype_card] at chains
  omega

end Faces

section Complexes

variable {V : Type} (K : AbstractSimplicialComplex V)

def Spans (t : Set V) : Prop := ∃ s ∈ K.faces, t ⊆ s

variable {K} in
theorem Spans.mono {t t' : Set V} (h : Spans K t) (le : t' ⊆ t) : Spans K t' :=
  let ⟨s, hs, sub⟩ := h
  ⟨s, hs, le.trans sub⟩

def heightSet (height : V → ℕ) (n : ℕ) : Set (Fin (n + 1) → V) :=
  {σ | StrictMono (height ∘ σ) ∧ Spans K (Set.range σ)}

theorem isFaceClosed_heightSet (height : V → ℕ) : IsFaceClosed (heightSet K height) :=
  fun _ _ hσ i => ⟨hσ.1.comp i.strictMono_succAbove,
    hσ.2.mono (Set.range_comp_subset_range _ _)⟩

instance [Finite V] (height : V → ℕ) (n : ℕ) : Fintype (heightSet K height n) :=
  Fintype.ofFinite _

structure Cocycle (G : Type) [Group G] where
  label : V → V → G
  mul_label : ∀ {u v w}, Spans K {u, v, w} → label u v * label v w = label u w

namespace Cocycle

variable {K} {Γ Q : Type} [Group Γ] [Group Q] (ℓ : Cocycle K Γ)

@[simp] theorem label_self (v : V) : ℓ.label v v = 1 :=
  mul_eq_left.1 (ℓ.mul_label (u := v) ⟨{v}, K.singleton_mem v, by simp⟩)

theorem inv_label {u v : V} (h : Spans K {u, v}) : (ℓ.label u v)⁻¹ = ℓ.label v u :=
  inv_eq_of_mul_eq_one_right
    ((ℓ.mul_label (h.mono (by simp [Set.insert_subset_iff]))).trans (ℓ.label_self u))

def map (φ : Γ →* Q) : Cocycle K Q where
  label u v := φ (ℓ.label u v)
  mul_label h := by rw [← map_mul, ℓ.mul_label h]

@[simp] theorem map_label (φ : Γ →* Q) (u v : V) : (ℓ.map φ).label u v = φ (ℓ.label u v) := rfl

def cover : AbstractSimplicialComplex (Γ × V) where
  faces := {s | s.Nonempty ∧ Spans K (Prod.snd '' (s : Set (Γ × V))) ∧
    ∀ x ∈ s, ∀ y ∈ s, x.1 * ℓ.label x.2 y.2 = y.1}
  isRelLowerSet_faces := fun _ ⟨nonempty, spans, sheets⟩ => ⟨nonempty, fun _ le nonempty =>
    ⟨nonempty, spans.mono (Set.image_mono (Finset.coe_subset.2 le)),
      fun x hx y hy => sheets x (le hx) y (le hy)⟩⟩
  singleton_mem x := by
    have vertex : Spans K {x.2} := ⟨{x.2}, K.singleton_mem _, by simp⟩
    simp [vertex, -Prod.forall]

variable {height : V → ℕ} {n : ℕ}

theorem mul_label_simplex (σ : heightSet K height n) (i j l : Fin (n + 1)) :
    ℓ.label (σ.1 i) (σ.1 j) * ℓ.label (σ.1 j) (σ.1 l) = ℓ.label (σ.1 i) (σ.1 l) :=
  ℓ.mul_label (σ.2.2.mono (by simp [Set.insert_subset_iff]))

def lift (g : Γ) (σ : heightSet K height n) : heightSet ℓ.cover (height ∘ Prod.snd) n :=
  ⟨fun i => (g * ℓ.label (σ.1 0) (σ.1 i), σ.1 i), σ.2.1, (Set.finite_range _).toFinset,
    ⟨by simp [Set.range_nonempty], σ.2.2.mono (by simp [Set.range_subset_iff]),
      by simp [mul_assoc, mul_label_simplex]⟩,
    (Set.Finite.coe_toFinset _).ge⟩

def liftEquiv : Γ × heightSet K height n ≃ heightSet ℓ.cover (height ∘ Prod.snd) n where
  toFun x := ℓ.lift x.1 x.2
  invFun σ := ((σ.1 0).1, ⟨Prod.snd ∘ σ.1, σ.2.1,
    let ⟨_, hs, le⟩ := σ.2.2
    hs.2.1.mono (Set.range_comp _ _ ▸ Set.image_mono le)⟩)
  left_inv := fun (g, σ) => Prod.ext (by simp [lift]) rfl
  right_inv σ :=
    let ⟨_, hs, le⟩ := σ.2.2
    Subtype.ext (funext fun i => Prod.ext (hs.2.2 _ (le ⟨0, rfl⟩) _ (le ⟨i, rfl⟩)) rfl)

@[simp] theorem lift_apply (g : Γ) (σ : heightSet K height n) (i : Fin (n + 1)) :
    (ℓ.lift g σ).1 i = (g * ℓ.label (σ.1 0) (σ.1 i), σ.1 i) := rfl

theorem exists_lift (τ : heightSet ℓ.cover (height ∘ Prod.snd) n) : ∃ g σ, ℓ.lift g σ = τ :=
  Prod.exists.1 (ℓ.liftEquiv.surjective τ)

theorem card_cover :
    Nat.card (heightSet ℓ.cover (height ∘ Prod.snd) n) =
      Nat.card Γ * Nat.card (heightSet K height n) :=
  (Nat.card_congr ℓ.liftEquiv.symm).trans (Nat.card_prod _ _)

end Cocycle

end Complexes

end

end B0096

