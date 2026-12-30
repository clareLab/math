module

public import B0193.Statements.Main
import Mathlib.NumberTheory.Padics.RingHoms

public section

open scoped commutatorElement

namespace B0193

variable {G V M : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup V] [AddCommGroup M]
  (ρ : G →* Multiplicative V) (k : ρ.ker →* Multiplicative M)
  (hk : ∀ x : ρ.ker, k x = 1 ↔ x.val ∈ (⁅(⊤ : Subgroup G), ρ.ker⁆).topologicalClosure)

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem commutator_mem_kernel (x y : G) : ⁅x, y⁆ ∈ ρ.ker := by
  rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm, mul_comm]

@[expose] def commutatorValue (x y : G) : M :=
  (k ⟨⁅x, y⁆, commutator_mem_kernel ρ x y⟩).toAdd

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem commutatorValue_swap (x y : G) :
    commutatorValue ρ k y x = -commutatorValue ρ k x y := by
  let z : ρ.ker := ⟨⁅x, y⁆, commutator_mem_kernel ρ x y⟩
  have he : (⟨⁅y, x⁆, commutator_mem_kernel ρ y x⟩ : ρ.ker) = z⁻¹ :=
    Subtype.ext (commutatorElement_inv x y).symm
  unfold commutatorValue
  rw [he, map_inv]
  rfl

include hk

theorem commutatorValue_ker (x y : G) (hy : y ∈ ρ.ker) :
    commutatorValue ρ k x y = 0 := by
  unfold commutatorValue
  rw [(hk _).mpr (Subgroup.le_topologicalClosure _
    (Subgroup.commutator_mem_commutator (Subgroup.mem_top x) hy))]
  rfl

theorem commutatorValue_mul (x y z : G) :
    commutatorValue ρ k (x * y) z = commutatorValue ρ k x z + commutatorValue ρ k y z := by
  let a : ρ.ker := ⟨⁅x, ⁅y, z⁆⁆, commutator_mem_kernel ρ _ _⟩
  let b : ρ.ker := ⟨⁅y, z⁆, commutator_mem_kernel ρ _ _⟩
  let c : ρ.ker := ⟨⁅x, z⁆, commutator_mem_kernel ρ _ _⟩
  have ha : k a = 1 := (hk a).mpr (Subgroup.le_topologicalClosure _
    (Subgroup.commutator_mem_commutator (Subgroup.mem_top x) b.property))
  have he : (⟨⁅x * y, z⁆, commutator_mem_kernel ρ _ _⟩ : ρ.ker) = a * b * c := by
    apply Subtype.ext
    change ⁅x * y, z⁆ = ⁅x, ⁅y, z⁆⁆ * ⁅y, z⁆ * ⁅x, z⁆
    rw [commutatorElement_mul_left_eq_conj_mul, ← conj_eq_commutatorElement_mul]
    rfl
  unfold commutatorValue
  rw [he, map_mul k, map_mul k, ha, one_mul, mul_comm]
  rfl

theorem commutatorValue_congr_left {x y : G} (h : ρ x = ρ y) (z : G) :
    commutatorValue ρ k x z = commutatorValue ρ k y z := by
  have h0 := commutatorValue_ker ρ k hk z (x⁻¹ * y) (by
    simp [MonoidHom.mem_ker, h])
  calc
    _ = commutatorValue ρ k x z + commutatorValue ρ k (x⁻¹ * y) z := by
      rw [commutatorValue_swap ρ k z (x⁻¹ * y), h0, neg_zero, add_zero]
    _ = _ := by rw [← commutatorValue_mul ρ k hk, mul_inv_cancel_left]

variable [CompactSpace G] [TopologicalSpace V] [T2Space V] [TopologicalSpace M]

theorem commutator_descent (hρ : Continuous ρ) (hs : Function.Surjective ρ)
    (hc : Continuous k) :
    ∃ B : V → V → M,
      (∀ x y : G, B (ρ x).toAdd (ρ y).toAdd = commutatorValue ρ k x y) ∧
      (∀ u v, B v u = -B u v) ∧ (∀ v, B v v = 0) ∧
      (∀ u v w, B (u + v) w = B u w + B v w) ∧
      ∀ w, Continuous (fun v => B v w) := by
  choose s hs' using hs
  let t (v : V) := s (.ofAdd v)
  have ht (v : V) : ρ (t v) = .ofAdd v := hs' _
  let B (v w : V) := commutatorValue ρ k (t v) (t w)
  have hleft (x : G) (w : V) : B (ρ x).toAdd w = commutatorValue ρ k x (t w) :=
    commutatorValue_congr_left ρ k hk (ht _) _
  refine ⟨B, ?_, fun u v => commutatorValue_swap ρ k _ _, ?_, ?_, ?_⟩
  · intro x y
    rw [hleft, commutatorValue_swap ρ k (t _),
      commutatorValue_congr_left ρ k hk (show ρ (t (ρ y).toAdd) = ρ y from ht _) x,
      commutatorValue_swap ρ k x y, neg_neg]
  · intro v
    have h : (⟨⁅t v, t v⁆, commutator_mem_kernel ρ _ _⟩ : ρ.ker) = 1 :=
      Subtype.ext (commutatorElement_self _)
    unfold B commutatorValue
    rw [h, map_one]
    rfl
  · intro u v w
    have he : ρ (t (u + v)) = ρ (t u * t v) := by rw [map_mul, ht, ht, ht]; rfl
    unfold B
    rw [commutatorValue_congr_left ρ k hk he, commutatorValue_mul ρ k hk]
  · intro w
    have hp : Continuous (fun x => (ρ x).toAdd) := continuous_toAdd.comp hρ
    have hs₁ : Function.Surjective (fun x => (ρ x).toAdd) :=
      fun v => ⟨t v, congrArg Multiplicative.toAdd (ht v)⟩
    have hq := hp.isClosedMap.isQuotientMap hp hs₁
    apply hq.continuous_iff.mpr
    simp only [Function.comp_def, hleft]
    apply continuous_toAdd.comp
    apply hc.comp
    apply Continuous.subtype_mk
    simp only [commutatorElement_def]
    fun_prop

end B0193
