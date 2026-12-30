module

public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

@[expose] public section

namespace B0192

variable {K α β ι : Type*} [DivisionRing K]

def fiberInclusion (i : α) : ι ↪ α × ι :=
  ⟨fun j => (i, j), fun _ _ h => congrArg Prod.snd h⟩

theorem fiber_mem_of_ne_zero {f : ι →₀ K} {x : α} {y : α × ι}
    (h : f.embDomain (fiberInclusion x) y ≠ 0) : x = y.1 := by
  by_contra hn
  apply h
  apply Finsupp.embDomain_of_notMem_range
  rintro ⟨j, hj⟩
  exact hn (congrArg Prod.fst hj)

theorem linearIndependent_coset_rows (p : α → β) (hp : Function.Injective p)
    (A : α → ι → ι →₀ K) (ha : ∀ x, LinearIndependent K (A x)) :
    LinearIndependent K (fun x : α × ι =>
      (A x.1 x.2).embDomain (fiberInclusion (p x.1))) := by
  classical
  rw [linearIndependent_iff']
  intro S w hw x hx
  let T := S.filter fun y => y.1 = x.1
  have ht : x ∈ T := Finset.mem_filter.mpr ⟨hx, rfl⟩
  have hi : Function.Injective (fun y : T => y.val.2) := by
    intro y z h
    exact Subtype.ext (Prod.ext (((Finset.mem_filter.mp y.2).2).trans
      (Finset.mem_filter.mp z.2).2.symm) h)
  have he := (ha x.1).comp _ hi
  refine Fintype.linearIndependent_iff.mp he (fun y => w y) ?_ ⟨x, ht⟩
  ext j
  have hz := DFunLike.congr_fun hw (p x.1, j)
  simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, Finsupp.zero_apply] at hz ⊢
  let f (y : α × ι) :=
    w y • (A y.1 y.2).embDomain (fiberInclusion (p y.1)) (p x.1, j)
  have hsum : ∑ y ∈ T, f y = ∑ y ∈ S, f y := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun y hy h => ?_
    have h0 : (A y.1 y.2).embDomain (fiberInclusion (p y.1)) (p x.1, j) = 0 := by
      by_contra hn
      exact h (Finset.mem_filter.mpr ⟨hy, hp (fiber_mem_of_ne_zero hn)⟩)
    exact (congrArg (w y • ·) h0).trans (smul_zero _)
  refine Eq.trans ?_ (hsum.trans hz)
  rw [← Finset.sum_coe_sort T]
  refine Finset.sum_congr rfl fun y _ => ?_
  unfold f
  rw [(Finset.mem_filter.mp y.2).2]
  exact congrArg (w y.val • ·)
    (Finsupp.embDomain_apply_self (fiberInclusion (p x.1)) (A x.1 y.val.2) j).symm

end B0192
