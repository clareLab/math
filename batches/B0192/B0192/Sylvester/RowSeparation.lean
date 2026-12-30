module

public import B0192.Sylvester.ScalarFactorization
public import B0192.Sylvester.Variation

@[expose] public section

namespace B0192

open Matrix

variable {E D : Type*} [DivisionRing E] [DivisionRing D]
  {ι κ σ : Type*} [Fintype κ] [Fintype σ] {f : E →+* D} {Z : Matrix κ σ D}

theorem IndependentRowsOver.exists_endomorphisms (hi : IndependentRowsOver f Z) (k : κ) :
    ∃ w : σ → Module.End ℤ D,
      (∀ j a, w j * leftMultiplication D (f a) = leftMultiplication D (f a) * w j) ∧
      (∑ j, w j (Z k j)) = 1 ∧ ∀ i, i ≠ k → (∑ j, w j (Z i j)) = 0 := by
  classical
  let _ : Module E D := Module.compHom D f
  let v : κ → σ → D := fun i j => Z i j
  have hv : LinearIndependent E v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    apply hi c
    intro j
    have h := congrFun hc j
    rw [Finset.sum_apply] at h
    exact h
  let V := Submodule.span E (v '' {i | i ≠ k})
  have hk : v k ∉ V := hv.notMem_span_image (show k ∉ {i | i ≠ k} by simp)
  obtain ⟨l, hl, he⟩ := LinearMap.exists_extend_of_notMem (0 : V →ₗ[E] D) hk 1
  let w (j : σ) := (l.comp (LinearMap.single E (fun _ : σ => D) j)).toAddMonoidHom.toIntLinearMap
  have hw (i : κ) : (∑ j, w j (Z i j)) = l (v i) := by
    change (∑ j, l (Pi.single j (Z i j))) = _
    rw [← map_sum]
    congr 1
    funext j
    simp [Finset.sum_apply, Pi.single_apply, v]
  refine ⟨w, fun j a => ?_, (hw k).trans he, fun i h => ?_⟩
  · apply LinearMap.ext
    intro x
    exact (l.comp (LinearMap.single E (fun _ : σ => D) j)).map_smul a x
  · rw [hw]
    have hm : v i ∈ V := Submodule.subset_span ⟨i, h, rfl⟩
    exact LinearMap.congr_fun hl ⟨v i, hm⟩

theorem IndependentRowsOver.eq_zero_of_variation [DecidableEq κ]
    (hi : IndependentRowsOver f Z) (C : Matrix ι κ D)
    (h : let g := leftMultiplication D
      ∀ w : Module.End ℤ D, (∀ a, w * g (f a) = g (f a) * w) →
        C.map g * diagonal (fun _ : κ => w) * Z.map g = (0 : Matrix ι σ (Module.End ℤ D))) :
    C = 0 := by
  ext i k
  obtain ⟨w, hw, hk, hl⟩ := hi.exists_endomorphisms k
  have hs (j : σ) : (∑ a, C i a * w j (Z a j)) = 0 := by
    have he := congrArg (fun M => M i j) (h (w j) (hw j))
    rw [Matrix.mul_apply] at he
    have hy := LinearMap.congr_fun he 1
    simpa [LinearMap.sum_apply, leftMultiplication] using hy
  have ht := Finset.sum_eq_zero (s := Finset.univ) fun j _ => hs j
  rw [Finset.sum_comm] at ht
  simp_rw [← Finset.mul_sum] at ht
  rw [Finset.sum_eq_single k, hk, mul_one] at ht
  · exact ht
  · intro j _ hj
    rw [hl j hj, mul_zero]
  · simp

end B0192
