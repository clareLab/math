module

public import B0194.Rank.FieldFolner

@[expose] public noncomputable section

namespace B0194

open Module LinearMap
open scoped Classical

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {n : ℕ}

def fieldCompression (u : (Fin n → k) →ₗ[k] K) (v : K →ₗ[k] (Fin n → k)) :
    K →+ Mat k n n where
  toFun a := LinearMap.toMatrix' (v.comp ((LinearMap.mul k K a).comp u))
  map_zero' := by simp
  map_add' a b := by simp [LinearMap.add_comp, LinearMap.comp_add]

theorem fieldCompression_one (u : (Fin n → k) →ₗ[k] K) (v : K →ₗ[k] (Fin n → k))
    (h : v.comp u = LinearMap.id) : fieldCompression u v 1 = 1 := by
  change LinearMap.toMatrix' _ = _
  have he : v.comp ((LinearMap.mul k K 1).comp u) = LinearMap.id := by
    apply LinearMap.ext
    intro x
    simpa using LinearMap.congr_fun h x
  rw [he, LinearMap.toMatrix'_id]

theorem fieldCompression_rank (u : (Fin n → k) →ₗ[k] K) (v : K →ₗ[k] (Fin n → k))
    (h : v.comp u = LinearMap.id) (V : Submodule k K) [FiniteDimensional k V]
    (hv : V ≤ LinearMap.range u) (a b : K) (hb : ∀ x ∈ V, b * x ∈ LinearMap.range u) :
    (fieldCompression u v (a * b) - fieldCompression u v a * fieldCompression u v b).rank +
      finrank k V ≤ n := by
  have he (x : K) (hx : x ∈ LinearMap.range u) : u (v x) = x := by
    obtain ⟨y, rfl⟩ := hx
    rw [show v (u y) = y from LinearMap.congr_fun h y]
  let F (c : K) := v.comp ((LinearMap.mul k K c).comp u)
  let L := F (a * b) - (F a).comp (F b)
  have hc : LinearMap.range (v.domRestrict V) ≤ LinearMap.ker L := by
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker]
    change v (a * b * u (v x.val)) - v (a * u (v (b * u (v x.val)))) = 0
    rw [he _ (hv x.property), he _ (hb _ x.property), mul_assoc, sub_self]
  have hi : Function.Injective (v.domRestrict V) := by
    intro x y heq
    exact Subtype.ext ((he _ (hv x.property)).symm.trans
      ((congrArg u heq).trans (he _ (hv y.property))))
  have hl := Submodule.finrank_mono hc
  rw [finrank_range_of_inj hi] at hl
  have hd := L.finrank_range_add_finrank_ker
  rw [finrank_pi, Fintype.card_fin] at hd
  change (LinearMap.toMatrix' (F (a * b)) - LinearMap.toMatrix' (F a) *
    LinearMap.toMatrix' (F b)).rank + _ ≤ _
  rw [← LinearMap.toMatrix'_comp, ← map_sub]
  have hm : (LinearMap.toMatrix' L).rank = finrank k (LinearMap.range L) := by
    change finrank k (LinearMap.range (Matrix.toLin' (LinearMap.toMatrix' L))) = _
    rw [Matrix.toLin'_toMatrix']
  change (LinearMap.toMatrix' L).rank + _ ≤ _
  omega

end B0194
