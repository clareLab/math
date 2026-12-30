module

public import B0192.CrossedProduct.Pullback
public import B0192.Descent.Projection
public import B0192.Sylvester.ReducedProduct

public section

namespace B0192.CrossedProduct

open Filter MonoidAlgebra

universe u

variable {K G : Type u} [DivisionRing K] [Group G] (X : CrossedProduct K G)

theorem exists_ringHom_of_terms {R : Type u} [Ring R] (t : G → K → R)
    (hz : ∀ g, t g 0 = 0) (ha : ∀ g a b, t g (a + b) = t g a + t g b)
    (ho : ∀ a, X.coeff a * X.unit 1 = 1 → t 1 a = 1)
    (hm : ∀ g h a b c, X.coeff a * X.unit g * (X.coeff b * X.unit h) =
      X.coeff c * X.unit (g * h) → t g a * t h b = t (g * h) c) :
    ∃ f : X.R →+* R, ∀ g a, f (X.coeff a * X.unit g) = t g a := by
  let l : (G →₀ K) →+ R := AddMonoidHom.mk' (fun s => s.sum t)
    fun _ _ => Finsupp.sum_add_index' hz ha
  let q := l.comp X.coordinates.symm.toAddMonoidHom
  have ht (g : G) (a : K) : q (X.coeff a * X.unit g) = t g a := by
    have hh : X.coordinates (Finsupp.single g a) = X.coeff a * X.unit g :=
      X.basisMap_single g a
    unfold q
    rw [← hh, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
      AddEquiv.symm_apply_apply]
    exact Finsupp.sum_single_index (hz g)
  have he : q 1 = 1 := by
    obtain ⟨a, hn, hh⟩ := X.exists_unit_one
    have h : X.coeff a⁻¹ * X.unit 1 = 1 := by
      rw [hh, ← map_mul, inv_mul_cancel₀ hn, map_one]
    exact (congrArg q h).symm.trans ((ht 1 a⁻¹).trans (ho _ h))
  have hmul (x y : X.R) : q (x * y) = q x * q y := by
    obtain ⟨s, rfl⟩ := X.bijective.2 x
    rw [Finsupp.sum_mul, map_finsuppSum, map_finsuppSum, Finsupp.sum_mul]
    refine Finset.sum_congr rfl fun g _ => ?_
    obtain ⟨r, rfl⟩ := X.bijective.2 y
    dsimp only
    rw [Finsupp.mul_sum, map_finsuppSum, map_finsuppSum, Finsupp.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    obtain ⟨c, hc⟩ := X.exists_term_mul_term (s g) (r h) g h
    dsimp only
    rw [hc, ht, ht, ht, hm _ _ _ _ _ hc]
  exact ⟨{ q with map_one' := he, map_mul' := hmul }, ht⟩

variable {I : Type u} (l : Filter I) {H : I → Type u} [∀ i, Group (H i)]
    (p : ∀ i, H i →* G) (s : ∀ i, G → H i)
    (hs : ∀ g, ∀ᶠ i in l, p i (s i g) = g)
    (hm : ∀ g h, ∀ᶠ i in l, s i g * s i h = s i (g * h))
    (Y : ∀ i, CrossedProduct K (H i))
    (j : ∀ i, (Y i).R →+* MonoidAlgebra X.R (H i))
    (hi : ∀ i, Function.Injective (j i))
    (hc : ∀ i a, j i ((Y i).coeff a) = single 1 (X.coeff a))
    (hu : ∀ i h, j i ((Y i).unit h) = single h (X.unit (p i h) : X.R))

include hs hm hi hc hu in
theorem exists_reduced_ringHom {D : I → Type u} [∀ i, Ring (D i)]
    (q : ∀ i, (Y i).R →+* D i) :
    ∃ f : X.R →+* ReducedProduct l D, ∀ g a,
      f (X.coeff a * X.unit g) = reducedMap l D
        (fun i => q i ((Y i).coeff a * (Y i).unit (s i g))) := by
  let t (i : I) (g : G) (a : K) := (Y i).coeff a * ((Y i).unit (s i g) : (Y i).R)
  have ht (i g a) (h : p i (s i g) = g) :
      j i (t i g a) = single (s i g) (X.coeff a * X.unit g) := by
    unfold t
    rw [map_mul, hc, hu, single_mul_single, one_mul, h]
  apply X.exists_ringHom_of_terms (fun g a => reducedMap l D (fun i => q i (t i g a)))
  · intro g
    rw [← map_zero (reducedMap l D), reducedMap_eq]
    exact Eventually.of_forall fun i => by simp [t]
  · intro g a b
    rw [← map_add, reducedMap_eq]
    exact Eventually.of_forall fun i => by simp [t, add_mul]
  · intro a ha
    rw [← map_one (reducedMap l D), reducedMap_eq]
    filter_upwards [hm 1 1, hs 1] with i he h₁
    have ho : s i 1 = 1 := by
      rw [one_mul] at he
      exact mul_right_cancel (he.trans (one_mul _).symm)
    have h : t i 1 a = 1 := hi i (by rw [ht _ _ _ h₁, ha, ho, map_one]; rfl)
    exact (congrArg (q i) h).trans (map_one _)
  · intro g h a b c he
    rw [← map_mul, reducedMap_eq]
    filter_upwards [hm g h, hs g, hs h, hs (g * h)] with i hh hg hk hgh
    change q i (t i g a) * q i (t i h b) = q i (t i (g * h) c)
    rw [← map_mul]
    apply congrArg (q i)
    apply hi i
    rw [map_mul, ht _ _ _ hg, ht _ _ _ hk, ht _ _ _ hgh, single_mul_single, he, hh]

end B0192.CrossedProduct
