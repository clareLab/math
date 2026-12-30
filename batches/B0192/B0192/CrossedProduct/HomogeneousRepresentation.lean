module

public import B0192.CrossedProduct.Uniqueness
public import B0192.Descent.Projection

@[expose] public section

namespace B0192.CrossedProduct

universe u

variable {K G : Type u} [DivisionRing K] [Group G] (X : CrossedProduct K G)
  {S : Type*} [Ring S]

theorem exists_ringHom_of_homogeneous (f : X.homogeneousUnits ⊤ →* S) (p : K →+* S)
    (hp : ∀ (u : X.homogeneousUnits ⊤) (a : K), X.homogeneousValue u = X.coeff a →
      f u = p a) :
    ∃! q : X.R →+* S, ∀ u : X.homogeneousUnits ⊤, q (X.homogeneousValue u) = f u := by
  let v (g : G) := X.lift ⊤ ⟨g, Subgroup.mem_top g⟩
  let t (g : G) (a : K) := p a * f (v g)
  let l : (G →₀ K) →+ S := AddMonoidHom.mk' (fun s => s.sum t)
    fun _ _ => Finsupp.sum_add_index' (fun g => by simp [t])
      (fun g a b => by simp only [t, map_add, add_mul])
  let q := l.comp X.coordinates.symm.toAddMonoidHom
  have ht (g : G) (a : K) : q (X.coeff a * X.unit g) = t g a := by
    have hh : X.coordinates (Finsupp.single g a) = X.coeff a * X.unit g :=
      X.basisMap_single g a
    unfold q
    rw [← hh, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
      AddEquiv.symm_apply_apply]
    exact Finsupp.sum_single_index (by simp [t])
  have he (u : X.homogeneousUnits ⊤) : q (X.homogeneousValue u) = f u := by
    obtain ⟨a, g, -, hu⟩ := mem_homogeneousUnits.mp u.2
    change X.homogeneousValue u = _ at hu
    have hh : X.homogeneousValue (u * (v g)⁻¹) = X.coeff a := by
      rw [X.homogeneousValue_mul, hu, mul_assoc]
      have hv : (X.unit g : X.R) = X.homogeneousValue (v g) := rfl
      rw [hv, ← X.homogeneousValue_mul, mul_inv_cancel, X.homogeneousValue_one, mul_one]
    rw [hu, ht]
    unfold t
    rw [← hp _ _ hh, ← map_mul, inv_mul_cancel_right]
  have hm (x y : X.R) : q (x * y) = q x * q y := by
    obtain ⟨s, rfl⟩ := X.bijective.2 x
    rw [Finsupp.sum_mul, map_finsuppSum, map_finsuppSum, Finsupp.sum_mul]
    refine Finset.sum_congr rfl fun g _ => ?_
    obtain ⟨b, rfl⟩ := X.bijective.2 y
    dsimp only
    rw [Finsupp.mul_sum, map_finsuppSum, map_finsuppSum, Finsupp.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    by_cases ha : s g = 0
    · simp [ha]
    by_cases hb : b h = 0
    · simp [hb]
    let u := X.termUnit ⊤ _ ha (Subgroup.mem_top g)
    let w := X.termUnit ⊤ _ hb (Subgroup.mem_top h)
    change q (X.homogeneousValue u * X.homogeneousValue w) =
      q (X.homogeneousValue u) * q (X.homogeneousValue w)
    rw [← X.homogeneousValue_mul, he, he, he, map_mul]
  have h1 : q 1 = 1 := (he 1).trans (map_one f)
  let φ : X.R →+* S := { q with map_one' := h1, map_mul' := hm }
  refine ⟨φ, he, fun ψ hψ => RingHom.ext fun x => ?_⟩
  obtain ⟨s, rfl⟩ := X.bijective.2 x
  rw [map_finsuppSum, map_finsuppSum]
  refine Finset.sum_congr rfl fun g _ => ?_
  by_cases ha : s g = 0
  · simp [ha]
  let u := X.termUnit ⊤ _ ha (Subgroup.mem_top g)
  exact (hψ u).trans (he u).symm

theorem eq_on_sub_of_homogeneous {L : Subgroup G} (p : X.sub L →+* S) (q : X.R →+* S)
    (h : ∀ (u : X.homogeneousUnits ⊤) (_ : (X.degree ⊤ u : G) ∈ L) (s : X.sub L),
      s.val = X.homogeneousValue u → p s = q s.val) (s : X.sub L) : p s = q s.val := by
  have he : p = q.comp (X.sub L).subtype := by
    apply X.ringHom_ext_of_homogeneous
    intro u
    obtain ⟨a, g, hg, hu⟩ := mem_homogeneousUnits.mp u.2
    have ha : a ≠ 0 := fun h0 => X.val_ne_zero u.val (by rw [hu, h0, map_zero, zero_mul])
    exact h (X.termUnit ⊤ a ha (Subgroup.mem_top g)) (by rw [X.degree_termUnit]; exact hg)
      _ hu
  exact DFunLike.congr_fun he s

end B0192.CrossedProduct
