module

public import B0188.ProP.FoxExpansion

@[expose] public section

open B0176 B0183

noncomputable section

namespace B0188

open MonoidAlgebra

universe u v w z

variable {G : Type v} [Group G] [TopologicalSpace G] {Q : Type z} [Group Q]
  {f : G →* Q} {t : Q →* G} {he : Function.RightInverse t f}
  {R : Type u} [CommRing R] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [CompactSpace f.ker] {p : ℕ} [Fact p.Prime] {X : Type w}
  {hp : (p : R) ∈ (⊥ : Ideal R)} {hG : IsProPGroup p G} {b : FreeProPBasis p f.ker X}

local notation "A" => completedGroupAlgebra G R

namespace FoxDerivatives

variable (D : FoxDerivatives f t he hp hG b)

theorem proj_idem (a : A) : D.proj (D.proj a) = D.proj a := by
  refine LinearMap.congr_fun ((D.continuous_proj.comp D.continuous_proj).ext
    D.continuous_proj fun g => ?_) a
  simp only [LinearMap.comp_apply, D.proj_apply, he _]

theorem proj_mul (a c : A) : D.proj (a * c) = D.proj a * D.proj c := by
  refine LinearMap.congr_fun ((D.continuous_proj.comp (IsQuotientContinuous.mulRight c)).ext
    ((IsQuotientContinuous.mulRight (D.proj c)).comp D.continuous_proj) fun g => ?_) a
  refine LinearMap.congr_fun ((D.continuous_proj.comp
    (IsQuotientContinuous.mulLeft (groupElement R g))).ext
    ((IsQuotientContinuous.mulLeft (D.proj (groupElement R g))).comp D.continuous_proj)
      fun h => ?_) c
  change D.proj (groupElement R g * groupElement R h) = D.proj (groupElement R g) *
    D.proj (groupElement R h)
  rw [← groupElement_mul, D.proj_apply, D.proj_apply, D.proj_apply, map_mul, map_mul,
    groupElement_mul]

theorem deriv_mul_kernel (x : X) (g : G) (n : f.ker) :
    D.deriv x (groupElement R (g * n.val)) = D.deriv x (groupElement R g) +
      groupElement R g * kernelDerivative f hp hG b x n := by
  rw [D.deriv_apply, D.deriv_apply, splitKernel_mul, kernelDerivative_mul, map_mul f,
    MonoidHom.mem_ker.mp n.property, mul_one, mul_add, ← mul_assoc, ← groupElement_mul,
    section_mul_splitKernel]

theorem deriv_mul_groupElement (x : X) (g h : G) :
    D.deriv x (groupElement R g * groupElement R h) =
      D.deriv x (groupElement R g * D.proj (groupElement R h)) +
        groupElement R g * D.deriv x (groupElement R h) := by
  have hh : g * h = g * t (f h) * (splitKernel f t he h).val := by
    rw [mul_assoc, section_mul_splitKernel]
  rw [← groupElement_mul, hh, D.deriv_mul_kernel, D.proj_apply, D.deriv_apply x h,
    groupElement_mul, mul_assoc]

theorem deriv_mul (x : X) (a c : A) :
    D.deriv x (a * c) = D.deriv x (a * D.proj c) + a * D.deriv x c := by
  have hd := D.continuous_deriv x
  refine LinearMap.congr_fun ((hd.comp (IsQuotientContinuous.mulRight c)).ext
    ((hd.comp (IsQuotientContinuous.mulRight (D.proj c))).add
      (IsQuotientContinuous.mulRight (D.deriv x c))) fun g => ?_) a
  have hl := IsQuotientContinuous.mulLeft (groupElement R g)
  exact LinearMap.congr_fun ((hd.comp hl).ext
    ((hd.comp (hl.comp D.continuous_proj)).add (hl.comp hd))
    (D.deriv_mul_groupElement x g)) c

theorem deriv_proj (x : X) (a : A) : D.deriv x (D.proj a) = 0 := by
  have h := D.deriv_mul x 1 (D.proj a)
  rw [D.proj_idem, one_mul, one_mul] at h
  exact add_left_cancel (show D.deriv x (D.proj a) + D.deriv x (D.proj a) =
      D.deriv x (D.proj a) + 0 by rw [← h, add_zero])

theorem deriv_mul_of_proj_eq_zero (x : X) (a c : A) (hc : D.proj c = 0) :
    D.deriv x (a * c) = a * D.deriv x c := by
  rw [D.deriv_mul, hc, mul_zero, map_zero, zero_add]

theorem deriv_mul_generator [DecidableEq X] (x y : X) (a : A) :
    D.deriv x (a * (groupElement R (b.generators y).val - 1)) = if x = y then a else 0 := by
  have hz : D.proj (groupElement R (b.generators y).val - 1) = 0 := by
    rw [map_sub, ← groupElement_one R (G := G), D.proj_apply, D.proj_apply,
      MonoidHom.mem_ker.mp (b.generators y).property, map_one f, sub_self]
  rw [D.deriv_mul_of_proj_eq_zero x _ _ hz, map_sub, ← groupElement_one R (G := G)]
  have heq : groupElement R (b.generators y).val =
      groupElement R (1 * (b.generators y).val) := by rw [one_mul]
  rw [heq, D.deriv_mul_kernel x 1 (b.generators y), add_sub_cancel_left, groupElement_one,
    one_mul, kernelDerivative_generator]
  split <;> simp

end FoxDerivatives

end B0188
