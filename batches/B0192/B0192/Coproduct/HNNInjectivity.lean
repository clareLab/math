module

public import B0192.Coproduct.HNNLength
public import B0192.Coproduct.HNNIncidence
public import B0192.Sylvester.Stabilization

@[expose] public section

namespace B0192.RingHNNExtension

universe u

open Matrix Finsupp HNNWord

variable {E D : Type u} [DivisionRing E] [DivisionRing D] {f g : E →+* D}
  {ι κ : Type*} [Fintype κ] {P Q : Matrix ι κ D}

theorem eq_zero_of_constant
    (hp : ∀ c : κ → E, (∀ a, ∑ j, P a j * f (c j) = 0) → ∀ j, c j = 0)
    (hq : ∀ c : κ → E, (∀ a, ∑ j, Q a j * g (c j) = 0) → ∀ j, c j = 0)
    (x : κ → RingHNNExtension f g)
    (hx : ∀ a, ∃ d : D, ∑ j, incidenceMatrix f g P Q a j * x j = of f g d) :
    ∀ j, x j = 0 := by
  classical
  let l := (nonempty_leftBasis f).some
  let r := (nonempty_leftBasis g).some
  let u := single (base l r) (1 : D)
  let ρ := representation l r
  let X := fun j => ρ (x j) u
  let Y := fun j => shift l r (X j)
  let F := Finset.univ.biUnion fun j => (X j).support ∪ (Y j).support
  intro i
  by_contra hn
  have hf : F.Nonempty := by
    have hh : X i ≠ 0 := by
      intro he
      have hh := congrArg (normalSum l r) he
      unfold X ρ u at hh
      rw [normalSum_representation, normalSum_base, mul_one] at hh
      exact hn (hh.trans (by simp [normalSum]))
    obtain ⟨w, hw⟩ := Finsupp.support_nonempty_iff.mpr hh
    exact ⟨w, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_union_left _ hw⟩⟩
  obtain ⟨w, hw, hmax⟩ := Finset.exists_max_image F (fun a => a.val.length) hf
  have hm (j) := shift_maximal l r (X j) w (by
    intro v hv
    have hn' : v ∉ (X j).support ∪ (Y j).support := fun hv' =>
      (not_le.mpr hv) (hmax _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hv'⟩))
    simpa [Y] using hn')
  obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hw
  have hne : ¬(X j w = 0 ∧ Y j w = 0) := by
    rintro ⟨h₁, h₂⟩
    simp [h₁, h₂] at hj
  have hw' : w ≠ base l r := by
    intro he
    exact hne ⟨(hm j).2.2.1 (by simp [he, base]), (hm j).2.2.2 (by simp [he, base])⟩
  have he (a) : (∑ k, (P a k * X k w + Q a k * Y k w)) = 0 := by
    obtain ⟨d, hd⟩ := hx a
    have hh := congrArg (fun z => ρ z u) hd
    have heq : (∑ k, (leftMul _ (P a k) (X k) + leftMul _ (Q a k) (Y k))) = leftMul _ d u := by
      simp only [ρ, representation, incidenceMatrix, Matrix.of_apply, map_sum,
        LinearMap.sum_apply, map_mul, map_add, lift_of, lift_t, mul_apply_eq_comp,
        LinearMap.add_apply] at hh
      exact hh
    have hh' := congrArg (fun z => z w) heq
    simpa [Finsupp.finsetSum_apply, leftMul_apply, u, hw'] using hh'
  rcases hwv : w.val with _ | ⟨a | b, s⟩
  · exact hw' (Subtype.ext hwv)
  · have hx0 (k) : X k w = 0 := (hm k).2.2.1 (by simp [hwv])
    choose c hc using fun k => (hm k).2.1
    have hc' (k) : Y k w = g (c k) := hc k
    have h0 := hq c (fun a => by simpa [hx0, hc'] using he a) j
    exact hne ⟨hx0 j, by rw [hc', h0, map_zero]⟩
  · have hy0 (k) : Y k w = 0 := (hm k).2.2.2 (by simp [hwv])
    choose c hc using fun k => (hm k).1
    have h0 := hp c (fun a => by simpa [hy0, hc] using he a) j
    exact hne ⟨by rw [hc, h0, map_zero], hy0 j⟩

theorem satisfiesNullity_of_independent [Fintype ι] [DecidableEq ι]
    (hp : ∀ c : κ → E, (∀ a, ∑ j, P a j * f (c j) = 0) → ∀ j, c j = 0)
    (hq : ∀ c : κ → E, (∀ a, ∑ j, Q a j * g (c j) = 0) → ∀ j, c j = 0) :
    SatisfiesNullity (incidenceMatrix f g P Q) := by
  apply satisfiesNullity_of_injective
  · intro p X hx
    ext j k
    exact eq_zero_of_constant hp hq (fun a => X a k)
      (fun a => ⟨0, (congrArg (fun M => M a k) hx).trans (map_zero _).symm⟩) j
  intro C hc
  have he : C = 0 := by
    ext j k
    apply eq_zero_of_constant hp hq (fun a => C a k) _ j
    intro a
    refine ⟨if a = k then 1 else 0, ?_⟩
    simpa [Matrix.mul_apply, Matrix.one_apply, apply_ite] using congrArg (fun M => M a k) hc
  have ht := (of_injective f g).nontrivial
  have hi : IsEmpty ι := ⟨fun i => by
    have hh := congrArg (fun M => M i i) hc
    simp [he] at hh⟩
  simp

end B0192.RingHNNExtension
