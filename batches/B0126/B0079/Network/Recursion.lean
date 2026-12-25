module

public import B0079.Network.Copies
public import B0079.Network.FlowBound

@[expose] public section

namespace B0079

open B0073 Finset Module Subdivision

namespace Subdivision

variable {N : Network} {L : ℕ}

theorem collapse_of_ne_leaf {z : Vertex N L} (hz : ∀ i, z ≠ .inr (.inr i)) :
    collapse N L z = z := by
  rcases z with v | ⟨a, j⟩ | i
  · rfl
  · rfl
  · exact absurd rfl (hz i)

theorem ite_collapse_segTail {M : Type*} [AddCommGroup M] (σ : Segment N L) (z : Vertex N L)
    (x : M) :
    (if collapse N L (segTail N L σ) = z then x else 0) =
      (if segTail N L σ = z then x else 0) + ∑ i : N.S, if σ = (.inr i, 0) then
        ((if .inl (N.snk i) = z then x else 0) - (if .inr (.inr i) = z then x else 0)) else 0 := by
  by_cases hσ : ∃ i, σ = (.inr i, 0)
  · obtain ⟨i, rfl⟩ := hσ
    have ht : segTail N L (.inr i, 0) = .inr (.inr i) := (segTail_eq_leaf_iff _ i).2 rfl
    rw [ht, Finset.sum_eq_single i (fun i' _ hi' => by simp [Ne.symm hi']) (by simp)]
    simp only [collapse, ite_true]
    abel
  · push Not at hσ
    have hz : ∀ i, segTail N L σ ≠ .inr (.inr i) := fun i h =>
      hσ i ((segTail_eq_leaf_iff σ i).1 h)
    rw [collapse_of_ne_leaf hz, Finset.sum_eq_zero fun i _ => by simp [hσ i]]
    abel

end Subdivision

namespace Amplification

variable {N₀ : Network} {L : ℕ} {Nin : Network} {Q : Type} [Group Q] [Fintype Q] [DecidableEq Q]
  {g : Nin.S × Segment N₀ L → Q} {M : Type*} [AddCommGroup M]

def rightJoint (g : Nin.S × Segment N₀ L → Q) (w : Right N₀ L Q) (ι : Nin.S) :
    Joint N₀ L Nin Q :=
  ((ι, w.2 * (g (ι, w.1))⁻¹), w.1)

def jointEquiv (g : Nin.S × Segment N₀ L → Q) : Joint N₀ L Nin Q ≃ Right N₀ L Q × Nin.S where
  toFun ω := (jointRight g ω, ω.1.1)
  invFun p := rightJoint g p.1 p.2
  left_inv ω := by simp [jointRight, rightJoint]
  right_inv p := by simp [jointRight, rightJoint]

omit [Fintype Q] [DecidableEq Q] in
theorem jointRight_rightJoint (w : Right N₀ L Q) (ι : Nin.S) :
    jointRight g (rightJoint g w ι) = w := by
  simp [jointRight, rightJoint]

theorem sum_jointRight (F : Joint N₀ L Nin Q → M) (w : Right N₀ L Q) :
    ∑ ω, (if jointRight g ω = w then F ω else 0) = ∑ ι, F (rightJoint g w ι) := by
  rw [← (jointEquiv g).symm.sum_comp]
  simp only [jointEquiv, Equiv.coe_fn_symm_mk, jointRight_rightJoint]
  exact sum_prod_fst_eq (fun p : Right N₀ L Q × Nin.S => F (rightJoint g p.1 p.2)) w

omit [Fintype Q] [DecidableEq Q] in
theorem eq_rightJoint_of_jointRight {ω : Joint N₀ L Nin Q} {w : Right N₀ L Q}
    (h : jointRight g ω = w) : ω = rightJoint g w ω.1.1 := by
  subst h
  simp [jointRight, rightJoint]

theorem session_eq_neg_entry {m : (network g).E ⊕ (network g).S → M}
    (hm : IsCirculation (network g).augmentedEnds m) (u : Left Nin Q) (i : N₀.S) :
    m (.inr (u, i)) = -m (.inl (.inr ((u, (.inr i, 0)), true))) := by
  have h := hm (.inl (u, .inr (.inr i)))
  rw [divergence_left] at h
  simp only [segHead_ne_leaf, ite_false, segTail_eq_leaf_iff, reduceCtorEq, Sum.inr.injEq,
    zero_sub, Finset.sum_neg_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  rw [eq_neg_iff_add_eq_zero, add_comm]
  rw [← neg_add, neg_eq_zero] at h
  exact h

theorem isCirculation_gammaEnds {m : (network g).E ⊕ (network g).S → M}
    (hm : IsCirculation (network g).augmentedEnds m)
    (hexit : ∀ ω, m (.inl (.inr (ω, false))) = m (.inl (.inr (ω, true)))) (u : Left Nin Q) :
    IsCirculation (gammaEnds N₀ L) (fun σ => m (.inl (.inr ((u, σ), true)))) := by
  intro z
  have hz := hm (.inl (u, z))
  rw [divergence_left] at hz
  simp only [hexit, session_eq_neg_entry hm] at hz
  refine Eq.trans ?_ hz
  have hneg : ∀ (c : Prop) [Decidable c] (x : M),
      (if c then -x else 0) = -(if c then x else 0) :=
    fun c _ x => by split_ifs <;> simp
  rw [divergence_eq_sum_ite]
  simp only [gammaEnds, collapse_segHead, ite_collapse_segTail, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, hneg, Finset.sum_neg_distrib]
  rw [Finset.sum_comm (s := univ) (t := univ)]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_sub_distrib]
  abel

theorem isCirculation_rightCopy {m : (network g).E ⊕ (network g).S → M}
    (hm : IsCirculation (network g).augmentedEnds m)
    (hexit : ∀ ω, m (.inl (.inr (ω, false))) = m (.inl (.inr (ω, true)))) (w : Right N₀ L Q) :
    IsCirculation Nin.augmentedEnds (Sum.elim (fun f => m (.inl (.inl (w, f))))
      (fun ι => -m (.inl (.inr (rightJoint g w ι, true))))) := by
  intro y
  have hy := hm (.inr (w, y))
  rw [divergence_right] at hy
  simp only [hexit] at hy
  refine Eq.trans ?_ hy
  have hneg : ∀ (c : Prop) [Decidable c] (x : M),
      (if c then -x else 0) = -(if c then x else 0) :=
    fun c _ x => by split_ifs <;> simp
  rw [divergence_eq_sum_ite, Fintype.sum_sum_type]
  simp only [Network.augmentedEnds, Sum.elim_inl, Sum.elim_inr]
  congr 1
  have e : ∀ ω : Joint N₀ L Nin Q,
      ((if jointRight g ω = w ∧ Nin.src ω.1.1 = y then m (.inl (.inr (ω, true))) else 0) -
        (if jointRight g ω = w ∧ Nin.snk ω.1.1 = y then m (.inl (.inr (ω, true))) else 0)) =
      if jointRight g ω = w then ((if Nin.src ω.1.1 = y then m (.inl (.inr (ω, true))) else 0) -
        (if Nin.snk ω.1.1 = y then m (.inl (.inr (ω, true))) else 0)) else 0 := fun ω => by
    by_cases h : jointRight g ω = w <;> simp [h]
  rw [Finset.sum_congr rfl fun ω _ => e ω, sum_jointRight]
  refine Finset.sum_congr rfl fun ι _ => ?_
  simp only [rightJoint]
  by_cases h1 : Nin.src ι = y <;> by_cases h2 : Nin.snk ι = y <;> simp [h1, h2]

end Amplification

end B0079
