module

public import B0184.Cost.Variation

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

namespace Perturbation

open Alphabet

variable {A B : Type} [Fintype A] [Fintype B] {P : Table A B}

theorem adjacent_support (hP : IsLaw P) (r : Extension P) (hr : r.costE = E P)
    (i j : r.Ω) (hi : 0 < r.μ i) (hj : 0 < r.μ j)
    (h : r.X i = r.X j ∨ r.Y i = r.Y j) :
    ∃ k, 0 < r.μ k ∧ r.C k = r.C j ∧ (r.X k, r.Y k) = (r.X i, r.Y i) := by
  by_contra hn
  have hc : r.C i ≠ r.C j := fun e => hn ⟨i, hi, e, rfl⟩
  let t := -11 + 2 * log (r.μ j) + 4 * log (r.μ i / 2)
  let s := min (r.μ i / 2) (exp t)
  have hs : 0 < s := lt_min (by positivity) (Real.exp_pos _)
  have hsi : 2 * s ≤ r.μ i := by linarith [show s ≤ r.μ i / 2 from min_le_left _ _]
  have hlog := (Real.log_le_iff_le_exp hs).mpr (show s ≤ exp t from min_le_right _ _)
  unfold t at hlog
  let q := transfer r i (r.C j) hs hsi
  have he : r.costE ≤ q.costE := hr.trans_le (E_le q)
  rw [cost_identity r hP, cost_identity q hP] at he
  let f := fun k => (r.X k, r.C k)
  let g := fun k => (r.Y k, r.C k)
  let z := fun k => (r.X k, r.Y k, r.C k)
  have hf := variation_bounds r.isLaw hs hsi f
    (a := (r.X i, r.C j)) (fun e => hc (Prod.mk.inj e).2)
  have hg := variation_bounds r.isLaw hs hsi g
    (a := (r.Y i, r.C j)) (fun e => hc (Prod.mk.inj e).2)
  have hw := (variation_bounds r.isLaw hs hsi r.C hc).2.2.1
  have hz0 : law r.μ z (r.X i, r.Y i, r.C j) = 0 := by
    apply law_eq_zero_of_notMem r.isLaw.1
    intro hk
    obtain ⟨k, hk', heq⟩ := mem_supportImage.mp hk
    simp only [z, Prod.mk.injEq] at heq
    exact absurd ⟨k, hk', heq.2.2, Prod.ext heq.1 heq.2.1⟩ hn
  have hz := (variation_bounds r.isLaw hs hsi z (a := (r.X i, r.Y i, r.C j))
    (fun e => hc (Prod.mk.inj (Prod.mk.inj e).2).2)).2.2.2 hz0
  have hxy : variation r.μ i s f (r.X i, r.C j) + variation r.μ i s g (r.Y i, r.C j) ≤
      s * (2 - log s) + s * (2 - log (r.μ j)) := by
    rcases h with hx | hy
    · have ha := hf.2.1 j hj (Prod.ext hx.symm rfl)
      linarith only [ha, hg.1]
    · exact add_le_add hf.1 (hg.2.1 j hj (Prod.ext hy.symm rfl))
  have ef : (fun k => (q.X k, q.C k)) = extend f (r.X i, r.C j) := by
    funext k; cases k <;> rfl
  have eg : (fun k => (q.Y k, q.C k)) = extend g (r.Y i, r.C j) := by
    funext k; cases k <;> rfl
  have ez : (fun k => (q.X k, q.Y k, q.C k)) = extend z (r.X i, r.Y i, r.C j) := by
    funext k; cases k <;> rfl
  rw [ef, eg, ez] at he
  unfold variation at hxy hz hw
  linarith! only [he, hxy, hw, hz, mul_le_mul_of_nonneg_left hlog hs.le, hs]

theorem full_support (hP : IsLaw P) (r : Extension P) (hr : r.costE = E P)
    (i : r.Ω) (hi : 0 < r.μ i) (z : A × B) (hz : z ∈ component P (r.X i, r.Y i)) :
    ∃ k, 0 < r.μ k ∧ r.C k = r.C i ∧ (r.X k, r.Y k) = z := by
  have hp := (mem_filter.mp hz).2.2
  clear hz
  induction hp with
  | refl => exact ⟨i, hi, rfl, rfl⟩
  | @tail a b _ hab ih =>
    obtain ⟨j, hj, hjc, rfl⟩ := ih
    obtain ⟨_, hb, hadj⟩ := hab
    obtain ⟨k, hk, hkb⟩ := mem_supportImage.mp ((mem_supportImage_iff r.isLaw.1).mpr
      (show 0 < law r.μ (fun k => (r.X k, r.Y k)) b by rw [r.marginal]; exact hb))
    subst b
    obtain ⟨l, hl, hlc, hlz⟩ := adjacent_support hP r hr k j hk hj
      (hadj.imp Eq.symm Eq.symm)
    exact ⟨l, hl, hlc.trans hjc, hlz⟩

end Perturbation

end B0184
