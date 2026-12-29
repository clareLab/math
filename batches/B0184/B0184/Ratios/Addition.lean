module

public import B0184.Ratios.Realization
public import B0184.Ratios.Necessity

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

variable {A B : Type} [Fintype A] [Fintype B] {P : Table A B}

namespace Ratios

theorem attainable_shared {z : ℝ} (hz : 0 ≤ z) : Attainable z z z 0 := by
  obtain ⟨I, f, μ, hμ, hh⟩ := exists_entropy hz
  let P := law μ (fun i => (i, i))
  have hp := isLaw_law hμ (fun i => (i, i))
  let r := Extension.ofRecords P μ hμ id id id (fun _ => ()) rfl
  have hx : hX P = z := (r.entropy_source hp Prod.fst).symm.trans hh
  have hy : hY P = z := (r.entropy_source hp Prod.snd).symm.trans hh
  have he : entropy P id = z :=
    (r.entropy_source hp id).symm.trans
      ((entropy_comp_injective hμ.1 id (φ := fun i => (i, i))
        (fun _ _ h => (Prod.mk.inj h).1)).trans hh)
  have hm : M P = z := by
    change hX P + hY P - entropy P id = z
    rw [hx, hy, he]; ring
  have ht : E P = 0 := le_antisymm
    ((Length.E_le_conditional hp).trans (by rw [he, hy]; simp)) (E_nonneg _)
  have := attainable_of_law hp
  rwa [hx, hy, hm, ht] at this

theorem attainable_independent {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Attainable x y 0 0 := by
  obtain ⟨I, f, μ, hμ, hh⟩ := exists_entropy hx
  obtain ⟨J, g, ν, hν, hk⟩ := exists_entropy hy
  let P : Table I J := prodWeight μ ν
  have hp : IsLaw P := isLaw_prodWeight hμ hν
  have hx' : hX P = x := (entropy_prodWeight_fst hμ hν id).trans hh
  have hy' : hY P = y := (entropy_prodWeight_snd hμ hν id).trans hk
  have hm : M P = 0 := by
    change hX P + hY P - entropy P id = 0
    have e : entropy P id = x + y := (entropy_prodWeight_pair hμ hν id id).trans
      (congrArg₂ (· + ·) hh hk)
    rw [hx', hy', e]; ring
  have he := le_antisymm ((E_le_M hp).trans_eq hm) (E_nonneg P)
  have := attainable_of_law hp
  rwa [hx', hy', hm, he] at this

theorem attainable_zero {x y z : ℝ} (hz : 0 ≤ z) (h : z ≤ min x y) :
    Attainable x y z 0 := by
  obtain ⟨hx, hy⟩ := le_min_iff.mp h
  have := (attainable_shared hz).add
    (attainable_independent (sub_nonneg.mpr hx) (sub_nonneg.mpr hy))
  simpa using this

theorem attainable_add {x y z t u : ℝ} (h : Attainable u u t t)
    (ht : t ≤ z) (hx : u - t ≤ x - z) (hy : u - t ≤ y - z) : Attainable x y z t := by
  have := h.add (attainable_zero (sub_nonneg.mpr ht)
    (le_min (by linarith : z - t ≤ x - u) (by linarith : z - t ≤ y - u)))
  simpa using this

theorem region_necessity {u v : ℝ} (h : ratioRegion u v) :
    0 < u ∧ u < 1 ∧ 1 - min u (1 - u) / 2 < v ∧ v ≤ 1 := by
  obtain ⟨hu, hu', _, hv, _, _, P, hP, hp, hx, hy, he⟩ := h
  refine ⟨hu, hu', ?_, hv⟩
  have hz : 0 ≤ M P := mutualInfo_nonneg hP _ _
  have hm : M P = hX P + hY P - entropy P id := rfl
  rw [div_eq_iff hp.ne'] at hx hy
  rcases hz.eq_or_lt with h0 | h0
  · have h1 : v = 1 := by
      apply mul_right_cancel₀ hp.ne'
      linarith
    have hh := lt_min hu (sub_pos.mpr hu')
    linarith
  obtain ⟨h1, h2⟩ := lt_min_iff.mp (twice_lt hP he h0)
  apply lt_of_mul_lt_mul_right _ hp.le
  rcases min_choice u (1 - u) with e | e <;> rw [e] <;> linarith

end Ratios

end B0184
