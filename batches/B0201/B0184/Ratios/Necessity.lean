module

public import B0184.Cost.Equality
public import B0184.Length.Rate

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

variable {A B : Type} [Fintype A] [Fintype B] {P : Table A B}

namespace Ratios

theorem twice_lt (hP : IsLaw P) (he : E P = M P) (hz : 0 < M P) :
    2 * M P < min (hX P) (hY P) := by
  obtain ⟨hx, hy⟩ := Perturbation.strict_conditional hP
  have hh : M P = hX P + hY P - entropy P id := rfl
  have hcx : M P < hX P := by linarith [Length.E_le_conditional hP]
  have hcy : M P < hY P := by
    have hq : E P ≤ entropy P id - hX P := by
      let r := Extension.ofRecords P P hP Prod.fst Prod.snd Prod.snd (fun _ => ()) (law_pair_self P)
      refine (E_le r).trans ?_
      unfold r
      rw [Extension.ofRecords_costE, costEOf,
        condMutualInfo_eq_zero_of_right hP.1 Prod.fst Prod.snd Prod.snd (fun _ _ h => h),
        condMutualInfo_eq_zero_of_left hP.1 Prod.snd Prod.fst Prod.snd (fun _ _ h => h),
        condMutualInfo]
      rw [entropy_congr hP.1 (f := fun z => (z.2, z.2, z.1)) (g := id)
          (fun z w _ _ => by simp [Prod.ext_iff, and_comm]),
        entropy_congr hP.1 (f := fun z => (z.2, z.1)) (g := id)
          (fun z w _ _ => by simp [Prod.ext_iff, and_comm])]
      change 0 + 0 + (entropy P id + entropy P id - hX P - entropy P id) ≤ _
      linarith
    linarith
  exact lt_min (by linarith [hx hcx]) (by linarith [hy hcy])

theorem ray_necessity {x y z : ℝ} (hz : 0 < z)
    (h : RealizesRay x y z (fun _ _ P => E P = M P)) : 2 * z < min x y := by
  obtain ⟨c, hc, _, _, P, hP, hx, hy, hm, he⟩ := h
  have h' := twice_lt hP he (hm.symm ▸ mul_pos hc hz)
  rw [lt_min_iff] at h'
  exact lt_min (lt_of_mul_lt_mul_left (by linarith) hc.le)
    (lt_of_mul_lt_mul_left (by linarith) hc.le)

theorem minimum_necessity {x y z : ℝ} (hz : z ≤ min x y)
    (h : RealizesRay x y z (fun _ _ P => E P = minInfo P)) :
    (x - z) * (y - z) = 0 ∨ z < min (x - z) (y - z) := by
  obtain ⟨c, hc, _, _, P, hP, hx, hy, hm, he⟩ := h
  by_cases e : (x - z) * (y - z) = 0
  · exact Or.inl e
  have h1 : z < x := lt_of_le_of_ne (le_min_iff.mp hz).1 (fun h => e (by rw [h]; ring))
  have h2 : z < y := lt_of_le_of_ne (le_min_iff.mp hz).2 (fun h => e (by rw [h]; ring))
  obtain ⟨ux, uy⟩ := Perturbation.strict_conditional hP
  have hh := lt_min (ux (by rw [hm, hx]; exact mul_lt_mul_of_pos_left h1 hc))
    (uy (by rw [hm, hy]; exact mul_lt_mul_of_pos_left h2 hc))
  rw [he, minInfo, min_lt_iff] at hh
  have hh' := lt_min_iff.mp (hh.resolve_right (lt_irrefl _))
  exact Or.inr (lt_min (lt_of_mul_lt_mul_left (by linarith) hc.le)
    (lt_of_mul_lt_mul_left (by linarith) hc.le))

end Ratios

end B0184
