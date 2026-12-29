module

public import B0184.Ratios.Unscaled

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

variable {A B : Type} [Fintype A] [Fintype B] {P : Table A B}

namespace Ratios



theorem ray_sufficiency {x y z : ℝ} (hz : 0 ≤ z) (h : 2 * z < min x y) :
    RealizesRay x y z (fun _ _ P => E P = M P) := by
  let c := 8 * log 2 / (min x y - 2 * z)
  have hl := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hd := sub_pos.mpr h
  have hc : 0 < c := by unfold c; positivity
  have he : c * (min x y - 2 * z) = 8 * log 2 := div_mul_cancel₀ _ hd.ne'
  obtain ⟨hx, hy⟩ := lt_min_iff.mp h
  have hxy : c * z ≤ min (c * x) (c * y) :=
    le_min (mul_le_mul_of_nonneg_left (by linarith) hc.le)
      (mul_le_mul_of_nonneg_left (by linarith) hc.le)
  obtain ⟨i, j, Q, hQ, hx', hy', hz', hE⟩ := unscaled _ _ _ (mul_nonneg hc.le hz) hxy
  refine ⟨c, hc, i, j, Q, hQ, hx', hy', hz', ?_⟩
  change E Q = M Q
  rw [hz', hE, min_eq_left]
  refine le_max_of_le_right ?_
  rw [le_sub_iff_add_le, le_min_iff]
  constructor <;> linarith [mul_le_mul_of_nonneg_left (min_le_left x y) hc.le,
    mul_le_mul_of_nonneg_left (min_le_right x y) hc.le]

theorem minimum_sufficiency {x y z : ℝ} (hz : 0 ≤ z) (h : z ≤ min x y)
    (ht : (x - z) * (y - z) = 0 ∨ z < min (x - z) (y - z)) :
    RealizesRay x y z (fun _ _ P => E P = minInfo P) := by
  obtain ⟨hx, hy⟩ := le_min_iff.mp h
  rcases ht with e | e
  · obtain ⟨i, j, Q, hQ, hx', hy', hz', hE⟩ := attainable_zero hz h
    refine ⟨1, one_pos, i, j, Q, hQ, by simpa using hx', by simpa using hy',
      by simpa using hz', ?_⟩
    change E Q = minInfo Q
    rw [minInfo, hx', hy', hz', hE]
    rcases mul_eq_zero.mp e with e | e
    · rw [e, min_eq_left (sub_nonneg.mpr hy), min_eq_right hz]
    · rw [e, min_eq_right (sub_nonneg.mpr hx), min_eq_right hz]
  · have hh : 2 * z < min x y := by
      obtain ⟨h1, h2⟩ := lt_min_iff.mp e
      exact lt_min (by linarith) (by linarith)
    obtain ⟨c, hc, i, j, Q, hQ, hx', hy', hz', hE⟩ := ray_sufficiency hz hh
    refine ⟨c, hc, i, j, Q, hQ, hx', hy', hz', ?_⟩
    change E Q = minInfo Q
    rw [minInfo, hE, hx', hy', hz', min_eq_left]
    rw [← mul_sub, ← mul_sub]
    exact le_min (mul_le_mul_of_nonneg_left (lt_min_iff.mp e).1.le hc.le)
      (mul_le_mul_of_nonneg_left (lt_min_iff.mp e).2.le hc.le)

theorem region_sufficiency {u v : ℝ}
    (h : 0 < u ∧ u < 1 ∧ 1 - min u (1 - u) / 2 < v ∧ v ≤ 1) : ratioRegion u v := by
  obtain ⟨hu, hu', hv, hv'⟩ := h
  have hh : 2 * (1 - v) < min u (1 - u) := by linarith
  obtain ⟨hx, hy⟩ := lt_min_iff.mp hh
  obtain ⟨c, hc, i, j, Q, hQ, h1, h2, h3, he⟩ :=
    ray_sufficiency (sub_nonneg.mpr hv') hh
  have hs : hX Q + hY Q = c := by rw [h1, h2]; ring
  have hm : M Q = hX Q + hY Q - entropy Q id := rfl
  refine ⟨hu, hu', max_le (by linarith) (by linarith), hv', i, j, Q, hQ,
    by linarith, ?_, ?_, he⟩
  · rw [hs, h1, mul_div_cancel_left₀ _ hc.ne']
  · rw [hs, div_eq_iff hc.ne']
    linarith

end Ratios

open Ratios

theorem triple_ratios : Statements.TripleRatios := by
  refine ⟨fun _ _ _ hz h => ⟨minimum_necessity h, minimum_sufficiency hz h⟩,
    fun _ _ _ hz => ⟨ray_necessity hz, ray_sufficiency hz.le⟩,
    fun _ _ => ⟨region_necessity, region_sufficiency⟩, ?_⟩
  intro x y z hz h t ht hu
  rcases ht.eq_or_lt with he | hp
  · rw [← he]
    exact attainable_zero hz h
  obtain ⟨u, hU, hb⟩ := attainable_symmetric hp
  obtain ⟨htz, hc⟩ := le_min_iff.mp hu
  have hd := (le_max_iff.mp hc).resolve_left hp.not_ge
  refine attainable_add hU htz ?_ ?_ <;>
    linarith [min_le_left (x - z) (y - z), min_le_right (x - z) (y - z)]

theorem scaled_attainable {x y z t c : ℝ} (ht : 0 ≤ t) (hz : t ≤ z)
    (hs : t < min x y - z) (hc : 8 * log 2 / (min x y - z - t) ≤ c) :
    Attainable (c * x) (c * y) (c * z) (c * t) := by
  have hd := sub_pos.mpr hs
  have hl := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hc0 : 0 < c := lt_of_lt_of_le (by positivity) hc
  rw [div_le_iff₀ hd] at hc
  have hx := mul_le_mul_of_nonneg_left (min_le_left x y) hc0.le
  have hy := mul_le_mul_of_nonneg_left (min_le_right x y) hc0.le
  refine triple_ratios.2.2.2 _ _ _ (mul_nonneg hc0.le (ht.trans hz)) ?_ _
    (mul_nonneg hc0.le ht) (le_min (mul_le_mul_of_nonneg_left hz hc0.le) ?_)
  · exact le_min (by linarith [mul_nonneg hc0.le ht]) (by linarith [mul_nonneg hc0.le ht])
  · apply le_max_of_le_right
    rw [le_sub_iff_add_le, le_min_iff]
    constructor <;> linarith

theorem entropy_ratios : Statements.EntropyRatios := by
  refine ⟨?_, fun _ _ _ _ ht hz hs _ hc => scaled_attainable ht hz hs hc,
    fun _ hs _ ht hu => attainable_field hs ht hu⟩
  intro x y z t
  constructor
  · rintro ⟨c, hc, _, _, P, hP, hx, hy, hm, he⟩
    change E P = c * t at he
    have ht : 0 ≤ t := le_of_mul_le_mul_left (by linarith [E_nonneg P]) hc
    have htz : t ≤ z := le_of_mul_le_mul_left (by linarith [E_le_M hP]) hc
    have hxy : M P = hX P + hY P - entropy P id := rfl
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
    have hz : z ≤ min x y := by
      have hb := Length.E_le_conditional hP
      have hn := E_nonneg P
      exact le_min (le_of_mul_le_mul_left (by linarith) hc)
        (le_of_mul_le_mul_left (by linarith) hc)
    refine ⟨ht, htz, hz, ?_⟩
    rcases ht.eq_or_lt with ht | ht
    · exact Or.inl ht.symm
    have hp : 0 < E P := by rw [he]; exact mul_pos hc ht
    obtain ⟨hu, hv⟩ := Perturbation.strict_conditional hP
    have h₁ := hu (by linarith [Length.E_le_conditional hP])
    have h₂ := hv (by linarith)
    right
    rw [lt_sub_iff_add_lt, lt_min_iff]
    constructor <;> apply lt_of_mul_lt_mul_left _ hc.le <;> linarith
  · rintro ⟨ht, hz', h, h₀ | hs⟩
    · subst t
      refine ⟨1, one_pos, ?_⟩
      simp only [one_mul]
      exact attainable_zero (ht.trans hz') h
    · have hl := Real.log_pos (by norm_num : (1 : ℝ) < 2)
      have hd := sub_pos.mpr hs
      exact ⟨8 * log 2 / (min x y - z - t), by positivity, scaled_attainable ht hz' hs le_rfl⟩

theorem regular_graph_bound : Statements.RegularGraphBound := by
  intro A _ _ D d l hD hr hc hd _ hs h
  have hn : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have hb : ∀ i j, |centered D d i j| ≤ 1 := by
    intro i j
    have hu : d ≤ Fintype.card A := by
      calc
        d = ∑ j, D i j := (hr i).symm
        _ ≤ ∑ _j : A, (1 : ℝ) := sum_le_sum fun j _ => by
          rcases hD i j with e | e <;> simp [e]
        _ = _ := by simp
    have h₀ := div_pos hd hn
    have h₁ := (div_le_one hn).mpr hu
    rw [centered, abs_le]
    rcases hD i j with e | e <;> constructor <;> linarith
  have hh := regular_hypercontractive hr hc hd (sq_nonneg l) h hb hs
  refine ⟨hh, E_eq_of_hypercontractive (law_of_rows ?_ (regular_rows hd hr)) hh⟩
  intro z
  unfold regularLaw
  rcases hD z.1 z.2 with e | e <;> rw [e] <;> positivity

end B0184
