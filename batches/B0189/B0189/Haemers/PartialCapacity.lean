module

public import B0189.Haemers.PartialTensor
public import B0189.Haemers.CodePower

@[expose] public section

noncomputable section

namespace B0189

open Statements Matrix
open scoped ComplexOrder Kronecker

variable {G H : Graph} {r : ℝ}

theorem HasPartialResolution.bound (h : HasPartialResolution G H r) (hr : 0 < r) :
    r * relativeCapacity ClassicalCohomomorphism haemersBound G ≤ haemersBound H := by
  by_contra! hlt
  rw [mul_comm] at hlt
  have he := (div_lt_iff₀ hr).mpr hlt
  obtain ⟨k, m, C, _, hc, hf, hm⟩ :=
    exists_classicalCode_of_lt (div_nonneg (haemersBound_nonneg H) hr.le) he
  have ht := ((h.power hr.le k).tensor (partialResolution_id C)
    (pow_nonneg hr.le k) zero_le_one).comp_classical hf
  have hle := trace_le_haemersBound ht
  rw [mul_one] at hle
  have hu := (haemersBound_strongProduct_le (strongPower H k) C).trans
    (mul_le_mul_of_nonneg_right (haemersBound_strongPower_le H k) (haemersBound_nonneg C))
  rw [div_pow, div_mul_eq_mul_div, div_lt_iff₀ (pow_pos hr k)] at hm
  exact hm.not_ge (hle.trans hu)

def labelGraph (G H : Graph) (f : Fin H.n → Fin G.n) : Graph where
  n := H.n
  rel y z := f y = f z ∨ (¬ G.rel (f y) (f z) ∧ H.rel y z)
  refl _ := Or.inl rfl
  symm _ _ := Or.imp Eq.symm fun h => ⟨fun hz => h.1 (G.symm _ _ hz), H.symm _ _ h.2⟩

theorem partialResolution_of_packing (f : Fin H.n → Fin G.n) {x : ℝ}
    (hx : x ∈ tracialPackingValues (labelGraph G H f)) :
    HasPartialResolution G H (1 - (G.n - x)) := by
  obtain ⟨A, _, τ, P, hp, ho, rfl⟩ := hx
  let Q := fun i y => if f y = i then P y else 0
  have hq : PartialResolution G H Q := by
    refine ⟨fun i y => ?_, fun i y z hyz => ?_, fun i j y z hij hyz => ?_⟩
    · unfold Q
      split
      · exact hp _
      · exact ⟨IsIdempotentElem.zero, IsSelfAdjoint.zero _⟩
    · unfold Q
      split_ifs with he he'
      · exact ho _ _ hyz (Or.inl (he.trans he'.symm))
      all_goals simp
    · unfold Q
      split_ifs with he he'
      · subst i j
        exact ho _ _ (fun h => hij (by rw [h]; exact G.refl _)) (Or.inr ⟨hij, hyz⟩)
      all_goals simp
  let a := fun i => ∑ y, (τ.toLinearMap (Q i y)).re
  have hu (i) : a i ≤ 1 := by
    have hid : IsIdempotentElem (∑ y, Q i y) := by
      rw [IsIdempotentElem, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum, Finset.sum_eq_single y]
      · exact (hq.1 i y).isIdempotentElem.eq
      · exact fun z _ hzy => hq.2.1 i y z hzy.symm
      · simp
    simpa only [map_sum, Complex.re_sum] using τ.re_le_one_of_idempotent hid
  have hs : ∑ i, a i = ∑ y, (τ.toLinearMap (P y)).re := by
    unfold a
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Complex.re_sum, ← map_sum]
    simp [Q]
  refine ⟨A, inferInstance, τ, Q, hq, fun i => ?_⟩
  have he := Finset.single_le_sum (f := fun j => 1 - a j)
    (fun j _ => sub_nonneg.mpr (hu j)) (Finset.mem_univ i)
  rw [Finset.sum_sub_distrib, hs, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ,
    Fintype.card_fin] at he
  exact sub_le_comm.mpr he

theorem tracialPackingNumber_le_of_relativeCapacity (f : Fin H.n → Fin G.n)
    (hc : 0 < relativeCapacity ClassicalCohomomorphism haemersBound G) :
    tracialPackingNumber (labelGraph G H f) ≤ (G.n : ℝ) - 1 +
      haemersBound H / relativeCapacity ClassicalCohomomorphism haemersBound G := by
  let c := relativeCapacity ClassicalCohomomorphism haemersBound G
  have hn : (tracialPackingValues (labelGraph G H f)).Nonempty :=
    ⟨_, ℂ, inferInstance, scalarState, fun _ => 0,
      fun _ => ⟨IsIdempotentElem.zero, IsSelfAdjoint.zero _⟩, fun _ _ _ _ => zero_mul _, rfl⟩
  refine csSup_le hn ?_
  intro x hx
  change x ≤ (G.n : ℝ) - 1 + haemersBound H / c
  have h := partialResolution_of_packing (G := G) (H := H) f hx
  by_contra! hlt
  have ht : haemersBound H / c < 1 - (G.n - x) := by linarith
  have hp := (div_nonneg (haemersBound_nonneg H) hc.le).trans_lt ht
  exact ((div_lt_iff₀ hc).mp ht).not_ge (h.bound hp)

theorem tracialPackingNumber_lt_of_relativeCapacity (f : Fin H.n → Fin G.n)
    (hr : haemersBound H < relativeCapacity ClassicalCohomomorphism haemersBound G) :
    tracialPackingNumber (labelGraph G H f) < G.n := by
  have hc := (haemersBound_nonneg H).trans_lt hr
  have hu := (div_lt_iff₀ hc).mpr (show haemersBound H < 1 * _ from by rwa [one_mul])
  exact lt_of_le_of_lt (tracialPackingNumber_le_of_relativeCapacity (H := H) f hc) (by linarith)

end B0189

end
