module

public import B0194.Rank.WindowImage
public import B0194.Rank.WindowMultiplicity

@[expose] public noncomputable section

namespace B0194

open Module MonoidAlgebra
open scoped Classical

variable {H Q E C : Type*} [Group H] [Group Q] [DivisionRing E] [Group C]
  (q : H →* Q) (t : H →* C) {m n : ℕ} (A : Mat (MonoidAlgebra E H) m n)

theorem coeff_mapDomain_eq_sum (a : MonoidAlgebra E H) (x : Q) :
    (mapDomain q a).coeff x = ∑ g ∈ a.coeff.support, if q g = x then a.coeff g else 0 := by
  have he : mapDomain q a = a.coeff.sum fun g c => single (q g) c := by
    conv_lhs => rw [← sum_coeff_single a]
    change mapDomainRingHom E q _ = _
    rw [map_finsuppSum]
    simp only [mapDomainRingHom_apply, mapDomain_single]
  rw [he, Finsupp.sum, coeff_sum, Finsupp.finsetSum_apply]
  simp only [coeff_single, Finsupp.single_apply]

theorem finiteImageMatrix_zero {S U : Finset Q}
    (hs : ∀ i j g, g ∈ (A i j).coeff.support → ∀ x ∈ S, (q g)⁻¹ * x ∈ U) :
    ∀ i j x y, x ∈ S → y ∉ U → finiteImageMatrix q A (i, x) (j, y) = 0 := by
  intro i j x y hx hy
  rw [finiteImageMatrix, coeff_mapDomain_eq_sum]
  refine Finset.sum_eq_zero fun g hg => ite_eq_right ?_
  intro he
  apply hy
  have h := hs i j g hg x hx
  simpa [he, mul_assoc] using h

theorem finiteImageMatrix_prod_row {S : Finset Q} (b : Q → C)
    (hb : ∀ i j g, g ∈ (A i j).coeff.support → ∀ x ∈ S, b ((q g)⁻¹ * x) = (t g)⁻¹ * b x) :
    ∀ i x, x ∈ S → ∀ c, finiteImageMatrix (q.prod t) A (i, x, c) =
      singleRow b ((b x)⁻¹ * c) (finiteImageMatrix q A (i, x)) := by
  intro i x hx c
  funext ⟨j, y, d⟩
  change (mapDomain (q.prod t) (A i j)).coeff (x * y⁻¹, c * d⁻¹) =
    if (b y)⁻¹ * d = (b x)⁻¹ * c then (mapDomain q (A i j)).coeff (x * y⁻¹) else 0
  rw [coeff_mapDomain_eq_sum, coeff_mapDomain_eq_sum]
  split_ifs with h
  · refine Finset.sum_congr rfl fun g hg => ?_
    have he : q.prod t g = (x * y⁻¹, c * d⁻¹) ↔ q g = x * y⁻¹ := by
      refine ⟨fun h => congrArg Prod.fst h, fun hq => Prod.ext hq ?_⟩
      have hh := hb i j g hg x hx
      simp only [hq, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one] at hh
      change t g = c * d⁻¹
      rw [eq_mul_inv_iff_mul_eq]
      rw [hh, mul_inv_rev, inv_inv, mul_assoc] at h
      exact mul_left_cancel h
    simp only [he]
  · refine Finset.sum_eq_zero fun g hg => ite_eq_right ?_
    intro he
    have hq : q g = x * y⁻¹ := congrArg Prod.fst he
    have ht : t g = c * d⁻¹ := congrArg Prod.snd he
    have hh := hb i j g hg x hx
    simp [hq, ht, mul_assoc] at hh
    exact h (by rw [hh]; simp [mul_assoc])

theorem regularRank_restricted [Fintype Q] {S U : Finset Q}
    (hs : ∀ i j g, g ∈ (A i j).coeff.support → ∀ x ∈ S, (q g)⁻¹ * x ∈ U) :
    (S.card : ℝ) * regularRank (A.map (mapDomain q)) ≤
      finrank E (rowsOn (finiteImageMatrix q A) S) ∧
    (finrank E (rowsOn (finiteImageMatrix q A) S) : ℝ) ≤
      U.card * regularRank (A.map (mapDomain q)) := by
  have he (i j x y g) : finiteImageMatrix q A (i, x * g) (j, y * g) =
      finiteImageMatrix q A (i, x) (j, y) := by simp [finiteImageMatrix, mul_assoc]
  obtain ⟨hl, hu⟩ := finite_window_bounds _ he _ _ (finiteImageMatrix_zero q A hs)
  have hp : (0 : ℝ) < Fintype.card Q := by exact_mod_cast Fintype.card_pos
  change _ * ((rowRank (finiteImageMatrix q A) : ℝ) / Fintype.card Q) ≤ _ ∧
    _ ≤ _ * ((rowRank (finiteImageMatrix q A) : ℝ) / Fintype.card Q)
  rw [← mul_div_assoc, div_le_iff₀ hp, ← mul_div_assoc, le_div_iff₀ hp,
    mul_comm (finrank E (rowsOn (finiteImageMatrix q A) S) : ℝ)]
  exact_mod_cast And.intro hl hu

end B0194
