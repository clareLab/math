module

public import B0194.Rank.BisetMatrix

@[expose] public noncomputable section

namespace B0194.Biset

open Filter Topology MonoidAlgebra
open scoped Classical

universe u

variable {F G I : Type*} [Group F] [Group G] {q : F →* G} {X : Biset.{u} F}
  {S : Finset F} {a : Fin X.n}

omit [Group G] in
def tests (S : Finset F) : Finset F := S.biUnion fun g => S.image fun h => g⁻¹ * h

theorem Good.eq (h : X.Good q (tests S) a) {g t : F} (hg : g ∈ S) (ht : t ∈ S) :
    X.point g a = X.point t a ↔ q g = q t := by
  have he := h (g⁻¹ * t) (Finset.mem_biUnion.mpr ⟨g, hg, Finset.mem_image_of_mem _ ht⟩)
  rw [map_mul, map_inv, Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq,
    map_mul, map_inv, inv_mul_eq_one] at he
  exact eq_comm.trans he

theorem coeff_block (x : MonoidAlgebra ℂ F) (a b : Fin X.n) (k : X.H) :
    (X.block x b a).coeff k =
      ∑ g ∈ x.coeff.support, if X.point g a = (b, k) then x.coeff g else 0 := by
  rw [block, Finsupp.sum, coeff_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun g _ => ?_
  by_cases h : (X.point g a).1 = b <;>
    simp [h, coeff_single, Finsupp.single_apply, Prod.ext_iff]

theorem coeff_domain (x : MonoidAlgebra ℂ F) (y : G) :
    (mapDomain q x).coeff y =
      ∑ g ∈ x.coeff.support, if q g = y then x.coeff g else 0 := by
  change x.coeff.mapDomain q y = _
  rw [Finsupp.mapDomain, Finsupp.sum, Finsupp.finsetSum_apply]
  simp [Finsupp.single_apply]

theorem Good.coeff (h : X.Good q (tests S) a) (x : MonoidAlgebra ℂ F)
    (hx : x.coeff.support ⊆ S) {g : F} (hg : g ∈ S) :
    (X.block x (X.point g a).1 a).coeff (X.point g a).2 = (mapDomain q x).coeff (q g) := by
  rw [coeff_block, Prod.mk.eta, coeff_domain]
  exact Finset.sum_congr rfl fun t ht => if_congr (h.eq (hx ht) hg) rfl rfl

theorem Good.zero (h : X.Good q (tests S) a) (x : MonoidAlgebra ℂ F)
    (hx : x.coeff.support ⊆ S) (he : mapDomain q x = 0) (b : Fin X.n) :
    X.block x b a = 0 := by
  ext k
  by_cases hy : ∃ g ∈ S, X.point g a = (b, k)
  · obtain ⟨g, hg, he'⟩ := hy
    have hc := h.coeff x hx hg
    rw [he', he] at hc
    exact hc
  rw [coeff_block]
  exact Finset.sum_eq_zero fun g hg => ite_eq_right fun e => hy ⟨g, hx hg, e⟩

theorem Approximates.scalarRank_zero {Y : I → Biset.{u} F} {l : Filter I}
    (h : Approximates q Y l) {x : MonoidAlgebra ℂ F} (hx : mapDomain q x = 0) :
    Tendsto (fun i => (Y i).rank.scalarRank x) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h (tests x.coeff.support) (ε / 2) (half_pos hε)] with i hi
  obtain ⟨P, hp, he⟩ := hi
  have hl := (vnRankSylvester (Y i).H).rank_restrictColumns_le_card ((Y i).block x) Pᶜ
  have hm : SylvesterRank.restrictColumns ((Y i).block x) Pᶜ = (Y i).block x := by
    refine Matrix.ext fun b a => ?_
    by_cases ha : a ∈ P
    · simp [SylvesterRank.restrictColumns, ha, (hp a ha).zero x (by exact le_rfl) hx b]
    · simp [SylvesterRank.restrictColumns, ha]
  rw [hm, Finset.card_compl, Fintype.card_fin,
    Nat.cast_sub (by simpa using Finset.card_le_univ P)] at hl
  have hn : (0 : ℝ) < (Y i).n := by exact_mod_cast NeZero.pos _
  have hn' : 0 ≤ (Y i).rank.scalarRank x := (Y i).rank.rank_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hn', scalarRank_eq, div_lt_iff₀ hn]
  linarith [mul_pos hε hn]

end B0194.Biset
