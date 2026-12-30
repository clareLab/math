module

public import B0194.Rank.RegularRankLimit
public import B0194.Rank.LeadingCoefficient

@[expose] public noncomputable section

namespace B0194

open Filter Topology MonoidAlgebra
open scoped Classical

universe u v

variable {G E Q C : Type*} [Group G] [DivisionRing E] [Group Q] [Group C]
  {H : Subgroup G} (χ : H →* Multiplicative ℤ) (b : Multiplicative ℤ →* C)
  (T : Finset H) {m n l s : ℕ} (A : H → Mat E m n)
  (e : Fin l ≃ Fin m × C) (f : Fin s ≃ Fin n × C) (q : G →* Q)

def regularProductEquiv {X Y : Type*} (e : X ≃ Y × C) : X × Q ≃ Y × Q × C where
  toFun p := ((e p.1).1, p.2, (e p.1).2)
  invFun r := (e.symm (r.1, r.2.2), r.2.1)
  left_inv p := by simp
  right_inv r := by simp

theorem subgroupSum_eq :
    subgroupSum T A = (groupMatrix A T).map (mapDomain H.subtype) := by
  refine Matrix.ext fun i j => ?_
  change _ = mapDomainRingHom E H.subtype (∑ g ∈ T, single g (A g i j))
  simp only [map_sum, mapDomainRingHom_apply, mapDomain_single, subgroupSum]
  rfl

theorem finiteImageMatrix_cyclicExpansion :
    finiteImageMatrix q (cyclicExpansion χ b T A e f) =
      (finiteImageMatrix ((q.comp H.subtype).prod (b.comp χ)) (groupMatrix A T)).submatrix
        (regularProductEquiv e) (regularProductEquiv f) := by
  refine Matrix.ext fun ⟨i, x⟩ ⟨j, y⟩ => ?_
  let t := (q.comp H.subtype).prod (b.comp χ)
  change (mapDomainRingHom E q (∑ g ∈ T, if b (χ g) * (f j).2 = (e i).2 then
      single g.val (A g (e i).1 (f j).1) else 0)).coeff (x * y⁻¹) =
    (mapDomainRingHom E t (∑ g ∈ T, single g (A g (e i).1 (f j).1))).coeff
      (x * y⁻¹, (e i).2 * (f j).2⁻¹)
  rw [map_sum, map_sum, coeff_sum, coeff_sum, Finsupp.finsetSum_apply, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun g _ => ?_
  have he : t g = (x * y⁻¹, (e i).2 * (f j).2⁻¹) ↔
      q g.val = x * y⁻¹ ∧ b (χ g) * (f j).2 = (e i).2 := by
    rw [Prod.ext_iff, ← eq_mul_inv_iff_mul_eq]
    rfl
  by_cases h : b (χ g) * (f j).2 = (e i).2 <;>
    simp [h, mapDomainRingHom_apply, mapDomain_single, Finsupp.single_apply, he]

theorem regularRank_cyclicExpansion [Fintype Q] [Fintype C] :
    regularRank ((cyclicExpansion χ b T A e f).map (mapDomain q)) =
      Fintype.card C * regularRank ((groupMatrix A T).map
        (mapDomain ((q.comp H.subtype).prod (b.comp χ)))) := by
  let t := (q.comp H.subtype).prod (b.comp χ)
  change (rowRank (finiteImageMatrix q (cyclicExpansion χ b T A e f)) : ℝ) / Fintype.card Q =
    _ * ((rowRank (finiteImageMatrix t (groupMatrix A T)) : ℝ) / Fintype.card (Q × C))
  rw [finiteImageMatrix_cyclicExpansion, rowRank_submatrix_equiv, Fintype.card_prod, Nat.cast_mul]
  have hc : (Fintype.card C : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hq : (Fintype.card Q : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  dsimp only [t]
  field_simp

theorem FiniteQuotientFamily.exists_invariant_regular_limit {G I : Type u} [Group G]
    (P : FiniteQuotientFamily G I) (ω : Ultrafilter I) (h : P.Growing ω)
    (E : Type v) [DivisionRing E] :
    ∃ r : SylvesterRank (MonoidAlgebra E G),
      (∀ a c (M : Mat (MonoidAlgebra E G) a c),
        Tendsto (fun i => regularRank (M.map (mapDomain (P.π i)))) ω (𝓝 (r.rank M))) ∧
      ∀ K : Subgroup G, K ≠ ⊥ → K.FG →
        ∃ ψ : K →* Multiplicative ℤ, Function.Surjective ψ ∧ CyclicInvariant r ψ := by
  obtain ⟨r, hr, ht⟩ := P.exists_cyclic_rank_limit.{u, v, 0} ω E h
  refine ⟨r, hr, fun K hn hg => ?_⟩
  obtain ⟨ψ, hp, hw⟩ := ht K hn hg
  refine ⟨ψ, hp, ?_⟩
  intro B _ _ t S a c M i j p v
  refine tendsto_nhds_unique (hr _ _ (cyclicExpansion ψ t S M p v)) ?_
  rw [subgroupSum_eq]
  have hlim := hw a c (groupMatrix M S) (fun _ => B) (fun _ => t)
  refine (hlim.const_mul (Fintype.card B : ℝ)).congr' (Eventually.of_forall fun x => ?_)
  exact (regularRank_cyclicExpansion ψ t S M p v (P.π x)).symm

end B0194
