module

public import B0194.Rank.CyclicLowerBound
public import B0194.Rank.CyclicAbsorption

@[expose] public noncomputable section

namespace B0194

open Filter Topology MonoidAlgebra SylvesterRank
open scoped Classical

variable {G E U : Type*} [Group G] [DivisionRing E] [Ring U]
  (φ : MonoidAlgebra E G →+* U) (p : SylvesterRank U)
  {H : Subgroup G} (χ : H →* Multiplicative ℤ)

def cyclicRank {C : Type} [Group C] [Fintype C] (b : Multiplicative ℤ →* C) :
    SylvesterRank (MonoidAlgebra E H) :=
  (p.amplification C).comap (cyclicHom φ χ b)

theorem cyclicRank_lower (T : Finset H) {m n : ℕ} (A : H → Mat E m n)
    (N w : ℕ) (hw : ∀ g ∈ T, (χ g).toAdd.natAbs ≤ w) (hn : 2 * w ≤ N + 1) :
    let a := p.rank ((subgroupSum T A).map φ)
    a - 2 * w * a / (↑(N + 1 : ℕ) : ℝ) ≤
      (cyclicRank φ p χ (cyclicExponent N)).rank (groupMatrix A T) := by
  let a := p.rank ((subgroupSum T A).map φ)
  have he : Fintype.card (Multiplicative (ZMod (N + 1))) = N + 1 :=
    (Fintype.card_congr (cyclicIndex N).symm).trans (Fintype.card_fin _)
  have hl := rank_cyclicHom_lower φ p χ T A N w (N + 1 - 2 * w) hw (by omega)
  rw [Nat.cast_sub hn, Nat.cast_mul, Nat.cast_ofNat] at hl
  change a - _ ≤ p.rankOf (flatten ((groupMatrix A T).map (cyclicHom φ χ (cyclicExponent N)))) /
    Fintype.card (Multiplicative (ZMod (N + 1)))
  rw [he, le_div_iff₀ (by positivity), sub_mul, div_mul_cancel₀ _ (by positivity)]
  dsimp only [a]
  linarith

theorem exists_dominating_cyclicRank :
    ∃ r : SylvesterRank (MonoidAlgebra E H),
      (∀ m n (A : Mat (MonoidAlgebra E H) m n),
        p.rank (A.map (φ.comp (mapDomainRingHom E H.subtype))) ≤ r.rank A) ∧
      ∀ K : Subgroup H, CyclicInvariant r (χ.comp K.subtype) := by
  let N (i : ℕ) := (i + 1).factorial - 1
  have hn (i : ℕ) : N i + 1 = (i + 1).factorial :=
    Nat.sub_add_cancel (Nat.factorial_pos _)
  have ht : Tendsto (fun i => N i + 1) atTop atTop := by
    refine tendsto_atTop_mono (fun i => ?_) tendsto_id
    rw [hn]
    exact (Nat.le_succ i).trans (Nat.self_le_factorial _)
  let ω := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨r, hr⟩ := SylvesterRank.exists_limit ω (fun i => cyclicRank φ p χ (cyclicExponent (N i)))
  refine ⟨r, ?_, ?_⟩
  · intro m n M
    obtain ⟨T, A, rfl⟩ := exists_groupMatrix M
    let w := T.sup fun g => (χ g).toAdd.natAbs
    let a := p.rank ((subgroupSum T A).map φ)
    have hlim : Tendsto (fun i => a - 2 * w * a / (↑(N i + 1 : ℕ) : ℝ)) atTop (𝓝 a) := by
      simpa only [sub_zero, Function.comp_def] using (tendsto_const_nhds (x := a)).sub
        ((tendsto_const_nhds (x := 2 * w * a)).div_atTop (tendsto_natCast_atTop_atTop.comp ht))
    have ha : p.rank ((groupMatrix A T).map (φ.comp (mapDomainRingHom E H.subtype))) = a := by
      rw [show a = p.rank ((subgroupSum T A).map φ) from rfl, subgroupSum_eq]
      rfl
    rw [ha]
    refine le_of_tendsto_of_tendsto (hlim.mono_left (Ultrafilter.of_le atTop)) (hr m n _) ?_
    apply (Ultrafilter.of_le atTop)
    filter_upwards [ht.eventually (eventually_ge_atTop (2 * w))] with i hi
    exact cyclicRank_lower φ p χ T A _ w
      (fun _ hg => Finset.le_sup (f := fun g => (χ g).toAdd.natAbs) hg) hi
  intro K D _ _ c T m n A l s e f
  refine tendsto_nhds_unique (hr l s _) (((hr m n (subgroupSum T A)).const_mul
    (Fintype.card D : ℝ)).congr' ?_)
  apply (Ultrafilter.of_le atTop)
  filter_upwards [eventually_ge_atTop (Fintype.card D)] with i hi
  obtain ⟨u, hu⟩ := exists_cyclic_factor c (N i)
    (by rw [hn]; exact Nat.dvd_factorial Fintype.card_pos (hi.trans (Nat.le_succ _)))
  exact (cyclicInvariant_amplification _ c φ p χ u hu K T m n A l s e f).symm

end B0194
