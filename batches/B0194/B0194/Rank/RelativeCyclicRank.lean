module

public import B0194.Rank.CyclicDomination

@[expose] public noncomputable section

namespace B0194

open Filter Topology MonoidAlgebra SylvesterRank
open scoped Classical

variable {G E U : Type*} [Group G] [DivisionRing E] [Ring U]
  (φ : MonoidAlgebra E G →+* U) (p : SylvesterRank U)
  {H : Subgroup G} (χ : H →* Multiplicative ℤ)

theorem cyclicRank_of_trivial_restriction {C : Type} [Group C] [Fintype C]
    (b : Multiplicative ℤ →* C) {L : Type*} [Group L] (j : L →* H) (hj : ∀ t, χ (j t) = 1)
    {m n : ℕ} (A : Mat (MonoidAlgebra E L) m n) :
    (cyclicRank φ p χ b).rank (A.map (mapDomain j)) =
      p.rank ((A.map (mapDomain j)).map (φ.comp (mapDomainRingHom E H.subtype))) := by
  let ψ := φ.comp (mapDomainRingHom E H.subtype)
  have he (z : MonoidAlgebra E L) (x y : C) :
      cyclicHom φ χ b (mapDomain j z) x y =
        if x = y then ψ (mapDomain j z) else 0 := by
    induction z using MonoidAlgebra.induction_linear with
    | zero => simp
    | add z w hz hw =>
      rw [mapDomain_add, map_add, Matrix.add_apply, hz, hw, map_add]
      split <;> simp
    | single t a =>
      rw [mapDomain_single, cyclicHom_single, hj, map_one, one_mul, eq_comm (a := y)]
      simp [ψ]
  let e := Fintype.equivFin C
  let M := A.map (mapDomain j)
  have h : flatten (M.map (cyclicHom φ χ b)) =
      (Matrix.blockDiagonal fun _ : Fin (Fintype.card C) => M.map ψ).submatrix
        (Equiv.prodCongr (Equiv.refl _) e) (Equiv.prodCongr (Equiv.refl _) e) := by
    refine Matrix.ext fun ⟨i, x⟩ ⟨k, y⟩ => ?_
    change cyclicHom φ χ b (mapDomain j (A i k)) x y =
      if e x = e y then ψ (mapDomain j (A i k)) else 0
    simp only [he, e.injective.eq_iff]
  change p.rankOf (flatten (M.map (cyclicHom φ χ b))) / Fintype.card C = p.rank (M.map ψ)
  rw [h, p.rankOf_submatrix_equiv, p.rankOf_blockDiagonal, p.rankOf_fin,
    mul_div_cancel_left₀ _ (by exact_mod_cast Fintype.card_ne_zero)]

theorem exists_relative_cyclicRank {L : Type*} [Group L] (j : L →* H)
    (hj : ∀ t, χ (j t) = 1) :
    ∃ r : SylvesterRank (MonoidAlgebra E H),
      (∀ m n (A : Mat (MonoidAlgebra E H) m n),
        p.rank (A.map (φ.comp (mapDomainRingHom E H.subtype))) ≤ r.rank A) ∧
      (∀ m n (A : Mat (MonoidAlgebra E L) m n), r.rank (A.map (mapDomain j)) =
        p.rank ((A.map (mapDomain j)).map (φ.comp (mapDomainRingHom E H.subtype)))) ∧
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
  refine ⟨r, ?_, ?_, ?_⟩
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
  · intro m n A
    refine tendsto_nhds_unique (hr m n _) (tendsto_const_nhds.congr' ?_)
    exact Eventually.of_forall fun i =>
      (cyclicRank_of_trivial_restriction φ p χ (cyclicExponent (N i)) j hj A).symm
  intro K D _ _ c T m n A l s e f
  refine tendsto_nhds_unique (hr l s _) (((hr m n (subgroupSum T A)).const_mul
    (Fintype.card D : ℝ)).congr' ?_)
  apply (Ultrafilter.of_le atTop)
  filter_upwards [eventually_ge_atTop (Fintype.card D)] with i hi
  obtain ⟨u, hu⟩ := exists_cyclic_factor c (N i)
    (by rw [hn]; exact Nat.dvd_factorial Fintype.card_pos (hi.trans (Nat.le_succ _)))
  exact (cyclicInvariant_amplification _ c φ p χ u hu K T m n A l s e f).symm

end B0194
