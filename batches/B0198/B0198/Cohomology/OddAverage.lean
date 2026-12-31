module

public import B0198.Cohomology.OddIndex

public section

namespace B0198.Cohomology

open Filter

variable {G A : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [TotallyDisconnectedSpace G] [AddCommGroup A] [DistribMulAction G A]
  {c : G → G → A}

theorem odd_average (H : Subgroup G) [CompactSpace H]
    (odd : ∀ U : Subgroup H, IsOpen (U : Set H) → Odd U.index)
    {n : ℕ} (ha : ∀ a : A, (2 ^ n : ℕ) • a = 0) (hc : IsTwoCocycle c) :
    ∃ b : G → A, IsLocallyConstant b ∧
      ∀ (g : G) (h : H), b g + g • b h - b (g * h) = c g h := by
  classical
  obtain ⟨U, ou, per⟩ := right_period H hc
  have hm := odd U ou
  have : U.FiniteIndex := ⟨by obtain ⟨m, hm⟩ := hm; omega⟩
  let := U.fintypeQuotientOfFiniteIndex
  let s : H ⧸ U → H := Quotient.out
  have hs (i : H ⧸ U) : (s i : H ⧸ U) = i := Quotient.out_eq' i
  let t (g : G) := ∑ i, c g (s i)
  have ht : IsLocallyConstant t := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro g
    have e (i : H ⧸ U) : IsLocallyConstant (fun x => c x (s i)) :=
      hc.1.comp_continuous (continuous_id.prodMk continuous_const)
    filter_upwards [eventually_all.mpr (fun i => (e i).eventually_eq g)] with x hx
    exact Finset.sum_congr rfl fun i _ => hx i
  let z := Nat.gcdA U.index (2 ^ n)
  refine ⟨fun g => z • t g, ht.comp (fun a => z • a), fun g h => ?_⟩
  have shift (i : H ⧸ U) : c g (s (h • i)) = c g (h * s i : H) := by
    have e : (s (h • i))⁻¹ * (h * s i) ∈ U := by
      apply QuotientGroup.eq.mp
      change (s (h • i) : H ⧸ U) = h • (s i : H ⧸ U)
      rw [hs, hs]
    simpa only [mul_inv_cancel_left] using (per g (s (h • i)) _ e).symm
  have sum : (∑ i, c g (h * s i : H)) = t g :=
    Fintype.sum_bijective (fun i : H ⧸ U => h • i) (MulAction.bijective h)
      _ (fun i => c g (s i)) (fun i => (shift i).symm)
  have e := congrArg (fun f : H ⧸ U → A => ∑ i, f i)
    (funext fun i => hc.2 g h.val (s i))
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    ← Finset.smul_sum] at e
  have card : Fintype.card (H ⧸ U) = U.index := Nat.card_eq_fintype_card.symm
  rw [card] at e
  change U.index • c g h + t (g * h) = g • t h + (∑ i, c g (h * s i : H)) at e
  rw [sum] at e
  rw [smul_comm g z, ← smul_add, ← smul_sub, add_comm, ← e, add_sub_cancel_right]
  exact inverse_odd hm ha _

end B0198.Cohomology
