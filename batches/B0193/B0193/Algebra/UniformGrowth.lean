module

public import B0193.Algebra.IteratedNorm
public import B0193.Algebra.ScalarImageBound
public import B0193.Algebra.ScalarImages

public section

namespace B0193

open Submodule

theorem uniform_growth : Statements.UniformGrowth := by
  intro p n₀ e B hp M _ _ _ J V hfin hrec R I he hv hd hf hb n hn
  obtain ⟨s, hs, hu⟩ := iterated_norm p n₀ J V hrec hd e
  have hz : Ideal.span {s} • V = ⊥ := eq_bot_iff.mpr (hu.trans he.le)
  have : Finite (M ⧸ (V ⊔ Ideal.span {(p : R)} • (⊤ : Submodule R M))) := hf
  have := hfin n₀ le_rfl
  obtain ⟨hx, hc⟩ := scalar_image_bound (J n₀) V (J (n₀ + e)) s (p : R) hs hz
  obtain ⟨f, hsur⟩ := scalar_image_chain J (fun i => normElement p i)
    (n₀ := n₀ + e) (fun i hi => hrec i (by omega)) n hn
  obtain ⟨g, hg⟩ := quotient_surjection I f hsur
  have hq : Finite (J n ⧸ multiples p R (J n)) := Finite.of_surjective g hg
  have ha : Nat.card (J n ⧸ multiples p R (J n)) ≤ p ^ B :=
    (Nat.card_le_card_of_surjective g hg).trans (hc.trans hb)
  refine ⟨hq, ha, fun hB => ?_⟩
  have : Module.Finite R (J n) := .of_fg (IsNoetherian.noetherian _)
  have h := norm_image_of_rank p n (J n) ((reduction_rank_le p B ha).trans_lt hB)
  have hm := congrArg (Submodule.map (J n).subtype) h
  unfold multiples at hm
  rw [map_smul'', map_smul'', Submodule.map_top, range_subtype] at hm
  have hstep : J (n + 1) = I • J n := (hrec _ (by omega)).trans hm
  have : Finite (M ⧸ (I • J n)) := by
    rw [← hstep]
    exact hfin _ (by omega)
  refine ⟨hstep, ?_⟩
  rw [hstep, ← (card_quotient_smul (J n) I).2]
  exact Nat.mul_le_mul_right _ ha

end B0193
