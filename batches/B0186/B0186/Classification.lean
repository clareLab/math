module

public import B0186.Obstruction
public import B0186.Transfer

public section

namespace B0186

open Statements

universe u

variable {S : Type} {R : Set (FreeGroup S)} {F : Type*} [Field F]

theorem rankGap_pos : 0 < rankGap := by
  unfold rankGap
  positivity

theorem quantitative_classification : QuantitativeClassification.{u} := by
  intro V _ G S _ R hR he
  obtain ⟨e⟩ := he
  obtain ⟨a, b, K, H, L, h, g⟩ := substitutions hR (finite_rels G) e
  refine ⟨⟨a, b, K, H, L, h, g⟩, ?_⟩
  intro a b K H L h g
  have hk := h.1
  refine ⟨?_, ?_⟩
  · intro hm ε hε
    have hh := h.2.1
    obtain ⟨hp, ht⟩ := matching_repair.{u} (ε / (2 * H)) (by positivity)
    exact ⟨div_pos (lt_min (half_pos hε) hp) (Nat.cast_pos.mpr hk),
      fun k _ => transfer_admissible h false hε hp (ht V G hm k).1⟩
  · intro hm flex c hc hcl δ hd N
    have hl := loss_pos flex g.2.1
    let θ := 1 - c * loss flex L / rankGap
    have hr := rankGap_pos
    have hp : 0 < θ := sub_pos.mpr ((div_lt_one hr).mpr
      ((lt_div_iff₀ (by positivity)).mp hcl))
    have ht : θ < 1 := sub_lt_self _ (by positivity)
    have hθ : (1 - θ) * rankGap / loss flex L = c := by
      unfold θ
      rw [sub_sub_cancel, div_mul_cancel₀ _ hr.ne', mul_div_cancel_right₀ _ (by positivity)]
    obtain ⟨n, A, hn, hA⟩ := graph_examples.{u} hm
      (min δ (θ * rankGap) / K) (div_pos (lt_min hd (mul_pos hp hr)) (by positivity)) N
    refine ⟨n, substTuple a A, hn, ?_⟩
    intro k _ _
    obtain ⟨hsmall, hfar⟩ := hA k
    have f : separated (rels G) (mapped (algebraMap ℚ k) A) rankGap :=
      fun m B hb => hfar m (fun i => (B i).val) ((exact_edges B).mp hb)
    have tr := transfer_far g (Nat.zero_lt_of_lt hn) hd hr hp ht hsmall f
    have gap := tr.2 flex
    rw [hθ] at gap
    rw [map_subst]
    exact ⟨tr.1, gap⟩

theorem flexible_of_fixed (h : stable F R false) : stable F R true := by
  intro ε he
  obtain ⟨δ, hd, hu⟩ := h ε he
  refine ⟨δ, hd, ?_⟩
  intro n hn A hA
  obtain ⟨m, B, hp, -, hb, hc⟩ := hu n hn A hA
  exact ⟨m, B, hp, Or.inl rfl, hb, hc⟩

theorem unstable_of_far {c : ℝ} (hc : 0 < c)
    (h : ∀ δ : ℝ, 0 < δ → ∃ (n : ℕ) (A : S → UnitMat F n),
      0 < n ∧ defectLt R A δ ∧ separated R A c) (flex : Bool) : ¬ stable F R flex := by
  intro hs
  obtain ⟨δ, hd, hu⟩ := hs c hc
  obtain ⟨n, A, hn, ha, hf⟩ := h δ hd
  obtain ⟨m, B, -, -, hb, he⟩ := hu n hn A ha
  obtain ⟨s, hl⟩ := hf m B hb
  exact (he s).not_ge hl

theorem rank_classification : RankClassification.{u} := by
  intro V _ G S _ R hR he k _ _
  obtain ⟨⟨a, b, K, H, L, h, g⟩, bounds⟩ := quantitative_classification.{u} V G S R hR he
  obtain ⟨hp, hn⟩ := bounds a b K H L h g
  have pos (hm : matching G) : stable k R false := by
    intro ε hε
    obtain ⟨hd, hu⟩ := hp hm ε hε
    exact ⟨_, hd, hu k⟩
  have neg (hs : stable k R true) : matching G := by
    by_contra hm
    have hr := rankGap_pos
    have hc : 0 < rankGap / (L + 1) := by positivity
    refine unstable_of_far (half_pos hc) ?_ true hs
    intro δ hd
    obtain ⟨n, A, h, hA⟩ := hn hm true _ (half_pos hc) (half_lt_self hc) δ hd 0
    exact ⟨n, _, h, (hA k).1, fun m B => (hA k).2 m B (Or.inl rfl)⟩
  exact ⟨⟨pos, fun h => neg (flexible_of_fixed h)⟩,
    ⟨fun h => flexible_of_fixed (pos h), neg⟩⟩

theorem graph_presentation_criterion : GraphPresentationCriterion.{u} := by
  intro V G
  refine ⟨?_, fun h δ hd N => graph_examples h δ hd N⟩
  intro k _ _ flex
  constructor
  · intro hm
    have hs : stable k (rels G) false := by
      intro ε he
      obtain ⟨hp, ht⟩ := matching_repair.{u} ε he
      exact ⟨_, hp, (ht V G hm k).1⟩
    cases flex
    · exact hs
    · exact flexible_of_fixed hs
  · intro hs
    by_contra hm
    refine unstable_of_far rankGap_pos ?_ flex hs
    intro δ hd
    obtain ⟨n, A, hn, hA⟩ := graph_examples.{u} hm δ hd 0
    obtain ⟨hd', hf⟩ := hA k
    exact ⟨n, _, hn, hd', fun m B hb =>
      hf m (fun i => (B i).val) ((exact_edges B).mp hb)⟩

end B0186
