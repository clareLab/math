module

public import B0062.Statements.Main
public import NonSoficSlice.Part1

@[expose] public section

namespace B0062

open Statements

theorem sofic_of_isSofic {G : Type*} [Group G] (h : IsSofic G) : SoficGroups.Sofic G := by
  refine ⟨fun F ε hε hε1 => ?_⟩
  obtain ⟨m, σ, hm, hσ1, hmul, hfix⟩ := h F (ε / 2) (by positivity)
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hεm : 0 < ε * m := mul_pos hε hmR
  refine ⟨⟨m, hm, σ, hσ1⟩, ⟨fun g hg k hk => ?_, fun g hg hg1 => ?_⟩⟩
  · have h1 := hmul g hg k hk
    show ((Finset.univ.filter fun x => σ (g * k) x ≠ σ g (σ k x)).card : ℝ) /
      Fintype.card (Fin m) < ε
    rw [Fintype.card_fin, div_lt_iff₀ hmR]
    linarith
  · have h1 := hfix g hg hg1
    have h2 := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin m))) (fun x => σ g x = x)
    rw [Finset.card_univ, Fintype.card_fin] at h2
    have h3 : ((Finset.univ.filter fun x => σ g x = x).card : ℝ) +
        ((Finset.univ.filter fun x => ¬ σ g x = x).card : ℝ) = m := by
      exact_mod_cast h2
    show 1 - ε < ((Finset.univ.filter fun x => ¬ σ g x = x).card : ℝ) / Fintype.card (Fin m)
    rw [Fintype.card_fin, lt_div_iff₀ hmR]
    linarith

end B0062
