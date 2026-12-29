module

public import B0184.Lists.Recovery

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

namespace PositionLists

variable {m : ℕ} (g : PositionLists m) {p : ℝ}

theorem deficit_flags (hm : 0 < m) (h0 : 0 < p) (h1 : p < 1) :
    p ^ 2 * (g.deficit - (1 + 4 * log 2)) ≤
      mutualInfo (g.flagWeight p) g.u g.v -
        costTOf (g.flagWeight p) g.u g.v g.firstRecord g.secondRecord := by
  have hp : p ∈ Set.Icc (0 : ℝ) 1 := ⟨h0.le, h1.le⟩
  have hu := g.entropy_strings_ge hp hm
  have hx := g.entropy_pair_strings hp hm
  have hca := g.entropy_strings_record hp g.A g.left
  have hcb : entropy (g.flagWeight p) (fun z => (g.u z, g.v z, g.secondRecord z)) =
      binEntropy p + p * binEntropy p + m * log 2 +
        p * (1 - p) * entropy g.μ g.B +
        p ^ 2 * (entropy g.μ (fun ω => (g.S ω, g.B ω)) - log 2) := by
    rw [g.entropy_exchange hp]
    simp only [v_exchange]
    exact g.entropy_strings_record hp g.B g.right
  have ha := g.entropy_string_record_le hp g.A g.left g.u (fun _ _ => rfl)
  have ha' := g.entropy_v_record_le hp g.A g.left (fun _ h => (mem_left_right g h).1)
  have hb : entropy (g.flagWeight p) (fun z => (g.u z, g.secondRecord z)) ≤
      m * log 2 + (binEntropy p + p * entropy g.μ g.B) := by
    rw [g.entropy_exchange hp]
    exact g.entropy_string_record_le hp g.B g.right g.u (fun _ _ => rfl)
  have hb' : entropy (g.flagWeight p) (fun z => (g.v z, g.secondRecord z)) ≤
      m * log 2 + (binEntropy p + p * entropy g.μ g.B) := by
    rw [g.entropy_exchange hp]
    simp only [v_exchange]
    exact g.entropy_v_record_le hp g.B g.right (fun _ h => (mem_left_right g h).2)
  have hr := g.entropy_records hp
  unfold records firstRecord at hr
  simp only [costTOf, condMutualInfo, mutualInfo, firstRecord, deficit,
    entropy_uniform_fin hm g.uniform]
  linarith only [hu, hx, hca, hcb, ha, ha', hb, hb', hr, entropy_flags_ge h0 h1]

end PositionLists

end B0184
