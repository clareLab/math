module

public import B0033.Balance.Step

@[expose] public section

namespace B0033

open Matrix
open scoped MatrixOrder ComplexOrder

noncomputable section

variable {m n : ℕ}

theorem Pairs.balance (P : Pairs m n) (hm : 0 < m) {ε : ℝ} (hε : 0 < ε) :
    ∃ g₁ g₂ : GL (Fin n) ℂ,
      (trace (((P.act g₁ g₂).mh - 1) * ((P.act g₁ g₂).mh - 1))).re +
        (trace (((P.act g₁ g₂).mv - 1) * ((P.act g₁ g₂).mv - 1))).re ≤ ε := by
  set S := Set.range fun g : GL (Fin n) ℂ × GL (Fin n) ℂ => (P.act g.1 g.2).pot
  have hne : S.Nonempty := ⟨_, ⟨(1, 1), rfl⟩⟩
  have hbdd : BddAbove S := by
    refine ⟨m * n * Real.log 4, ?_⟩
    rintro _ ⟨g, rfl⟩
    exact Pairs.pot_le _
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hpos : 0 < (m : ℝ) / 6 * ε := by positivity
  obtain ⟨_, ⟨g, rfl⟩, hg⟩ := exists_lt_of_lt_csSup hne (sub_lt_self (sSup S) hpos)
  obtain ⟨h₁, h₂, hstep⟩ := (P.act g.1 g.2).step hm
  refine ⟨g.1, g.2, ?_⟩
  have hle : ((P.act g.1 g.2).act h₁ h₂).pot ≤ sSup S := by
    rw [Pairs.act_act]
    exact le_csSup hbdd ⟨(h₁ * g.1, h₂ * g.2), rfl⟩
  have hlt : (m : ℝ) / 6 * ((trace (((P.act g.1 g.2).mh - 1) * ((P.act g.1 g.2).mh - 1))).re +
      (trace (((P.act g.1 g.2).mv - 1) * ((P.act g.1 g.2).mv - 1))).re) < m / 6 * ε := by
    simp only at hg
    linarith
  exact (lt_of_mul_lt_mul_left hlt (by positivity)).le

end

end B0033
