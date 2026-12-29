module

public import B0187.Envelope.Completion

@[expose] public section

namespace B0187

noncomputable section

open Statements

universe u

variable {A : Type u} [Ring A]

theorem rank_eq_of_comap_eq (S : Subring (Operator A)) (h₁ : translation 1 ∈ S)
    (h₂ : translation (-1) ∈ S) (hE : parityProjection ∈ S) (hsc : ∀ a, scalar a ∈ S)
    (β : ℕ → A) (hgen : envelopeGenerators β ⊆ S)
    (hS : S ≤ Subring.closure (envelopeGenerators β ∪ Set.range (scalar : A → Operator A)))
    (r r' : RankFunction S) (hr : IsSylvesterRank r) (hr' : IsSylvesterRank r')
    (h : RankFunction.comap ((scalar : A →+* Operator A).codRestrict S hsc) r =
      RankFunction.comap ((scalar : A →+* Operator A).codRestrict S hsc) r') :
    r = r' := by
  classical
  funext a b X
  have key : ∀ ε > 0, r a b X ≤ r' a b X + ε ∧ r' a b X ≤ r a b X + ε := by
    intro ε hε
    set δ : ℝ := ε / (2 * ((a * b : ℕ) + 1)) with hδ
    have hδ0 : 0 < δ := by positivity
    choose m₀ hm₀ using fun p : Fin a × Fin b =>
      eventually_dense_dyadicMap S h₁ h₂ hE hsc β hgen hS (X p.1 p.2) δ hδ0
    set M := Finset.univ.sup m₀
    choose Y hY using fun p : Fin a × Fin b => hm₀ p M (Finset.le_sup (Finset.mem_univ p))
    set Yh : Matrix (Fin a) (Fin b) (Matrix (Fin (2 ^ M)) (Fin (2 ^ M)) A) :=
      Matrix.of fun i j => Y (i, j)
    have hsum : ∀ (s : RankFunction S), IsSylvesterRank s →
        ∑ i, ∑ j, entryRank s (X i j - dyadicMap S h₁ h₂ hE hsc M (Yh i j)) ≤ (a * b) * δ := by
      intro s hs
      calc ∑ i, ∑ j, entryRank s (X i j - dyadicMap S h₁ h₂ hE hsc M (Yh i j))
          ≤ ∑ _i : Fin a, ∑ _j : Fin b, δ :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (hY (i, j) s hs).le
        _ = (a * b) * δ := by simp [Finset.sum_const, mul_assoc]
    have hab : ((a * b : ℕ) : ℝ) * δ ≤ ε / 2 := by
      rw [hδ, mul_div_assoc']
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have hmid : r a b (Yh.map (dyadicMap S h₁ h₂ hE hsc M)) =
        r' a b (Yh.map (dyadicMap S h₁ h₂ hE hsc M)) := by
      rw [rank_map_dyadicMap S h₁ h₂ hE hsc r hr, rank_map_dyadicMap S h₁ h₂ hE hsc r' hr', h]
    have e₁ := hr.rank_le_rank_add_rank_sub X (Yh.map (dyadicMap S h₁ h₂ hE hsc M))
    have e₂ := hr'.rank_le_rank_add_rank_sub (Yh.map (dyadicMap S h₁ h₂ hE hsc M)) X
    have e₃ := hr'.rank_le_rank_add_rank_sub X (Yh.map (dyadicMap S h₁ h₂ hE hsc M))
    have e₄ := hr.rank_le_rank_add_rank_sub (Yh.map (dyadicMap S h₁ h₂ hE hsc M)) X
    rw [hr'.rank_sub_comm] at e₂
    rw [hr.rank_sub_comm] at e₄
    have f₁ := (hr.rank_le_sum_entryRank (X - Yh.map (dyadicMap S h₁ h₂ hE hsc M))).trans
      (hsum r hr)
    have f₂ := (hr'.rank_le_sum_entryRank (X - Yh.map (dyadicMap S h₁ h₂ hE hsc M))).trans
      (hsum r' hr')
    push_cast at hab f₁ f₂
    constructor <;> linarith
  apply le_antisymm
  · exact le_of_forall_pos_le_add fun ε hε => (key ε hε).1
  · exact le_of_forall_pos_le_add fun ε hε => (key ε hε).2

end

end B0187
