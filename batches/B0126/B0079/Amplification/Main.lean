module

public import B0079.Amplification.Sequence
public import B0079.Biaffine.Base
public import B0079.Code.Composition

@[expose] public section

namespace B0079

open B0073 Subdivision Amplification

noncomputable section

universe u

theorem exists_code_chain {N₀ : Network} {F : Type*} [Field F]
    {C₀ : List (N₀.Transmission F (N₀.S × Fin 1))} (h₀ : N₀.IsLinearCode Prod.fst C₀)
    (hf : ∀ t ∈ C₀, t.forward = true) (hnd : (C₀.map Network.Transmission.edge).Nodup)
    (G : ℕ → ℕ) : ∀ j, ∃ C : List ((chain N₀ G j).Transmission F ((chain N₀ G j).S × Fin 1)),
      (chain N₀ G j).IsLinearCode Prod.fst C ∧ (C.map Network.Transmission.edge).Nodup
  | 0 => ⟨C₀, h₀, hnd⟩
  | j + 1 => by
    obtain ⟨C, hC, hCn⟩ := exists_code_chain h₀ hf hnd G j
    obtain ⟨CB, hB, hBf, hBn⟩ := Subdivision.exists_code (L := 1) h₀ hf hnd
    exact exists_code_network (g := stepLabel N₀ (chain N₀ G j) (G j)) hB hBf hBn hC hCn

theorem amplification (p : ℕ) (hp : p.Prime) (ε : ℝ) (hε : 0 < ε) :
    ∃ D : Network, D.IsSimple ∧ (∀ e, D.cap e = 1) ∧ Nonempty D.S ∧ FlowBound D ε ∧
      ∀ (F : Type u) [Field F], CharP F p →
        ∃ b : ℕ, 0 < b ∧ Nonempty (ScheduledCode F (toGraphNetwork D) b b) := by
  have := Fact.mk hp
  obtain ⟨N₀, hS, hcap, hE, hcyc, C₀, h₀, hnd, hf⟩ := exists_base_network p
  have hk₀ : 0 < Fintype.card N₀.S := by omega
  have hseg : Fintype.card (Segment N₀ 1) = (Fintype.card N₀.E + Fintype.card N₀.S) * 2 := by
    rw [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = Fintype.card (Segment N₀ 1) / (Fintype.card N₀.S * 11) :=
    ⟨_, rfl⟩
  have hθ1 : θ < 1 := by
    rw [hθ, div_lt_one (by positivity)]
    have : Fintype.card (Segment N₀ 1) < Fintype.card N₀.S * 11 := by omega
    exact_mod_cast this
  have hθ0 : 0 ≤ θ := by
    rw [hθ]
    positivity
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = (1 + θ) / 2 := ⟨_, rfl⟩
  have hθμ : θ ≤ μ := by linarith
  have hμ1 : μ < 1 := by linarith
  have hμ0 : 0 < μ := by linarith
  have hμθ : 0 < μ - θ := by linarith
  choose G hG6 hGb using fun j : ℕ =>
    exists_girth (mul_pos hμθ (pow_pos hμ0 j)) (2 * Fintype.card (Segment N₀ 1) /
      Fintype.card N₀.S)
  have hGb' : ∀ j, 2 * Fintype.card (Segment N₀ 1) / (Fintype.card N₀.S * ((G j : ℝ) - 1)) ≤
      (μ - θ) * μ ^ j := fun j => by
    rw [← div_div]
    exact hGb j
  have hpot : HasPotentialProperty (baseEnds N₀) 6 := by
    have h := hasPotentialProperty_of_girth (ends := baseEnds N₀) (g := 6) (by norm_num)
      fun m c v h => hcyc m c v (isCycle_baseEnds N₀ h)
    push_cast at h
    exact h
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one hε hμ1
  refine ⟨chain N₀ G j, isSimple_chain N₀ hS G j, cap_chain N₀ hcap G j,
    nonempty_chain N₀ (Fintype.card_pos_iff.mp hk₀) G j,
    (flowBound_chain N₀ hpot hk₀ hθ hθμ hG6 hGb' j).mono hj.le, ?_⟩
  intro F _ hF
  obtain ⟨C, hC, hCn⟩ := exists_code_chain h₀ hf hnd G j
  obtain ⟨CK⟩ := Underlying.exists_code_of_list (isSimple_chain N₀ hS G j) C hC
    (fun e => by
      rw [cap_chain N₀ hcap G j e, one_mul]
      exact Network.load_le_one_of_nodup hCn e) (cap_chain N₀ hcap G j)
  let β := Module.finBasisOfFinrankEq (ZMod p) (GaloisField p 14)
    (GaloisField.finrank p (by norm_num : (14 : ℕ) ≠ 0))
  exact ⟨14, by norm_num, ⟨ScheduledCode.map (ZMod.castHom (dvd_refl p) F)
    (ScheduledCode.restrictScalars β CK)⟩⟩

end

end B0079
