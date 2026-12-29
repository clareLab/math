module

public import B0182.Range.Criteria
public import B0057.Main

@[expose] public section

namespace B0182

open Finset
open scoped BigOperators ComplexConjugate

theorem le_of_strongInverse_primeField (p : ℕ) [Fact p.Prime] (k : ℕ)
    (h : Statements.StrongInverse p k (fun n : ℕ => Fin n → ZMod p)) : k ≤ p + 2 := by
  by_contra hk
  push Not at hk
  have hp := (Fact.out : p.Prime)
  obtain ⟨c, hc, hB⟩ := B0057.strongInverseFailsPrimeField p k (by omega)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hanti : Antitone fun j : ℕ => c / (2 * ((j : ℝ) + 1)) := by
    intro i j hij
    have : (i : ℝ) ≤ j := by exact_mod_cast hij
    exact div_le_div_of_nonneg_left hc.le (by positivity) (by linarith)
  obtain ⟨M, hM⟩ := h ((p : ℝ) ^ (-(3 / 2 : ℝ))) (Real.rpow_pos_of_pos hp0 _)
    (fun j => c / (2 * ((j : ℝ) + 1))) (fun j => div_pos hc (by positivity)) hanti
  obtain ⟨n₀, hn₀⟩ := hB M (1 / 4) (by norm_num)
  obtain ⟨f, hf, -, hgow, H₂, hH₂, hgood₂⟩ := hn₀ n₀ le_rfl
  obtain ⟨H₁, hH₁, hgood₁⟩ := hM n₀ f (fun x => (hf x).le) hgow
  have hN : (Fintype.card (Fin M → Fin n₀ → ZMod p) : ℝ) = (p : ℝ) ^ (n₀ * M) := by
    rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_fin]
    push_cast
    rw [← pow_mul]
  have hN₁ : (Fintype.card (Fin n₀ → ZMod p) : ℝ) ^ M = (p : ℝ) ^ (n₀ * M) := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    push_cast
    rw [← pow_mul]
  obtain ⟨hh, hhm⟩ : (H₁ ∩ H₂).Nonempty := by
    rw [← Finset.card_pos]
    have h1 := Finset.card_union_add_card_inter H₁ H₂
    have h2 := Finset.card_le_univ (H₁ ∪ H₂)
    have h1' : ((H₁ ∪ H₂).card : ℝ) + (H₁ ∩ H₂).card = H₁.card + H₂.card := by
      exact_mod_cast h1
    have h2' : ((H₁ ∪ H₂).card : ℝ) ≤ Fintype.card (Fin M → Fin n₀ → ZMod p) := by
      exact_mod_cast h2
    rw [hN] at h2'
    rw [hN₁] at hH₁
    have hpos : (0 : ℝ) < (p : ℝ) ^ (n₀ * M) := by positivity
    have : (0 : ℝ) < (H₁ ∩ H₂).card := by linarith
    exact_mod_cast this
  obtain ⟨hh₁, hh₂⟩ := Finset.mem_inter.1 hhm
  obtain ⟨j, hj1, hjM, P, hP, F, -, hcorr, hclose⟩ := hgood₁ hh hh₁
  have hlow := hgood₂ hh hh₂ j hj1 hjM P hP hcorr (fun r => F (WithLp.toLp 2 r))
  have hsm : ∀ (a : ZMod p) (v : Fin n₀ → ZMod p), a.val • v = a • v := fun a v => by
    rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
  simp only [hsm] at hclose
  have hjR : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have hlt : c / (2 * ((j : ℝ) + 1)) < c / j :=
    div_lt_div_of_pos_left hc (by linarith) (by linarith)
  linarith [hlow.trans hclose]

end B0182
