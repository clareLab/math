module

public import B0173.Matrix.BandSigning

@[expose] public section

namespace B0173

open Finset Matrix
open scoped ComplexOrder

noncomputable section

variable {F : Type} [Fintype F] [DecidableEq F]

theorem exists_good_signs {ι : Type} [Fintype ι] (bad : ι → Finset (F → Bool))
    (hflip : ∀ i σ, σ ∈ bad i → (fun e => !σ e) ∈ bad i)
    (hcount : ∑ i, ((bad i).card : ℝ) < Fintype.card (F → Bool)) :
    ∃ σ : F → Bool, (∀ i, σ ∉ bad i) ∧ 2 * (univ.filter fun e => σ e = true).card ≤
      Fintype.card F := by
  classical
  have hU : (univ.biUnion bad).card < Fintype.card (F → Bool) := by
    have h1 := card_biUnion_le (s := univ) (t := bad)
    have h2 : ((univ.biUnion bad).card : ℝ) ≤ ∑ i, ((bad i).card : ℝ) := by exact_mod_cast h1
    exact_mod_cast h2.trans_lt hcount
  obtain ⟨σ, -, hσ⟩ := exists_mem_notMem_of_card_lt_card (s := univ.biUnion bad) (t := univ)
    (by rw [card_univ]; exact hU)
  have hgood : ∀ i, σ ∉ bad i := fun i h => hσ (mem_biUnion.2 ⟨i, mem_univ _, h⟩)
  by_cases h : 2 * (univ.filter fun e => σ e = true).card ≤ Fintype.card F
  · exact ⟨σ, hgood, h⟩
  · refine ⟨fun e => !σ e, fun i h' => hgood i ?_, ?_⟩
    · have := hflip i _ h'
      simpa using this
    · have hc := card_filter_add_card_filter_not (s := (univ : Finset F)) (fun e => σ e = true)
      have he : (univ.filter fun e => (!σ e) = true) = univ.filter fun e => ¬ σ e = true := by
        refine filter_congr fun e _ => ?_
        cases σ e <;> simp
      rw [he]
      rw [card_univ] at hc
      omega

variable {m : Type} [Fintype m] [DecidableEq m]

omit [DecidableEq F] in
theorem trace_signedSum_flip_pow (Y : F → Matrix m m ℂ) (σ : F → Bool) (q : ℕ) :
    trace (signedSum Y (fun e => !σ e) ^ (2 * q + 2)) = trace (signedSum Y σ ^ (2 * q + 2)) := by
  rw [signedSum_flip_all, Even.neg_pow ⟨q + 1, by ring⟩]

theorem abs_eigenvalues_lt_of_not_le {S : Matrix m m ℂ} (hS : S.IsHermitian) {η : ℝ}
    (hη : 0 < η) (q : ℕ) (h : ¬ η ^ (2 * q + 2) ≤ (trace (S ^ (2 * q + 2))).re) (k : m) :
    |hS.eigenvalues k| < η :=
  abs_eigenvalues_lt_of_trace_pow_lt hS hη q (not_le.1 h) k

end

end B0173
