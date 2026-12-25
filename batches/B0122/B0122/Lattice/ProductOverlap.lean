module

public import B0122.Lattice.ProductState

@[expose] public section

namespace B0122

open B0077 hiding ampliation
open Matrix

variable {L N : ℕ}

theorem mem_qubitsOn_iff {k : ℕ} {Λ X : Finset Site} {q : Qubit k Λ} :
    q ∈ qubitsOn k Λ X ↔ q.1.1 ∈ X := by
  simp [qubitsOn]

variable (bond : Site → Prop) [DecidablePred bond] (p : Qubit (2 * N) (box L) → Fin 2)
  (F : (Fin 6 → Fin 2) → ℂ)

theorem replicaOverlap_latticeVector_qubitsOn (X Y : Finset Site)
    (hpaired : ∀ x : Qubit (2 * N) (box L), IsBondQubit L N x → bond x.1.1 →
      pairedSite L x.1.1 ∉ X ∧ pairedSite L x.1.1 ∉ Y) (a b : ℝ) :
    replicaOverlap (latticeVector L N bond p F) (qubitsOn (2 * N) (box L) X)
        (qubitsOn (2 * N) (box L) Y) a b =
      (∏ x ∈ Finset.univ.filter (fun x => IsBondQubit L N x ∧ bond x.1.1),
        ((((if x.1.1 ∈ X then (1 / 2 : ℝ) else 1) ^ a *
          (if x.1.1 ∈ Y then (1 / 2 : ℝ) else 1) ^ b : ℝ) : ℂ))) *
      replicaOverlap F (Finset.univ.filter fun m => copySite L m ∈ X)
        (Finset.univ.filter fun m => copySite L m ∈ Y) a b ^
          (Finset.univ.filter (IsSiteQubit L N)).card := by
  rw [replicaOverlap_latticeVector, ← Finset.prod_filter_mul_prod_filter_not Finset.univ
    (fun x => IsBondQubit L N x ∧ bond x.1.1)]
  refine congrArg₂ (· * ·) ?_ ?_
  · refine Finset.prod_congr rfl fun x hx => ?_
    have hb := (Finset.mem_filter.1 hx).2
    obtain ⟨hX, hY⟩ := hpaired x hb.1 hb.2
    rw [replicaOverlap_blockFactor_of_bond bond p F hb
      (by rw [mem_qubitsOn_iff]; exact hX) (by rw [mem_qubitsOn_iff]; exact hY)]
    simp only [mem_qubitsOn_iff]
  · rw [← Finset.prod_filter_mul_prod_filter_not _ (IsSiteQubit L N)]
    have h1 : ∏ x ∈ (Finset.univ.filter fun x => ¬ (IsBondQubit L N x ∧ bond x.1.1)).filter
        (fun x => ¬ IsSiteQubit L N x),
        replicaOverlap (blockFactor (blockMap L N) (latticeFactor L N bond p F) x)
          (blockSet (blockMap L N) (qubitsOn (2 * N) (box L) X) x)
          (blockSet (blockMap L N) (qubitsOn (2 * N) (box L) Y) x) a b = 1 := by
      refine Finset.prod_eq_one fun x hx => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact replicaOverlap_blockFactor_of_basis bond p F hx.1 hx.2 _ _ a b
    have h2 : (Finset.univ.filter fun x => ¬ (IsBondQubit L N x ∧ bond x.1.1)).filter
        (IsSiteQubit L N) = Finset.univ.filter (IsSiteQubit L N) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      exact fun hd hb => not_isBondQubit_of_isSiteQubit hd hb.1
    rw [h1, mul_one, h2, ← Finset.prod_const]
    refine Finset.prod_congr rfl fun x hx => ?_
    have hd := (Finset.mem_filter.1 hx).2
    rw [replicaOverlap_blockFactor_of_site bond p F hd]
    congr 1 <;> ext m <;> simp [copyEquiv_apply, mem_qubitsOn_iff, copyQubit]

def siteQubitOfIndex (hL : 1 ≤ L) {n : ℕ} (hn : n < N) : Qubit (2 * N) (box L) :=
  (⟨(45 * (L : ℤ), 50 * (L : ℤ)), copySite_mem hL 0⟩, ⟨2 * n, by omega⟩)

theorem card_filter_isSiteQubit (hL : 1 ≤ L) :
    (Finset.univ.filter (IsSiteQubit L N)).card = N := by
  suffices h : (Finset.range N).card = (Finset.univ.filter (IsSiteQubit L N)).card by
    rw [← h, Finset.card_range]
  refine Finset.card_bij (fun n hn => siteQubitOfIndex hL (Finset.mem_range.1 hn))
    (fun n hn => ?_) (fun n hn n' hn' h => ?_) (fun x hx => ?_)
  · simp [siteQubitOfIndex, IsSiteQubit]
  · have := congrArg (fun q : Qubit (2 * N) (box L) => (q.2 : ℕ)) h
    simp only [siteQubitOfIndex] at this
    omega
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, IsSiteQubit] at hx
    refine ⟨(x.2 : ℕ) / 2, Finset.mem_range.2 (by have := x.2.2; omega), ?_⟩
    refine Prod.ext (Subtype.ext hx.1.symm) (Fin.ext ?_)
    simp only [siteQubitOfIndex]
    omega

end B0122
