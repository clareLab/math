module

public import B0189.Haemers.Elimination

@[expose] public section

noncomputable section

namespace B0189

open Statements Matrix
open scoped ComplexOrder Kronecker

open Polynomial

namespace PolynomialRank

variable {G : Graph} {m n h r : ℕ}

structure OrthogonalFamily (G : Graph) (m n h r : ℕ) where
  U : Rows (Fin G.n) m n
  V : Rows (Fin G.n) m n
  p : Fin r → Fin G.n
  A : Fin r → Fin n → ℂ[X]
  B : Fin r → Fin n → ℂ[X]
  decomposition : HasDecomposition h r (pairing U V)
  edge : ∀ v w, v ≠ w → G.rel v w → ∀ i j, X ^ (h + 1) ∣ U v i ⬝ᵥ V w j
  left : ∀ i w, G.rel (p i) w → ∀ j, X ^ (h + 1) ∣ A i ⬝ᵥ V w j
  right : ∀ j v, G.rel v (p j) → ∀ i, X ^ (h + 1) ∣ U v i ⬝ᵥ B j
  diagonal : ∀ i, ∃ d ≤ h, ∃ q, A i ⬝ᵥ B i = X ^ d * q ∧ constantCoeff q ≠ 0
  offDiagonal : ∀ i j, i ≠ j → G.rel (p i) (p j) → X ^ (h + 1) ∣ A i ⬝ᵥ B j

theorem OrthogonalFamily.extend (F : OrthogonalFamily G m n h r) (hr : r < m) :
    Nonempty (OrthogonalFamily G m n h (r + 1)) := by
  obtain ⟨d, v, a, b, q, hd, hp, hq, hv⟩ := exists_pivot F.decomposition hr
  choose t ht using fun i => hv i b
  choose s hs using fun j => hv a j
  let U := eliminate F.U v a q t
  let V := eliminate F.V v b q s
  refine ⟨⟨U, V, Fin.cons v F.p, Fin.cons (F.U v a) F.A, Fin.cons (F.V v b) F.B,
    eliminate_decomposition F.decomposition hq hp ht hs, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro w z hwz he i j
    exact eliminate_left (fun k => eliminate_right (F.edge w z hwz he k) j) i
  · intro i
    refine Fin.cases ?_ (fun k => ?_) i
    · intro w hw j
      change G.rel v w at hw
      change X ^ (h + 1) ∣ F.U v a ⬝ᵥ V w j
      by_cases hwv : v = w
      · subst w
        rw [dotProduct_comm, show V v j ⬝ᵥ F.U v a = 0 from
          eliminate_orthogonal ((dotProduct_comm _ _).trans hp)
            (fun l => (dotProduct_comm _ _).trans (hs l)) j]
        exact dvd_zero _
      · exact eliminate_right (F.edge v w hwv hw a) j
    · simp only [Fin.cons_succ]
      exact fun w hw j => eliminate_right (F.left k w hw) j
  · intro j
    refine Fin.cases ?_ (fun k => ?_) j
    · intro w hw i
      change G.rel w v at hw
      change X ^ (h + 1) ∣ U w i ⬝ᵥ F.V v b
      by_cases hwv : w = v
      · subst w
        rw [show U v i ⬝ᵥ F.V v b = 0 from eliminate_orthogonal hp ht i]
        exact dvd_zero _
      · exact eliminate_left (fun l => F.edge w v hwv hw l b) i
    · simp only [Fin.cons_succ]
      exact fun w hw i => eliminate_left (F.right k w hw) i
  · intro i
    refine Fin.cases ?_ (fun k => ?_) i
    · exact ⟨d, hd, q, hp, hq⟩
    · simpa only [Fin.cons_succ] using F.diagonal k
  · intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp only [Fin.cons_succ, Fin.cons_zero]
    · exact fun hn => (hn rfl).elim
    · exact fun _ he => F.right _ _ he a
    · exact fun _ he => F.left _ _ he b
    · exact fun hn he => F.offDiagonal _ _ (fun hij => hn (congrArg Fin.succ hij)) he

theorem OrthogonalFamily.complete (F : OrthogonalFamily G m n h 0) :
    Nonempty (OrthogonalFamily G m n h m) := by
  suffices ∀ r ≤ m, Nonempty (OrthogonalFamily G m n h r) from this m le_rfl
  intro r
  induction r with
  | zero => exact fun _ => ⟨F⟩
  | succ r ih =>
    intro hr
    obtain ⟨H⟩ := ih (by omega)
    exact H.extend hr

end PolynomialRank

end B0189

end
