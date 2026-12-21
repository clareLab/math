module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix

@[expose] public section

open Finset

namespace B0035.Statements

section

variable {V W : Type*} [Fintype V] [Fintype W]

noncomputable def costPerm (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj]
    [DecidableRel H.Adj] (π : V ≃ W) : ℝ :=
  ∑ v, ∑ v', |G.adjMatrix ℝ v v' - H.adjMatrix ℝ (π v) (π v')|

noncomputable def deltaEd (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj]
    [DecidableRel H.Adj] : ℝ :=
  (⨅ π : V ≃ W, costPerm G H π) / (Fintype.card V : ℝ) ^ 2

def IsCoupling (Q : Matrix V W ℝ) : Prop :=
  (∀ v w, 0 ≤ Q v w) ∧ (∀ v, ∑ w, Q v w = 1 / Fintype.card V) ∧
    (∀ w, ∑ v, Q v w = 1 / Fintype.card W)

noncomputable def costOT (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj]
    [DecidableRel H.Adj] (Q : Matrix V W ℝ) : ℝ :=
  ∑ v, ∑ v', ∑ w, ∑ w', |G.adjMatrix ℝ v v' - H.adjMatrix ℝ w w'| * Q v w * Q v' w'

noncomputable def deltaOT (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj]
    [DecidableRel H.Adj] : ℝ :=
  ⨅ Q : {Q : Matrix V W ℝ // IsCoupling Q}, costOT G H Q.1

end

def graphG (n a : ℕ) : SimpleGraph (ZMod n) where
  Adj i j := i ≠ j ∧ (i + j + 1).val < a
  symm := ⟨fun i j h => ⟨h.1.symm, by rw [add_comm j i]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def graphH (n a : ℕ) : SimpleGraph (ZMod n) where
  Adj u v := u ≠ v ∧ (u + v).val < a
  symm := ⟨fun u v h => ⟨h.1.symm, by rw [add_comm v u]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance decAdjG (n a : ℕ) : DecidableRel (graphG n a).Adj := fun i j =>
  inferInstanceAs (Decidable (i ≠ j ∧ (i + j + 1).val < a))

instance decAdjH (n a : ℕ) : DecidableRel (graphH n a).Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧ (u + v).val < a))

def blowup {V : Type*} (G : SimpleGraph V) (b : ℕ) : SimpleGraph (V × Fin b) where
  Adj x y := G.Adj x.1 y.1
  symm := ⟨fun _ _ h => G.adj_symm h⟩
  loopless := ⟨fun _ h => G.irrefl h⟩

instance decAdjBlowup {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (b : ℕ) :
    DecidableRel (blowup G b).Adj := fun x y => inferInstanceAs (Decidable (G.Adj x.1 y.1))

noncomputable section

def qp (n : ℕ) (p : ℝ) : Matrix (ZMod n) (ZMod n) ℝ :=
  fun i u => (if u = i then 1 - p else 0) + (if u = i + 1 then p else 0)

def eta (b : ℕ) : ℝ := if Odd b then 1 / (b : ℝ) else 0

end

/-- R0079 Edit distance can exceed its optimal-transport relaxation by a factor of 3/2 − ε for
  every ε > 0: for simple graphs G and H on finite vertex sets V and W of the same size N,
  with 0/1 adjacency matrices A_G and A_H, the edit cost of a bijection π from V to W is the number
  of ordered pairs (v, v′) of vertices of G with A_G(v, v′) ≠ A_H(πv, πv′), and the edit distance
  δ_ed(G, H) is the least edit cost, an infimum over the nonempty finite set of bijections, divided
  by N²; a fractional alignment is a matrix Q indexed by V × W with nonnegative entries and with
  every row sum and every column sum equal to 1/N, and the optimal-transport distance δ_ed^OT(G, H)
  is the infimum, over the nonempty set of fractional alignments Q, of the sum over
  v, v′ in V and w, w′ in W of |A_G(v, v′) − A_H(w, w′)| Q(v, w) Q(v′, w′); then for every ε > 0
  there are simple graphs G and H on one finite vertex set with δ_ed^OT(G, H) > 0 and
  δ_ed(G, H) ≥ (3/2 − ε) δ_ed^OT(G, H); explicitly, for natural numbers n ≥ 1 and a let G(n, a)
  and H(n, a) be the simple graphs on Z/n in which distinct i and j are adjacent exactly when the
  representative in {0, …, n − 1} of i + j + 1, respectively of i + j, is less than a;
  for every m ≥ 1, with n = 6m + 2 and a = 2m + 1, the graphs G = G(n, a) and H = H(n, a) satisfy
  2n − 256n/log₂ n ≤ n² δ_ed(G, H) ≤ 2n − 2, 2 ≤ n² δ_ed^OT(G, H) ≤ 8m + 2, δ_ed^OT(G, H) > 0 and
  δ_ed(G, H) ≥ (3/2 − 256/log₂ n) δ_ed^OT(G, H), and for the matrix Q
  with Q(i, i) = Q(i, i + 1) = 1/(2n) for every i and all other entries 0 the sum defining
  δ_ed^OT(G, H), evaluated at Q, equals (8m + 2)/n² -/
def ThreeHalvesGap : Prop :=
  (∀ ε : ℝ, 0 < ε →
    ∃ (V : Type) (_ : Fintype V) (G H : SimpleGraph V) (_ : DecidableRel G.Adj)
      (_ : DecidableRel H.Adj),
      0 < deltaOT G H ∧ (3 / 2 - ε) * deltaOT G H ≤ deltaEd G H) ∧
  ∀ (n a : ℕ) [NeZero n] (m : ℕ), 1 ≤ m → n = 6 * m + 2 → a = 2 * m + 1 →
    (2 * (n : ℝ) - 256 * n / Real.logb 2 n ≤ (n : ℝ) ^ 2 * deltaEd (graphG n a) (graphH n a) ∧
      (n : ℝ) ^ 2 * deltaEd (graphG n a) (graphH n a) ≤ 2 * n - 2) ∧
    (2 ≤ (n : ℝ) ^ 2 * deltaOT (graphG n a) (graphH n a) ∧
      (n : ℝ) ^ 2 * deltaOT (graphG n a) (graphH n a) ≤ 8 * m + 2 ∧
      (n : ℝ) ^ 2 * costOT (graphG n a) (graphH n a) ((1 / (n : ℝ)) • qp n (1 / 2)) =
        8 * m + 2) ∧
    0 < deltaOT (graphG n a) (graphH n a) ∧
    (3 / 2 - 256 / Real.logb 2 n) * deltaOT (graphG n a) (graphH n a) ≤
      deltaEd (graphG n a) (graphH n a)

/-- R0080 Up to 256n/log₂ n, n² times the optimal-transport distance of two graphs G(n, a) and
  H(n, a) on Z/n is n + a, and n² times the edit distance of their b-fold blow-ups is
  n + a + (n − a)/b² for odd b and n + a for even b ≥ 2, for even n ≥ 4 and odd a in [n/3, n/2]: for
  simple graphs G and H on finite vertex sets V and W of the same size N, with 0/1 adjacency
  matrices A_G and A_H, the edit cost of a bijection π from V to W is the number of ordered pairs
  (v, v′) of vertices of G with A_G(v, v′) ≠ A_H(πv, πv′), the edit distance δ_ed(G, H) is the least
  edit cost, an infimum over the nonempty finite set of bijections, divided by N², and the
  optimal-transport distance δ_ed^OT(G, H) is the infimum, over the nonempty set of matrices Q
  indexed by V × W with nonnegative entries and with every row sum and every column sum equal to
  1/N, of the sum over v, v′ in V and w, w′ in W of |A_G(v, v′) − A_H(w, w′)| Q(v, w) Q(v′, w′); for
  b ≥ 1 the b-fold blow-up G^(b) of G is the graph on V × {0, …, b − 1} in which (v, s) and (v′, s′)
  are adjacent exactly when v and v′ are adjacent in G; for natural numbers n ≥ 1 and a let G(n, a)
  and H(n, a) be the simple graphs on Z/n in which distinct i and j are adjacent exactly when the
  representative in {0, …, n − 1} of i + j + 1, respectively of i + j, is less than a, and let
  η_b = 1/b for odd b and η_b = 0 for even b; then for every even n ≥ 4, every odd a with n ≤ 3a and
  2a ≤ n and every b ≥ 1, n + a + (n − a)η_b² − 256n/log₂ n ≤ n² δ_ed(G(n, a)^(b), H(n, a)^(b))
  ≤ n + a − 1 + (n − a − 1)η_b²
  and n + a − 256n/log₂ n ≤ n² δ_ed^OT(G(n, a), H(n, a)) ≤ n + a − 1 -/
def BlowupParity : Prop :=
  ∀ (n a b : ℕ) [NeZero n], 4 ≤ n → Even n → Odd a → n ≤ 3 * a → 2 * a ≤ n → 1 ≤ b →
    ((n : ℝ) + a + (n - a) * eta b ^ 2 - 256 * n / Real.logb 2 n ≤
        (n : ℝ) ^ 2 * deltaEd (blowup (graphG n a) b) (blowup (graphH n a) b) ∧
      (n : ℝ) ^ 2 * deltaEd (blowup (graphG n a) b) (blowup (graphH n a) b) ≤
        n + a - 1 + (n - a - 1) * eta b ^ 2) ∧
    ((n : ℝ) + a - 256 * n / Real.logb 2 n ≤ (n : ℝ) ^ 2 * deltaOT (graphG n a) (graphH n a) ∧
      (n : ℝ) ^ 2 * deltaOT (graphG n a) (graphH n a) ≤ n + a - 1)

end B0035.Statements
