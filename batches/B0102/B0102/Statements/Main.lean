module

public import B0035.Statements.Main

@[expose] public section

namespace B0102

open B0035.Statements

def triangleWithIsolatedVertex : SimpleGraph (Fin 4) where
  Adj i j := i ≠ j ∧ i.val < 3 ∧ j.val < 3
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def twoDisjointEdges : SimpleGraph (Fin 4) where
  Adj u v := u ≠ v ∧ u.val / 2 = v.val / 2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance decAdjTriangle : DecidableRel triangleWithIsolatedVertex.Adj := fun i j =>
  inferInstanceAs (Decidable (i ≠ j ∧ i.val < 3 ∧ j.val < 3))

instance decAdjEdges : DecidableRel twoDisjointEdges.Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧ u.val / 2 = v.val / 2))

namespace Statements

/-- R0238 The b-fold blow-ups of K₃ ⊔ K₁ and 2K₂ have edit distance 5/16 + η_b²/16, and the pair
  has optimal-transport relaxation 5/16: for simple graphs G and H on N vertices each with
  adjacency matrices A_G and A_H, δ_ed(G, H) is the minimum over bijections π of Σ_{v, v′} |A_G(v,
  v′) − A_H(πv, πv′)|/N² and δ_ed^OT(G, H) the infimum over couplings Q of the uniform
  distributions on the two vertex sets of Σ_{v, v′, w, w′} |A_G(v, v′) − A_H(w, w′)| Q(v, w) Q(v′,
  w′), and η_b = 1/b for odd b and η_b = 0 for even b; then for every b ≥ 1, δ_ed((K₃ ⊔ K₁)^(b),
  (2K₂)^(b)) = 5/16 + η_b²/16, and δ_ed^OT(K₃ ⊔ K₁, 2K₂) = 5/16, attained -/
def EditDistanceOfBlowups : Prop :=
  (∀ b : ℕ, 1 ≤ b →
    deltaEd (blowup triangleWithIsolatedVertex b) (blowup twoDisjointEdges b) =
      5 / 16 + eta b ^ 2 / 16) ∧
    deltaOT triangleWithIsolatedVertex twoDisjointEdges = 5 / 16 ∧
    ∃ Q : Matrix (Fin 4) (Fin 4) ℝ,
      IsCoupling Q ∧ costOT triangleWithIsolatedVertex twoDisjointEdges Q = 5 / 16

/-- R0239 Two graphs on 26 vertices whose edit distance exceeds its optimal-transport relaxation by
  a factor of at least 23/17: for simple graphs G and H on N vertices each with adjacency matrices
  A_G and A_H, δ_ed(G, H) is the minimum over bijections π of Σ_{v, v′} |A_G(v, v′) − A_H(πv,
  πv′)|/N² and δ_ed^OT(G, H) the infimum over couplings Q of the uniform distributions on the two
  vertex sets of Σ_{v, v′, w, w′} |A_G(v, v′) − A_H(w, w′)| Q(v, w) Q(v′, w′); let G(n, a) and H(n,
  a) be the graphs on ℤ/n in which distinct i and j are adjacent when the residue of i + j + 1,
  respectively of i + j, in {0, …, n − 1} is less than a; then n² δ_ed(G(n, a), H(n, a)) = 2n − 6
  for (n, a) = (8, 3), (14, 5), (20, 7) and (26, 9), δ_ed^OT(G(26, 9), H(26, 9)) > 0 and δ_ed(G(26,
  9), H(26, 9)) ≥ (23/17) δ_ed^OT(G(26, 9), H(26, 9)) -/
def GapAboveFourThirds : Prop :=
  ((8 : ℝ) ^ 2 * deltaEd (graphG 8 3) (graphH 8 3) = 10 ∧
    (14 : ℝ) ^ 2 * deltaEd (graphG 14 5) (graphH 14 5) = 22 ∧
    (20 : ℝ) ^ 2 * deltaEd (graphG 20 7) (graphH 20 7) = 34 ∧
    (26 : ℝ) ^ 2 * deltaEd (graphG 26 9) (graphH 26 9) = 46) ∧
    0 < deltaOT (graphG 26 9) (graphH 26 9) ∧
    (23 / 17 : ℝ) * deltaOT (graphG 26 9) (graphH 26 9) ≤ deltaEd (graphG 26 9) (graphH 26 9)

end Statements

end B0102
