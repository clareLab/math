module

public import B0064.Statements.Main

@[expose] public section

namespace B0106.Statements

open B0040 B0064

def presentationSize (P : FinPres) (w : Word P.n) : ℕ :=
  1 + P.n + P.rels.length + (P.rels.map List.length).sum + w.length

/-- R0247 Polynomial size of the lists of constraints modulo m that detect the nontrivial words of
  finitely presented groups: for every integer m ≥ 2, every finite presentation with n generators
  and a list R of relators and every word w, the list of constraints that the map reduceLin m of
  R0135 assigns to the presentation and w has at most 2^{28m}·N^{2Ω(m)} variables and at most as
  many constraints, where N = 1 + n + |R| + ℓ, ℓ is the total length of the relators and of w, and
  Ω(m) is the number of prime factors of m counted with multiplicity -/
def ReductionEveryModulusSize : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∀ (P : FinPres) (w : Word P.n),
    Fintype.card (reduceLin m P w).V ≤
        2 ^ (28 * m) * presentationSize P w ^ (2 * m.primeFactorsList.length) ∧
      (reduceLin m P w).cons.length ≤
        2 ^ (28 * m) * presentationSize P w ^ (2 * m.primeFactorsList.length)

end B0106.Statements
