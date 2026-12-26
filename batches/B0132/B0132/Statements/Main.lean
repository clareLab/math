module

public import B0080.Statements.Main
public import Mathlib.Algebra.Group.Subgroup.Basic

@[expose] public section

namespace B0132

open B0080

def IsDescendingChain {G : Type*} [Group G] (c : ℕ → Subgroup G) : Prop :=
  (∀ j, (c j).FiniteIndex) ∧ Antitone c ∧ ⨅ j, c j = ⊥

def PairsSatisfy (k : Type) [Field k] (P : (ℕ → ℝ) → (ℕ → ℝ) → Prop) (idx : ℕ → Prop)
    (G : Type) [Group G] : Prop :=
  ∀ (a b : ℕ) (A : Matrix (Fin a) (Fin b) (MonoidAlgebra k G)) (c c' : ℕ → Subgroup G),
    IsResidualChain c → IsResidualChain c' → (∀ j, idx (c j).index) → (∀ j, idx (c' j).index) →
      P (fun j => normalizedRank A (c j)) (fun j => normalizedRank A (c' j))

namespace Statements

/-- R0323 Embedding into Kazhdan groups extending every chain of finite-index subgroups: for every
  prime p, every finitely generated group F embeds in a finitely generated group G with Kazhdan's
  property (T) such that every descending chain (F_j) of normal subgroups of F of finite index with
  trivial intersection is (F ∩ G_j) for a descending chain (G_j) of normal subgroups of G of finite
  index with trivial intersection with ⋂_j F·G_j = F and [G : G_j] a power of p whenever [F : F_j]
  is, and every descending chain (H_j) of subgroups of F of finite index with trivial intersection
  is (F ∩ D_j) for a descending chain (D_j) of subgroups of G of finite index with trivial
  intersection with ⋂_j ⟨F, D_j⟩ = F, [⟨F, D_j⟩ : D_j] = [F : H_j] and [G : D_j] a power of p
  whenever the normal core of H_j in F has index a power of p -/
def ChainExtension : Prop :=
  ∀ p : ℕ, p.Prime → ∀ (F : Type) [Group F] [Group.FG F],
    ∃ (G : Type) (_ : Group G) (ι : F →* G), Group.FG G ∧ HasPropertyT G ∧
      Function.Injective ι ∧
      (∀ c : ℕ → Subgroup F, IsResidualChain c →
        ∃ c' : ℕ → Subgroup G, IsResidualChain c' ∧ (∀ j, (c' j).comap ι = c j) ∧
          ⨅ j, (ι.range ⊔ c' j) = ι.range ∧
          ∀ j, (∃ e, (c j).index = p ^ e) → ∃ e, (c' j).index = p ^ e) ∧
      ∀ c : ℕ → Subgroup F, IsDescendingChain c →
        ∃ c' : ℕ → Subgroup G, IsDescendingChain c' ∧ (∀ j, (c' j).comap ι = c j) ∧
          ⨅ j, (ι.range ⊔ c' j) = ι.range ∧
          (∀ j, (c' j).relIndex (ι.range ⊔ c' j) = (c j).index) ∧
          ∀ j, (∃ e, (c j).normalCore.index = p ^ e) → ∃ e, (c' j).index = p ^ e

/-- R0324 Questions on normalised ranks along chains of normal subgroups reduce to Kazhdan groups:
  for every field k and every property P of pairs of real sequences, r_N denoting the k-rank of A
  over k[G/N] divided by [G : N], P holds for (r_{N_j})_j and (r_{N′_j})_j for every finitely
  generated group G with Kazhdan's property (T), every matrix A over k[G] and all descending chains
  (N_j), (N′_j) of normal subgroups of G of finite index with trivial intersection if and only if it
  holds for every finitely generated group G, and the same holds for every prime p with all chains
  of p-power index -/
def TransferPrinciple : Prop :=
  ∀ (k : Type) [Field k] (P : (ℕ → ℝ) → (ℕ → ℝ) → Prop),
    ((∀ (G : Type) [Group G], Group.FG G → HasPropertyT G → PairsSatisfy k P (fun _ => True) G) ↔
      ∀ (G : Type) [Group G], Group.FG G → PairsSatisfy k P (fun _ => True) G) ∧
    ∀ p : ℕ, p.Prime →
      ((∀ (G : Type) [Group G], Group.FG G → HasPropertyT G →
          PairsSatisfy k P (fun n => ∃ e, n = p ^ e) G) ↔
        ∀ (G : Type) [Group G], Group.FG G → PairsSatisfy k P (fun n => ∃ e, n = p ^ e) G)

end Statements

end B0132
