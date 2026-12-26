module

public import B0132.Statements.Main
public import B0080.Rank.Subgroup

@[expose] public section

namespace B0132

open Filter Topology B0080

def RanksConverge (k : Type) [Field k] (G : Type) [Group G] : Prop :=
  ∀ (a b : ℕ) (A : Matrix (Fin a) (Fin b) (MonoidAlgebra k G)) (c : ℕ → Subgroup G),
    IsResidualChain c → ∃ L : ℝ, Tendsto (fun j => normalizedRank A (c j)) atTop (𝓝 L)

def RankTransfer : Prop :=
  ∀ p : ℕ, p.Prime → ∀ (F : Type) [Group F] [Group.FG F],
    ∃ (G : Type) (_ : Group G) (ι : F →* G), Group.FG G ∧ HasPropertyT G ∧
      Function.Injective ι ∧
      ∀ c : ℕ → Subgroup F, IsResidualChain c →
        ∃ c' : ℕ → Subgroup G, IsResidualChain c' ∧
          (∀ j, (∃ e, (c j).index = p ^ e) → ∃ e, (c' j).index = p ^ e) ∧
          ∀ (k : Type) [Field k] (a b : ℕ) (A : Matrix (Fin a) (Fin b) (MonoidAlgebra k F))
            (j : ℕ), normalizedRank (A.map fun x => x.mapDomain ι) (c' j) = normalizedRank A (c j)

def ConvergenceEquivalence : Prop :=
  ∀ (k : Type) [Field k],
    (∀ (G : Type) [Group G], Group.FG G → HasPropertyT G → RanksConverge k G) ↔
      ∀ (G : Type) [Group G], Group.FG G → RanksConverge k G

theorem rankTransfer_of_chainExtension (h : Statements.ChainExtension) :
    RankTransfer := by
  intro p hp F _ _
  obtain ⟨G, _, ι, hfg, hT, hι, ha, -⟩ := h p hp F
  refine ⟨G, inferInstance, ι, hfg, hT, hι, fun c hc => ?_⟩
  obtain ⟨c', hc', hcomap, -, hidx⟩ := ha c hc
  refine ⟨c', hc', hidx, fun k _ a b A j => ?_⟩
  have := hc'.1 j
  have := hc'.2.1 j
  rw [normalizedRank_map ι (c' j) A, hcomap j]

theorem pairsSatisfy_of_rankTransfer (h : RankTransfer) (k : Type) [Field k]
    (P : (ℕ → ℝ) → (ℕ → ℝ) → Prop) (idx : ℕ → Prop) (p : ℕ) (hp : p.Prime)
    (hidx : ∀ n m : ℕ, idx n → ((∃ e, n = p ^ e) → ∃ e, m = p ^ e) → idx m)
    (hT : ∀ (G : Type) [Group G], Group.FG G → HasPropertyT G → PairsSatisfy k P idx G)
    (G : Type) [Group G] (hG : Group.FG G) : PairsSatisfy k P idx G := by
  intro a b A c c' hc hc' hi hi'
  obtain ⟨G', _, ι, hfg, hT', -, hd⟩ := h p hp G
  obtain ⟨d, hd1, hd2, hd3⟩ := hd c hc
  obtain ⟨d', hd1', hd2', hd3'⟩ := hd c' hc'
  have key := hT G' hfg hT' a b (A.map fun x => x.mapDomain ι) d d' hd1 hd1'
    (fun j => hidx _ _ (hi j) (hd2 j)) (fun j => hidx _ _ (hi' j) (hd2' j))
  have e1 : (fun j => normalizedRank (A.map fun x => x.mapDomain ι) (d j)) =
      fun j => normalizedRank A (c j) := funext fun j => hd3 k a b A j
  have e2 : (fun j => normalizedRank (A.map fun x => x.mapDomain ι) (d' j)) =
      fun j => normalizedRank A (c' j) := funext fun j => hd3' k a b A j
  rw [e1, e2] at key
  exact key

theorem transferPrinciple_of_rankTransfer (h : RankTransfer) :
    Statements.TransferPrinciple := by
  intro k _ P
  refine ⟨⟨fun hT G _ hG => pairsSatisfy_of_rankTransfer h k P _ 2 Nat.prime_two
      (fun _ _ _ _ => trivial) hT G hG, fun hall G _ hG _ => hall G hG⟩,
    fun p hp => ⟨fun hT G _ hG => pairsSatisfy_of_rankTransfer h k P _ p hp
      (fun _ _ hn hm => hm hn) hT G hG, fun hall G _ hG _ => hall G hG⟩⟩

theorem convergenceEquivalence_of_rankTransfer (h : RankTransfer) :
    ConvergenceEquivalence := by
  intro k _
  refine ⟨fun hT G _ hG => ?_, fun hall G _ hG _ => hall G hG⟩
  intro a b A c hc
  obtain ⟨G', _, ι, hfg, hT', -, hd⟩ := h 2 Nat.prime_two G
  obtain ⟨d, hd1, -, hd3⟩ := hd c hc
  obtain ⟨L, hL⟩ := hT G' hfg hT' a b (A.map fun x => x.mapDomain ι) d hd1
  have e : (fun j => normalizedRank (A.map fun x => x.mapDomain ι) (d j)) =
      fun j => normalizedRank A (c j) := funext fun j => hd3 k a b A j
  rw [e] at hL
  exact ⟨L, hL⟩

end B0132
