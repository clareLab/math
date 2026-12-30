module

public import B0192.Statements.Main
public import B0096.ArtinGroup.Defs
public import Mathlib.GroupTheory.SemidirectProduct

@[expose] public section

namespace B0192

universe u

def IsThreeManifold (M : Type*) [TopologicalSpace M] : Prop :=
  ∀ x : M, ∃ (U : Set M) (V : Set {y : Fin 3 → ℝ // 0 ≤ y 0}),
    IsOpen U ∧ x ∈ U ∧ IsOpen V ∧ Nonempty (U ≃ₜ V)

open CrossedProduct MulAction

def GraphCombination : Prop :=
  ∀ (G K : Type u) [Group G] [DivisionRing K] (T : TreeAction G) (X : CrossedProduct K G)
    (i : ∀ v : T.V, DivRep (X.sub (stabilizer G v))),
    IsLocallyIndicable G → (∀ v, X.IsHughesFree _ (i v)) →
      (∃ U : DivRep (X.treeRing T i), U.IsUniversal) ∧
      ∀ U : DivRep (X.treeRing T i), U.IsUniversal → X.IsHughesFree ⊤ (X.treeRep T i U)

def GroupCombination : Prop :=
  ∀ (G : Type u) [Group G] (T : TreeAction G),
    (∀ v : T.V, IsHughesFreeEmbeddable (stabilizer G v)) →
      (IsHughesFreeEmbeddable G ↔ IsLocallyIndicable G)

def HereditaryGroupCombination : Prop :=
  ∀ (G : Type u) [Group G] (T : TreeAction G), IsLocallyIndicable G →
    (∀ v : T.V, IsHereditarilyHughesFreeEmbeddable (stabilizer G v)) →
      IsHereditarilyHughesFreeEmbeddable G

def LocallyCyclicCombination : Prop :=
  ∀ (G : Type u) [Group G] (T : TreeAction G),
    (∀ v : T.V, IsLocallyIndicable (stabilizer G v)) →
    (∀ v w : T.V, T.graph.Adj v w → IsLocallyCyclic ↥(stabilizer G v ⊓ stabilizer G w)) →
      IsLocallyIndicable G

def LewinCombination : Prop :=
  ∀ (G : Type u) [Group G] (T : TreeAction G),
    (∀ v : T.V, IsLewin (stabilizer G v)) →
    (∀ v w : T.V, T.graph.Adj v w → IsLocallyCyclic ↥(stabilizer G v ⊓ stabilizer G w)) →
      IsLewin G

def OneRelatorProductEmbedding : Prop :=
  ∀ (A B : Type u) [Group A] [Group B] (w : Monoid.Coprod A B),
    IsHughesFreeEmbeddable A → IsHughesFreeEmbeddable B →
    (∀ a : A, ¬ IsConj w (Monoid.Coprod.inl a)) →
    (∀ b : B, ¬ IsConj w (Monoid.Coprod.inr b)) →
    (∀ (y : Monoid.Coprod A B) (n : ℕ), 2 ≤ n → w ≠ y ^ n) →
      IsHughesFreeEmbeddable (Monoid.Coprod A B ⧸ Subgroup.normalClosure {w})

def OneRelatorProductHereditary : Prop :=
  ∀ (A B : Type u) [Group A] [Group B] (w : Monoid.Coprod A B),
    IsHereditarilyHughesFreeEmbeddable A → IsHereditarilyHughesFreeEmbeddable B →
    (∀ a : A, ¬ IsConj w (Monoid.Coprod.inl a)) →
    (∀ b : B, ¬ IsConj w (Monoid.Coprod.inr b)) →
    (∀ (y : Monoid.Coprod A B) (n : ℕ), 2 ≤ n → w ≠ y ^ n) →
      IsHereditarilyHughesFreeEmbeddable (Monoid.Coprod A B ⧸ Subgroup.normalClosure {w})

def OneRelatorEmbedding : Prop :=
  ∀ (ι : Type u) (r : FreeGroup ι),
    IsTorsionFreeGroup (FreeGroup ι ⧸ Subgroup.normalClosure {r}) →
      IsHereditarilyHughesFreeEmbeddable (FreeGroup ι ⧸ Subgroup.normalClosure {r})

def OneRelatorCoherence : Prop :=
  ∀ (ι k : Type u) [Field k] (r : FreeGroup ι),
    IsCoherent (MonoidAlgebra k (FreeGroup ι ⧸ Subgroup.normalClosure {r}))

def GraphDescent : Prop :=
  ∀ (G K : Type u) [Group G] [DivisionRing K] (T : TreeAction G) (N : Subgroup G) [N.Normal]
    [N.FiniteIndex] (X : CrossedProduct K G)
    (i : ∀ v : T.V, DivRep (X.sub (stabilizer G v))),
    IsTorsionFreeGroup G → IsLocallyIndicable N → (∀ v, X.IsLinnell _ (i v)) →
      X.HasUniqueLinnell ∧ (∃ U : DivRep (X.treeRing T i), U.IsUniversal) ∧
      ∀ U : DivRep (X.treeRing T i), U.IsUniversal →
        X.IsLinnell ⊤ (X.treeRep T i U) ∧
        ∀ s : G ⧸ N → G, (∀ f, (s f : G ⧸ N) = f) →
          LinearIndependent (X.coefficientField (X.treeRep T i U) N)
            (fun f => (X.treeRep T i U).map (X.subUnit ⊤ ⟨s f, Subgroup.mem_top _⟩)) ∧
          Submodule.span (X.coefficientField (X.treeRep T i U) N)
            (Set.range fun f => (X.treeRep T i U).map (X.subUnit ⊤ ⟨s f, Subgroup.mem_top _⟩)) =
            ⊤

def HughesFreeRestriction : Prop :=
  ∀ (G K : Type u) [Group G] [DivisionRing K] (X : CrossedProduct K G) (L M : Subgroup G)
    (i : DivRep (X.sub L)), M ≤ L → X.IsHughesFree L i →
      ∃ j : DivRep (X.sub M), X.IsHughesFree M j ∧ ∃ e : j.D →+* i.D,
        ∀ s : X.sub M, ∀ s' : X.sub L, (s : X.R) = s' → e (j.map s) = i.map s'

def HughesFreeLinnell : Prop :=
  ∀ (G K : Type u) [Group G] [DivisionRing K] (X : CrossedProduct K G) (L : Subgroup G)
    (i : DivRep (X.sub L)), X.IsHughesFree L i → X.IsLinnell L i

def HughesFreeUniqueness : Prop :=
  ∀ (G K : Type u) [Group G] [DivisionRing K] (X : CrossedProduct K G) (L : Subgroup G)
    (i j : DivRep (X.sub L)), X.IsHughesFree L i → X.IsHughesFree L j →
      ∃! e : i.D ≃+* j.D, ∀ s, e (i.map s) = j.map s


def LinnellHughesFree : Prop :=
  ∀ (G K : Type u) [Group G] [DivisionRing K] (X : CrossedProduct K G) (L : Subgroup G)
    (i : DivRep (X.sub L)), IsLocallyIndicable L → (X.IsLinnell L i ↔ X.IsHughesFree L i)

def SylvesterUniversal : Prop :=
  ∀ (R : Type u) [Ring R], IsSylvesterDomain R →
    ∃ i : DivRep R, i.IsUniversal ∧
      ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) R), rightRank (A.map i.map) = innerRank A

def SylvesterCharacterization : Prop :=
  ∀ (R : Type u) [Ring R], IsSylvesterDomain R ↔
    ∃ i : DivRep R, ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) R),
      rightRank (A.map i.map) = innerRank A

def IsSemifir (R : Type*) [Ring R] : Prop :=
  InvariantBasisNumber R ∧ ∀ I : Ideal R, I.FG → Module.Free R I

def SemifirUniversal : Prop :=
  ∀ (R : Type u) [Ring R], IsSemifir R → IsSylvesterDomain R ∧
    ∃ i : DivRep R, i.IsUniversal ∧
      ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) R), rightRank (A.map i.map) = innerRank A

end B0192

namespace B0192

universe u

def LinnellRestriction : Prop :=
  ∀ (G K : Type u) [Group G] [DivisionRing K] (X : CrossedProduct K G) (L M : Subgroup G)
    (i : DivRep (X.sub L)), M ≤ L → X.IsLinnell L i →
      ∃ j : DivRep (X.sub M), X.IsLinnell M j ∧ ∃ e : j.D →+* i.D,
        ∀ s : X.sub M, ∀ s' : X.sub L, (s : X.R) = s' → e (j.map s) = i.map s'

def FiniteIndexSpan : Prop :=
  ∀ (G K : Type u) [Group G] [DivisionRing K] (X : CrossedProduct K G) (L M : Subgroup G)
    (i : DivRep (X.sub L)), M ≤ L → i.IsEpic → ∀ (ι : Type u) [Finite ι] (s : ι → L),
      (∀ g : L, ∃ a, (g : G) * (s a : G)⁻¹ ∈ M) →
        Submodule.span (X.coefficientField i M) (Set.range fun a => i.map (X.subUnit L (s a))) = ⊤

def LinnellTransversalBasis : Prop :=
  ∀ (G K : Type u) [Group G] [DivisionRing K] (X : CrossedProduct K G) (L M : Subgroup G)
    (i : DivRep (X.sub L)), M ≤ L → X.IsLinnell L i → ∀ (ι : Type u) [Finite ι] (s : ι → L),
      (∀ g : L, ∃ a, (g : G) * (s a : G)⁻¹ ∈ M) →
      (∀ a b, (s a : G) * (s b : G)⁻¹ ∈ M → a = b) →
        LinearIndependent (X.coefficientField i M) (fun a => i.map (X.subUnit L (s a))) ∧
        Submodule.span (X.coefficientField i M) (Set.range fun a => i.map (X.subUnit L (s a))) = ⊤

def VirtuallyLocallyIndicableUniqueness : Prop :=
  ∀ (G K : Type u) [Group G] [DivisionRing K] (X : CrossedProduct K G) (L M : Subgroup G)
    [Finite (L ⧸ M.subgroupOf L)] (i j : DivRep (X.sub L)), M ≤ L → IsLocallyIndicable M →
      X.IsLinnell L i → X.IsLinnell L j → ∃! e : i.D ≃+* j.D, ∀ s, e (i.map s) = j.map s

end B0192

namespace B0192

universe u

def LinnellFiniteIndexCriterion : Prop :=
  ∀ (G K : Type u) [Group G] [DivisionRing K] (X : CrossedProduct K G) (N : Subgroup G)
    [N.FiniteIndex] (i : DivRep (X.sub ⊤)), Function.Injective i.map → i.IsEpic →
      (X.IsLinnell ⊤ i ↔
        (∃ j : DivRep (X.sub N), X.IsLinnell N j ∧ ∃ e : j.D →+* i.D,
          ∀ s : X.sub N, ∀ s' : X.sub ⊤, (s : X.R) = s' → e (j.map s) = i.map s') ∧
        ∀ (n : ℕ) (g : Fin n → (⊤ : Subgroup G)),
          (∀ a b, (g a : G) * (g b : G)⁻¹ ∈ N → a = b) →
          LinearIndependent (X.coefficientField i N) fun a => i.map (X.subUnit ⊤ (g a)))

end B0192

namespace B0192

universe u

open MulAction

def TreeRingExtension : Prop :=
  ∀ (G K : Type u) [Group G] [DivisionRing K] (T : TreeAction G) (X : CrossedProduct K G)
    (i : ∀ v : T.V, DivRep (X.sub (stabilizer G v))), (∀ v, (i v).IsEpic) →
      ∀ (S : Type u) [Ring S] (f : X.R →+* S),
        (∃! q : X.treeRing T i →+* S, ∀ x, q (X.treeRingOf T i x) = f x) ↔
          ∀ v, ∃ p : (i v).D →+* S, ∀ s, p ((i v).map s) = f s.val

def TreeRingUniqueness : Prop :=
  ∀ (G K : Type u) [Group G] [DivisionRing K] (T : TreeAction G) (N : Subgroup G)
    [N.FiniteIndex] (X : CrossedProduct K G) (i j : ∀ v : T.V, DivRep (X.sub (stabilizer G v))),
    IsLocallyIndicable N → (∀ v, X.IsLinnell _ (i v)) → (∀ v, X.IsLinnell _ (j v)) →
      ∃! e : X.treeRing T i ≃+* X.treeRing T j,
        ∀ x, e (X.treeRingOf T i x) = X.treeRingOf T j x

end B0192

namespace B0192

universe u

def SylvesterMatrixRank : Prop :=
  ∀ (R : Type u) [Ring R], IsSylvesterDomain R → ∀ i : DivRep R, i.IsUniversal →
    ∀ (D : Type u) [DivisionRing D] (d : ℕ) (f : R →+* Matrix (Fin d) (Fin d) D)
      (m n : ℕ) (A : Matrix (Fin m) (Fin n) R),
        blockRank (A.map f) ≤ d * rightRank (A.map i.map)

end B0192

namespace B0192

universe u

def ExtensionCombination : Prop :=
  ∀ (G K : Type u) [Group G] [DivisionRing K] (N : Subgroup G) [N.Normal]
    (X : CrossedProduct K G) (B : DivRep (X.sub N)), X.IsHughesFree N B →
    ∀ s : G ⧸ N → G, (∀ a, (s a : G ⧸ N) = a) →
      (∃ (Y : CrossedProduct B.D (G ⧸ N)) (q : X.R →+* Y.R), Function.Injective q ∧
        (∀ x : X.sub N, q x.val = Y.coeff (B.map x)) ∧ ∀ a, q (X.unit (s a)) = Y.unit a) ∧
      ∀ (Y : CrossedProduct B.D (G ⧸ N)) (q : X.R →+* Y.R),
        (∀ x : X.sub N, q x.val = Y.coeff (B.map x)) → (∀ a, q (X.unit (s a)) = Y.unit a) →
          Y.HasHughesFree ⊤ → X.HasHughesFree ⊤

def ExtensionClosure : Prop :=
  ∀ (G : Type u) [Group G] (N : Subgroup G) [N.Normal],
    (IsHughesFreeEmbeddable N → IsHughesFreeEmbeddable (G ⧸ N) →
      IsHughesFreeEmbeddable G) ∧
    (IsHereditarilyHughesFreeEmbeddable N → IsHereditarilyHughesFreeEmbeddable (G ⧸ N) →
      IsHereditarilyHughesFreeEmbeddable G)

def DirectedUnionClosure : Prop :=
  ∀ (G ι : Type u) [Group G] [Nonempty ι] (H : ι → Subgroup G),
    Directed (· ≤ ·) H → (⨆ i, H i) = ⊤ →
      ((∀ i, IsHughesFreeEmbeddable (H i)) → IsHughesFreeEmbeddable G) ∧
      ((∀ i, IsHereditarilyHughesFreeEmbeddable (H i)) →
        IsHereditarilyHughesFreeEmbeddable G)

end B0192

namespace B0192

universe u

def PowerRelatorSubgroups : Prop :=
  ∀ (ι : Type u) (a b w : FreeGroup ι), a ≠ 1 → b ≠ 1 →
    ((∃ s : Set ι, a ∈ Subgroup.closure (FreeGroup.of '' s) ∧
        b ∈ Subgroup.closure (FreeGroup.of '' sᶜ) ∧ w = a * b⁻¹) ∨
      (∃ t : ι, a ∈ Subgroup.closure (FreeGroup.of '' {t}ᶜ) ∧
        b ∈ Subgroup.closure (FreeGroup.of '' {t}ᶜ) ∧
        w = a * FreeGroup.of t * b⁻¹ * (FreeGroup.of t)⁻¹)) →
      ∀ n : ℕ, 0 < n → ∀ H : Subgroup (FreeGroup ι ⧸ Subgroup.normalClosure {w ^ n}),
        (∀ (k : Type u) [Field k], IsCoherent (MonoidAlgebra k H)) ∧
        (IsHereditarilyHughesFreeEmbeddable H ↔ IsTorsionFreeGroup H) ∧
        (n = 1 → IsLewin H)

end B0192

namespace B0192

universe u

def RepeatedBlockCoherence : Prop :=
  ∀ (ι : Type u) (t : ι) (a b w : FreeGroup ι),
    a ∈ Subgroup.closure (FreeGroup.of '' {t}ᶜ) →
    b ∈ Subgroup.closure (FreeGroup.of '' {t}ᶜ) →
    ((∃ m : ℕ, 0 < m ∧ IsConj w ((FreeGroup.of t * a) ^ m * b)) ∨
      (a ≠ 1 ∧ b ≠ 1 ∧ IsConj w (FreeGroup.of t * a * (FreeGroup.of t)⁻¹ * b))) →
    ∀ (n : ℕ) (H : Subgroup (FreeGroup ι ⧸ Subgroup.normalClosure {w ^ n}))
      (k : Type u) [Field k], IsCoherent (MonoidAlgebra k H)

end B0192

namespace B0192

open MulAction

universe u

def TreeNormalClosureBasis : Prop :=
  ∀ (P G I : Type u) [Group P] [Group G] (T : TreeAction P) (q : P →* G)
    (w : I → P) (v : I → T.V), Function.Surjective q →
    (∀ x y, T.graph.Adj x y → ∀ k : q.ker, k.val • x = x → k.val • y = y → k = 1) →
    q.ker = Subgroup.normalClosure (Set.range w) → (∀ i, w i • v i = v i) →
    (∀ i j (a : P), a • v i = v j → i = j) →
    (∀ i, let D := (stabilizer P (v i)).map q
      ∃ (s : D → P) (b : FreeGroup D →* P), (∀ d, q (s d) = d.val) ∧
        Function.Injective b ∧ b.range = q.ker ⊓ stabilizer P (v i) ∧
        ∀ d, b (FreeGroup.of d) = s d * w i * (s d)⁻¹) →
    ∃ (s : I × G → P) (e : FreeGroup (I × G) ≃* q.ker), (∀ j, q (s j) = j.2) ∧
      ∀ j, (e (FreeGroup.of j)).val = s j * w j.1 * (s j)⁻¹

end B0192

namespace B0192

universe u

def TranslatedRelatorSubgroups : Prop :=
  ∀ (G : Type u) [Group G] (S : Finset G) (r : G → FreeGroup G),
    IsLocallyIndicable G → S.Nonempty →
    (∀ a, r a ∈ Subgroup.closure (FreeGroup.of '' ((fun x => a * x) '' (S : Set G)))) →
    (∀ a, ∀ x ∈ S, ∀ y ∈ Subgroup.closure (FreeGroup.of '' ({a * x} : Set G)ᶜ),
      y ∈ Subgroup.normalClosure {r a} → y = 1) →
    ∀ a, ∀ y ∈ Subgroup.closure (FreeGroup.of '' ((fun x => a * x) '' (S : Set G))),
      y ∈ Subgroup.normalClosure (Set.range r) ↔ y ∈ Subgroup.normalClosure {r a}

end B0192

namespace B0192

open SimpleGraph

universe u

def NonpowerEdgeOrbit : Prop :=
  ∀ (G : Type u) [Group G] (T : TreeAction G) (D : SimpleGraph T.V) (x y : T.V) (w : G),
    D ≤ T.graph → (∀ g : G, ∀ {v z}, D.Adj v z → D.Adj (g • v) (g • z)) → D.Adj x y →
    (∀ b : G, ∀ n : ℕ, 2 ≤ n → w ≠ b ^ n) →
    let C := T.graph.deleteEdges (Set.range fun g : G => s(g • x, g • y))
    (∀ v, ∀ g : G, (D ⊓ C).Reachable v (g • v) → g = 1) →
    (D.deleteEdges {s(x, y)}).Reachable x (w • x) →
      ((D ⊓ C).Reachable x (w • y) ∨ (D ⊓ C).Reachable x (w⁻¹ • y)) ∧
      (∀ U : Subgroup G, (∀ g : G, C.Reachable x (g • x) → g ∈ U) → w ∈ U → U = ⊤) ∧
      ∀ L : SimpleGraph T.V, L ≤ D →
        (∀ g : G, ∀ {v z}, L.Adj v z → L.Adj (g • v) (g • z)) →
        ¬ L.Reachable x (w • x) → ∀ v, ∀ g : G, L.Reachable v (g • v) → g = 1

end B0192

namespace B0192

open Monoid.Coprod

universe u

def OneRelatorProductIndicability : Prop :=
  ∀ (A B : Type u) [Group A] [Group B] (w : Monoid.Coprod A B),
    IsLocallyIndicable A → IsLocallyIndicable B →
    (∀ a : A, ¬ IsConj w (inl a)) → (∀ b : B, ¬ IsConj w (inr b)) →
    (∀ z : Monoid.Coprod A B, ∀ n : ℕ, 2 ≤ n → w ≠ z ^ n) →
    let p := QuotientGroup.mk' (Subgroup.normalClosure {w})
    Function.Injective (p.comp (inl : A →* Monoid.Coprod A B)) ∧
    Function.Injective (p.comp (inr : B →* Monoid.Coprod A B)) ∧
    IsLocallyIndicable (Monoid.Coprod A B ⧸ Subgroup.normalClosure {w})

def syllablePrefixes {A B G : Type u} [Group A] [Group B] [Group G]
    (l : A →* G) (r : B →* G) (g : G) : List (A × B) → List G
  | [] => []
  | x :: L => (g * l x.1) :: (g * l x.1 * r x.2) ::
      syllablePrefixes l r (g * l x.1 * r x.2) L

def OneRelatorProductPrefixes : Prop :=
  ∀ (A B G : Type u) [Group A] [Group B] [Group G] (p : Monoid.Coprod A B →* G)
    (L : List (A × B)), Function.Surjective p → IsLocallyIndicable G →
    p.ker = Subgroup.normalClosure {(L.map fun x => (inl x.1 : Monoid.Coprod A B) * inr x.2).prod} →
    (∀ x ∈ L, p (inl x.1) ≠ 1 ∧ p (inr x.2) ≠ 1) →
    (syllablePrefixes (p.comp inl) (p.comp inr) 1 L).Nodup

end B0192

namespace B0192

open MulAction Monoid.Coprod SimpleGraph

universe u

def TreeRelator : Prop :=
  ∀ (P : Type u) [Group P] (T : TreeAction P) (w : P) (o : T.V)
    (p : T.graph.Walk o (w • o)), IsLocallyIndicable P →
    (∀ x y, T.graph.Adj x y → ∀ g : P, g • x = x → g • y = y → g = 1) →
    (∀ a : P, ∀ n : ℕ, 2 ≤ n → w ≠ a ^ n) → (∃ x y, s(x, y) ∈ p.edges) →
    (p.append (p.map (⟨fun x => w • x, T.map_adj w⟩ : T.graph →g T.graph))).IsPath →
    let N := Subgroup.normalClosure {w}
    let q := QuotientGroup.mk' N
    IsLocallyIndicable (P ⧸ N) ∧
    (∀ v : T.V, Function.Injective (q.comp (stabilizer P v).subtype)) ∧
    (∃ (s : (P ⧸ N) → P) (e : FreeGroup (P ⧸ N) ≃* N),
      (∀ g, q (s g) = g) ∧ ∀ g, (e (FreeGroup.of g)).val = s g * w * (s g)⁻¹) ∧
    ∀ (H K : Type u) [Group H] [DivisionRing K] (a : H →* P ⧸ N) (X : CrossedProduct K H),
      IsLocallyIndicable H → (∀ v : T.V, X.HasHughesFree (((stabilizer P v).map q).comap a)) →
      X.HasHughesFree ⊤

def OneRelatorProductSubgroups : Prop :=
  ∀ (A B : Type u) [Group A] [Group B] (w : Monoid.Coprod A B),
    IsLocallyIndicable A → IsLocallyIndicable B →
    (∀ a : A, ¬ IsConj w (inl a)) → (∀ b : B, ¬ IsConj w (inr b)) →
    (∀ a : Monoid.Coprod A B, ∀ n : ℕ, 2 ≤ n → w ≠ a ^ n) →
    let N := Subgroup.normalClosure {w}
    let q := QuotientGroup.mk' N
    ∀ (L : Subgroup (Monoid.Coprod A B ⧸ N)) (K : Type u) [DivisionRing K]
      (X : CrossedProduct K L),
      (∀ g, X.HasHughesFree (((MulAut.conj g).toMonoidHom.comp
        (q.comp (inl : A →* Monoid.Coprod A B))).range.comap L.subtype)) →
      (∀ g, X.HasHughesFree (((MulAut.conj g).toMonoidHom.comp
        (q.comp (inr : B →* Monoid.Coprod A B))).range.comap L.subtype)) →
      X.HasHughesFree ⊤

def FreeEdgeDescent : Prop :=
  ∀ (G K : Type u) [Group G] [DivisionRing K] (T : TreeAction G) (X : CrossedProduct K G),
    IsTorsionFreeGroup G →
    (∀ x y, T.graph.Adj x y → ∀ g : G, g • x = x → g • y = y → g = 1) →
    (∀ v : T.V, ∃ N : Subgroup (stabilizer G v),
      N.Normal ∧ N.FiniteIndex ∧ IsLocallyIndicable N) →
    (∀ v : T.V, ∃ i : DivRep (X.sub (stabilizer G v)), X.IsLinnell _ i) →
    X.HasUniqueLinnell

end B0192

namespace B0192

universe u v

def CompactGeneration : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [T2Space X] [ConnectedSpace X] (x : X),
    IsThreeManifold X →
    (IsMulFG (FundamentalGroup X x) ↔
      ∃ (A : Set X) (ha : x ∈ A), IsCompact A ∧ IsPathConnected A ∧
        Function.Surjective (FundamentalGroup.map
          (⟨Subtype.val, continuous_subtype_val⟩ : C(A, X)) ⟨x, ha⟩))

def CompactAbelianRepresentations : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [T2Space X] (x : X), IsThreeManifold X →
    ∀ (A : Set X) (ha : x ∈ A), IsCompact A → IsPathConnected A →
      let f := FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(A, X)) ⟨x, ha⟩
      Function.Surjective f → ∃ (B : Set X) (h : A ⊆ B), IsCompact B ∧
        ∀ (D : Type v) [CommGroup D] (χ : FundamentalGroup B ⟨x, h ha⟩ →* D),
          ∃! ψ : FundamentalGroup X x →* D, ∀ g, ψ (f g) =
            χ (FundamentalGroup.map (⟨Set.inclusion h, continuous_inclusion h⟩ : C(A, B))
              ⟨x, ha⟩ g)

end B0192

namespace B0192

universe u v

def HughesFreeFiniteRelations : Prop :=
  ∀ (P G : Type u) [Group P] [Group G] (p : P →* G), Function.Surjective p →
    (IsHughesFreeEmbeddable G ↔ ∀ F : Finset P, (F : Set P) ⊆ p.ker →
      ∃ (H : Type u) (_ : Group H) (q : P →* H) (r : H →* G),
        (∀ x, r (q x) = p x) ∧ (∀ x ∈ F, q x = 1) ∧ IsHughesFreeEmbeddable H)

def LinnellFiniteRelations : Prop :=
  ∀ (P G K : Type u) [Group P] [Group G] [DivisionRing K] (p : P →* G),
    Function.Surjective p →
      ((∀ X : CrossedProduct K G, ∃ U : DivRep (X.sub ⊤), X.IsLinnell ⊤ U) ↔
        ∀ F : Finset P, (F : Set P) ⊆ p.ker →
          ∃ (H : Type u) (_ : Group H) (q : P →* H) (r : H →* G),
            (∀ x, r (q x) = p x) ∧ (∀ x ∈ F, q x = 1) ∧
            ∀ Y : CrossedProduct K H, ∃ V : DivRep (Y.sub ⊤), Y.IsLinnell ⊤ V)

def LocallyIndicableKernelFiniteRelations : Prop :=
  ∀ (P G : Type u) [Group P] [Group G] (p : P →* G), Function.Surjective p →
    ∀ (Q : Type v) [Group Q] [Finite Q],
      ((∃ d : G →* Q, IsLocallyIndicable d.ker) ↔ ∀ F : Finset P, (F : Set P) ⊆ p.ker →
        ∃ (H : Type u) (_ : Group H) (q : P →* H) (r : H →* G) (d : H →* Q),
          (∀ x, r (q x) = p x) ∧ (∀ x ∈ F, q x = 1) ∧ IsLocallyIndicable d.ker)

def CompactLinnellDivision : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] (o : X) [IsMulFG (FundamentalGroup X o)]
    (K : Type u) [DivisionRing K] (Q : Type v) [Group Q] [Finite Q],
    (∀ B : Set X, o ∈ B → IsCompact B → ∃ (C : Set X) (ho : o ∈ C), B ⊆ C ∧ IsCompact C ∧
      ∃ d : FundamentalGroup C ⟨o, ho⟩ →* Q, IsLocallyIndicable d.ker) →
    (∀ B : Set X, o ∈ B → IsCompact B → ∃ (C : Set X) (ho : o ∈ C), B ⊆ C ∧ IsCompact C ∧
      ∀ Y : CrossedProduct K (FundamentalGroup C ⟨o, ho⟩),
        ∃ V : DivRep (Y.sub ⊤), Y.IsLinnell ⊤ V) →
    (∃ d : FundamentalGroup X o →* Q, IsLocallyIndicable d.ker) ∧
      ∀ Y : CrossedProduct K (FundamentalGroup X o), Y.HasUniqueLinnell

end B0192

namespace B0192

universe u v

def CofinalCompactHughesFree : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] (o : X),
    (∀ B : Set X, o ∈ B → IsCompact B → ∃ (C : Set X) (ho : o ∈ C), B ⊆ C ∧ IsCompact C ∧
      IsHughesFreeEmbeddable (FundamentalGroup C ⟨o, ho⟩)) →
    IsHughesFreeEmbeddable (FundamentalGroup X o)

def CofinalCompactLinnell : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] (o : X) (K : Type u) [DivisionRing K],
    (∀ B : Set X, o ∈ B → IsCompact B → ∃ (C : Set X) (ho : o ∈ C), B ⊆ C ∧ IsCompact C ∧
      ∀ Y : CrossedProduct K (FundamentalGroup C ⟨o, ho⟩),
        ∃ V : DivRep (Y.sub ⊤), Y.IsLinnell ⊤ V) →
    (∀ Y : CrossedProduct K (FundamentalGroup X o), ∃ V : DivRep (Y.sub ⊤), Y.IsLinnell ⊤ V) ∧
    ∀ (Q : Type v) [Group Q] [Finite Q],
      (∀ B : Set X, o ∈ B → IsCompact B → ∃ (C : Set X) (ho : o ∈ C), B ⊆ C ∧ IsCompact C ∧
        ∃ d : FundamentalGroup C ⟨o, ho⟩ →* Q, IsLocallyIndicable d.ker) →
      (∃ d : FundamentalGroup X o →* Q, IsLocallyIndicable d.ker) ∧
        ∀ Y : CrossedProduct K (FundamentalGroup X o), Y.HasUniqueLinnell

end B0192

namespace B0192

universe u

def HasLinnellDivisionRings (K G : Type u) [DivisionRing K] [Group G] : Prop :=
  ∀ X : CrossedProduct K G, X.HasUniqueLinnell

def FreeFactorDescent : Prop :=
  ∀ (K G : Type u) [DivisionRing K] [Group G], IsTorsionFreeGroup G →
    (∀ (H : Type u) [Group H] [IsMulFG H] [Nontrivial H] (i : H →* G),
      Function.Injective i →
      ∃ (A B : Type u) (_ : Group A) (_ : Group B), Nontrivial A ∧
        Nonempty (Monoid.Coprod A B ≃* H) ∧
        (∃ N : Subgroup A, N.Normal ∧ N.FiniteIndex ∧ IsLocallyIndicable N) ∧
        HasLinnellDivisionRings K A) →
    (∀ H : Subgroup G, H.FG →
      ∃ N : Subgroup H, N.Normal ∧ N.FiniteIndex ∧ IsLocallyIndicable N) ∧
    HasLinnellDivisionRings K G

end B0192

namespace B0192

universe u

def FactorsThroughHughesFree (X : Type u) [TopologicalSpace X] (o : X) : Prop :=
  ∀ (C : Set X) (h : o ∈ C), IsCompact C →
    ∃ (H : Type u) (_ : Group H) (q : FundamentalGroup C ⟨o, h⟩ →* H)
      (r : H →* FundamentalGroup X o),
      (∀ g, r (q g) = FundamentalGroup.map
        (⟨Subtype.val, continuous_subtype_val⟩ : C(C, X)) ⟨o, h⟩ g) ∧ IsHughesFreeEmbeddable H

def CompactFactorization : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] (o : X),
    IsHughesFreeEmbeddable (FundamentalGroup X o) ↔ FactorsThroughHughesFree X o

def CoverFreeFactorDescent : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ConnectedSpace X] (o : X) (K : Type u) [DivisionRing K], IsThreeManifold X →
    IsTorsionFreeGroup (FundamentalGroup X o) →
    (∀ (E : Type u) [TopologicalSpace E] [PathConnectedSpace E] (p : E → X) (e : E),
      IsCoveringMap p → p e = o → Nontrivial (FundamentalGroup E e) →
      IsMulFG (FundamentalGroup E e) → FactorsThroughHughesFree E e ∨
        ∃ (A B : Type u) (_ : Group A) (_ : Group B), Nontrivial A ∧
          Nonempty (Monoid.Coprod A B ≃* FundamentalGroup E e) ∧
          (∃ N : Subgroup A, N.Normal ∧ N.FiniteIndex ∧ IsLocallyIndicable N) ∧
          HasLinnellDivisionRings K A) →
    HasLinnellDivisionRings K (FundamentalGroup X o)

end B0192

namespace B0192

universe u

def ComplexEmbedding : Prop :=
  ∀ (X : PolygonalComplex.{u}) [Finite X.D], X.IsReducible → X.HasNoProperPowers →
    ∀ x : X.V, IsHereditarilyHughesFreeEmbeddable (X.FundamentalGroup x)

def ExactRootOrder : Prop :=
  ∀ (ι : Type u) (w : FreeGroup ι), w ≠ 1 → ∀ n : ℕ, 0 < n →
    ∃ (F : Type) (_ : Group F) (_ : Finite F)
      (q : (FreeGroup ι ⧸ Subgroup.normalClosure {w ^ n}) →* F),
      Function.Surjective q ∧ orderOf (q (QuotientGroup.mk w)) = n

open Monoid.Coprod

def ProductBasis : Prop :=
  ∀ (A B : Type u) [Group A] [Group B] (w : Monoid.Coprod A B),
    IsLocallyIndicable A → IsLocallyIndicable B →
    (∀ a : A, ¬ IsConj w (inl a)) → (∀ b : B, ¬ IsConj w (inr b)) →
    (∀ z : Monoid.Coprod A B, ∀ n : ℕ, 2 ≤ n → w ≠ z ^ n) →
    let N := Subgroup.normalClosure {w}
    ∃ (s : (Monoid.Coprod A B ⧸ N) → Monoid.Coprod A B)
      (e : FreeGroup (Monoid.Coprod A B ⧸ N) ≃* N),
      (∀ g, QuotientGroup.mk' N (s g) = g) ∧
      ∀ g, (e (FreeGroup.of g)).val = s g * w * (s g)⁻¹

def PoweredProductSubgroups : Prop :=
  ∀ (A B : Type u) [Group A] [Group B] (w : Monoid.Coprod A B),
    IsHereditarilyHughesFreeEmbeddable A → IsHereditarilyHughesFreeEmbeddable B →
    (∀ a : A, ¬ IsConj w (inl a)) → (∀ b : B, ¬ IsConj w (inr b)) →
    (∀ z : Monoid.Coprod A B, ∀ n : ℕ, 2 ≤ n → w ≠ z ^ n) →
    ∀ n : ℕ, 0 < n → ∀ H : Subgroup (Monoid.Coprod A B ⧸ Subgroup.normalClosure {w ^ n}),
      IsHereditarilyHughesFreeEmbeddable H ↔ IsTorsionFreeGroup H

end B0192

namespace B0192

universe u

def HereditaryFiniteRelations : Prop :=
  ∀ (P G : Type u) [Group P] [Group G] (p : P →* G), Function.Surjective p →
    (IsHereditarilyHughesFreeEmbeddable G ↔ ∀ F : Finset P, (F : Set P) ⊆ p.ker →
      ∃ (H : Type u) (_ : Group H) (q : P →* H) (r : H →* G),
        (∀ x, r (q x) = p x) ∧ (∀ x ∈ F, q x = 1) ∧ IsHereditarilyHughesFreeEmbeddable H)

def InfiniteComplexEmbedding : Prop :=
  ∀ X : PolygonalComplex.{u}, X.HasNoProperPowers →
    (∀ S : Set X.D, S.Finite → S.Nonempty → ∃ d ∈ S, ∃ e ∈ (X.boundary d).edges,
      (∀ a ∈ S \ {d}, e ∉ (X.boundary a).edges) ∧
      ∀ (y : X.V) (p : X.Path (X.start d) y) (q : X.Path y y), e ∉ q.edges →
        X.projection (S \ {d}) (X.boundary d).word ≠
          X.projection (S \ {d}) (p.word * q.word * p.word⁻¹)) →
    ∀ x : X.V, IsHereditarilyHughesFreeEmbeddable (X.FundamentalGroup x)

end B0192

namespace B0192

universe u

def DirectionCriterion : Prop :=
  ∀ (G K : Type u) [Group G] [DivisionRing K] (X : CrossedProduct K G)
    (L : Subgroup G) (i : DivRep (X.sub L)),
    X.IsHughesFree L i ↔ i.IsEpic ∧ ∀ H : Subgroup L, H ≠ ⊥ → H.FG →
      ∃ (χ : H →* Multiplicative ℤ) (t : H), χ t = Multiplicative.ofAdd 1 ∧
        LinearIndependent (X.coefficientField i ((χ.ker.map H.subtype).map L.subtype))
          fun j : ℤ => i.map (X.subUnit L t.val) ^ j

end B0192

namespace B0192

universe u

def SeparatesCompactLoops (X : Type u) [TopologicalSpace X] (o : X) : Prop :=
  ∀ (C : Set X) (ho : o ∈ C), IsCompact C →
    ∃ (D : Type u) (_ : DivisionRing D) (ρ : FundamentalGroup C ⟨o, ho⟩ →* D),
      ∀ a b, ρ a = ρ b → FundamentalGroup.map
        (⟨Subtype.val, continuous_subtype_val⟩ : C(C, X)) ⟨o, ho⟩ a =
        FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(C, X)) ⟨o, ho⟩ b

def CompactDivisionRepresentation : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] (o : X),
    (∃ (D : Type u) (_ : DivisionRing D) (ρ : FundamentalGroup X o →* D),
      Function.Injective ρ) ↔ SeparatesCompactLoops X o

def IsFreelyIndecomposable (G : Type u) [Group G] : Prop :=
  ∀ (A B : Type u) [Group A] [Group B] [Nontrivial A] [Nontrivial B],
    ¬ Nonempty (Monoid.Coprod A B ≃* G)

def IndecomposableCoverDescent : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ConnectedSpace X] (o : X) (K : Type u) [DivisionRing K], IsThreeManifold X →
    IsTorsionFreeGroup (FundamentalGroup X o) → SeparatesCompactLoops X o →
    (∀ (E : Type u) [TopologicalSpace E] [PathConnectedSpace E] (p : E → X) (e : E),
      IsCoveringMap p → p e = o → Nontrivial (FundamentalGroup E e) →
      IsMulFG (FundamentalGroup E e) → IsFreelyIndecomposable (FundamentalGroup E e) →
      (∃ N : Subgroup (FundamentalGroup E e), N.Normal ∧ N.FiniteIndex ∧ IsLocallyIndicable N) ∧
        HasLinnellDivisionRings K (FundamentalGroup E e)) →
    (∀ H : Subgroup (FundamentalGroup X o), H.FG →
      (∃ N : Subgroup H, N.Normal ∧ N.FiniteIndex ∧ IsLocallyIndicable N) ∧
        HasLinnellDivisionRings K H) ∧ HasLinnellDivisionRings K (FundamentalGroup X o)

end B0192

namespace B0192

universe u

def DiskAttachmentCoherence : Prop :=
  ∀ (X : PolygonalComplex.{u}) (d : X.D),
    (∃ ι : Type u, Nonempty (X.Presentation {d}ᶜ ≃* FreeGroup ι)) →
    ∀ (x : X.V) (H : Subgroup (X.FundamentalGroup x)) (k : Type u) [Field k],
      IsCoherent (MonoidAlgebra k H)

end B0192

namespace B0192

universe u

def FreeProductGeneratorBound : Prop :=
  ∀ (A B : Type u) [Group A] [Group B] (s : Finset (Monoid.Coprod A B)),
    Subgroup.closure (s : Set (Monoid.Coprod A B)) = ⊤ →
    ∃ (a : Finset A) (b : Finset B), Subgroup.closure (a : Set A) = ⊤ ∧
      Subgroup.closure (b : Set B) = ⊤ ∧ a.card + b.card ≤ s.card

def FreeDecompositionDescent : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ConnectedSpace X] (o : X) (K : Type u) [DivisionRing K], IsThreeManifold X →
    IsTorsionFreeGroup (FundamentalGroup X o) →
    (∀ (E : Type u) [TopologicalSpace E] [PathConnectedSpace E] (p : E → X) (e : E),
      IsCoveringMap p → p e = o → Nontrivial (FundamentalGroup E e) →
      IsMulFG (FundamentalGroup E e) → IsFreelyIndecomposable (FundamentalGroup E e) →
      (∃ N : Subgroup (FundamentalGroup E e), N.Normal ∧ N.FiniteIndex ∧ IsLocallyIndicable N) ∧
        HasLinnellDivisionRings K (FundamentalGroup E e)) →
    (∀ H : Subgroup (FundamentalGroup X o), H.FG →
      (∃ N : Subgroup H, N.Normal ∧ N.FiniteIndex ∧ IsLocallyIndicable N) ∧
        HasLinnellDivisionRings K H) ∧ HasLinnellDivisionRings K (FundamentalGroup X o)

end B0192

namespace B0192

universe u

def FoxDerivativeCoherence : Prop :=
  ∀ (I J G k : Type u) [Group G] [Field k] (p : FreeGroup I →* G)
    (w : J → FreeGroup I), Function.Surjective p →
    p.ker = Subgroup.normalClosure (Set.range w) → IsHughesFreeEmbeddable G →
    (∀ S : Finset J, S.Nonempty → ∃ j ∈ S, ∃ d : FreeGroup I → MonoidAlgebra k G,
      (∀ a b, d (a * b) = d a + MonoidAlgebra.of k G (p a) * d b) ∧
      d (w j) ≠ 0 ∧ ∀ i ∈ S, i ≠ j → d (w i) = 0) →
    ∀ H : Subgroup G, IsCoherent (MonoidAlgebra k H)

def ComplexCoherence : Prop :=
  ∀ (X : PolygonalComplex.{u}) [Finite X.D], X.IsReducible → X.HasNoProperPowers →
    ∀ (x : X.V) (H : Subgroup (X.FundamentalGroup x)) (k : Type u) [Field k],
      IsCoherent (MonoidAlgebra k H)

end B0192

namespace B0192

universe u

open MulAction

def LocalGraphDescent : Prop :=
  ∀ (G K : Type u) [Group G] [DivisionRing K] (T : TreeAction G) (X : CrossedProduct K G),
    (∀ M : Subgroup G, M.FG → ∃ N : Subgroup M, N.FiniteIndex ∧ IsLocallyIndicable N) →
    (X.HasUniqueLinnell ↔
      ∀ v : T.V, ∃ j : DivRep (X.sub (stabilizer G v)), X.IsLinnell _ j) ∧
    ∀ i : ∀ v : T.V, DivRep (X.sub (stabilizer G v)), (∀ v, X.IsLinnell _ (i v)) →
      IsSylvesterDomain (X.treeRing T i) ∧ (∃ U : DivRep (X.treeRing T i), U.IsUniversal) ∧
      ∀ U : DivRep (X.treeRing T i), U.IsUniversal →
        X.IsLinnell ⊤ (X.treeRep T i U) ∧
        ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) (X.treeRing T i)),
          rightRank (A.map U.map) = innerRank A ∧
          ∀ (B : Type u) [DivisionRing B] (d : ℕ) (ρ : X.treeRing T i →+* Matrix (Fin d) (Fin d) B),
            blockRank (A.map ρ) ≤ d * rightRank (A.map U.map)

end B0192

namespace B0192

universe u

def SubgroupFlatDimension : Prop :=
  ∀ (G k D : Type u) [Group G] [Field k] [DivisionRing D] (H : Subgroup G)
    (φ : MonoidAlgebra k G →+* D), HasRightFlatDimensionLEOne φ →
      ∀ (B : Subfield D) (ψ : MonoidAlgebra k H →+* B),
        (∀ (h : H) (a : k), (ψ (MonoidAlgebra.single h a) : D) =
          φ (MonoidAlgebra.single h.val a)) → HasRightFlatDimensionLEOne ψ

def ComplexFlatDimension : Prop :=
  ∀ (X : PolygonalComplex.{u}) [Finite X.D], X.IsReducible → X.HasNoProperPowers →
    ∀ (x : X.V) (H : Subgroup (X.FundamentalGroup x)) (k : Type u) [Field k],
      ∃ (D : Type u) (_ : DivisionRing D) (φ : MonoidAlgebra k H →+* D),
        Function.Injective φ ∧ Subfield.closure (Set.range φ) = ⊤ ∧
        (∀ (L : Subgroup H) (n : ℕ) (g : Fin n → H),
          (∀ i j, g i * (g j)⁻¹ ∈ L → i = j) →
          LinearIndependent
            (Subfield.closure (Set.range fun t : L × k => φ (MonoidAlgebra.single t.1.val t.2)))
            (fun i => φ (MonoidAlgebra.single (g i) 1))) ∧ HasRightFlatDimensionLEOne φ

end B0192

namespace B0192

universe u

def CommutingSquaresDivision : Prop :=
  ∀ (G : Type u) [Group G], IsTorsionFreeGroup G →
    (∀ a b : G, a ^ 2 * b ^ 2 = b ^ 2 * a ^ 2) →
    (∀ H : Subgroup G, H.FG → ∃ N : Subgroup H, N.Normal ∧ N.FiniteIndex ∧
      (∀ a b : N, a * b = b * a) ∧ ∀ x : H, x ^ 2 ∈ N) ∧
    ∀ (K : Type u) [DivisionRing K], HasLinnellDivisionRings K G

end B0192

namespace B0192

universe u

def AbelianByCyclicDivision : Prop :=
  ∀ (G Q : Type u) [Group G] [Group Q] [IsCyclic Q], IsTorsionFreeGroup G →
    ∀ p : G →* Q, (∀ a b : p.ker, a * b = b * a) →
      IsHereditarilyHughesFreeEmbeddable G ∧
        ∀ (H : Subgroup G) (K : Type u) [DivisionRing K], HasLinnellDivisionRings K H

end B0192

namespace B0192

open Monoid.Coprod

universe u

def PowerPresentationCoherence : Prop :=
  ∀ (I J G Q k : Type u) [Group G] [Group Q] [Field k] (p : FreeGroup I →* G)
    (w : J → FreeGroup I) (n : J → ℕ), Function.Surjective p → (∀ j, 0 < n j) →
    p.ker = Subgroup.normalClosure (Set.range fun j => w j ^ n j) →
    ∀ (F : Type) [Group F] [Finite F] (q : G →* F), (∀ j, orderOf (q (p (w j))) = n j) →
    IsHughesFreeEmbeddable q.ker →
    ∀ π : G →* Q, IsLocallyIndicable Q →
    (∀ S : Finset J, S.Nonempty → ∃ j ∈ S, ∃ d : FreeGroup I → MonoidAlgebra k G,
      (∀ a b, d (a * b) = d a + MonoidAlgebra.of k G (p a) * d b) ∧
      d (w j) ≠ 0 ∧ Set.InjOn π ↑(d (w j)).coeff.support ∧ ∀ i ∈ S, i ≠ j → d (w i) = 0) →
    ∀ H : Subgroup G, IsCoherent (MonoidAlgebra k H)

def PoweredProductCoherence : Prop :=
  ∀ (X Y : PolygonalComplex.{u}) [Finite X.D] [Finite Y.D], X.IsReducible →
    X.HasNoProperPowers → Y.IsReducible → Y.HasNoProperPowers → ∀ (x : X.V) (y : Y.V),
    let A := X.FundamentalGroup x
    let B := Y.FundamentalGroup y
    ∀ w : Monoid.Coprod A B, (∀ a : A, ¬ IsConj w (inl a)) → (∀ b : B, ¬ IsConj w (inr b)) →
    (∀ z : Monoid.Coprod A B, ∀ n : ℕ, 2 ≤ n → w ≠ z ^ n) →
    ∀ n : ℕ, 0 < n →
    let G := Monoid.Coprod A B ⧸ Subgroup.normalClosure {w ^ n}
    (∃ (F : Type) (_ : Group F) (_ : Finite F) (q : G →* F),
      Function.Surjective q ∧ orderOf (q (QuotientGroup.mk w)) = n) →
    ∀ (H : Subgroup G) (k : Type u) [Field k], IsCoherent (MonoidAlgebra k H)

end B0192

namespace B0192

universe u v

def IndicableNoncompactCovers (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ (E : Type u) [TopologicalSpace E] [PathConnectedSpace E] (p : E → X),
    IsCoveringMap p → ¬ CompactSpace E → ∀ e : E, Nontrivial (FundamentalGroup E e) →
      IsMulFG (FundamentalGroup E e) →
        ∃ χ : FundamentalGroup E e →* Multiplicative ℤ, Function.Surjective χ

def AbelianIntersectionDivision : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [ConnectedSpace X],
    IsThreeManifold X → IndicableNoncompactCovers X →
    ∀ (U V : Set X), IsOpen U → IsOpen V → U ∪ V = Set.univ →
      IsPathConnected U → IsPathConnected V → IsPathConnected (U ∩ V) →
    ∀ a : ↥(U ∩ V), IsMulFG (FundamentalGroup X a.val) →
      IsTorsionFreeGroup (FundamentalGroup X a.val) →
      (∀ g : FundamentalGroup X a.val, g ≠ 1 →
        ∃ H : Subgroup (FundamentalGroup X a.val), H.FiniteIndex ∧ g ∉ H) →
      IsMulFG (FundamentalGroup ↥(U ∩ V) a) →
      (∀ g h : FundamentalGroup ↥(U ∩ V) a, g * h = h * g) →
      Function.Injective (FundamentalGroup.map
        (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(U ∩ V), X)) a) →
    ∀ (K : Type u) [DivisionRing K],
      HasLinnellDivisionRings K (FundamentalGroup U ⟨a.val, a.2.1⟩) →
      HasLinnellDivisionRings K (FundamentalGroup V ⟨a.val, a.2.2⟩) →
      ∀ x : X, HasLinnellDivisionRings K (FundamentalGroup X x)

def NonseparatingDivision : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [ConnectedSpace X],
    IsThreeManifold X → IndicableNoncompactCovers X →
    ∀ (U V : Set X), IsOpen U → IsOpen V → U ∪ V = Set.univ → IsPathConnected U →
    ∀ (Y : Type v) [TopologicalSpace Y] [PathConnectedSpace Y] (e : V ≃ₜ Y × ℝ),
      (∀ a : V, a.val ∈ U ↔ (e a).2 ≠ 0) →
      (∀ a : V, Function.Injective (FundamentalGroup.map
        (⟨Subtype.val, continuous_subtype_val⟩ : C(V, X)) a)) →
    ∀ (K : Type u) [DivisionRing K] (x : U), HasLinnellDivisionRings K (FundamentalGroup U x) →
      ∀ y : X, IsLocallyIndicable (FundamentalGroup X y) ∧
        HasLinnellDivisionRings K (FundamentalGroup X y)

end B0192

namespace B0192

open Bundle

universe u v

def BundleEmbedding : Prop :=
  ∀ (B : Type v) [TopologicalSpace B] [T1Space B] (q : ℝ → B), IsCoveringMap q →
    ∀ (F : Type (max u v)) [TopologicalSpace F] (E : B → Type (max u v))
      [∀ b, TopologicalSpace (E b)]
      [∀ b, Nonempty (E b)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
      (t : ℝ) (a : E (q t)),
      let j := FundamentalGroup.map ⟨_, FiberBundle.continuous_totalSpaceMk F E (q t)⟩ a
      (Function.Injective j ∧ ∃ χ : FundamentalGroup (TotalSpace F E)
        (TotalSpace.mk' F (q t) a) →* Multiplicative ℤ, j.range = χ.ker) ∧
      (IsHereditarilyHughesFreeEmbeddable
        (FundamentalGroup (TotalSpace F E) (TotalSpace.mk' F (q t) a)) ↔
        IsHereditarilyHughesFreeEmbeddable (FundamentalGroup (E (q t)) a))

def BundleOneRelatorDivision : Prop :=
  ∀ (B : Type v) [TopologicalSpace B] [T1Space B] (q : ℝ → B), IsCoveringMap q →
    ∀ (F : Type (max u v)) [TopologicalSpace F] (E : B → Type (max u v))
      [∀ b, TopologicalSpace (E b)]
      [∀ b, Nonempty (E b)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
      (t : ℝ) (a : E (q t)),
      let G := FundamentalGroup (TotalSpace F E) (TotalSpace.mk' F (q t) a)
      IsTorsionFreeGroup G →
      ∀ (ι : Type (max u v)) (r : FreeGroup ι),
        Nonempty (FundamentalGroup (E (q t)) a ≃* (FreeGroup ι ⧸ Subgroup.normalClosure {r})) →
        IsHereditarilyHughesFreeEmbeddable G ∧
          ∀ (H : Subgroup G) (K : Type (max u v)) [DivisionRing K], HasLinnellDivisionRings K H

end B0192

namespace B0192

universe u

def FiniteExtensionDivision : Prop :=
  ∀ (G K : Type u) [Group G] [DivisionRing K] (N : Subgroup G) [N.Normal] [N.FiniteIndex]
    (X : CrossedProduct K G) (B : DivRep (X.sub N)), X.IsHughesFree N B →
    ∀ s : G ⧸ N → G, (∀ a, (s a : G ⧸ N) = a) →
    ∀ (Y : CrossedProduct B.D (G ⧸ N)) (q : X.R →+* Y.R),
      (∀ x : X.sub N, q x.val = Y.coeff (B.map x)) →
      (∀ a, q (X.unit (s a)) = Y.unit a) →
      (X.HasUniqueLinnell ↔ NoZeroDivisors Y.R) ∧
        ∀ i : DivRep (X.sub ⊤), X.IsLinnell ⊤ i →
          ∃ e : Y.R ≃+* i.D, ∀ x : X.sub ⊤, e (q x.val) = i.map x

end B0192

namespace B0192

universe u

open MulAction

def ResiduallyFreeCombination : Prop :=
  ∀ (G : Type u) [Group G] (T : TreeAction G),
    (∀ v : T.V, ∀ g : stabilizer G v, g ≠ 1 →
      ∃ (ι : Type u) (f : stabilizer G v →* FreeGroup ι), f g ≠ 1) →
    (∀ x y, T.graph.Adj x y →
      ∀ a b : ↥(stabilizer G x ⊓ stabilizer G y), a * b = b * a) →
    IsLocallyIndicable G

def DirectProductVertexEmbedding : Prop :=
  ∀ (G : Type u) [Group G] (T : TreeAction G),
    (∀ v : T.V, ∃ (ι κ : Type u) (f : stabilizer G v →* FreeGroup ι × FreeGroup κ),
      Function.Injective f) →
    (∀ x y, T.graph.Adj x y →
      ∀ a b : ↥(stabilizer G x ⊓ stabilizer G y), a * b = b * a) →
    IsHereditarilyHughesFreeEmbeddable G

def ResiduallyFreeDescent : Prop :=
  ∀ (G K : Type u) [Group G] [DivisionRing K] (T : TreeAction G) (N : Subgroup G)
    [N.Normal] [N.FiniteIndex], IsTorsionFreeGroup G →
    (∀ v : T.V, ∀ g : stabilizer N v, g ≠ 1 →
      ∃ (ι : Type u) (f : stabilizer N v →* FreeGroup ι), f g ≠ 1) →
    (∀ x y, T.graph.Adj x y →
      ∀ a b : ↥(stabilizer N x ⊓ stabilizer N y), a * b = b * a) →
    (∀ v : T.V, HasLinnellDivisionRings K (stabilizer G v)) →
    HasLinnellDivisionRings K G

end B0192

namespace B0192

open Set

universe u v

def EmbedsInProductOfFreeGroups (A : Type u) [Group A] : Prop :=
  ∃ (ι κ : Type u) (f : A →* FreeGroup ι × FreeGroup κ), Function.Injective f

def SeparatingEmbedding : Prop :=
  ∀ (X : Type u) [TopologicalSpace X], IsThreeManifold X →
    ∀ (U V : Set X), U ∪ V = univ → IsOpen U → IsOpen V → IsPathConnected U →
      IsPathConnected V → IsPathConnected (U ∩ V) →
    ∀ a : ↥(U ∩ V), (∀ g h : FundamentalGroup ↥(U ∩ V) a, g * h = h * g) →
      Function.Injective (FundamentalGroup.map
        (⟨Set.inclusion inter_subset_left, continuous_inclusion _⟩ : C(↥(U ∩ V), U)) a) →
      Function.Injective (FundamentalGroup.map
        (⟨Set.inclusion inter_subset_right, continuous_inclusion _⟩ : C(↥(U ∩ V), V)) a) →
      EmbedsInProductOfFreeGroups (FundamentalGroup U ⟨a.val, a.2.1⟩) →
      EmbedsInProductOfFreeGroups (FundamentalGroup V ⟨a.val, a.2.2⟩) →
      ∀ x : X, IsHereditarilyHughesFreeEmbeddable (FundamentalGroup X x)

def NonseparatingEmbedding : Prop :=
  ∀ (X : Type u) [TopologicalSpace X], IsThreeManifold X →
    ∀ (U V : Set X), U ∪ V = univ → IsOpen U → IsOpen V → IsPathConnected U →
    ∀ (Y : Type v) [TopologicalSpace Y] [PathConnectedSpace Y] (e : V ≃ₜ Y × ℝ),
      (∀ a : V, a.val ∈ U ↔ (e a).2 ≠ 0) →
      (∀ a : V, ∀ g h : FundamentalGroup V a, g * h = h * g) →
      (∀ a : ↥(U ∩ V), Function.Injective (FundamentalGroup.map
        (⟨Set.inclusion inter_subset_left, continuous_inclusion _⟩ : C(↥(U ∩ V), U)) a)) →
      ∀ x : U, EmbedsInProductOfFreeGroups (FundamentalGroup U x) →
      ∀ z : X, IsHereditarilyHughesFreeEmbeddable (FundamentalGroup X z)

end B0192

namespace B0192

open Filter Topology B0096

universe u v

def ArtinExtension : Prop :=
  ∀ (V ι : Type u) (Γ : SimpleGraph V) (F : Subgroup (FreeGroup ι))
    (a : F →* MulAut (RightAngledArtinGroup Γ)),
    IsHereditarilyHughesFreeEmbeddable (SemidirectProduct (RightAngledArtinGroup Γ) F a)

def SpecialChainDependence : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], ∃ (X : PrecubicalSet) (v : X.cube 0), X.IsSpecial ∧ X.IsCompact ∧
    X.IsConnected ∧ X.HasDimension 5 ∧ ∃ (G : Type) (_ : Group G),
      Nonempty (G ≃* X.FundamentalGroup v) ∧ IsHughesFreeEmbeddable (ULift.{v} G) ∧
      ∃ c c' : ℕ → Subgroup G, IsResidualChain c ∧ IsResidualChain c' ∧
        (∀ j, c' j ≤ c j) ∧ (∀ j, ∃ e, (c j).index = p ^ e) ∧
        (∀ j, ∃ e, (c' j).index = p ^ e) ∧
        (∃ L : ℝ, 0 < L ∧
          Tendsto (fun j => (groupBetti (ZMod p) (c j) 4 : ℝ) / (c j).index) atTop (𝓝 L)) ∧
        Tendsto (fun j => (groupBetti (ZMod p) (c' j) 4 : ℝ) / (c' j).index) atTop (𝓝 0) ∧
        ∃ L L' : ℝ, L ≠ L' ∧
          Tendsto (fun j => (groupBetti (ZMod p) (c j) 3 : ℝ) / (c j).index) atTop (𝓝 L) ∧
          Tendsto (fun j => (groupBetti (ZMod p) (c' j) 3 : ℝ) / (c' j).index) atTop (𝓝 L')

end B0192
