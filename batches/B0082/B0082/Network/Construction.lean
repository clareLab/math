module

public import B0082.Code.ReedSolomon
public import B0082.Statements.Main

@[expose] public section

namespace B0082

open B0073 B0073.Network

open Matrix

variable (F : Type) [Field F] [Fintype F] (m : ℕ) [Fact (1 < m)] (h : ℕ)

abbrev RowVertex : Type := CongruenceElement F m ⧸ rowSubgroup F m h

abbrev ColumnVertex : Type := CongruenceElement F m ⧸ columnSubgroup F m

abbrev KernelElement : Type := {g : CongruenceElement F m // levelOneMap h g = 0}

abbrev OffKernelElement : Type := {g : CongruenceElement F m // levelOneMap h g ≠ 0}

abbrev TannerVertex : Type :=
  RowVertex F m h ⊕ ColumnVertex F m ⊕ (KernelElement F m h ⊕ KernelElement F m h)

abbrev TannerEdge : Type := OffKernelElement F m h ⊕ (KernelElement F m h ⊕ KernelElement F m h)

variable {F m h}

noncomputable def rowOf (g : CongruenceElement F m) : TannerVertex F m h :=
  .inl (QuotientGroup.mk g)

noncomputable def columnOf (g : CongruenceElement F m) : TannerVertex F m h :=
  .inr (.inl (QuotientGroup.mk g))

def sourceOf (δ : KernelElement F m h) : TannerVertex F m h := .inr (.inr (.inl δ))

def sinkOf (δ : KernelElement F m h) : TannerVertex F m h := .inr (.inr (.inr δ))

noncomputable def tannerEnds : TannerEdge F m h → TannerVertex F m h × TannerVertex F m h
  | .inl g => (rowOf g.1, columnOf g.1)
  | .inr (.inl δ) => (rowOf δ.1, sourceOf δ)
  | .inr (.inr δ) => (sinkOf δ, columnOf δ.1)

def edgeElement : TannerEdge F m h → CongruenceElement F m
  | .inl g => g.1
  | .inr (.inl δ) => δ.1
  | .inr (.inr δ) => δ.1

variable (F m h) in
noncomputable def tannerNetwork : Network where
  V := TannerVertex F m h
  E := TannerEdge F m h
  S := KernelElement F m h
  fintypeV := Fintype.ofFinite _
  fintypeE := Fintype.ofFinite _
  fintypeS := Fintype.ofFinite _
  decEqV := Classical.decEq _
  decEqE := Classical.decEq _
  decEqS := Classical.decEq _
  ends := tannerEnds
  cap _ := 1
  src := sourceOf
  snk := sinkOf

omit [Fintype F] in
theorem incident_row {e : TannerEdge F m h} {r : RowVertex F m h}
    (he : (tannerEnds e).1 = .inl r ∨ (tannerEnds e).2 = .inl r) :
    (tannerEnds e).1 = .inl r ∧ QuotientGroup.mk (edgeElement e) = r := by
  rcases e with g | δ | δ <;>
    rcases he with he | he <;> simp_all [tannerEnds, rowOf, columnOf, sourceOf, sinkOf, edgeElement]

omit [Fintype F] in
theorem incident_column {e : TannerEdge F m h} {c : ColumnVertex F m}
    (he : (tannerEnds e).1 = .inr (.inl c) ∨ (tannerEnds e).2 = .inr (.inl c)) :
    (tannerEnds e).2 = .inr (.inl c) ∧ QuotientGroup.mk (edgeElement e) = c := by
  rcases e with g | δ | δ <;>
    rcases he with he | he <;> simp_all [tannerEnds, rowOf, columnOf, sourceOf, sinkOf, edgeElement]

omit [Fintype F] in
theorem incident_source {e : TannerEdge F m h} {δ : KernelElement F m h}
    (he : (tannerEnds e).1 = sourceOf δ ∨ (tannerEnds e).2 = sourceOf δ) :
    e = .inr (.inl δ) := by
  rcases e with g | δ' | δ' <;>
    rcases he with he | he <;> simp_all [tannerEnds, rowOf, columnOf, sourceOf, sinkOf]

omit [Fintype F] in
theorem incident_sink {e : TannerEdge F m h} {δ : KernelElement F m h}
    (he : (tannerEnds e).1 = sinkOf δ ∨ (tannerEnds e).2 = sinkOf δ) :
    e = .inr (.inr δ) := by
  rcases e with g | δ' | δ' <;>
    rcases he with he | he <;> simp_all [tannerEnds, rowOf, columnOf, sourceOf, sinkOf]

omit [Fintype F] in
theorem edgeElement_injective_row {e e' : TannerEdge F m h} {r : RowVertex F m h}
    (he : (tannerEnds e).1 = .inl r) (he' : (tannerEnds e').1 = .inl r)
    (hp : edgeElement e = edgeElement e') : e = e' := by
  rcases e with ⟨g, hg⟩ | ⟨δ, hδ⟩ | ⟨δ, hδ⟩ <;> rcases e' with ⟨g', hg'⟩ | ⟨δ', hδ'⟩ | ⟨δ', hδ'⟩ <;>
    simp only [tannerEnds, rowOf, columnOf, sourceOf, sinkOf, edgeElement, reduceCtorEq]
      at he he' hp
  all_goals first
    | (subst hp; rfl)
    | exact absurd (hp ▸ hδ') hg
    | exact absurd (hp.symm ▸ hδ) hg'

omit [Fintype F] in
theorem edgeElement_injective_column {e e' : TannerEdge F m h} {c : ColumnVertex F m}
    (he : (tannerEnds e).2 = .inr (.inl c)) (he' : (tannerEnds e').2 = .inr (.inl c))
    (hp : edgeElement e = edgeElement e') : e = e' := by
  rcases e with ⟨g, hg⟩ | ⟨δ, hδ⟩ | ⟨δ, hδ⟩ <;> rcases e' with ⟨g', hg'⟩ | ⟨δ', hδ'⟩ | ⟨δ', hδ'⟩ <;>
    simp only [tannerEnds, rowOf, columnOf, sourceOf, sinkOf, edgeElement, reduceCtorEq,
      Sum.inr.injEq] at he he' hp
  all_goals first
    | (subst hp; rfl)
    | exact absurd (hp ▸ hδ') hg
    | exact absurd (hp.symm ▸ hδ) hg'

theorem tannerNetwork_isSimple (hfrob : ∀ a b : F, (a + b) ^ h = a ^ h + b ^ h) (hh : 0 < h) :
    (tannerNetwork F m h).IsSimple := by
  constructor
  · intro e
    change (tannerEnds e).1 ≠ (tannerEnds e).2
    rcases e with g | δ | δ <;> simp [tannerEnds, rowOf, columnOf, sourceOf, sinkOf]
  · intro e f hef
    change tannerEnds e = tannerEnds f ∨ tannerEnds e = (tannerEnds f).swap at hef
    rcases e with ⟨g, hg⟩ | δ | δ <;> rcases f with ⟨g', hg'⟩ | δ' | δ'
    · rcases hef with hef | hef
      · have h1 := Sum.inl.inj (congrArg Prod.fst hef)
        have h2 := Sum.inl.inj (Sum.inr.inj (congrArg Prod.snd hef))
        exact congrArg Sum.inl (Subtype.ext (eq_of_row_column hfrob hh h1 h2))
      · exact absurd (congrArg Prod.fst hef) (by simp [tannerEnds, rowOf, columnOf])
    all_goals
      simp only [tannerEnds, rowOf, columnOf, sourceOf, sinkOf, Prod.swap, Prod.mk.injEq,
        Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, false_and, and_false, or_false] at hef ⊢
    all_goals first
      | exact congrArg (fun x => Sum.inr (Sum.inl x)) hef.2
      | exact congrArg (fun x => Sum.inr (Sum.inr x)) hef.1

theorem tannerNetwork_isLeaf_source (δ : KernelElement F m h) :
    (tannerNetwork F m h).IsLeaf (sourceOf δ) := by
  unfold Network.IsLeaf
  rw [Finset.card_eq_one]
  refine ⟨.inr (.inl δ), Finset.ext fun e => ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun he => Finset.mem_singleton.2 (incident_source he),
    fun he => (Finset.mem_singleton.1 he) ▸ Or.inr rfl⟩

theorem tannerNetwork_isLeaf_sink (δ : KernelElement F m h) :
    (tannerNetwork F m h).IsLeaf (sinkOf δ) := by
  unfold Network.IsLeaf
  rw [Finset.card_eq_one]
  refine ⟨.inr (.inr δ), Finset.ext fun e => ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun he => Finset.mem_singleton.2 (incident_sink he),
    fun he => (Finset.mem_singleton.1 he) ▸ Or.inl rfl⟩

theorem tannerNetwork_hasLeafTerminals : (tannerNetwork F m h).HasLeafTerminals := by
  refine ⟨fun δ δ' hδ => ?_, fun δ δ' hδ => ?_, fun δ δ' => ?_, fun δ =>
    ⟨tannerNetwork_isLeaf_source δ, tannerNetwork_isLeaf_sink δ⟩⟩
  · exact Sum.inl.inj (Sum.inr.inj (Sum.inr.inj hδ))
  · exact Sum.inr.inj (Sum.inr.inj (Sum.inr.inj hδ))
  · simp [tannerNetwork, sourceOf, sinkOf]

end B0082
