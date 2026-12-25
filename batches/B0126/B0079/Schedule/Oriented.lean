module

public import B0079.Schedule.Underlying
public import B0079.Graph.Cycle

@[expose] public section

namespace B0079

noncomputable section

universe u

variable {N : GraphNetwork} {F : Type u} [Field F] {h : ℕ} (C : ScheduledCode F N 1 h)

include C

open Classical in
def orientedEnds (e : N.graph.edgeSet) : N.V × N.V :=
  if he : ∃ t, edgeOf C t = e then (C.sender he.choose, C.receiver he.choose) else Quot.out e.1

theorem mk_orientedEnds (e : N.graph.edgeSet) :
    s((orientedEnds C e).1, (orientedEnds C e).2) = e.1 := by
  unfold orientedEnds
  split_ifs with he
  · exact congrArg Subtype.val he.choose_spec
  · exact Quot.out_eq e.1

def oriented : B0073.Network where
  V := N.V
  E := ↥N.graph.edgeSet
  S := N.S
  fintypeE := Fintype.ofFinite _
  decEqE := Classical.decEq _
  ends := orientedEnds C
  cap _ := 1
  src := N.source
  snk := N.terminal

theorem eq_of_edgeOf {t t' : C.ι} (he : edgeOf C t = edgeOf C t') : t = t' := by
  have h1 : s(C.sender t', C.receiver t') = s(C.sender t, C.receiver t) :=
    (congrArg Subtype.val he).symm
  have key := C.usage (C.sender t) (C.receiver t)
  have hc : Fintype.card {x // s(C.sender x, C.receiver x) = s(C.sender t, C.receiver t)} ≤ 1 :=
    key
  have := Fintype.card_le_one_iff.mp hc ⟨t, rfl⟩ ⟨t', h1⟩
  exact congrArg Subtype.val this

theorem orientedEnds_edgeOf (t : C.ι) :
    orientedEnds C (edgeOf C t) = (C.sender t, C.receiver t) := by
  unfold orientedEnds
  split_ifs with h1
  · rw [eq_of_edgeOf C h1.choose_spec]
  · exact absurd ⟨t, rfl⟩ h1

theorem isSimple_oriented : (oriented C).IsSimple := by
  constructor
  · intro e he
    have h1 := mk_orientedEnds C e
    have h2 : (e.1 : Sym2 N.V) = s((orientedEnds C e).1, (orientedEnds C e).1) := by
      rw [← h1]
      exact congrArg (fun y => s((orientedEnds C e).1, y)) he.symm
    have := N.graph.not_isDiag_of_mem_edgeSet e.2
    rw [h2, Sym2.mk_isDiag_iff] at this
    exact this rfl
  · intro e f hef
    apply Subtype.ext
    rw [← mk_orientedEnds C e, ← mk_orientedEnds C f]
    rcases hef with hef | hef
    · exact congrArg (fun o : N.V × N.V => s(o.1, o.2)) hef
    · show s((orientedEnds C e).1, (orientedEnds C e).2) = _
      rw [show orientedEnds C e = (orientedEnds C f).swap from hef]
      exact Sym2.eq_swap

theorem oriented_mk_augmentedEnds (a : (oriented C).E ⊕ (oriented C).S) :
    s(((oriented C).augmentedEnds a).1, ((oriented C).augmentedEnds a).2) =
      Sum.elim (fun e : (oriented C).E => e.1) (fun i => s(N.source i, N.terminal i)) a := by
  cases a with
  | inl e => exact mk_orientedEnds C e
  | inr i => rfl

theorem oriented_adj_of_augmentedEnds {g : ℕ} (hN : N.AugmentedGirthAtLeast g)
    (a : (oriented C).E ⊕ (oriented C).S) {x y : N.V}
    (hxy : (oriented C).augmentedEnds a = (x, y)) :
    (N.graph ⊔ N.demandGraph).Adj x y := by
  have hm := oriented_mk_augmentedEnds C a
  rw [hxy] at hm
  cases a with
  | inl e =>
    left
    have := e.2
    have hm' : (e.1 : Sym2 N.V) = s(x, y) := hm.symm
    rw [hm'] at this
    exact this
  | inr i =>
    right
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy
    exact ⟨(hN.1 i).1, Or.inl ⟨i, rfl, rfl⟩⟩

theorem oriented_mk_augmentedEnds_injective {g : ℕ} (hN : N.AugmentedGirthAtLeast g)
    {a a' : (oriented C).E ⊕ (oriented C).S}
    (hs : s(((oriented C).augmentedEnds a).1, ((oriented C).augmentedEnds a).2) =
      s(((oriented C).augmentedEnds a').1, ((oriented C).augmentedEnds a').2)) : a = a' := by
  rw [oriented_mk_augmentedEnds, oriented_mk_augmentedEnds] at hs
  cases a with
  | inl e =>
    cases a' with
    | inl e' => exact congrArg Sum.inl (Subtype.ext hs)
    | inr i =>
      have := e.2
      rw [show e.1 = s(N.source i, N.terminal i) from hs] at this
      exact ((hN.1 i).2 this).elim
  | inr i =>
    cases a' with
    | inl e' =>
      have := e'.2
      rw [show e'.1 = s(N.source i, N.terminal i) from hs.symm] at this
      exact ((hN.1 i).2 this).elim
    | inr j => exact congrArg Sum.inr (hN.2.1 i j hs)

theorem oriented_cycle {g : ℕ} (hN : N.AugmentedGirthAtLeast g) (n : ℕ)
    (c : Fin (n + 1) → (oriented C).E ⊕ (oriented C).S) (v : Fin (n + 1) → (oriented C).V)
    (hcyc : B0073.IsCycle (oriented C).augmentedEnds c v) : g ≤ n + 1 := by
  obtain ⟨hc, hv, hends⟩ := hcyc
  have hadj : ∀ k, (N.graph ⊔ N.demandGraph).Adj (v k) (v (k + 1)) := by
    intro k
    rcases hends k with h | h
    · exact oriented_adj_of_augmentedEnds C hN _ h
    · exact (oriented_adj_of_augmentedEnds C hN _ h).symm
  rcases Nat.lt_or_ge n 2 with hn | hn
  · exfalso
    rcases Nat.lt_or_ge n 1 with hn1 | hn1
    · have hn0 : n = 0 := by omega
      subst hn0
      have := hadj 0
      have e : (0 : Fin (0 + 1)) + 1 = 0 := by decide
      exact this.ne (congrArg v e.symm)
    · have hn' : n = 1 := by omega
      subst hn'
      have e0 : (oriented C).augmentedEnds (c 0) = (v 0, v 1) ∨
          (oriented C).augmentedEnds (c 0) = (v 1, v 0) := hends 0
      have e1 : (oriented C).augmentedEnds (c 1) = (v 1, v 0) ∨
          (oriented C).augmentedEnds (c 1) = (v 0, v 1) := hends 1
      have h1 : s(((oriented C).augmentedEnds (c 0)).1, ((oriented C).augmentedEnds (c 0)).2) =
          s(((oriented C).augmentedEnds (c 1)).1, ((oriented C).augmentedEnds (c 1)).2) := by
        rcases e0 with e0 | e0 <;> rcases e1 with e1 | e1 <;> rw [e0, e1] <;>
          simp [Sym2.eq_swap]
      have := hc (oriented_mk_augmentedEnds_injective C hN h1)
      exact absurd this (by decide)
  · have h1 := egirth_le_of_cycle hn v hv hadj
    have h2 := hN.2.2
    exact_mod_cast h2.trans h1

def forwardTransmission (t : C.ι) : (oriented C).Transmission F (N.S × Fin h) :=
  ⟨edgeOf C t, true, C.coeff t⟩

theorem sender_forwardTransmission (t : C.ι) :
    (oriented C).sender (forwardTransmission C t) = C.sender t := by
  show (orientedEnds C (edgeOf C t)).1 = _
  rw [orientedEnds_edgeOf]

theorem receiver_forwardTransmission (t : C.ι) :
    (oriented C).receiver (forwardTransmission C t) = C.receiver t := by
  show (orientedEnds C (edgeOf C t)).2 = _
  rw [orientedEnds_edgeOf]

def forwardCode : List ((oriented C).Transmission F (N.S × Fin h)) :=
  (sortedTransmissions C).map (forwardTransmission C)

theorem nodup_forwardCode :
    ((forwardCode C).map B0073.Network.Transmission.edge).Nodup := by
  rw [forwardCode, List.map_map]
  refine List.Nodup.map (fun t t' h => eq_of_edgeOf C h) ?_
  exact (List.mergeSort_perm _ _).nodup_iff.mpr (Finset.nodup_toList _)

theorem forward_forwardCode : ∀ t ∈ forwardCode C, t.forward = true := by
  intro t ht
  obtain ⟨x, -, rfl⟩ := List.mem_map.mp ht
  rfl

theorem isLinearCode_forwardCode : (oriented C).IsLinearCode Prod.fst (forwardCode C) := by
  constructor
  · intro l₁ t l₂ hC
    obtain ⟨L₁, L₂, hL, rfl, h2⟩ := List.map_eq_append_iff.mp hC
    obtain ⟨x, L₃, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.mp h2
    refine (congrArg (fun v => (forwardTransmission C x).codingVector ∈
      (oriented C).knowledge Prod.fst (List.map (forwardTransmission C) L₁) v)
      (sender_forwardTransmission C x)).mpr ?_
    have hsort := pairwise_sortedTransmissions C
    rw [hL, List.pairwise_append, List.pairwise_cons] at hsort
    have key : knowledge F N C.receiver C.time C.coeff (C.sender x) (C.time x) ≤
        (oriented C).knowledge Prod.fst (List.map (forwardTransmission C) L₁) (C.sender x) := by
      refine Submodule.span_mono ?_
      rintro f (⟨p, hp, rfl⟩ | ⟨t', ht', hlt, rfl⟩)
      · exact Or.inl ⟨p, hp, rfl⟩
      · have hmem : t' ∈ L₁ := by
          have hm := mem_sortedTransmissions C t'
          rw [hL, List.mem_append, List.mem_cons] at hm
          rcases hm with hm | rfl | hm
          · exact hm
          · omega
          · have := hsort.2.1.1 t' hm
            simp only [decide_eq_true_eq] at this
            omega
        exact Or.inr ⟨forwardTransmission C t', List.mem_map_of_mem hmem,
          (receiver_forwardTransmission C t').trans ht', rfl⟩
    exact key (C.causal x)
  · rintro ⟨i, j⟩
    obtain ⟨n, hn⟩ := C.decodes i j
    have key : knowledge F N C.receiver C.time C.coeff (N.terminal i) n ≤
        (oriented C).knowledge Prod.fst (forwardCode C) (N.terminal i) := by
      refine Submodule.span_mono ?_
      rintro f (⟨p, hp, rfl⟩ | ⟨t', ht', -, rfl⟩)
      · exact Or.inl ⟨p, hp, rfl⟩
      · exact Or.inr ⟨forwardTransmission C t',
          List.mem_map_of_mem (mem_sortedTransmissions C t'),
          (receiver_forwardTransmission C t').trans ht', rfl⟩
    exact key hn

theorem card_edges_oriented : Fintype.card (oriented C).E = Nat.card N.graph.edgeSet := by
  show Fintype.card (oriented C).E = Nat.card (oriented C).E
  rw [@Nat.card_eq_fintype_card _ (oriented C).fintypeE]

end

end B0079
