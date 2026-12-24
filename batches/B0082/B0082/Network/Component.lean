module

public import B0082.Network.Restriction
public import B0082.Network.Distance

@[expose] public section

namespace B0082

open B0073 B0073.Network

namespace Network

variable (N : Network)

theorem component_closed (C : N.underlyingGraph.ConnectedComponent) (e : N.E) :
    (N.ends e).1 ∈ {v | N.underlyingGraph.connectedComponentMk v = C} ↔
      (N.ends e).2 ∈ {v | N.underlyingGraph.connectedComponentMk v = C} := by
  simp only [Set.mem_ofPred_eq]
  by_cases he : (N.ends e).1 = (N.ends e).2
  · rw [he]
  · rw [SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj (N.adj_of_ends he)]

theorem restrict_connected {Q : Set N.V} {hQ : ∀ e, (N.ends e).1 ∈ Q ↔ (N.ends e).2 ∈ Q}
    {hS : ∀ i, N.src i ∈ Q ↔ N.snk i ∈ Q}
    (hreach : ∀ u ∈ Q, ∀ w ∈ Q, N.underlyingGraph.Reachable u w) (hne : Q.Nonempty) :
    (N.restrict Q hQ hS).underlyingGraph.Connected := by
  have hlift : ∀ (x y : N.V) (p : N.underlyingGraph.Walk x y) (hx : x ∈ Q),
      ∃ hy : y ∈ Q, (N.restrict Q hQ hS).underlyingGraph.Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
    intro x y p
    induction p with
    | nil => exact fun hx => ⟨hx, SimpleGraph.Reachable.refl _⟩
    | cons hadj p ih =>
      intro hx
      rename_i a b c
      obtain ⟨e, he⟩ := N.exists_edge_of_adj hadj
      have hb : b ∈ Q := by
        rcases he with he | he
        · have h1 := (hQ e).1 (by rw [he]; exact hx)
          rw [he] at h1
          exact h1
        · have h1 := (hQ e).2 (by rw [he]; exact hx)
          rw [he] at h1
          exact h1
      obtain ⟨hc, hr⟩ := ih hb
      refine ⟨hc, SimpleGraph.Reachable.trans ?_ hr⟩
      refine SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj _ _ _).2
        ⟨fun h => hadj.ne (congrArg Subtype.val h), ?_⟩)
      rcases he with he | he
      · refine Or.inl ⟨⟨e, by rw [he]; exact hx⟩, Prod.ext ?_ ?_⟩
        · exact Subtype.ext (congrArg Prod.fst he)
        · exact Subtype.ext (congrArg Prod.snd he)
      · refine Or.inr ⟨⟨e, by rw [he]; exact hb⟩, Prod.ext ?_ ?_⟩
        · exact Subtype.ext (congrArg Prod.fst he)
        · exact Subtype.ext (congrArg Prod.snd he)
  obtain ⟨v, hv⟩ := hne
  have : Nonempty (N.restrict Q hQ hS).V := ⟨⟨v, hv⟩⟩
  refine ⟨fun u w => ?_⟩
  obtain ⟨p⟩ := hreach u.1 u.2 w.1 w.2
  obtain ⟨_, hr⟩ := hlift u.1 w.1 p u.2
  exact hr

theorem card_restrict_V_le {Q : Set N.V} {hQ : ∀ e, (N.ends e).1 ∈ Q ↔ (N.ends e).2 ∈ Q}
    {hS : ∀ i, N.src i ∈ Q ↔ N.snk i ∈ Q} :
    Fintype.card (N.restrict Q hQ hS).V ≤ Fintype.card N.V :=
  Fintype.card_le_of_injective Subtype.val Subtype.val_injective

theorem exists_component_card_le {K : Type*} [Field K] {k n : ℕ} (hC : N.CertifiesRate K k n)
    (hk : 0 < k) (lam : ℕ) (hE : Fintype.card N.E ≤ lam * Fintype.card N.S)
    (hinc : ∀ v, ∃ e, (N.ends e).1 = v ∨ (N.ends e).2 = v) (hV : Nonempty N.V) :
    ∃ (Q : Set N.V) (hQ : ∀ e, (N.ends e).1 ∈ Q ↔ (N.ends e).2 ∈ Q)
      (hS : ∀ i, N.src i ∈ Q ↔ N.snk i ∈ Q),
      (N.restrict Q hQ hS).underlyingGraph.Connected ∧
      Fintype.card (N.restrict Q hQ hS).E ≤ lam * Fintype.card (N.restrict Q hQ hS).S ∧
      0 < Fintype.card (N.restrict Q hQ hS).S := by
  classical
  set G := N.underlyingGraph
  have : Fintype G.ConnectedComponent := Fintype.ofFinite _
  set Qc : G.ConnectedComponent → Set N.V := fun C => {v | G.connectedComponentMk v = C}
  set fE : N.E → G.ConnectedComponent := fun e => G.connectedComponentMk (N.ends e).1
  set fS : N.S → G.ConnectedComponent := fun i => G.connectedComponentMk (N.src i)
  have hEsum : Fintype.card N.E = ∑ C, Fintype.card {e // fE e = C} := by
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr (Equiv.sigmaFiberEquiv fE).symm
  have hSsum : Fintype.card N.S = ∑ C, Fintype.card {i // fS i = C} := by
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr (Equiv.sigmaFiberEquiv fS).symm
  obtain ⟨C, hCle⟩ : ∃ C, Fintype.card {e // fE e = C} ≤ lam * Fintype.card {i // fS i = C} := by
    by_contra hcon
    push Not at hcon
    obtain ⟨v⟩ := hV
    have hlt := Finset.sum_lt_sum_of_nonempty ⟨G.connectedComponentMk v, Finset.mem_univ _⟩
      fun C _ => hcon C
    rw [← Finset.mul_sum, ← hSsum, ← hEsum] at hlt
    omega
  have hQ : ∀ e, (N.ends e).1 ∈ Qc C ↔ (N.ends e).2 ∈ Qc C := N.component_closed C
  have hS : ∀ i, N.src i ∈ Qc C ↔ N.snk i ∈ Qc C := src_mem_iff_snk_mem hQ hC hk
  have hEC : Fintype.card (N.restrict (Qc C) hQ hS).E = Fintype.card {e // fE e = C} :=
    Fintype.card_congr (Equiv.refl _)
  have hSC : Fintype.card (N.restrict (Qc C) hQ hS).S = Fintype.card {i // fS i = C} :=
    Fintype.card_congr (Equiv.refl _)
  refine ⟨Qc C, hQ, hS, ?_, ?_, ?_⟩
  · refine N.restrict_connected (fun u hu w hw => ?_) ?_
    · exact SimpleGraph.ConnectedComponent.exact (hu.trans hw.symm)
    · obtain ⟨v, hv⟩ := C.exists_rep
      exact ⟨v, hv⟩
  · rw [hEC, hSC]
    exact hCle
  · rw [hSC]
    obtain ⟨v, hv⟩ := C.exists_rep
    obtain ⟨e, he⟩ := hinc v
    have hmem : fE e = C := by
      rcases he with he | he
      · show G.connectedComponentMk (N.ends e).1 = C
        rw [he]
        exact hv
      · exact (hQ e).2 (by show G.connectedComponentMk (N.ends e).2 = C; rw [he]; exact hv)
    have h1 : 0 < Fintype.card {e // fE e = C} := Fintype.card_pos_iff.2 ⟨⟨e, hmem⟩⟩
    refine Nat.pos_of_ne_zero fun h0 => ?_
    rw [h0, mul_zero] at hCle
    omega

end Network

end B0082
