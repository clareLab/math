module

public import B0079.Code.Valid
public import B0079.Network.Amplification

@[expose] public section

namespace B0079

open B0073 Finset

namespace Subdivision

variable {N : Network} {L : ℕ}

theorem mem_prefix_of_lt {n : ℕ} {A B : List (Fin n)} {x y : Fin n}
    (h : List.finRange n = A ++ x :: B) (hy : y < x) : y ∈ A := by
  have hm : y ∈ List.finRange n := List.mem_finRange y
  have hs := List.pairwise_lt_finRange n
  rw [h] at hm hs
  rcases List.mem_append.1 hm with h1 | h1
  · exact h1
  · exfalso
    rw [List.pairwise_append] at hs
    rcases List.mem_cons.1 h1 with h2 | h2
    · exact lt_irrefl _ (h2 ▸ hy)
    · exact lt_asymm hy ((List.pairwise_cons.1 hs.2.1).1 y h2)

theorem segTail_zero (b : Arc N) : segTail N L (b, 0) = start N L b := by
  simp [segTail]

theorem segTail_succ (b : Arc N) (r : Fin (L + 1)) (hr : r.val ≠ 0) :
    segTail N L (b, r) = segHead N L (b, ⟨r.val - 1, by omega⟩) := by
  unfold segTail segHead
  rw [dite_eq_right hr, dite_eq_left (show r.val - 1 < L by omega)]

theorem segHead_last (b : Arc N) : segHead N L (b, Fin.last L) = finish N L b := by
  simp [segHead]

abbrev network (N : Network) (L : ℕ) : Network where
  V := Vertex N L
  E := Segment N L
  S := N.S
  ends σ := (segTail N L σ, segHead N L σ)
  cap _ := 1
  src i := .inr (.inr i)
  snk i := .inl (N.snk i)

variable {F : Type*} [Field F]

def chainTransmission (i : N.S) (r : Fin (L + 1)) :
    (network N L).Transmission F (N.S × Fin 1) :=
  ⟨(.inr i, r), true, Pi.single (i, 0) 1⟩

def relayTransmission (t : N.Transmission F (N.S × Fin 1)) (r : Fin (L + 1)) :
    (network N L).Transmission F (N.S × Fin 1) :=
  ⟨(.inl t.edge, r), true, t.codingVector⟩

noncomputable def chains : List ((network N L).Transmission F (N.S × Fin 1)) :=
  (Finset.univ.toList : List N.S).flatMap fun i => (List.finRange (L + 1)).map
    (chainTransmission i)

def relays (C : List (N.Transmission F (N.S × Fin 1))) :
    List ((network N L).Transmission F (N.S × Fin 1)) :=
  C.flatMap fun t => (List.finRange (L + 1)).map (relayTransmission t)

theorem single_eq (j : N.S × Fin 1) :
    (Pi.single j 1 : N.S × Fin 1 → F) = Pi.single (j.1, 0) 1 := by
  obtain ⟨i, k⟩ := j
  rw [Subsingleton.elim k 0]

theorem chain_mem (i : N.S) (r : Fin (L + 1)) :
    chainTransmission (F := F) i r ∈ chains (N := N) (L := L) :=
  List.mem_flatMap.2 ⟨i, Finset.mem_toList.2 (Finset.mem_univ i),
    List.mem_map.2 ⟨r, List.mem_finRange r, rfl⟩⟩

theorem single_mem_chains {l : List ((network N L).Transmission F (N.S × Fin 1))}
    (hl : chains ⊆ l) (j : N.S × Fin 1) :
    Pi.single j 1 ∈ (network N L).knowledge Prod.fst l (.inl (N.src j.1)) := by
  rw [single_eq]
  have h := Network.codingVector_mem_knowledge (N := network N L) (owner := Prod.fst)
    (hl (chain_mem (F := F) j.1 (Fin.last L)))
  have e : (network N L).receiver (chainTransmission (F := F) j.1 (Fin.last L)) =
      .inl (N.src j.1) := by
    simp [Network.receiver, chainTransmission, network, segHead_last, finish]
  rw [e] at h
  exact h

theorem validAfter_chains :
    Network.ValidAfter (network N L) Prod.fst [] (chains (F := F) (N := N) (L := L)) := by
  refine Network.ValidAfter.flatMap _ _ _ fun A i B _ => ?_
  refine Network.ValidAfter.map _ fun A' r B' hr => ?_
  by_cases h0 : r.val = 0
  · have e : (network N L).sender (chainTransmission (F := F) i r) =
        (network N L).src ((i, (0 : Fin 1)) : N.S × Fin 1).1 := by
      have : r = 0 := Fin.ext h0
      subst this
      simp [Network.sender, chainTransmission, network, segTail_zero, start]
    rw [e]
    exact Network.single_mem_knowledge (N := network N L) _ _
  · have hk : chainTransmission (F := F) i ⟨r.val - 1, by omega⟩ ∈ A'.map (chainTransmission i) :=
      List.mem_map.2 ⟨_, mem_prefix_of_lt hr (Fin.mk_lt_of_lt_val (by omega)), rfl⟩
    refine Network.knowledge_mono (N := network N L) (owner := Prod.fst)
      (l := A'.map (chainTransmission i))
      (fun s hs => List.mem_append_right _ hs) _ ?_
    have h := Network.codingVector_mem_knowledge (N := network N L) (owner := Prod.fst) hk
    have e : (network N L).receiver (chainTransmission (F := F) i ⟨r.val - 1, by omega⟩) =
        (network N L).sender (chainTransmission (F := F) i r) := by
      simp [Network.receiver, Network.sender, chainTransmission, network, segTail_succ _ _ h0]
    rw [e] at h
    exact h

omit [Field F] in
theorem relay_mem {C : List (N.Transmission F (N.S × Fin 1))} {t : N.Transmission F (N.S × Fin 1)}
    (ht : t ∈ C) (r : Fin (L + 1)) : relayTransmission t r ∈ relays (L := L) C :=
  List.mem_flatMap.2 ⟨t, ht, List.mem_map.2 ⟨r, List.mem_finRange r, rfl⟩⟩

theorem codingVector_mem_relays {C : List (N.Transmission F (N.S × Fin 1))}
    {l : List ((network N L).Transmission F (N.S × Fin 1))} (hl : relays C ⊆ l)
    {t : N.Transmission F (N.S × Fin 1)} (ht : t ∈ C) (hf : t.forward = true) :
    t.codingVector ∈ (network N L).knowledge Prod.fst l (.inl (N.receiver t)) := by
  have h := Network.codingVector_mem_knowledge (N := network N L) (owner := Prod.fst)
    (hl (relay_mem (L := L) ht (Fin.last L)))
  have e : (network N L).receiver (relayTransmission (L := L) t (Fin.last L)) =
      .inl (N.receiver t) := by
    simp [Network.receiver, relayTransmission, segHead_last, finish, hf]
  rw [e] at h
  exact h

theorem validAfter_relays {C : List (N.Transmission F (N.S × Fin 1))}
    (hC : N.IsLinearCode Prod.fst C) (hfwd : ∀ t ∈ C, t.forward = true) :
    Network.ValidAfter (network N L) Prod.fst chains (relays C) := by
  refine Network.ValidAfter.flatMap _ _ _ fun A t B hAB => ?_
  have htC : t ∈ C := by rw [hAB]; exact List.mem_append_right _ List.mem_cons_self
  refine Network.ValidAfter.map _ fun A' r B' hr => ?_
  by_cases h0 : r.val = 0
  · have e : (network N L).sender (relayTransmission t r) = .inl (N.sender t) := by
      have : r = 0 := Fin.ext h0
      subst this
      simp [Network.sender, relayTransmission, segTail_zero, start, hfwd t htC]
    rw [e]
    refine Network.knowledge_mono (N := network N L) (owner := Prod.fst)
      (l := chains ++ relays A)
      (fun s hs => List.mem_append_left _ hs) _ ?_
    refine Network.map_mem_knowledge (N := N)
      (LinearMap.id : (N.S × Fin 1 → F) →ₗ[F] (N.S × Fin 1 → F))
      (fun j hj => ?_) (fun t' ht' hrec => ?_)
      (hC.1 A t B hAB)
    · rw [← hj]
      exact single_mem_chains (List.subset_append_left _ _) j
    · have ht'C : t' ∈ C := by rw [hAB]; exact List.mem_append_left _ ht'
      rw [← hrec]
      exact codingVector_mem_relays (List.subset_append_right _ _) ht' (hfwd t' ht'C)
  · have hk : relayTransmission t ⟨r.val - 1, by omega⟩ ∈
        A'.map (relayTransmission (L := L) t) :=
      List.mem_map.2 ⟨_, mem_prefix_of_lt hr (Fin.mk_lt_of_lt_val (by omega)), rfl⟩
    refine Network.knowledge_mono (N := network N L) (owner := Prod.fst)
      (l := A'.map (relayTransmission t)) (fun s hs => List.mem_append_right _ hs) _ ?_
    have h := Network.codingVector_mem_knowledge (N := network N L) (owner := Prod.fst) hk
    have e : (network N L).receiver (relayTransmission t ⟨r.val - 1, by omega⟩) =
        (network N L).sender (relayTransmission t r) := by
      simp [Network.receiver, Network.sender, relayTransmission, segTail_succ _ _ h0]
    rw [e] at h
    exact h
theorem decoding {C : List (N.Transmission F (N.S × Fin 1))} (hC : N.IsLinearCode Prod.fst C)
    (hfwd : ∀ t ∈ C, t.forward = true) (j : N.S × Fin 1) :
    Pi.single j 1 ∈ (network N L).knowledge Prod.fst (chains ++ relays C)
      ((network N L).snk j.1) := by
  refine Network.map_mem_knowledge (N := N)
    (LinearMap.id : (N.S × Fin 1 → F) →ₗ[F] (N.S × Fin 1 → F))
    (fun j' hj => ?_) (fun t ht hrec => ?_) (hC.2 j)
  · show Pi.single j' 1 ∈ (network N L).knowledge Prod.fst _ (.inl (N.snk j.1))
    rw [← hj]
    exact single_mem_chains (List.subset_append_left _ _) j'
  · show t.codingVector ∈ (network N L).knowledge Prod.fst _ (.inl (N.snk j.1))
    rw [← hrec]
    exact codingVector_mem_relays (List.subset_append_right _ _) ht (hfwd t ht)

theorem nodup_edges {C : List (N.Transmission F (N.S × Fin 1))}
    (hnd : (C.map Network.Transmission.edge).Nodup) :
    ((chains ++ relays (L := L) C).map Network.Transmission.edge).Nodup := by
  rw [List.map_append, List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · rw [chains, List.map_flatMap, List.nodup_flatMap]
    refine ⟨fun i _ => ?_, ?_⟩
    · rw [List.map_map]
      exact (List.nodup_finRange _).map fun r r' h => by
        simpa [chainTransmission] using h
    · refine (Finset.nodup_toList _).pairwise_of_forall_ne fun i _ i' _ hii' => ?_
      intro x hx hx'
      simp only [List.map_map, List.mem_map, List.mem_finRange, true_and, Function.comp,
        chainTransmission] at hx hx'
      obtain ⟨r, rfl⟩ := hx
      obtain ⟨r', h⟩ := hx'
      simp only [Prod.mk.injEq, Sum.inr.injEq] at h
      exact hii' h.1.symm
  · rw [relays, List.map_flatMap, List.nodup_flatMap]
    refine ⟨fun t _ => ?_, ?_⟩
    · rw [List.map_map]
      exact (List.nodup_finRange _).map fun r r' h => by
        simpa [relayTransmission] using h
    · rw [List.Nodup, List.pairwise_map] at hnd
      refine hnd.imp fun {t t'} htt' => ?_
      intro x hx hx'
      simp only [List.map_map, List.mem_map, List.mem_finRange, true_and, Function.comp,
        relayTransmission] at hx hx'
      obtain ⟨r, rfl⟩ := hx
      obtain ⟨r', h⟩ := hx'
      simp only [Prod.mk.injEq, Sum.inl.injEq] at h
      exact htt' h.1.symm
  · intro a ha b hb hab
    simp only [chains, relays, List.map_flatMap, List.mem_flatMap, List.mem_map,
      List.mem_finRange, true_and, chainTransmission, relayTransmission] at ha hb
    obtain ⟨i, _, _, ⟨r, rfl⟩, rfl⟩ := ha
    obtain ⟨t, _, _, ⟨r', rfl⟩, rfl⟩ := hb
    simp at hab

theorem exists_code {C : List (N.Transmission F (N.S × Fin 1))}
    (hC : N.IsLinearCode Prod.fst C) (hfwd : ∀ t ∈ C, t.forward = true)
    (hnd : (C.map Network.Transmission.edge).Nodup) :
    ∃ C' : List ((network N L).Transmission F (N.S × Fin 1)),
      (network N L).IsLinearCode Prod.fst C' ∧ (∀ t ∈ C', t.forward = true) ∧
        (C'.map Network.Transmission.edge).Nodup := by
  refine ⟨chains ++ relays C, Network.isLinearCode_of_validAfter ?_ (decoding (L := L) hC hfwd),
    fun t ht => ?_, nodup_edges (L := L) hnd⟩
  · refine validAfter_chains.append ?_
    rw [List.nil_append]
    exact validAfter_relays hC hfwd
  · simp only [List.mem_append, chains, relays, List.mem_flatMap, List.mem_map] at ht
    rcases ht with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> rfl

end Subdivision

end B0079
