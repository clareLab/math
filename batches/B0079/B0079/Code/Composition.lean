module

public import B0079.Code.Subdivision
public import B0079.Network.Recursion

@[expose] public section

namespace B0079

open B0073 Finset Subdivision

namespace Amplification

variable {N₀ : Network} {L : ℕ} {Nin : Network} {Q : Type} [Group Q] [Fintype Q] [DecidableEq Q]
  {g : Nin.S × Segment N₀ L → Q} {F : Type*} [Field F]

omit [Fintype Q] [DecidableEq Q] in
theorem rightJoint_jointRight (ω : Joint N₀ L Nin Q) : rightJoint g (jointRight g ω) ω.1.1 = ω := by
  simp [jointRight, rightJoint]

def embed (u : Left Nin Q) : (N₀.S × Fin 1 → F) →ₗ[F] ((Left Nin Q × N₀.S) × Fin 1 → F) where
  toFun x p := if p.1.1 = u then x (p.1.2, p.2) else 0
  map_add' x y := by
    funext p
    split_ifs <;> simp [*]
  map_smul' c x := by
    funext p
    split_ifs <;> simp [*]

omit [Group Q] [Fintype Q] in
theorem embed_single (u : Left Nin Q) (j : N₀.S × Fin 1) :
    embed (F := F) u (Pi.single j 1) = Pi.single ((u, j.1), j.2) 1 := by
  funext p
  obtain ⟨⟨u', i⟩, k⟩ := p
  simp only [embed, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hu : u' = u
  · subst hu
    simp [Pi.single_apply, Prod.ext_iff]
  · simp [hu, Prod.ext_iff]

def substitution (g : Nin.S × Segment N₀ L → Q) (w : Right N₀ L Q) (c : N₀.S × Fin 1 → F) :
    (Nin.S × Fin 1 → F) →ₗ[F] ((Left Nin Q × N₀.S) × Fin 1 → F) :=
  ∑ ι : Nin.S, (LinearMap.proj (ι, (0 : Fin 1))).smulRight (embed (rightJoint g w ι).1 c)

omit [Fintype Q] in
theorem substitution_single (w : Right N₀ L Q) (c : N₀.S × Fin 1 → F) (j : Nin.S × Fin 1) :
    substitution g w c (Pi.single j 1) = embed (rightJoint g w j.1).1 c := by
  obtain ⟨ι, k⟩ := j
  rw [Subsingleton.elim k 0]
  simp only [substitution, LinearMap.sum_apply, LinearMap.smulRight_apply,
    LinearMap.proj_apply]
  rw [Finset.sum_eq_single ι (fun ι' _ h => by simp [h]) (by simp)]
  simp

variable (g)

def entryTransmission (u : Left Nin Q)
    (t : (Subdivision.network N₀ L).Transmission F (N₀.S × Fin 1)) :
    (network g).Transmission F ((network g).S × Fin 1) :=
  ⟨.inr ((u, t.edge), true), true, embed u t.codingVector⟩

def exitTransmission (u : Left Nin Q)
    (t : (Subdivision.network N₀ L).Transmission F (N₀.S × Fin 1)) :
    (network g).Transmission F ((network g).S × Fin 1) :=
  ⟨.inr ((u, t.edge), false), true, embed u t.codingVector⟩

def innerTransmission (h : Q) (t : (Subdivision.network N₀ L).Transmission F (N₀.S × Fin 1))
    (t' : Nin.Transmission F (Nin.S × Fin 1)) :
    (network g).Transmission F ((network g).S × Fin 1) :=
  ⟨.inl ((t.edge, h), t'.edge), t'.forward,
    substitution g (t.edge, h) t.codingVector t'.codingVector⟩

noncomputable def block (C : List (Nin.Transmission F (Nin.S × Fin 1)))
    (t : (Subdivision.network N₀ L).Transmission F (N₀.S × Fin 1)) :
    List ((network g).Transmission F ((network g).S × Fin 1)) :=
  ((Finset.univ : Finset (Left Nin Q)).toList.map fun u => entryTransmission g u t) ++
    ((Finset.univ : Finset Q).toList.flatMap fun h => C.map (innerTransmission g h t)) ++
    ((Finset.univ : Finset (Left Nin Q)).toList.map fun u => exitTransmission g u t)

variable {g}

theorem sender_entry (u : Left Nin Q)
    (t : (Subdivision.network N₀ L).Transmission F (N₀.S × Fin 1)) :
    (network g).sender (entryTransmission g u t) = .inl (u, segTail N₀ L t.edge) := rfl

theorem receiver_entry (u : Left Nin Q)
    (t : (Subdivision.network N₀ L).Transmission F (N₀.S × Fin 1)) :
    (network g).receiver (entryTransmission g u t) =
      .inr (jointRight g (u, t.edge), Nin.src u.1) := rfl

theorem sender_exit (u : Left Nin Q)
    (t : (Subdivision.network N₀ L).Transmission F (N₀.S × Fin 1)) :
    (network g).sender (exitTransmission g u t) =
      .inr (jointRight g (u, t.edge), Nin.snk u.1) := rfl

theorem receiver_exit (u : Left Nin Q)
    (t : (Subdivision.network N₀ L).Transmission F (N₀.S × Fin 1)) :
    (network g).receiver (exitTransmission g u t) = .inl (u, segHead N₀ L t.edge) := rfl

theorem sender_inner (h : Q) (t : (Subdivision.network N₀ L).Transmission F (N₀.S × Fin 1))
    (t' : Nin.Transmission F (Nin.S × Fin 1)) :
    (network g).sender (innerTransmission g h t t') = .inr ((t.edge, h), Nin.sender t') := by
  unfold innerTransmission Network.sender
  cases t'.forward <;> rfl

theorem receiver_inner (h : Q) (t : (Subdivision.network N₀ L).Transmission F (N₀.S × Fin 1))
    (t' : Nin.Transmission F (Nin.S × Fin 1)) :
    (network g).receiver (innerTransmission g h t t') = .inr ((t.edge, h), Nin.receiver t') := by
  unfold innerTransmission Network.receiver
  cases t'.forward <;> rfl

theorem receiver_entry_rightJoint (w : Right N₀ L Q)
    (t : (Subdivision.network N₀ L).Transmission F (N₀.S × Fin 1)) (ht : t.edge = w.1)
    (ι : Nin.S) :
    (network g).receiver (entryTransmission g (rightJoint g w ι).1 t) = .inr (w, Nin.src ι) := by
  rw [receiver_entry]
  obtain ⟨σ, h⟩ := w
  simp only at ht
  subst ht
  simp [jointRight, rightJoint]

theorem exit_mem_block (C : List (Nin.Transmission F (Nin.S × Fin 1))) (u : Left Nin Q)
    (t : (Subdivision.network N₀ L).Transmission F (N₀.S × Fin 1)) :
    exitTransmission g u t ∈ block g C t :=
  List.mem_append_right _ (List.mem_map.2 ⟨u, Finset.mem_toList.2 (Finset.mem_univ u), rfl⟩)

theorem validAfter_block {CB : List ((Subdivision.network N₀ L).Transmission F (N₀.S × Fin 1))}
    (hB : (Subdivision.network N₀ L).IsLinearCode Prod.fst CB) (hBf : ∀ t ∈ CB, t.forward = true)
    {C : List (Nin.Transmission F (Nin.S × Fin 1))} (hin : Nin.IsLinearCode Prod.fst C)
    {A B : List ((Subdivision.network N₀ L).Transmission F (N₀.S × Fin 1))}
    {t : (Subdivision.network N₀ L).Transmission F (N₀.S × Fin 1)} (hAB : CB = A ++ t :: B) :
    Network.ValidAfter (network g) Prod.fst (A.flatMap (block g C)) (block g C t) := by
  have htB : t ∈ CB := by rw [hAB]; exact List.mem_append_right _ List.mem_cons_self
  have hsendB : (Subdivision.network N₀ L).sender t = segTail N₀ L t.edge := by
    simp [Network.sender, hBf t htB]
  set P := A.flatMap (block g C)
  set E := (Finset.univ : Finset (Left Nin Q)).toList.map fun u => entryTransmission g u t
  set I := (Finset.univ : Finset Q).toList.flatMap fun h => C.map (innerTransmission g h t)
  have hE : Network.ValidAfter (network g) Prod.fst P E := by
    refine Network.ValidAfter.of_forall fun s hs => ?_
    obtain ⟨u, -, rfl⟩ := List.mem_map.1 hs
    rw [sender_entry]
    have hv := hB.1 A t B hAB
    rw [hsendB] at hv
    refine Network.map_mem_knowledge (N := Subdivision.network N₀ L) (embed u) (fun j hj => ?_)
      (fun t'' ht'' hrec => ?_) hv
    · rw [embed_single, ← hj]
      exact Network.single_mem_knowledge (N := network g) P ((u, j.1), j.2)
    · have ht''B : t'' ∈ CB := by rw [hAB]; exact List.mem_append_left _ ht''
      have hm : exitTransmission g u t'' ∈ P :=
        List.mem_flatMap.2 ⟨t'', ht'', exit_mem_block C u t''⟩
      have h := Network.codingVector_mem_knowledge (N := network g) (owner := Prod.fst) hm
      rw [receiver_exit] at h
      have e : segHead N₀ L t''.edge = segTail N₀ L t.edge := by
        rw [← hrec]
        simp [Network.receiver, hBf t'' ht''B]
      rw [e] at h
      exact h
  have hcopy : ∀ h : Q,
      Network.ValidAfter (network g) Prod.fst E (C.map (innerTransmission g h t)) := by
    intro h
    refine Network.ValidAfter.map _ fun l₁ t' l₂ hC => ?_
    rw [sender_inner]
    refine Network.map_mem_knowledge (N := Nin) (substitution g (t.edge, h) t.codingVector)
      (fun j hj => ?_)
      (fun t'' ht'' hrec => ?_) (hin.1 l₁ t' l₂ hC)
    · rw [substitution_single]
      have hm : entryTransmission g (rightJoint g (t.edge, h) j.1).1 t ∈
          E ++ l₁.map (innerTransmission g h t) :=
        List.mem_append_left _ (List.mem_map.2 ⟨_, Finset.mem_toList.2 (Finset.mem_univ _), rfl⟩)
      have hk := Network.codingVector_mem_knowledge (N := network g) (owner := Prod.fst) hm
      rw [receiver_entry_rightJoint (t.edge, h) t rfl, hj] at hk
      exact hk
    · have hm : innerTransmission g h t t'' ∈ E ++ l₁.map (innerTransmission g h t) :=
        List.mem_append_right _ (List.mem_map.2 ⟨t'', ht'', rfl⟩)
      have hk := Network.codingVector_mem_knowledge (N := network g) (owner := Prod.fst) hm
      rw [receiver_inner, hrec] at hk
      exact hk
  have hI : Network.ValidAfter (network g) Prod.fst (P ++ E) I := by
    refine Network.ValidAfter.flatMap _ _ _ fun A' h B' _ => ?_
    exact (hcopy h).mono_left fun s hs =>
      List.mem_append_left _ (List.mem_append_right _ hs)
  have hX : Network.ValidAfter (network g) Prod.fst (P ++ (E ++ I))
      ((Finset.univ : Finset (Left Nin Q)).toList.map fun u => exitTransmission g u t) := by
    refine Network.ValidAfter.of_forall fun s hs => ?_
    obtain ⟨u, -, rfl⟩ := List.mem_map.1 hs
    rw [sender_exit]
    have hw : (jointRight g (u, t.edge)).1 = t.edge := rfl
    have key := Network.map_mem_knowledge (N := Nin)
      (substitution g (jointRight g (u, t.edge)) t.codingVector)
      (K := (network g).knowledge Prod.fst (P ++ (E ++ I))
        (.inr (jointRight g (u, t.edge), Nin.snk u.1)))
      (fun j hj => ?_) (fun t'' ht'' hrec => ?_) (hin.2 (u.1, 0))
    · rw [substitution_single, rightJoint_jointRight (g := g) (u, t.edge)] at key
      exact key
    · rw [substitution_single]
      have hm : entryTransmission g (rightJoint g (jointRight g (u, t.edge)) j.1).1 t ∈
          P ++ (E ++ I) :=
        List.mem_append_right _ (List.mem_append_left _
          (List.mem_map.2 ⟨_, Finset.mem_toList.2 (Finset.mem_univ _), rfl⟩))
      have hk := Network.codingVector_mem_knowledge (N := network g) (owner := Prod.fst) hm
      rw [receiver_entry_rightJoint _ t hw.symm, hj] at hk
      exact hk
    · have hm : innerTransmission g (jointRight g (u, t.edge)).2 t t'' ∈ P ++ (E ++ I) :=
        List.mem_append_right _ (List.mem_append_right _ (List.mem_flatMap.2
          ⟨_, Finset.mem_toList.2 (Finset.mem_univ _), List.mem_map.2 ⟨t'', ht'', rfl⟩⟩))
      have hk := Network.codingVector_mem_knowledge (N := network g) (owner := Prod.fst) hm
      rw [receiver_inner, hrec] at hk
      exact hk
  exact (hE.append hI).append hX

theorem decoding_network {CB : List ((Subdivision.network N₀ L).Transmission F (N₀.S × Fin 1))}
    (hB : (Subdivision.network N₀ L).IsLinearCode Prod.fst CB) (hBf : ∀ t ∈ CB, t.forward = true)
    (C : List (Nin.Transmission F (Nin.S × Fin 1))) (j : (network g).S × Fin 1) :
    Pi.single j 1 ∈ (network g).knowledge Prod.fst (CB.flatMap (block g C))
      ((network g).snk j.1) := by
  obtain ⟨⟨u, i⟩, k⟩ := j
  have key := Network.map_mem_knowledge (N := Subdivision.network N₀ L) (embed u)
    (K := (network g).knowledge Prod.fst (CB.flatMap (block g C)) (.inl (u, .inl (N₀.snk i))))
    (fun j hj => ?_) (fun t ht hrec => ?_) (hB.2 (i, k))
  · rw [embed_single] at key
    exact key
  · simp at hj
  · have hm : exitTransmission g u t ∈ CB.flatMap (block g C) :=
      List.mem_flatMap.2 ⟨t, ht, exit_mem_block C u t⟩
    have hk := Network.codingVector_mem_knowledge (N := network g) (owner := Prod.fst) hm
    have e : segHead N₀ L t.edge = .inl (N₀.snk i) := by
      rw [← show (Subdivision.network N₀ L).receiver t = segHead N₀ L t.edge by
        simp [Network.receiver, hBf t ht]]
      exact hrec
    rw [receiver_exit, e] at hk
    exact hk

def segmentKey : Edge N₀ L Nin Q → Segment N₀ L
  | .inl ((σ, _), _) => σ
  | .inr ((_, σ), _) => σ

theorem segmentKey_block (C : List (Nin.Transmission F (Nin.S × Fin 1)))
    (t : (Subdivision.network N₀ L).Transmission F (N₀.S × Fin 1)) {x : Edge N₀ L Nin Q}
    (hx : x ∈ (block g C t).map Network.Transmission.edge) : segmentKey x = t.edge := by
  simp only [block, List.map_append, List.mem_append, List.mem_map, List.mem_flatMap] at hx
  rcases hx with (⟨_, ⟨u, _, rfl⟩, rfl⟩ | ⟨_, ⟨h, _, t', _, rfl⟩, rfl⟩) | ⟨_, ⟨u, _, rfl⟩, rfl⟩ <;>
    rfl

theorem nodup_block {C : List (Nin.Transmission F (Nin.S × Fin 1))}
    (hnd : (C.map Network.Transmission.edge).Nodup)
    (t : (Subdivision.network N₀ L).Transmission F (N₀.S × Fin 1)) :
    ((block g C t).map Network.Transmission.edge).Nodup := by
  simp only [block, List.map_append, List.map_map, List.map_flatMap]
  rw [List.nodup_append, List.nodup_append]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · exact (Finset.nodup_toList _).map fun u u' h => by
      simpa [entryTransmission] using h
  · rw [List.nodup_flatMap]
    refine ⟨fun h _ => ?_, ?_⟩
    · have : (Network.Transmission.edge ∘ innerTransmission g h t) =
          (fun f => (.inl ((t.edge, h), f) : (network g).E)) ∘ Network.Transmission.edge := rfl
      rw [this, ← List.map_map]
      exact hnd.map fun f f' e => by simpa using e
    · refine (Finset.nodup_toList _).pairwise_of_forall_ne fun h _ h' _ hh x hx hx' => ?_
      simp only [List.mem_map, Function.comp, innerTransmission] at hx hx'
      obtain ⟨_, _, rfl⟩ := hx
      obtain ⟨_, _, e⟩ := hx'
      simp only [Sum.inl.injEq, Prod.mk.injEq] at e
      exact hh e.1.2.symm
  · intro a ha b hb hab
    simp only [List.mem_map, List.mem_flatMap, Function.comp, entryTransmission,
      innerTransmission] at ha hb
    obtain ⟨_, _, rfl⟩ := ha
    obtain ⟨_, _, _, _, rfl⟩ := hb
    simp at hab
  · exact (Finset.nodup_toList _).map fun u u' h => by
      simpa [exitTransmission] using h
  · intro a ha b hb hab
    simp only [List.mem_append, List.mem_map, List.mem_flatMap, Function.comp,
      entryTransmission, innerTransmission, exitTransmission] at ha hb
    obtain ⟨_, _, rfl⟩ := hb
    rcases ha with ⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> simp at hab

theorem exists_code_network {CB : List ((Subdivision.network N₀ L).Transmission F (N₀.S × Fin 1))}
    (hB : (Subdivision.network N₀ L).IsLinearCode Prod.fst CB) (hBf : ∀ t ∈ CB, t.forward = true)
    (hBnd : (CB.map Network.Transmission.edge).Nodup)
    {C : List (Nin.Transmission F (Nin.S × Fin 1))} (hin : Nin.IsLinearCode Prod.fst C)
    (hnd : (C.map Network.Transmission.edge).Nodup) :
    ∃ C' : List ((network g).Transmission F ((network g).S × Fin 1)),
      (network g).IsLinearCode Prod.fst C' ∧ (C'.map Network.Transmission.edge).Nodup := by
  refine ⟨CB.flatMap (block g C), Network.isLinearCode_of_validAfter ?_
    (decoding_network hB hBf C), ?_⟩
  · refine Network.ValidAfter.flatMap _ _ _ fun A t B hAB => ?_
    rw [List.nil_append]
    exact validAfter_block hB hBf hin hAB
  · rw [List.map_flatMap, List.nodup_flatMap]
    refine ⟨fun t _ => nodup_block hnd t, ?_⟩
    rw [List.Nodup, List.pairwise_map] at hBnd
    refine hBnd.imp fun {t t'} htt' x hx hx' => htt' ?_
    rw [← segmentKey_block C t hx, segmentKey_block C t' hx']

end Amplification

end B0079
