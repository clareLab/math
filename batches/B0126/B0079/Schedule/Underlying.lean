module

public import B0079.Schedule.Network
public import B0073.Code.Duality

@[expose] public section

namespace B0079

open B0073

noncomputable section

universe u

abbrev toGraphNetwork (D : Network) : GraphNetwork where
  V := D.V
  graph := SimpleGraph.fromRel fun x y => ∃ e, D.ends e = (x, y)
  S := D.S
  source := D.src
  terminal := D.snk

namespace Underlying

variable {D : B0073.Network}

theorem adj_iff {x y : D.V} :
    (toGraphNetwork D).graph.Adj x y ↔ x ≠ y ∧ ∃ e, D.ends e = (x, y) ∨ D.ends e = (y, x) := by
  show (x ≠ y ∧ ((∃ e, D.ends e = (x, y)) ∨ ∃ e, D.ends e = (y, x))) ↔ _
  rw [exists_or]

theorem adj_of_mk (hS : D.IsSimple) (e : D.E) {x y : D.V}
    (h : s((D.ends e).1, (D.ends e).2) = s(x, y)) : (toGraphNetwork D).graph.Adj x y := by
  rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact adj_iff.mpr ⟨h1 ▸ h2 ▸ hS.1 e, e, Or.inl (Prod.ext h1 h2)⟩
  · exact adj_iff.mpr ⟨fun hxy => hS.1 e (h1.trans (hxy.symm.trans h2.symm)), e,
      Or.inr (Prod.ext h1 h2)⟩

theorem eq_of_mk (hS : D.IsSimple) {e f : D.E}
    (h : s((D.ends e).1, (D.ends e).2) = s((D.ends f).1, (D.ends f).2)) : e = f := by
  refine hS.2 e f ?_
  rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl (Prod.ext h1 h2)
  · exact Or.inr (Prod.ext h1 h2)

theorem mk_sender_receiver {F J : Type*} (t : D.Transmission F J) :
    s((D.ends t.edge).1, (D.ends t.edge).2) = s(D.sender t, D.receiver t) := by
  unfold B0073.Network.sender B0073.Network.receiver
  cases t.forward
  · exact Sym2.eq_swap
  · rfl

theorem usage_le_of_edge (hS : D.IsSimple) {ι : Type} [Fintype ι] (sender receiver : ι → D.V)
    (edge : ι → D.E)
    (hedge : ∀ t, s((D.ends (edge t)).1, (D.ends (edge t)).2) = s(sender t, receiver t))
    {b : ℕ} (hb : ∀ e, Fintype.card {t // edge t = e} ≤ b) (x y : D.V) :
    Fintype.card {t // s(sender t, receiver t) = s(x, y)} ≤ b := by
  by_cases hne : Nonempty {t // s(sender t, receiver t) = s(x, y)}
  · obtain ⟨t₀, ht₀⟩ := hne
    have key : ∀ t : {t // s(sender t, receiver t) = s(x, y)}, edge t.1 = edge t₀ := fun t =>
      eq_of_mk hS ((hedge t.1).trans (t.2.trans (ht₀.symm.trans (hedge t₀).symm)))
    refine le_trans (Fintype.card_le_of_injective (fun t => (⟨t.1, key t⟩ :
      {t // edge t = edge t₀})) fun a c hac => Subtype.ext
        (by have h1 := congrArg Subtype.val hac; exact h1)) (hb _)
  · rw [not_nonempty_iff] at hne
    rw [Fintype.card_eq_zero_iff.mpr hne]
    exact Nat.zero_le b

section OfList

variable (hS : D.IsSimple) {F : Type u} [Field F] {k n : ℕ}
  (C : List (D.Transmission F (D.S × Fin k))) (hC : D.IsLinearCode Prod.fst C)
  (hload : ∀ e, D.load C e ≤ D.cap e * n) (hcap : ∀ e, D.cap e = 1)

include hS hC hload hcap in
theorem exists_code_of_list : Nonempty (ScheduledCode F (toGraphNetwork D) n k) := by
  refine ⟨{
    ι := Fin C.length
    sender := fun i => D.sender C[i]
    receiver := fun i => D.receiver C[i]
    time := fun i => i.val
    coeff := fun i => C[i].codingVector
    adj := fun i => adj_of_mk hS _ (mk_sender_receiver C[i])
    causal := fun i => ?_
    decodes := fun i j => ⟨C.length, ?_⟩
    usage := usage_le_of_edge hS _ _ (fun i => C[i].edge) (fun i => mk_sender_receiver C[i])
      (fun e => ?_) }⟩
  · refine Submodule.span_mono ?_ (hC.mem_take i)
    rintro x (⟨j, hj, rfl⟩ | ⟨t, ht, hr, rfl⟩)
    · exact Or.inl ⟨j, hj, rfl⟩
    · obtain ⟨m, hm, rfl⟩ := List.mem_take_iff_getElem.mp ht
      exact Or.inr ⟨⟨m, by omega⟩, hr, by simp only; omega, rfl⟩
  · refine Submodule.span_mono ?_ (hC.2 (i, j))
    rintro x (⟨j', hj', rfl⟩ | ⟨t, ht, hr, rfl⟩)
    · exact Or.inl ⟨j', hj', rfl⟩
    · obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp ht
      exact Or.inr ⟨⟨m, hm⟩, hr, hm, rfl⟩
  · rw [Fintype.card_subtype, ← B0073.Network.load_eq_card]
    simpa [hcap e] using hload e

end OfList

section ToList

variable {F : Type u} [Field F] {b h : ℕ} (C : ScheduledCode F (toGraphNetwork D) b h)

def codeEdge (t : C.ι) : D.E := Classical.choose (adj_iff.mp (C.adj t)).2

theorem codeEdge_spec (t : C.ι) : D.ends (codeEdge C t) = (C.sender t, C.receiver t) ∨
    D.ends (codeEdge C t) = (C.receiver t, C.sender t) :=
  Classical.choose_spec (adj_iff.mp (C.adj t)).2

theorem mk_codeEdge (t : C.ι) :
    s((D.ends (codeEdge C t)).1, (D.ends (codeEdge C t)).2) = s(C.sender t, C.receiver t) := by
  rcases codeEdge_spec C t with h | h
  · exact congrArg (fun o : D.V × D.V => s(o.1, o.2)) h
  · rw [h]
    exact Sym2.eq_swap

theorem card_codeEdge_le (e : D.E) : Fintype.card {t // codeEdge C t = e} ≤ b := by
  have key : ∀ t : {t // codeEdge C t = e},
      s(C.sender t.1, C.receiver t.1) = s((D.ends e).1, (D.ends e).2) := fun t => by
    rw [← mk_codeEdge C t.1, t.2]
  exact le_trans (Fintype.card_le_of_injective (fun t => (⟨t.1, key t⟩ :
    {t // s(C.sender t, C.receiver t) = s((D.ends e).1, (D.ends e).2)}))
    fun x y hxy => Subtype.ext (by have h1 := congrArg Subtype.val hxy; exact h1)) (C.usage _ _)

def listTransmission (t : C.ι) : D.Transmission F (D.S × Fin h) :=
  ⟨codeEdge C t, decide ((D.ends (codeEdge C t)).1 = C.sender t), C.coeff t⟩

theorem sender_receiver_listTransmission (t : C.ι) :
    D.sender (listTransmission C t) = C.sender t ∧
      D.receiver (listTransmission C t) = C.receiver t := by
  have hne : C.sender t ≠ C.receiver t := (C.adj t).ne
  have hspec := codeEdge_spec C t
  unfold B0073.Network.sender B0073.Network.receiver listTransmission
  dsimp only
  generalize D.ends (codeEdge C t) = o at hspec ⊢
  rcases hspec with rfl | rfl
  · simp
  · simp [hne.symm]

def listCode : List (D.Transmission F (D.S × Fin h)) :=
  (sortedTransmissions C).map (listTransmission C)

theorem isLinearCode_listCode : D.IsLinearCode Prod.fst (listCode C) := by
  constructor
  · intro l₁ t l₂ hC
    obtain ⟨L₁, L₂, hL, rfl, h2⟩ := List.map_eq_append_iff.mp hC
    obtain ⟨x, L₃, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.mp h2
    refine (congrArg (fun v => (listTransmission C x).codingVector ∈
      D.knowledge Prod.fst (List.map (listTransmission C) L₁) v)
      (sender_receiver_listTransmission C x).1).mpr ?_
    have hsort := pairwise_sortedTransmissions C
    rw [hL, List.pairwise_append, List.pairwise_cons] at hsort
    have key : knowledge F (toGraphNetwork D) C.receiver C.time C.coeff (C.sender x) (C.time x) ≤
        D.knowledge Prod.fst (List.map (listTransmission C) L₁) (C.sender x) := by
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
        exact Or.inr ⟨listTransmission C t', List.mem_map_of_mem hmem,
          (sender_receiver_listTransmission C t').2.trans ht', rfl⟩
    exact key (C.causal x)
  · rintro ⟨i, j⟩
    obtain ⟨n, hn⟩ := C.decodes i j
    have key : knowledge F (toGraphNetwork D) C.receiver C.time C.coeff
        ((toGraphNetwork D).terminal i) n ≤ D.knowledge Prod.fst (listCode C) (D.snk i) := by
      refine Submodule.span_mono ?_
      rintro f (⟨p, hp, rfl⟩ | ⟨t', ht', -, rfl⟩)
      · exact Or.inl ⟨p, hp, rfl⟩
      · exact Or.inr ⟨listTransmission C t', List.mem_map_of_mem (mem_sortedTransmissions C t'),
          (sender_receiver_listTransmission C t').2.trans ht', rfl⟩
    exact key hn

theorem countP_le_card {α : Type*} [Fintype α] (p : α → Bool) {l : List α} (hl : l.Nodup) :
    l.countP p ≤ Fintype.card {x // p x = true} := by
  have h1 : (l.filter p).Nodup := hl.filter p
  have h2 : ∀ x ∈ l.filter p, p x = true := fun x hx => (List.mem_filter.mp hx).2
  rw [List.countP_eq_length_filter]
  calc (l.filter p).length = ((l.filter p).pmap Subtype.mk h2).length := List.length_pmap.symm
    _ ≤ _ := (List.Nodup.pmap (fun _ _ _ _ h => congrArg Subtype.val h) h1).length_le_card

theorem load_listCode (e : D.E) : D.load (listCode C) e ≤ b := by
  unfold B0073.Network.load listCode sortedTransmissions
  rw [List.countP_map, (List.mergeSort_perm _ _).countP_eq]
  refine le_trans (countP_le_card _ (Finset.nodup_toList _)) (le_trans (le_of_eq ?_)
    (card_codeEdge_le C e))
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun t => by
    simp only [Function.comp, listTransmission]
    exact decide_eq_true_iff)

include C in
theorem achievesRate_listCode (hcap : ∀ e, D.cap e = 1) : D.AchievesRate F h b :=
  ⟨listCode C, isLinearCode_listCode C, fun e => by rw [hcap e, one_mul]; exact load_listCode C e⟩

end ToList

end Underlying

end

end B0079
