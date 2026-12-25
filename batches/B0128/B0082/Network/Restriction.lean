module

public import B0082.Certificate.Circulation

@[expose] public section

namespace B0082

open B0073 B0073.Network

namespace Network

variable (N : Network) (Q : Set N.V)

noncomputable def restrict (hQ : ∀ e, (N.ends e).1 ∈ Q ↔ (N.ends e).2 ∈ Q)
    (hS : ∀ i, N.src i ∈ Q ↔ N.snk i ∈ Q) : Network where
  V := {v // v ∈ Q}
  E := {e // (N.ends e).1 ∈ Q}
  S := {i // N.src i ∈ Q}
  fintypeV := Fintype.ofFinite _
  fintypeE := Fintype.ofFinite _
  fintypeS := Fintype.ofFinite _
  decEqV := inferInstance
  decEqE := inferInstance
  decEqS := inferInstance
  ends e := (⟨(N.ends e.1).1, e.2⟩, ⟨(N.ends e.1).2, (hQ e.1).1 e.2⟩)
  cap e := N.cap e.1
  src i := ⟨N.src i.1, i.2⟩
  snk i := ⟨N.snk i.1, (hS i.1).1 i.2⟩

variable {N Q} {hQ : ∀ e, (N.ends e).1 ∈ Q ↔ (N.ends e).2 ∈ Q}
  {hS : ∀ i, N.src i ∈ Q ↔ N.snk i ∈ Q}

omit hQ hS in
theorem mem_of_incident (hQ : ∀ e, (N.ends e).1 ∈ Q ↔ (N.ends e).2 ∈ Q) {e : N.E} {v : N.V}
    (hv : v ∈ Q)
    (he : (N.ends e).1 = v ∨ (N.ends e).2 = v) : (N.ends e).1 ∈ Q := by
  rcases he with he | he
  · rw [he]
    exact hv
  · exact (hQ e).2 (he ▸ hv)

theorem restrict_isSimple (hN : N.IsSimple) : (N.restrict Q hQ hS).IsSimple := by
  constructor
  · intro e he
    exact hN.1 e.1 (congrArg Subtype.val he)
  · intro e f hef
    refine Subtype.ext (hN.2 e.1 f.1 ?_)
    rcases hef with hef | hef
    · left
      have h1 := congrArg (fun p => p.1.1) hef
      have h2 := congrArg (fun p => p.2.1) hef
      exact Prod.ext h1 h2
    · right
      have h1 := congrArg (fun p => p.1.1) hef
      have h2 := congrArg (fun p => p.2.1) hef
      exact Prod.ext h1 h2

theorem degree_restrict (v : (N.restrict Q hQ hS).V) :
    (N.restrict Q hQ hS).degree v = N.degree v.1 := by
  unfold degree
  refine Finset.card_bij (fun e _ => e.1) (fun e he => ?_) (fun e _ f _ hef => Subtype.ext hef)
    (fun e he => ?_)
  · have he' := (Finset.mem_filter.1 he).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rcases he' with he' | he'
    · exact Or.inl (congrArg Subtype.val he')
    · exact Or.inr (congrArg Subtype.val he')
  · have he' := (Finset.mem_filter.1 he).2
    refine ⟨⟨e, mem_of_incident hQ v.2 he'⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    rcases he' with he' | he'
    · exact Or.inl (Subtype.ext he')
    · exact Or.inr (Subtype.ext he')

theorem restrict_hasLeafTerminals (hN : N.HasLeafTerminals) :
    (N.restrict Q hQ hS).HasLeafTerminals := by
  obtain ⟨h1, h2, h3, h4⟩ := hN
  refine ⟨fun i j hij => Subtype.ext (h1 (congrArg Subtype.val hij)),
    fun i j hij => Subtype.ext (h2 (congrArg Subtype.val hij)),
    fun i j hij => h3 i.1 j.1 (congrArg Subtype.val hij), fun i => ⟨?_, ?_⟩⟩
  · show (N.restrict Q hQ hS).degree _ = 1
    rw [degree_restrict]
    exact (h4 i.1).1
  · show (N.restrict Q hQ hS).degree _ = 1
    rw [degree_restrict]
    exact (h4 i.1).2

def liftAugmented : (N.restrict Q hQ hS).E ⊕ (N.restrict Q hQ hS).S → N.E ⊕ N.S :=
  Sum.map Subtype.val Subtype.val

theorem augmentedEnds_liftAugmented (a : (N.restrict Q hQ hS).E ⊕ (N.restrict Q hQ hS).S) :
    N.augmentedEnds (liftAugmented a) =
      (((N.restrict Q hQ hS).augmentedEnds a).1.1, ((N.restrict Q hQ hS).augmentedEnds a).2.1) := by
  rcases a with e | s <;> rfl

theorem isCycle_restrict {n : ℕ}
    {c : Fin (n + 1) → (N.restrict Q hQ hS).E ⊕ (N.restrict Q hQ hS).S}
    {v : Fin (n + 1) → (N.restrict Q hQ hS).V}
    (hc : IsCycle (N.restrict Q hQ hS).augmentedEnds c v) :
    IsCycle N.augmentedEnds (liftAugmented ∘ c) (Subtype.val ∘ v) := by
  obtain ⟨hcinj, hvinj, hends⟩ := hc
  refine ⟨fun i j hij => hcinj ((Sum.map_injective.2 ⟨Subtype.val_injective,
    Subtype.val_injective⟩) hij), fun i j hij => hvinj (Subtype.ext hij), fun i => ?_⟩
  · rw [Function.comp_apply, augmentedEnds_liftAugmented]
    rcases hends i with he | he
    · left
      rw [he]
      rfl
    · right
      rw [he]
      rfl

variable {K : Type*} [Field K] {k n : ℕ}

def restrictIndex (v : (N.restrict Q hQ hS).V) :
    N.View k n v.1 → (N.restrict Q hQ hS).View k n v
  | .inl ⟨⟨e, t⟩, he⟩ => .inl ⟨⟨⟨e, mem_of_incident hQ v.2 he⟩, t⟩, by
      rcases he with he | he
      · exact Or.inl (Subtype.ext he)
      · exact Or.inr (Subtype.ext he)⟩
  | .inr (.inl ⟨(i, t), hi⟩) => .inr (.inl ⟨(⟨i, hi ▸ v.2⟩, t), Subtype.ext hi⟩)
  | .inr (.inr ⟨(i, t), hi⟩) => .inr (.inr ⟨(⟨i, (hS i).2 (hi ▸ v.2)⟩, t), Subtype.ext hi⟩)

open Classical in
noncomputable def extendSlot (x : (N.restrict Q hQ hS).Slot n → K) : N.Slot n → K :=
  fun s => if hs : (N.ends s.1).1 ∈ Q then x ⟨⟨s.1, hs⟩, s.2⟩ else 0

open Classical in
noncomputable def extendSession (a : (N.restrict Q hQ hS).S × Fin k → K) : N.S × Fin k → K :=
  fun j => if hj : N.src j.1 ∈ Q then a (⟨j.1, hj⟩, j.2) else 0

theorem view_extend (v : (N.restrict Q hQ hS).V) (x : (N.restrict Q hQ hS).Slot n → K)
    (a c : (N.restrict Q hQ hS).S × Fin k → K) :
    N.view v.1 (extendSlot x) (extendSession a) (extendSession c) =
      (N.restrict Q hQ hS).view v x a c ∘ restrictIndex v := by
  funext t
  rcases t with ⟨⟨e, t⟩, he⟩ | ⟨⟨i, t⟩, hi⟩ | ⟨⟨i, t⟩, hi⟩
  · show extendSlot x ⟨e, t⟩ = _
    simp only [extendSlot]
    rw [dite_eq_left (mem_of_incident hQ v.2 he)]
    rfl
  · show extendSession a (i, t) = _
    simp only [extendSession]
    rw [dite_eq_left (hi ▸ v.2)]
    rfl
  · show extendSession c (i, t) = _
    simp only [extendSession]
    rw [dite_eq_left ((hS i).2 (hi ▸ v.2))]
    rfl

theorem view_extend_of_not_mem {w : N.V} (hw : w ∉ Q) (x : (N.restrict Q hQ hS).Slot n → K)
    (a c : (N.restrict Q hQ hS).S × Fin k → K) :
    N.view w (extendSlot x) (extendSession a) (extendSession c) = 0 := by
  funext t
  rcases t with ⟨⟨e, t⟩, he⟩ | ⟨⟨i, t⟩, hi⟩ | ⟨⟨i, t⟩, hi⟩
  · show extendSlot x ⟨e, t⟩ = 0
    simp only [extendSlot]
    rw [dite_eq_right (fun hm => by
      rcases he with he | he
      · exact hw (he ▸ hm)
      · exact hw (he ▸ (hQ e).1 hm))]
  · show extendSession a (i, t) = 0
    simp only [extendSession]
    rw [dite_eq_right (fun hm => hw (hi ▸ hm))]
  · show extendSession c (i, t) = 0
    simp only [extendSession]
    rw [dite_eq_right (fun hm => hw (hi ▸ (hS i).1 hm))]

theorem certifiesRate_restrict (hC : N.CertifiesRate K k n) :
    (N.restrict Q hQ hS).CertifiesRate K k n := by
  classical
  obtain ⟨C⟩ := hC
  let chk : (v : (N.restrict Q hQ hS).V) → Submodule K ((N.restrict Q hQ hS).View k n v → K) :=
    fun v => (C.check v.1).comap (LinearMap.funLeft K K (restrictIndex v))
  refine ⟨⟨chk, fun a' => ?_, fun x' a' c' hacc => ?_⟩⟩
  · obtain ⟨x, hx⟩ := C.complete (extendSession a')
    refine ⟨fun s => x ⟨s.1.1, s.2⟩, fun v => Submodule.mem_comap.2 ?_⟩
    convert hx v.1 using 1
    funext t
    rcases t with ⟨⟨e, t⟩, he⟩ | ⟨⟨i, t⟩, hi⟩ | ⟨⟨i, t⟩, hi⟩
    · rfl
    · show _ = extendSession a' (i, t)
      simp only [extendSession]
      rw [dite_eq_left (hi ▸ v.2)]
      rfl
    · show _ = extendSession a' (i, t)
      simp only [extendSession]
      rw [dite_eq_left ((hS i).2 (hi ▸ v.2))]
      rfl
  · have hacc' : ∀ w, N.view w (extendSlot x') (extendSession a') (extendSession c') ∈
        C.check w := by
      intro w
      by_cases hw : w ∈ Q
      · have h1 := view_extend (hQ := hQ) (hS := hS) (⟨w, hw⟩ : (N.restrict Q hQ hS).V) x' a' c'
        have h2 := Submodule.mem_comap.1 (hacc ⟨w, hw⟩)
        change (N.restrict Q hQ hS).view ⟨w, hw⟩ x' a' c' ∘ restrictIndex ⟨w, hw⟩ ∈
          C.check w at h2
        rw [← h1] at h2
        exact h2
      · rw [view_extend_of_not_mem hw]
        exact Submodule.zero_mem _
    have := C.sound _ _ _ hacc'
    funext ⟨⟨i, hi⟩, t⟩
    have h1 := congrFun this (i, t)
    simp only [extendSession, dite_eq_left hi] at h1
    exact h1

theorem src_mem_iff_snk_mem (hQ : ∀ e, (N.ends e).1 ∈ Q ↔ (N.ends e).2 ∈ Q)
    (hC : N.CertifiesRate K k n) (hk : 0 < k) (i : N.S) : N.src i ∈ Q ↔ N.snk i ∈ Q := by
  classical
  obtain ⟨C⟩ := hC
  set e : N.S × Fin k → K := Pi.single (i, ⟨0, hk⟩) 1
  obtain ⟨x, hx⟩ := C.complete e
  set xQ : N.Slot n → K := fun s => if (N.ends s.1).1 ∈ Q then x s else 0
  set aQ : N.S × Fin k → K := fun j => if N.src j.1 ∈ Q then e j else 0
  set cQ : N.S × Fin k → K := fun j => if N.snk j.1 ∈ Q then e j else 0
  have hacc : ∀ w, N.view w xQ aQ cQ ∈ C.check w := by
    intro w
    by_cases hw : w ∈ Q
    · convert hx w using 1
      funext t
      rcases t with ⟨s, hs⟩ | ⟨j, hj⟩ | ⟨j, hj⟩
      · show xQ s = x s
        refine ite_eq_left ?_
        rcases hs with hs | hs
        · exact hs ▸ hw
        · exact (hQ s.1).2 (hs ▸ hw)
      · exact ite_eq_left (hj ▸ hw)
      · exact ite_eq_left (hj ▸ hw)
    · convert Submodule.zero_mem (C.check w) using 1
      funext t
      rcases t with ⟨s, hs⟩ | ⟨j, hj⟩ | ⟨j, hj⟩
      · show xQ s = 0
        refine ite_eq_right fun hm => ?_
        rcases hs with hs | hs
        · exact hw (hs ▸ hm)
        · exact hw (hs ▸ (hQ s.1).1 hm)
      · exact ite_eq_right fun hm => hw (hj ▸ hm)
      · exact ite_eq_right fun hm => hw (hj ▸ hm)
  have h := congrFun (C.sound _ _ _ hacc) (i, ⟨0, hk⟩)
  simp only [aQ, cQ, e, Pi.single_eq_same] at h
  by_cases h1 : N.src i ∈ Q <;> by_cases h2 : N.snk i ∈ Q <;> simp_all

end Network

end B0082
