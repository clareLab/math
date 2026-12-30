module

public import B0191.Thompson.Replacement

@[expose] public section

namespace B0191

open Statements

noncomputable section

def IsCompletePrefixCode (C : Finset (List Bool)) : Prop :=
  (∀ a ∈ C, ∀ b ∈ C, a ≠ b → Incomparable a b) ∧ ∀ x, ∃ c ∈ C, InCylinder c x

theorem prefix_or_prefix_of_replacesPrefix {g : Equiv.Perm (ℕ → Bool)} {a b c : List Bool}
    (ha : ReplacesPrefix g a c) (hb : ReplacesPrefix g b c) : a <+: b ∨ b <+: a := by
  have h : prefixAppend a (fun _ => false) = prefixAppend b fun _ => false :=
    g.injective (by rw [ha, hb])
  exact prefix_or_prefix_of_prefixAppend_eq h

theorem eq_nil_of_card_eq_one {C : Finset (List Bool)} (hC : IsCompletePrefixCode C)
    (h1 : C.card = 1) : C = {[]} := by
  obtain ⟨c, rfl⟩ := Finset.card_eq_one.1 h1
  cases c with
  | nil => rfl
  | cons i c =>
    exfalso
    obtain ⟨d, hd, ⟨y, hy⟩⟩ := hC.2 (prefixAppend [!i] fun _ => false)
    rw [Finset.mem_singleton] at hd
    subst hd
    have := congrFun hy 0
    rw [prefixAppend_lt (p := [!i]) (i := 0) _ (by simp),
      prefixAppend_lt (p := i :: c) (i := 0) _ (by simp)] at this
    simp at this

theorem exists_siblings {C : Finset (List Bool)} (hC : IsCompletePrefixCode C)
    (h2 : 2 ≤ C.card) : ∃ u, u ++ [false] ∈ C ∧ u ++ [true] ∈ C := by
  obtain ⟨m, hm, hmax⟩ := C.exists_max_image List.length (Finset.card_pos.mp (by omega))
  have hm0 : m ≠ [] := by
    rintro rfl
    obtain ⟨c, hc, hcm⟩ : ∃ c ∈ C, c ≠ [] := by
      by_contra hne
      push Not at hne
      have h := Finset.card_le_card (fun c hc => Finset.mem_singleton.2 (hne c hc) :
        C ⊆ {[]})
      simp at h
      omega
    exact (hC.1 [] hm c hc hcm.symm).1 List.nil_prefix
  obtain ⟨u, i, rfl⟩ : ∃ u i, m = u ++ [i] := by
    rcases List.eq_nil_or_concat m with h | ⟨u, i, h⟩
    · exact absurd h hm0
    · exact ⟨u, i, by rw [h, List.concat_eq_append]⟩
  obtain ⟨c, hc, hxc⟩ := hC.2 (prefixAppend (u ++ [!i]) fun _ => false)
  have hcl : c.length ≤ (u ++ [!i]).length := by
    have := hmax c hc
    simp only [List.length_append, List.length_singleton] at this ⊢
    exact this
  have hpre : c <+: u ++ [!i] := (inCylinder_iff_prefix _ hcl).1 hxc
  have hceq : c = u ++ [!i] := by
    rcases List.prefix_concat_iff.1 hpre with h | hcu
    · exact h
    · exfalso
      have hne : c ≠ u ++ [i] := by
        rintro rfl
        have := hcu.length_le
        simp at this
      exact (hC.1 c hc _ hm hne).1 (hcu.trans (List.prefix_append u [i]))
  subst hceq
  cases i
  · exact ⟨u, hm, hc⟩
  · exact ⟨u, hc, hm⟩

def mergeSiblings (C : Finset (List Bool)) (u : List Bool) : Finset (List Bool) :=
  insert u ((C.erase (u ++ [false])).erase (u ++ [true]))

theorem not_mem_of_siblings {C : Finset (List Bool)} (hC : IsCompletePrefixCode C) {u : List Bool}
    (hu : u ++ [false] ∈ C) : u ∉ C := by
  intro h
  have hne : u ≠ u ++ [false] := by
    intro h'
    have := congrArg List.length h'
    simp at this
  exact (hC.1 u h _ hu hne).1 (List.prefix_append u [false])

theorem mem_mergeSiblings {C : Finset (List Bool)} {u c : List Bool} :
    c ∈ mergeSiblings C u ↔ c = u ∨ (c ≠ u ++ [true] ∧ c ≠ u ++ [false] ∧ c ∈ C) := by
  simp [mergeSiblings, Finset.mem_erase]

theorem isCompletePrefixCode_mergeSiblings {C : Finset (List Bool)} (hC : IsCompletePrefixCode C)
    {u : List Bool} (hu0 : u ++ [false] ∈ C) (hu1 : u ++ [true] ∈ C) :
    IsCompletePrefixCode (mergeSiblings C u) := by
  have huC := not_mem_of_siblings hC hu0
  have key : ∀ b ∈ C, b ≠ u ++ [true] → b ≠ u ++ [false] → Incomparable u b := by
    intro b hb hb1 hb0
    have hbu : b ≠ u := fun h => huC (h ▸ hb)
    refine ⟨?_, ?_⟩
    · rintro ⟨r, rfl⟩
      cases r with
      | nil => exact hbu (List.append_nil u)
      | cons j r =>
        have hj : u ++ [j] ∈ C := by cases j <;> assumption
        have hne : u ++ [j] ≠ u ++ j :: r := by
          intro h
          cases j
          · exact hb0 h.symm
          · exact hb1 h.symm
        exact (hC.1 _ hj _ hb hne).1 ⟨r, by simp⟩
    · intro h
      exact (hC.1 b hb _ hu0 hb0).1 (h.trans (List.prefix_append u [false]))
  refine ⟨?_, ?_⟩
  · intro a ha b hb hab
    rw [mem_mergeSiblings] at ha hb
    rcases ha with rfl | ⟨ha1, ha0, ha⟩
    · rcases hb with rfl | ⟨hb1, hb0, hb⟩
      · exact absurd rfl hab
      · exact key b hb hb1 hb0
    · rcases hb with rfl | ⟨hb1, hb0, hb⟩
      · exact (key a ha ha1 ha0).symm
      · exact hC.1 a ha b hb hab
  · intro x
    obtain ⟨c, hc, hx⟩ := hC.2 x
    by_cases h1 : c = u ++ [true]
    · subst h1
      exact ⟨u, Finset.mem_insert_self _ _, inCylinder_append hx⟩
    · by_cases h0 : c = u ++ [false]
      · subst h0
        exact ⟨u, Finset.mem_insert_self _ _, inCylinder_append hx⟩
      · exact ⟨c, mem_mergeSiblings.2 (Or.inr ⟨h1, h0, hc⟩), hx⟩

theorem card_mergeSiblings {C : Finset (List Bool)} (hC : IsCompletePrefixCode C)
    {u : List Bool} (hu0 : u ++ [false] ∈ C) (hu1 : u ++ [true] ∈ C) :
    (mergeSiblings C u).card + 1 = C.card := by
  have huC := not_mem_of_siblings hC hu0
  have hne : u ++ [true] ≠ u ++ [false] := by simp
  have h1 : u ++ [true] ∈ C.erase (u ++ [false]) := Finset.mem_erase.2 ⟨hne, hu1⟩
  have hu : u ∉ (C.erase (u ++ [false])).erase (u ++ [true]) := fun h =>
    huC (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
  rw [mergeSiblings, Finset.card_insert_of_notMem hu, Finset.card_erase_of_mem h1,
    Finset.card_erase_of_mem hu0]
  have := Finset.card_pos.2 ⟨_, hu0⟩
  have : 2 ≤ C.card := by
    have h := Finset.card_le_card (show {u ++ [false], u ++ [true]} ⊆ C by
      intro c hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl <;> assumption)
    rw [Finset.card_pair hne.symm] at h
    exact h
  omega

section

variable (H : Subgroup (Equiv.Perm (ℕ → Bool)))
  (hH : ∀ a b, Incomparable a b → cylinderSwap a b ∈ H)

include hH

theorem exists_mem_replacesPrefix (n : ℕ) :
    ∀ C C' : Finset (List Bool), IsCompletePrefixCode C → IsCompletePrefixCode C' →
      C.card = n + 1 → C'.card = n + 1 →
      ∃ g ∈ H, ∀ c ∈ C, ∃ c' ∈ C', ReplacesPrefix g c c' := by
  induction n with
  | zero =>
    intro C C' hC hC' h1 h1'
    rw [eq_nil_of_card_eq_one hC h1, eq_nil_of_card_eq_one hC' h1']
    refine ⟨1, H.one_mem, fun c hc => ⟨[], Finset.mem_singleton_self _, ?_⟩⟩
    rw [Finset.mem_singleton.1 hc]
    exact replacesPrefix_one []
  | succ n ih =>
    intro C C' hC hC' h1 h1'
    obtain ⟨u, hu0, hu1⟩ := exists_siblings hC (by omega)
    obtain ⟨v, hv0, hv1⟩ := exists_siblings hC' (by omega)
    have hM := isCompletePrefixCode_mergeSiblings hC hu0 hu1
    have hM' := isCompletePrefixCode_mergeSiblings hC' hv0 hv1
    obtain ⟨g₀, hg₀, hmap⟩ := ih _ _ hM hM'
      (by have := card_mergeSiblings hC hu0 hu1; omega)
      (by have := card_mergeSiblings hC' hv0 hv1; omega)
    obtain ⟨w, hw, huw⟩ := hmap u (Finset.mem_insert_self _ _)
    have huC := not_mem_of_siblings hC hu0
    have hother : ∀ c ∈ C, c ≠ u ++ [true] → c ≠ u ++ [false] →
        ∃ c' ∈ mergeSiblings C' v, c' ≠ w ∧ ReplacesPrefix g₀ c c' := by
      intro c hc hc1 hc0
      have hcM : c ∈ mergeSiblings C u := mem_mergeSiblings.2 (Or.inr ⟨hc1, hc0, hc⟩)
      obtain ⟨c', hc', hcc'⟩ := hmap c hcM
      refine ⟨c', hc', ?_, hcc'⟩
      rintro rfl
      have hcu : c ≠ u := fun h => huC (h ▸ hc)
      have hinc := hM.1 c hcM u (Finset.mem_insert_self _ _) hcu
      rcases prefix_or_prefix_of_replacesPrefix hcc' huw with h | h
      · exact hinc.1 h
      · exact hinc.2 h
    have hsib : ∀ c ∈ C, (c = u ++ [true] ∨ c = u ++ [false]) →
        ∃ j : Bool, c = u ++ [j] := by
      intro c _ h
      rcases h with h | h
      · exact ⟨true, h⟩
      · exact ⟨false, h⟩
    have hvj : ∀ j : Bool, v ++ [j] ∈ C' := by
      intro j
      cases j <;> assumption
    have hmemC' : ∀ c' ∈ mergeSiblings C' v, c' ≠ v → c' ∈ C' := by
      intro c' hc' hne
      rcases mem_mergeSiblings.1 hc' with h | ⟨-, -, h⟩
      · exact absurd h hne
      · exact h
    by_cases hwv : w = v
    · subst hwv
      refine ⟨g₀, hg₀, fun c hc => ?_⟩
      by_cases hcs : c = u ++ [true] ∨ c = u ++ [false]
      · obtain ⟨j, rfl⟩ := hsib c hc hcs
        exact ⟨w ++ [j], hvj j, huw.append [j]⟩
      · push Not at hcs
        obtain ⟨c', hc', hne, hcc'⟩ := hother c hc hcs.1 hcs.2
        exact ⟨c', hmemC' c' hc' hne, hcc'⟩
    · have hinc : Incomparable w v := hM'.1 w hw v (Finset.mem_insert_self _ _) hwv
      refine ⟨cylinderSwap w v * g₀, H.mul_mem (hH w v hinc) hg₀, fun c hc => ?_⟩
      by_cases hcs : c = u ++ [true] ∨ c = u ++ [false]
      · obtain ⟨j, rfl⟩ := hsib c hc hcs
        exact ⟨v ++ [j], hvj j, (huw.append [j]).mul
          ((replacesPrefix_cylinderSwap_left hinc).append [j])⟩
      · push Not at hcs
        obtain ⟨c', hc', hne, hcc'⟩ := hother c hc hcs.1 hcs.2
        by_cases hcv : c' = v
        · subst hcv
          exact ⟨w, hmemC' w hw hwv, hcc'.mul (replacesPrefix_cylinderSwap_right hinc)⟩
        · exact ⟨c', hmemC' c' hc' hcv, hcc'.mul (replacesPrefix_cylinderSwap_of_incomparable
            (hM'.1 c' hc' w hw hne) (hM'.1 c' hc' v (Finset.mem_insert_self _ _) hcv))⟩

theorem mem_of_permutes_cylinders (C : Finset (List Bool)) :
    (∀ a ∈ C, ∀ b ∈ C, a ≠ b → Incomparable a b) → ∀ h : Equiv.Perm (ℕ → Bool),
      (∀ c ∈ C, ∃ c' ∈ C, ReplacesPrefix h c c') →
      (∀ x, (∀ c ∈ C, ¬ InCylinder c x) → h x = x) → h ∈ H := by
  classical
  induction C using Finset.induction_on with
  | empty =>
    intro _ h _ hfix
    have : h = 1 := Equiv.ext fun x => hfix x (fun c hc => absurd hc (Finset.notMem_empty c))
    rw [this]
    exact H.one_mem
  | insert c C hcC ih =>
    intro hinc h hmap hfix
    have hinc' : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → Incomparable a b := fun a ha b hb hab =>
      hinc a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb) hab
    obtain ⟨c', hc', hcc'⟩ := hmap c (Finset.mem_insert_self _ _)
    have himage : ∀ e ∈ C, ∀ e', ReplacesPrefix h e e' → e' ≠ c' := by
      intro e he e' hee' rfl
      have hec : e ≠ c := fun h => hcC (h ▸ he)
      have hi := hinc e (Finset.mem_insert_of_mem he) c (Finset.mem_insert_self _ _) hec
      rcases prefix_or_prefix_of_replacesPrefix hee' hcc' with h' | h'
      · exact hi.1 h'
      · exact hi.2 h'
    by_cases hcc : c' = c
    · subst hcc
      refine ih hinc' h (fun e he => ?_) (fun x hx => ?_)
      · obtain ⟨e', he', hee'⟩ := hmap e (Finset.mem_insert_of_mem he)
        refine ⟨e', ?_, hee'⟩
        rcases Finset.mem_insert.1 he' with h' | h'
        · exact absurd h' (himage e he e' hee')
        · exact h'
      · by_cases hxc : InCylinder c' x
        · obtain ⟨y, rfl⟩ := hxc
          exact hcc' y
        · refine hfix x fun d hd => ?_
          rcases Finset.mem_insert.1 hd with rfl | hd
          · exact hxc
          · exact hx d hd
    · have hc'C : c' ∈ C := by
        rcases Finset.mem_insert.1 hc' with h' | h'
        · exact absurd h' hcc
        · exact h'
      have hi : Incomparable c c' :=
        hinc c (Finset.mem_insert_self _ _) c' hc' (Ne.symm hcc)
      have hmem : cylinderSwap c c' * h ∈ H := by
        refine ih hinc' _ (fun e he => ?_) (fun x hx => ?_)
        · obtain ⟨e', he', hee'⟩ := hmap e (Finset.mem_insert_of_mem he)
          have hne := himage e he e' hee'
          rcases Finset.mem_insert.1 he' with rfl | he'C
          · exact ⟨c', hc'C, hee'.mul (replacesPrefix_cylinderSwap_left hi)⟩
          · have hec : e' ≠ c := fun h' => hcC (h' ▸ he'C)
            exact ⟨e', he'C, hee'.mul (replacesPrefix_cylinderSwap_of_incomparable
              (hinc e' (Finset.mem_insert_of_mem he'C) c (Finset.mem_insert_self _ _) hec)
              (hinc e' (Finset.mem_insert_of_mem he'C) c' hc' hne))⟩
        · by_cases hxc : InCylinder c x
          · obtain ⟨y, rfl⟩ := hxc
            rw [Equiv.Perm.mul_apply, hcc' y, replacesPrefix_cylinderSwap_right hi y]
          · have hfx : h x = x := hfix x fun d hd => by
              rcases Finset.mem_insert.1 hd with rfl | hd
              · exact hxc
              · exact hx d hd
            rw [Equiv.Perm.mul_apply, hfx, cylinderSwap_apply_of_not hxc (hx c' hc'C)]
      have : h = cylinderSwap c c' * (cylinderSwap c c' * h) := by
        rw [← mul_assoc, cylinderSwap_mul_self, one_mul]
      rw [this]
      exact H.mul_mem (hH c c' hi) hmem

theorem mem_of_isPrefixReplacement {σ : Equiv.Perm (ℕ → Bool)} (hσ : IsPrefixReplacement σ) :
    σ ∈ H := by
  classical
  obtain ⟨L, hL⟩ := (isPrefixReplacement_iff σ).1 hσ
  choose! f hf using hL
  set D : Finset (List Bool) := (Finset.univ : Finset (Fin L → Bool)).image List.ofFn with hD
  have hDlen : ∀ d ∈ D, d.length = L := by
    intro d hd
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hd
    exact List.length_ofFn
  have hDmem : ∀ x, initialSegment L x ∈ D := fun x =>
    Finset.mem_image.2 ⟨fun i => x i, Finset.mem_univ _, rfl⟩
  have heq : ∀ d ∈ D, ∀ e ∈ D, ∀ m, f e = f d ++ m → d = e := by
    intro d hd e he m hm
    have h1 : ReplacesPrefix σ (d ++ m) (f e) := by
      rw [hm]
      exact (hf d (hDlen d hd)).append m
    have hl : d.length = e.length := by rw [hDlen d hd, hDlen e he]
    rcases prefix_or_prefix_of_replacesPrefix h1 (hf e (hDlen e he)) with h | h
    · exact ((List.prefix_append d m).trans h).eq_of_length hl
    · rcases List.prefix_or_prefix_of_prefix h (List.prefix_append d m) with h' | h'
      · exact (h'.eq_of_length hl.symm).symm
      · exact h'.eq_of_length hl
  have hDcode : IsCompletePrefixCode D := by
    refine ⟨fun a ha b hb hab => ⟨fun h => hab (h.eq_of_length (by rw [hDlen a ha,
      hDlen b hb])), fun h => hab (h.eq_of_length (by rw [hDlen a ha, hDlen b hb])).symm⟩,
      fun x => ⟨initialSegment L x, hDmem x, ⟨tailSeq L x,
        (prefixAppend_initialSegment L x).symm⟩⟩⟩
  have hRcode : IsCompletePrefixCode (D.image f) := by
    refine ⟨fun a ha b hb hab => ?_, fun x => ?_⟩
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hb
      refine ⟨fun ⟨m, hm⟩ => hab ?_, fun ⟨m, hm⟩ => hab ?_⟩
      · rw [heq d hd e he m hm.symm]
      · rw [heq e he d hd m hm.symm]
    · set z := σ⁻¹ x
      refine ⟨f (initialSegment L z), Finset.mem_image_of_mem f (hDmem z), tailSeq L z, ?_⟩
      rw [← hf _ (length_initialSegment L z), prefixAppend_initialSegment, perm_apply_inv_self]
  have hcard : (D.image f).card = D.card := by
    refine Finset.card_image_of_injOn fun d hd e he hde => ?_
    exact heq d hd e he [] (by rw [List.append_nil]; exact hde.symm)
  obtain ⟨n, hn⟩ : ∃ n, D.card = n + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.2 ⟨_, hDmem fun _ => false⟩)
  obtain ⟨g, hg, hgmap⟩ := exists_mem_replacesPrefix H hH n _ _ hRcode hDcode (by omega) hn
  have hgσ : g * σ ∈ H := by
    refine mem_of_permutes_cylinders H hH D hDcode.1 _ (fun d hd => ?_) (fun x hx => ?_)
    · obtain ⟨d', hd', h'⟩ := hgmap (f d) (Finset.mem_image_of_mem f hd)
      exact ⟨d', hd', (hf d (hDlen d hd)).mul h'⟩
    · obtain ⟨c, hc, hxc⟩ := hDcode.2 x
      exact absurd hxc (hx c hc)
  have : σ = g⁻¹ * (g * σ) := by rw [← mul_assoc, inv_mul_cancel, one_mul]
  rw [this]
  exact H.mul_mem (H.inv_mem hg) hgσ

end

end

end B0191
