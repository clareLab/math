module

public import B0162.SignVector
public import B0162.AlgebraicNormalForm
public import Mathlib.Data.List.Destutter
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Pi

@[expose] public section

namespace B0162

open Finset

section Runs

variable {α : Type*} [DecidableEq α]

def runCount (l : List α) : ℕ := (l.destutter (· ≠ ·)).length

theorem runCount_cons (a : α) (l : List α) :
    runCount (a :: l) = runCount l + if l.head? = some a then 0 else 1 := by
  cases l with
  | nil => rfl
  | cons b l =>
    unfold runCount
    rw [List.destutter_cons_cons, List.destutter_cons']
    by_cases h : a = b
    · subst h
      simp
    · have hb : ¬ (b :: l).head? = some a := by simpa using Ne.symm h
      rw [ite_eq_left h, ite_eq_right hb, List.length_cons]

theorem runCount_cons_cons (a b : α) (l : List α) :
    runCount (a :: b :: l) = runCount (b :: l) + if b = a then 0 else 1 := by
  rw [runCount_cons]
  simp

theorem runCount_le_cons (a : α) (l : List α) : runCount l ≤ runCount (a :: l) := by
  rw [runCount_cons]
  omega

theorem runCount_le_length (l : List α) : runCount l ≤ l.length :=
  (List.destutter_sublist _ l).length_le

theorem runCount_pos {l : List α} (h : l ≠ []) : 0 < runCount l := by
  cases l with
  | nil => exact absurd rfl h
  | cons a l =>
    unfold runCount
    rw [List.destutter_cons']
    exact List.length_pos_of_ne_nil (List.destutter'_ne_nil l _)

theorem runCount_cons_le (a b : α) (l : List α) :
    runCount (a :: l) ≤ runCount (b :: l) + if a = b then 0 else 1 := by
  by_cases hab : a = b
  · subst hab
    simp
  · rw [ite_eq_right hab, runCount_cons, runCount_cons]
    split_ifs <;> omega

theorem runCount_mono_aux {l₁ l₂ : List α} (h : l₁.Sublist l₂) :
    runCount l₁ ≤ runCount l₂ ∧ ∀ a, runCount (a :: l₁) ≤ runCount (a :: l₂) := by
  induction h with
  | slnil => exact ⟨le_rfl, fun _ => le_rfl⟩
  | @cons l₁ l₂ b _ ih =>
    refine ⟨ih.1.trans (runCount_le_cons b l₂), fun a => (ih.2 a).trans ?_⟩
    have h1 := runCount_cons_le a b l₂
    have h2 := runCount_cons_cons a b l₂
    by_cases hab : a = b
    · subst hab
      simp only [ite_true] at h1 h2
      omega
    · rw [ite_eq_right hab] at h1
      rw [ite_eq_right (Ne.symm hab)] at h2
      omega
  | @cons_cons l₁ l₂ b _ ih =>
    refine ⟨ih.2 b, fun a => ?_⟩
    rw [runCount_cons_cons, runCount_cons_cons]
    have := ih.2 b
    omega

theorem runCount_mono {l₁ l₂ : List α} (h : l₁.Sublist l₂) : runCount l₁ ≤ runCount l₂ :=
  (runCount_mono_aux h).1

theorem runCount_lt_of_sublist {a : α} {l₁ : List α} :
    ∀ {b : α} {l₂ : List α}, (a :: l₁).Sublist l₂ → b ≠ a →
      runCount (a :: l₁) < runCount (b :: l₂)
  | _, [], h, _ => by cases h
  | b, c :: l₂, h, hab => by
    rw [runCount_cons_cons]
    cases h with
    | cons _ h' =>
      by_cases hca : c = a
      · subst hca
        have h1 := runCount_mono h'
        have h2 := runCount_le_cons c l₂
        rw [ite_eq_right (Ne.symm hab)]
        omega
      · have := runCount_lt_of_sublist h' hca
        split_ifs <;> omega
    | cons_cons _ h' =>
      have := (runCount_mono_aux h').2 a
      rw [ite_eq_right (Ne.symm hab)]
      omega

theorem head_eq_of_runCount_eq {a b : α} {l₁ l₂ : List α} (h : (a :: l₁).Sublist (b :: l₂))
    (he : runCount (a :: l₁) = runCount (b :: l₂)) : a = b := by
  by_contra hab
  cases h with
  | cons _ h' =>
    have := runCount_lt_of_sublist h' (Ne.symm hab)
    omega
  | cons_cons _ h' => exact hab rfl

theorem runCount_map {β : Type*} [DecidableEq β] {f : α → β} (hf : Function.Injective f)
    (l : List α) : runCount (l.map f) = runCount l := by
  unfold runCount
  rw [← List.map_destutter_ne l hf, List.length_map]

end Runs

theorem signType_ne_zero_cases {s : SignType} (h : s ≠ 0) : s = -1 ∨ s = 1 := by
  revert s
  decide

theorem signType_eq_of_ne {s r q : SignType} (hs : s ≠ 0) (hr : r ≠ 0) (hq : q ≠ 0)
    (h1 : s ≠ q) (h2 : r ≠ q) : s = r := by
  rcases signType_ne_zero_cases hs with rfl | rfl <;>
    rcases signType_ne_zero_cases hr with rfl | rfl <;>
    rcases signType_ne_zero_cases hq with rfl | rfl <;>
    first | rfl | exact absurd rfl h1 | exact absurd rfl h2

theorem signType_neg_ne_iff {s r : SignType} (hs : s ≠ 0) (hr : r ≠ 0) : -s ≠ r ↔ s = r := by
  revert s r
  decide

theorem signType_ne_neg_iff {s r : SignType} (hs : s ≠ 0) (hr : r ≠ 0) : s ≠ -r ↔ s = r := by
  revert s r
  decide

theorem signType_neg_injective : Function.Injective fun s : SignType => -s :=
  fun _ _ h => signType_neg_inj.1 h

variable {N : ℕ}

theorem signRunCount_eq (l : List SignType) : signRunCount l = runCount (l.filter (· ≠ 0)) := rfl

theorem filter_ofFn_sublist : ∀ {N : ℕ} {x y : Fin N → SignType}, IsOnFace x y →
    ((List.ofFn x).filter (· ≠ 0)).Sublist ((List.ofFn y).filter (· ≠ 0))
  | 0, _, _, _ => by simp
  | N + 1, x, y, h => by
    have ih := filter_ofFn_sublist (N := N) (x := fun i => x i.succ) (y := fun i => y i.succ)
      fun j hj => h j.succ hj
    rw [List.ofFn_succ, List.ofFn_succ, List.filter_cons, List.filter_cons]
    by_cases hx : x 0 = 0
    · simp only [hx, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false]
      split_ifs
      · exact ih.cons _
      · exact ih
    · have hy : y 0 = x 0 := h 0 hx
      simp only [hy, hx, ne_eq, not_false_eq_true, decide_true, ite_true]
      exact ih.cons_cons _

theorem isOnFace_alternatingTwist {x y : Fin N → SignType} (h : IsOnFace x y) :
    IsOnFace (alternatingTwist x) (alternatingTwist y) := by
  intro j hj
  unfold alternatingTwist at hj ⊢
  split_ifs at hj ⊢
  · rw [h j fun h0 => hj (signType_neg_eq_zero.2 h0)]
  · rw [h j hj]

theorem alternatingTwist_neg (x : Fin N → SignType) :
    alternatingTwist (-x) = -alternatingTwist x := by
  funext j
  simp only [alternatingTwist, Pi.neg_apply]
  split_ifs <;> rfl

theorem alternatingTwist_ne_zero_iff {x : Fin N → SignType} {j : Fin N} :
    alternatingTwist x j ≠ 0 ↔ x j ≠ 0 := by
  unfold alternatingTwist
  split_ifs
  · exact not_congr signType_neg_eq_zero
  · exact Iff.rfl

theorem filter_ofFn_neg (z : Fin N → SignType) :
    (List.ofFn (-z)).filter (· ≠ 0) = ((List.ofFn z).filter (· ≠ 0)).map fun s => -s := by
  have h1 : List.ofFn (-z) = (List.ofFn z).map fun s => -s := by
    rw [List.map_ofFn]
    rfl
  rw [h1, List.filter_map]
  congr 1
  refine List.filter_congr fun s _ => ?_
  simp

def alternation (x : Fin N → SignType) : ℕ := signRunCount (List.ofFn (alternatingTwist x))

theorem alternation_mono {x y : Fin N → SignType} (h : IsOnFace x y) :
    alternation x ≤ alternation y :=
  runCount_mono (filter_ofFn_sublist (isOnFace_alternatingTwist h))

theorem alternation_neg (x : Fin N → SignType) : alternation (-x) = alternation x := by
  unfold alternation
  rw [signRunCount_eq, signRunCount_eq, alternatingTwist_neg, filter_ofFn_neg,
    runCount_map signType_neg_injective]

theorem length_filter_ofFn (z : Fin N → SignType) :
    ((List.ofFn z).filter (· ≠ 0)).length = (univ.filter fun j => z j ≠ 0).card := by
  rw [← List.countP_eq_length_filter, List.countP_ofFn]
  simp

theorem alternation_le (x : Fin N → SignType) :
    alternation x ≤ (univ.filter fun j => x j ≠ 0).card := by
  unfold alternation
  rw [signRunCount_eq]
  refine (runCount_le_length _).trans_eq ?_
  rw [length_filter_ofFn]
  congr 1
  ext j
  simp only [mem_filter, mem_univ, true_and]
  exact alternatingTwist_ne_zero_iff

theorem filter_ofFn_ne_nil {z : Fin N → SignType} (hz : z ≠ 0) :
    (List.ofFn z).filter (· ≠ 0) ≠ [] := by
  obtain ⟨j, hj⟩ : ∃ j, z j ≠ 0 := by
    by_contra h
    push Not at h
    exact hz (funext h)
  refine List.ne_nil_of_mem (a := z j) ?_
  rw [List.mem_filter, List.mem_ofFn]
  exact ⟨⟨j, rfl⟩, by simpa using hj⟩

theorem alternatingTwist_ne_zero {x : Fin N → SignType} (hx : x ≠ 0) : alternatingTwist x ≠ 0 := by
  intro h
  apply hx
  funext j
  by_contra hj
  exact alternatingTwist_ne_zero_iff.2 hj (congrFun h j)

theorem alternation_pos {x : Fin N → SignType} (hx : x ≠ 0) : 0 < alternation x :=
  runCount_pos (filter_ofFn_ne_nil (alternatingTwist_ne_zero hx))

def firstSign (z : Fin N → SignType) : SignType := ((List.ofFn z).filter (· ≠ 0)).headD 0

theorem firstSign_neg (z : Fin N → SignType) : firstSign (-z) = -firstSign z := by
  unfold firstSign
  rw [filter_ofFn_neg]
  exact List.headD_map (f := fun s : SignType => -s) (a := 0)

theorem firstSign_ne_zero {z : Fin N → SignType} (hz : z ≠ 0) : firstSign z ≠ 0 := by
  unfold firstSign
  have hne := filter_ofFn_ne_nil hz
  obtain ⟨a, l, hl⟩ := List.exists_cons_of_ne_nil hne
  have ha : a ∈ (List.ofFn z).filter (· ≠ 0) := by
    rw [hl]
    exact List.mem_cons_self
  rw [hl]
  simpa using (List.mem_filter.1 ha).2

theorem firstSign_eq_of_alternation_eq {x y : Fin N → SignType} (h : IsOnFace x y) (hx : x ≠ 0)
    (he : alternation x = alternation y) :
    firstSign (alternatingTwist x) = firstSign (alternatingTwist y) := by
  have hs := filter_ofFn_sublist (isOnFace_alternatingTwist h)
  unfold alternation at he
  rw [signRunCount_eq, signRunCount_eq] at he
  unfold firstSign
  obtain ⟨a, l₁, h₁⟩ :=
    List.exists_cons_of_ne_nil (filter_ofFn_ne_nil (alternatingTwist_ne_zero hx))
  rw [h₁] at hs he ⊢
  cases h₂ : (List.ofFn (alternatingTwist y)).filter (· ≠ 0) with
  | nil =>
    rw [h₂] at hs
    cases hs
  | cons b l₂ =>
    rw [h₂] at hs he
    exact head_eq_of_runCount_eq hs he

theorem runCount_ofFn {α : Type*} [DecidableEq α] :
    ∀ {M : ℕ} (w : Fin (M + 1) → α),
      runCount (List.ofFn w) = 1 + (univ.filter fun j : Fin M => w j.castSucc ≠ w j.succ).card
  | 0, w => by simp [runCount, List.ofFn_succ]
  | M + 1, w => by
    have ih := runCount_ofFn (M := M) fun i => w i.succ
    rw [List.ofFn_succ, runCount_cons, ih, Fin.card_filter_univ_succ']
    rw [List.ofFn_succ]
    simp only [List.head?_cons, Option.some.injEq, Fin.succ_castSucc]
    split_ifs
    all_goals first | omega | (exfalso; simp_all)

def changeSet {M : ℕ} (v : Fin (M + 1) → SignType) : Finset (Fin M) :=
  univ.filter fun j => v j.castSucc ≠ v j.succ

theorem alternation_eq_of_full {M : ℕ} {v : Fin (M + 1) → SignType} (hv : ∀ j, v j ≠ 0) :
    alternation v + (changeSet v).card = M + 1 := by
  unfold alternation
  rw [signRunCount_eq, List.filter_eq_self.2, runCount_ofFn]
  · have hc : (univ.filter fun j : Fin M =>
        alternatingTwist v j.castSucc ≠ alternatingTwist v j.succ) =
        univ.filter fun j : Fin M => ¬ (v j.castSucc ≠ v j.succ) := by
      refine filter_congr fun j _ => ?_
      unfold alternatingTwist
      have hpar : ((j.succ : Fin (M + 1)) : ℕ) % 2 = 0 ↔
          ¬ ((j.castSucc : Fin (M + 1)) : ℕ) % 2 = 0 := by
        simp only [Fin.val_succ, Fin.val_castSucc]
        omega
      split_ifs with h1 h2 h2
      · exact absurd h1 (hpar.1 h2)
      · rw [signType_neg_ne_iff (hv _) (hv _), not_not]
      · rw [signType_ne_neg_iff (hv _) (hv _), not_not]
      · exact absurd (hpar.2 h1) h2
    rw [hc]
    unfold changeSet
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin M)))
      (fun j : Fin M => v j.castSucc ≠ v j.succ)
    rw [card_univ, Fintype.card_fin] at this
    omega
  · intro s hs
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hs
    simpa using alternatingTwist_ne_zero_iff.2 (hv j)

theorem eq_of_changeSet_eq {M : ℕ} {v w : Fin (M + 1) → SignType} (hv : ∀ j, v j ≠ 0)
    (hw : ∀ j, w j ≠ 0) (h0 : v 0 = w 0) (hc : changeSet v = changeSet w) : v = w := by
  funext j
  induction j using Fin.induction with
  | zero => exact h0
  | succ i ih =>
    have hi : i ∈ changeSet v ↔ i ∈ changeSet w := by rw [hc]
    simp only [changeSet, mem_filter, mem_univ, true_and] at hi
    by_cases h : v i.castSucc ≠ v i.succ
    · have h' := hi.1 h
      rw [ih] at h
      exact signType_eq_of_ne (hv _) (hw _) (hw i.castSucc) (Ne.symm h) (Ne.symm h')
    · have h' : ¬ w i.castSucc ≠ w i.succ := fun h'' => h (hi.2 h'')
      push Not at h h'
      rw [← h, ← h', ih]

theorem card_full_vectors (N : ℕ) :
    (univ.filter fun v : Fin N → SignType => ∀ j, v j ≠ 0).card = 2 ^ N := by
  rw [← Fintype.card_subtype, Fintype.card_congr (Equiv.subtypePiEquivPi
    (β := fun _ : Fin N => SignType) (p := fun _ s => s ≠ 0)), Fintype.card_pi]
  have : Fintype.card {s : SignType // s ≠ 0} = 2 := by decide
  simp [this]

theorem card_full_changeSet_le {M : ℕ} (t : ℕ) :
    (univ.filter fun v : Fin (M + 1) → SignType => (∀ j, v j ≠ 0) ∧ (changeSet v).card ≤ t).card =
      2 * (univ.filter fun S : Finset (Fin M) => S.card ≤ t).card := by
  classical
  set F := univ.filter fun v : Fin (M + 1) → SignType => ∀ j, v j ≠ 0
  set T := (univ.filter fun s : SignType => s ≠ 0) ×ˢ (univ : Finset (Finset (Fin M)))
  let Φ : (Fin (M + 1) → SignType) → SignType × Finset (Fin M) := fun v => (v 0, changeSet v)
  have hinj : Set.InjOn Φ F := by
    intro v hv w hw h
    simp only [F, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hv hw
    simp only [Φ, Prod.mk.injEq] at h
    exact eq_of_changeSet_eq hv hw h.1 h.2
  have hsub : F.image Φ ⊆ T := by
    intro p hp
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hp
    simp only [F, mem_filter, mem_univ, true_and] at hv
    simp [T, Φ, hv 0]
  have hT : T.card = 2 ^ (M + 1) := by
    have h2 : (univ.filter fun s : SignType => s ≠ 0).card = 2 := by decide
    rw [card_product, h2, card_univ, Fintype.card_finset, Fintype.card_fin, pow_succ]
    ring
  have himage : F.image Φ = T := by
    refine eq_of_subset_of_card_le hsub ?_
    rw [card_image_of_injOn hinj, hT, card_full_vectors]
  have hG : (univ.filter fun v : Fin (M + 1) → SignType =>
      (∀ j, v j ≠ 0) ∧ (changeSet v).card ≤ t).image Φ = T.filter fun p => p.2.card ≤ t := by
    ext p
    constructor
    · intro hp
      obtain ⟨v, hv, rfl⟩ := mem_image.1 hp
      simp only [mem_filter, mem_univ, true_and] at hv
      refine mem_filter.2 ⟨himage ▸ mem_image_of_mem Φ ?_, hv.2⟩
      simpa [F] using hv.1
    · intro hp
      obtain ⟨hpT, hpt⟩ := mem_filter.1 hp
      rw [← himage] at hpT
      obtain ⟨v, hv, rfl⟩ := mem_image.1 hpT
      simp only [F, mem_filter, mem_univ, true_and] at hv
      exact mem_image_of_mem Φ (by simpa using ⟨hv, hpt⟩)
  have hinj' : Set.InjOn Φ (univ.filter fun v : Fin (M + 1) → SignType =>
      (∀ j, v j ≠ 0) ∧ (changeSet v).card ≤ t) := by
    refine hinj.mono ?_
    intro v hv
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, F] at hv ⊢
    exact hv.1
  rw [← card_image_of_injOn hinj', hG]
  have : T.filter (fun p => p.2.card ≤ t) = (univ.filter fun s : SignType => s ≠ 0) ×ˢ
      (univ.filter fun S : Finset (Fin M) => S.card ≤ t) := by
    ext p
    simp [T]
  rw [this, card_product]
  have h2 : (univ.filter fun s : SignType => s ≠ 0).card = 2 := by decide
  rw [h2]

theorem card_finset_card_le_eq_sum {M t : ℕ} (h : t ≤ M) :
    (univ.filter fun S : Finset (Fin M) => S.card ≤ t).card =
      ∑ j ∈ Finset.range (t + 1), M.choose j := by
  have := card_finset_card_le (J := Fin M) t
  rw [Fintype.card_subtype, Fintype.card_fin] at this
  rw [this, reedMullerDim, min_eq_right h]

theorem card_faceCol (N t : ℕ) (h : t + 1 ≤ N) :
    Fintype.card (FaceCol N t) = 2 * ∑ j ∈ range (t + 1), (N - 1).choose j := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  rw [Fintype.card_of_subtype (univ.filter fun v : Fin (M + 1) → SignType =>
    (∀ j, v j ≠ 0) ∧ (changeSet v).card ≤ t), card_full_changeSet_le,
    card_finset_card_le_eq_sum (by omega), Nat.add_sub_cancel]
  intro v
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨hv, hc⟩
    refine ⟨hv, ?_⟩
    have := alternation_eq_of_full hv
    unfold alternation at this
    omega
  · rintro ⟨hv, hc⟩
    refine ⟨hv, ?_⟩
    have := alternation_eq_of_full hv
    unfold alternation at this
    omega

end B0162
