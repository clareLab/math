module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.List.Forall2
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.Group.Nat

@[expose] public section

namespace B0096

noncomputable section

variable {W : Type*} [DecidableEq W] (Gr : SimpleGraph W)

abbrev ProjectionIndex : Type _ :=
  {q : W × W // q.1 = q.2 ∨ ¬ Gr.Adj q.1 q.2}

abbrev ProjectionMonoid : Type _ :=
  ProjectionIndex Gr → FreeMonoid W

def projectionLetter (u : W) : ProjectionMonoid Gr :=
  fun q => if q.1.1 = u ∨ q.1.2 = u then FreeMonoid.of u else 1

theorem projectionLetter_commute {u v : W} (h : Gr.Adj u v) :
    Commute (projectionLetter Gr u) (projectionLetter Gr v) := by
  change projectionLetter Gr u * projectionLetter Gr v =
    projectionLetter Gr v * projectionLetter Gr u
  funext q
  obtain ⟨⟨a, b⟩, hq⟩ := q
  have key : ¬ ((a = u ∨ b = u) ∧ (a = v ∨ b = v)) := by
    rintro ⟨hu, hv⟩
    rcases hq with hab | hq
    · have hab' : a = b := hab
      subst hab'
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> exact h.ne rfl
    · have hq' : ¬ Gr.Adj a b := hq
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact h.ne rfl
      · exact hq' h
      · exact hq' h.symm
      · exact h.ne rfl
  simp only [Pi.mul_apply, projectionLetter]
  by_cases hu : a = u ∨ b = u
  · have hv : ¬ (a = v ∨ b = v) := fun hv => key ⟨hu, hv⟩
    simp only [hv, ↓reduceIte, mul_one, one_mul]
  · simp only [hu, ↓reduceIte, mul_one, one_mul]

def syllableWord : List (W × ℕ) → ProjectionMonoid Gr
  | [] => 1
  | x :: S => projectionLetter Gr x.1 ^ x.2 * syllableWord S

theorem syllableWord_append (S S' : List (W × ℕ)) :
    syllableWord Gr (S ++ S') = syllableWord Gr S * syllableWord Gr S' := by
  induction S with
  | nil => simp [syllableWord]
  | cons x S ih => simp [syllableWord, ih, mul_assoc]

omit [DecidableEq W] in
theorem toList_of_pow (u : W) (n : ℕ) :
    (FreeMonoid.of u ^ n).toList = List.replicate n u := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, FreeMonoid.toList_mul, ih, FreeMonoid.toList_of, List.replicate_succ']

theorem toList_syllableWord_cons (x : W × ℕ) (S : List (W × ℕ)) (q : ProjectionIndex Gr) :
    (syllableWord Gr (x :: S) q).toList =
      (if q.1.1 = x.1 ∨ q.1.2 = x.1 then List.replicate x.2 x.1 else []) ++
        (syllableWord Gr S q).toList := by
  simp only [syllableWord, Pi.mul_apply, Pi.pow_apply, FreeMonoid.toList_mul, projectionLetter]
  split_ifs
  · rw [toList_of_pow]
  · rw [one_pow, FreeMonoid.toList_one]

def diagonalIndex (w : W) : ProjectionIndex Gr :=
  ⟨(w, w), Or.inl rfl⟩

def letterCount (w : W) (m : ProjectionMonoid Gr) : ℕ :=
  (m (diagonalIndex Gr w)).toList.length

theorem letterCount_nil (w : W) : letterCount Gr w (syllableWord Gr []) = 0 :=
  rfl

theorem letterCount_cons (x : W × ℕ) (S : List (W × ℕ)) (w : W) :
    letterCount Gr w (syllableWord Gr (x :: S)) =
      (if x.1 = w then x.2 else 0) + letterCount Gr w (syllableWord Gr S) := by
  unfold letterCount
  rw [toList_syllableWord_cons]
  by_cases h : x.1 = w
  · subst h
    simp [diagonalIndex]
  · have h' : ¬ w = x.1 := fun e => h e.symm
    simp [diagonalIndex, h, h']

theorem letterCount_eq_sum (w : W) (S : List (W × ℕ)) :
    letterCount Gr w (syllableWord Gr S) = (S.map fun x => if x.1 = w then x.2 else 0).sum := by
  induction S with
  | nil => rfl
  | cons x S ih => rw [letterCount_cons, ih, List.map_cons, List.sum_cons]

theorem exists_mem_of_letterCount_pos {w : W} {S : List (W × ℕ)}
    (h : 0 < letterCount Gr w (syllableWord Gr S)) : ∃ y ∈ S, y.1 = w := by
  induction S with
  | nil => exact absurd h (lt_irrefl 0)
  | cons x S ih =>
    rw [letterCount_cons] at h
    by_cases hx : x.1 = w
    · exact ⟨x, List.mem_cons_self, hx⟩
    · simp only [hx, ↓reduceIte, zero_add] at h
      obtain ⟨y, hy, hyw⟩ := ih h
      exact ⟨y, List.mem_cons_of_mem _ hy, hyw⟩

variable [Fintype W]

def totalLength (m : ProjectionMonoid Gr) : ℕ :=
  ∑ w : W, letterCount Gr w m

theorem totalLength_syllableWord (S : List (W × ℕ)) :
    totalLength Gr (syllableWord Gr S) = (S.map Prod.snd).sum := by
  induction S with
  | nil => simp [totalLength, letterCount_nil]
  | cons x S ih =>
    rw [List.map_cons, List.sum_cons, ← ih]
    simp only [totalLength, letterCount_cons, Finset.sum_add_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]

def IsSeparating (w v : W) : Prop :=
  v ≠ w ∧ ¬ Gr.Adj w v

def pairIndex (w v : W) (h : IsSeparating Gr w v) : ProjectionIndex Gr :=
  ⟨(w, v), Or.inr h.2⟩

def countBefore (w v : W) : List W → ℕ → ℕ
  | [], _ => 0
  | a :: X, g =>
    if a = w then
      match g with
      | 0 => 0
      | g + 1 => countBefore w v X g
    else if a = v then countBefore w v X g + 1 else countBefore w v X g

omit [Fintype W] in
theorem countBefore_replicate_self (w v : W) (n : ℕ) (X : List W) (g : ℕ) :
    countBefore w v (List.replicate n w ++ X) g =
      if g < n then 0 else countBefore w v X (g - n) := by
  induction n generalizing g with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append]
    rcases g with _ | g
    · simp [countBefore]
    · simp only [countBefore, ↓reduceIte, ih]
      by_cases h : g < n
      · simp [h, show g + 1 < n + 1 by omega]
      · simp only [h, ↓reduceIte, show ¬ g + 1 < n + 1 by omega,
          show g + 1 - (n + 1) = g - n by omega]

omit [Fintype W] in
theorem countBefore_replicate_of_ne (w v : W) (hv : v ≠ w) (n : ℕ) (X : List W) (g : ℕ) :
    countBefore w v (List.replicate n v ++ X) g = countBefore w v X g + n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append]
    simp only [countBefore, hv, ↓reduceIte, ih]
    omega

open Classical in
def profile (w : W) (m : ProjectionMonoid Gr) (g : ℕ) : ℕ :=
  ∑ v : {v // IsSeparating Gr w v}, countBefore w v.1 (m (pairIndex Gr w v.1 v.2)).toList g

theorem profile_cons_self (w : W) (n : ℕ) (S : List (W × ℕ)) (g : ℕ) :
    profile Gr w (syllableWord Gr ((w, n) :: S)) g =
      if g < n then 0 else profile Gr w (syllableWord Gr S) (g - n) := by
  unfold profile
  have key : ∀ v : {v // IsSeparating Gr w v},
      countBefore w v.1 (syllableWord Gr ((w, n) :: S) (pairIndex Gr w v.1 v.2)).toList g =
        if g < n then 0 else
          countBefore w v.1 (syllableWord Gr S (pairIndex Gr w v.1 v.2)).toList (g - n) := by
    intro v
    rw [toList_syllableWord_cons]
    simp only [pairIndex, true_or, ↓reduceIte]
    exact countBefore_replicate_self w v.1 n _ g
  simp only [key]
  split_ifs <;> simp

theorem profile_cons_of_isSeparating (w : W) {u : W} (hu : IsSeparating Gr w u) (n : ℕ)
    (S : List (W × ℕ)) (g : ℕ) :
    profile Gr w (syllableWord Gr ((u, n) :: S)) g = profile Gr w (syllableWord Gr S) g + n := by
  classical
  unfold profile
  have key : ∀ v : {v // IsSeparating Gr w v},
      countBefore w v.1 (syllableWord Gr ((u, n) :: S) (pairIndex Gr w v.1 v.2)).toList g =
        countBefore w v.1 (syllableWord Gr S (pairIndex Gr w v.1 v.2)).toList g +
          if v = ⟨u, hu⟩ then n else 0 := by
    intro v
    rw [toList_syllableWord_cons]
    by_cases hv : v = ⟨u, hu⟩
    · subst hv
      simp only [pairIndex, or_true, ↓reduceIte]
      exact countBefore_replicate_of_ne w u hu.1 n _ g
    · have h1 : ¬ (w = u ∨ v.1 = u) := by
        rintro (h | h)
        · exact hu.1 h.symm
        · exact hv (Subtype.ext h)
      simp only [pairIndex, h1, ↓reduceIte, List.nil_append, hv, add_zero]
  simp only [key, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

theorem profile_cons_of_not (w : W) {u : W} (hw : u ≠ w) (hu : ¬ IsSeparating Gr w u) (n : ℕ)
    (S : List (W × ℕ)) (g : ℕ) :
    profile Gr w (syllableWord Gr ((u, n) :: S)) g = profile Gr w (syllableWord Gr S) g := by
  unfold profile
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [toList_syllableWord_cons]
  have h1 : ¬ (w = u ∨ v.1 = u) := by
    rintro (h | h)
    · exact hw h.symm
    · exact hu (h ▸ v.2)
  simp only [pairIndex, h1, ↓reduceIte, List.nil_append]

open Classical in
def profileSet (w : W) (m : ProjectionMonoid Gr) : Finset ℕ :=
  (Finset.range (letterCount Gr w m)).image (profile Gr w m)

theorem profileSet_cons_self (w : W) {n : ℕ} (hn : 0 < n) (S : List (W × ℕ)) :
    profileSet Gr w (syllableWord Gr ((w, n) :: S)) =
      insert 0 (profileSet Gr w (syllableWord Gr S)) := by
  classical
  ext y
  simp only [profileSet, Finset.mem_image, Finset.mem_range, Finset.mem_insert, letterCount_cons,
    ↓reduceIte, profile_cons_self]
  constructor
  · rintro ⟨g, hg, rfl⟩
    by_cases h : g < n
    · left
      simp [h]
    · right
      exact ⟨g - n, by omega, by simp [h]⟩
  · rintro (rfl | ⟨g, hg, rfl⟩)
    · exact ⟨0, by omega, by simp [hn]⟩
    · exact ⟨g + n, by omega, by simp⟩

theorem profileSet_cons_self_zero (w : W) (S : List (W × ℕ)) :
    profileSet Gr w (syllableWord Gr ((w, 0) :: S)) = profileSet Gr w (syllableWord Gr S) := by
  classical
  have e : profile Gr w (syllableWord Gr ((w, 0) :: S)) = profile Gr w (syllableWord Gr S) :=
    funext fun g => by simp [profile_cons_self]
  simp only [profileSet, letterCount_cons, ↓reduceIte, zero_add, e]

theorem profileSet_cons_of_isSeparating (w : W) {u : W} (hu : IsSeparating Gr w u) (n : ℕ)
    (S : List (W × ℕ)) :
    profileSet Gr w (syllableWord Gr ((u, n) :: S)) =
      (profileSet Gr w (syllableWord Gr S)).image (· + n) := by
  classical
  have hw : ¬ u = w := hu.1
  simp only [profileSet, letterCount_cons, hw, ↓reduceIte, zero_add, Finset.image_image]
  refine Finset.image_congr ?_
  intro g _
  simp only [Function.comp_apply, profile_cons_of_isSeparating Gr w hu]

theorem profileSet_cons_of_not (w : W) {u : W} (hw : u ≠ w) (hu : ¬ IsSeparating Gr w u) (n : ℕ)
    (S : List (W × ℕ)) :
    profileSet Gr w (syllableWord Gr ((u, n) :: S)) = profileSet Gr w (syllableWord Gr S) := by
  classical
  simp only [profileSet, letterCount_cons, hw, ↓reduceIte, zero_add]
  refine Finset.image_congr ?_
  intro g _
  exact profile_cons_of_not Gr w hw hu n S g

theorem card_profileSet_le (w : W) (S : List (W × ℕ)) :
    (profileSet Gr w (syllableWord Gr S)).card ≤ S.countP (fun x => x.1 = w ∧ 0 < x.2) := by
  classical
  induction S with
  | nil => simp [profileSet, letterCount_nil]
  | cons x S ih =>
    obtain ⟨u, n⟩ := x
    by_cases huw : u = w
    · subst huw
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [profileSet_cons_self_zero]
        simpa [List.countP_cons] using ih
      · rw [profileSet_cons_self Gr u hn]
        refine (Finset.card_insert_le _ _).trans ?_
        simp only [List.countP_cons, hn, and_self, decide_true, ↓reduceIte]
        omega
    · by_cases hs : IsSeparating Gr w u
      · rw [profileSet_cons_of_isSeparating Gr w hs]
        refine (Finset.card_image_le).trans ?_
        simpa [List.countP_cons, huw] using ih
      · rw [profileSet_cons_of_not Gr w huw hs]
        simpa [List.countP_cons, huw] using ih

def IsSeparated {α : Type*} (S : List (W × α)) : Prop :=
  ∀ A x B y C, S = A ++ x :: (B ++ y :: C) → x.1 = y.1 → ∃ z ∈ B, IsSeparating Gr x.1 z.1

omit [DecidableEq W] [Fintype W] in
theorem IsSeparated.tail {α : Type*} {x : W × α} {S : List (W × α)}
    (h : IsSeparated Gr (x :: S)) :
    IsSeparated Gr S := fun A a B b C hS hab => h (x :: A) a B b C (by rw [hS]; rfl) hab

omit [Fintype W] in
theorem exists_split_first {α : Type*} (p : α → Prop) [DecidablePred p] {S : List α}
    (h : ∃ y ∈ S, p y) : ∃ B y C, S = B ++ y :: C ∧ p y ∧ ∀ z ∈ B, ¬ p z := by
  induction S with
  | nil => simp at h
  | cons a S ih =>
    by_cases ha : p a
    · exact ⟨[], a, S, rfl, ha, by simp⟩
    · obtain ⟨y, hy, hpy⟩ := h
      rcases List.mem_cons.1 hy with rfl | hy
      · exact absurd hpy ha
      · obtain ⟨B, b, C, rfl, hb, hB⟩ := ih ⟨y, hy, hpy⟩
        refine ⟨a :: B, b, C, rfl, hb, ?_⟩
        intro z hz
        rcases List.mem_cons.1 hz with rfl | hz
        · exact ha
        · exact hB z hz

open Classical in
theorem profile_append_of_forall_ne (w : W) (B S : List (W × ℕ)) (hB : ∀ z ∈ B, z.1 ≠ w)
    (g : ℕ) :
    profile Gr w (syllableWord Gr (B ++ S)) g =
      profile Gr w (syllableWord Gr S) g +
        (B.map fun z => if IsSeparating Gr w z.1 then z.2 else 0).sum := by
  classical
  induction B with
  | nil => simp
  | cons z B ih =>
    obtain ⟨u, n⟩ := z
    have hu : u ≠ w := hB (u, n) List.mem_cons_self
    have ih' := ih fun z hz => hB z (List.mem_cons_of_mem _ hz)
    rw [List.cons_append, List.map_cons, List.sum_cons]
    by_cases hs : IsSeparating Gr w u
    · rw [profile_cons_of_isSeparating Gr w hs, ih']
      simp only [hs, ↓reduceIte]
      omega
    · rw [profile_cons_of_not Gr w hu hs, ih']
      simp only [hs, ↓reduceIte]
      omega

theorem zero_not_mem_profileSet {w : W} {n : ℕ} {S : List (W × ℕ)}
    (hpos : ∀ x ∈ S, 0 < x.2) (hsep : IsSeparated Gr ((w, n) :: S)) :
    0 ∉ profileSet Gr w (syllableWord Gr S) := by
  classical
  intro h0
  simp only [profileSet, Finset.mem_image, Finset.mem_range] at h0
  obtain ⟨g, hg, hg0⟩ := h0
  obtain ⟨B, y, C, rfl, hy, hB⟩ := exists_split_first (fun z : W × ℕ => z.1 = w)
    (exists_mem_of_letterCount_pos Gr (w := w) (S := S) (by omega))
  obtain ⟨z, hzB, hz⟩ := hsep [] (w, n) B y C rfl hy.symm
  have hz' : IsSeparating Gr w z.1 := hz
  rw [profile_append_of_forall_ne Gr w B _ hB] at hg0
  have hle : z.2 ≤ (B.map fun z => if IsSeparating Gr w z.1 then z.2 else 0).sum := by
    have := List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem (f :=
      fun z : W × ℕ => if IsSeparating Gr w z.1 then z.2 else 0) hzB)
    simpa [hz'] using this
  have hzpos : 0 < z.2 := hpos z (List.mem_append_left _ hzB)
  omega

theorem card_profileSet_eq (w : W) (S : List (W × ℕ)) (hpos : ∀ x ∈ S, 0 < x.2)
    (hsep : IsSeparated Gr S) :
    (profileSet Gr w (syllableWord Gr S)).card = S.countP (fun x => x.1 = w) := by
  classical
  induction S with
  | nil => simp [profileSet, letterCount_nil]
  | cons x S ih =>
    obtain ⟨u, n⟩ := x
    have ih' := ih (fun z hz => hpos z (List.mem_cons_of_mem _ hz)) hsep.tail
    by_cases huw : u = w
    · subst huw
      have hn : 0 < n := hpos (u, n) List.mem_cons_self
      rw [profileSet_cons_self Gr u hn,
        Finset.card_insert_of_notMem (zero_not_mem_profileSet Gr
          (fun z hz => hpos z (List.mem_cons_of_mem _ hz)) hsep), ih']
      simp
    · by_cases hs : IsSeparating Gr w u
      · rw [profileSet_cons_of_isSeparating Gr w hs,
          Finset.card_image_of_injective _ (add_left_injective n), ih']
        simp [huw]
      · rw [profileSet_cons_of_not Gr w huw hs, ih']
        simp [huw]

omit [Fintype W] in
theorem countP_lt_of_forall₂ {w : W} {S S' : List (W × ℕ)}
    (h : List.Forall₂ (fun x y => x.1 = y.1) S S') :
    S'.countP (fun y => y.1 = w ∧ 0 < y.2) ≤ S.countP (fun x => x.1 = w) ∧
      ((∃ y ∈ S', y.1 = w ∧ y.2 = 0) →
        S'.countP (fun y => y.1 = w ∧ 0 < y.2) < S.countP (fun x => x.1 = w)) := by
  induction h with
  | nil => simp
  | cons hxy hrest ih =>
    rename_i x y S S'
    obtain ⟨ih1, ih2⟩ := ih
    simp only [List.countP_cons]
    have key : (if decide (y.1 = w ∧ 0 < y.2) = true then 1 else 0) ≤
        (if decide (x.1 = w) = true then 1 else 0) := by
      by_cases hy : y.1 = w ∧ 0 < y.2
      · have hx : x.1 = w := hxy.trans hy.1
        simp [hy, hx]
      · simp [hy]
    refine ⟨by omega, ?_⟩
    rintro ⟨z, hz, hzw, hz0⟩
    rcases List.mem_cons.1 hz with hzy | hz
    · have hx : x.1 = w := hxy.trans (hzy ▸ hzw)
      have hy0 : y.2 = 0 := hzy ▸ hz0
      have e1 : (if decide (y.1 = w ∧ 0 < y.2) = true then 1 else 0) = 0 := by simp [hy0]
      have e2 : (if decide (x.1 = w) = true then 1 else 0) = 1 := by simp [hx]
      omega
    · have := ih2 ⟨z, hz, hzw, hz0⟩
      omega

omit [DecidableEq W] [Fintype W] in
theorem eq_of_forall₂_of_sum_eq {S S' : List (W × ℕ)}
    (h : List.Forall₂ (fun x y => x.1 = y.1 ∧ x.2 ≤ y.2) S S')
    (hs : (S'.map Prod.snd).sum = (S.map Prod.snd).sum) : S' = S := by
  induction h with
  | nil => rfl
  | cons hxy hrest ih =>
    rename_i x y S S'
    have hle : (S.map Prod.snd).sum ≤ (S'.map Prod.snd).sum := by
      clear ih hs
      induction hrest with
      | nil => rfl
      | cons h' _ ih' =>
        simp only [List.map_cons, List.sum_cons]
        exact Nat.add_le_add h'.2 ih'
    simp only [List.map_cons, List.sum_cons] at hs
    have h2 : y.2 = x.2 := by omega
    rw [ih (by omega)]
    exact congrArg (· :: S) (Prod.ext hxy.1.symm h2)

theorem eq_of_syllableWord_eq {S S' : List (W × ℕ)}
    (h : List.Forall₂ (fun x y => x.1 = y.1 ∧ x.2 ∣ y.2) S S') (hpos : ∀ x ∈ S, 0 < x.2)
    (hsep : IsSeparated Gr S) (he : syllableWord Gr S' = syllableWord Gr S) : S' = S := by
  classical
  have hpos' : ∀ y ∈ S', 0 < y.2 := by
    intro y hy
    by_contra hy0
    have hlt := (countP_lt_of_forall₂ (w := y.1) (h.imp fun _ _ hxy => hxy.1)).2
      ⟨y, hy, rfl, by omega⟩
    have h1 := card_profileSet_le Gr y.1 S'
    have h2 := card_profileSet_eq Gr y.1 S hpos hsep
    rw [he] at h1
    omega
  have h' : List.Forall₂ (fun x y => x.1 = y.1 ∧ x.2 ≤ y.2) S S' := by
    have hS' : List.Forall₂ (fun x y => (x.1 = y.1 ∧ x.2 ∣ y.2) ∧ 0 < y.2) S S' := by
      clear he hsep hpos
      induction h with
      | nil => exact List.Forall₂.nil
      | cons hxy _ ih =>
        exact List.Forall₂.cons ⟨hxy, hpos' _ List.mem_cons_self⟩
          (ih fun z hz => hpos' z (List.mem_cons_of_mem _ hz))
    exact hS'.imp fun x y hxy => ⟨hxy.1.1, Nat.le_of_dvd hxy.2 hxy.1.2⟩
  refine eq_of_forall₂_of_sum_eq h' ?_
  rw [← totalLength_syllableWord Gr, ← totalLength_syllableWord Gr, he]

end

end B0096
