module

public import B0040.Reduction.Construction

@[expose] public section

namespace B0040

structure CiIdx (P : FinPres) (p : ℕ) where
  σ : Side
  l : P.Letter
  k : Fin 4
  i : Fin (p - 2)
  deriving DecidableEq, Fintype

inductive Coord (p : ℕ) (P : FinPres) (w : Word P.n) where
  | r (i : Fin 2)
  | c (j : Fin 2)
  | s
  | t
  | ci (x : CiIdx P p)
  | ri (i : Fin (p - 3))
  | pv (ι : Inst P w) (S : Co p)
  deriving DecidableEq, Fintype

variable {p : ℕ} {P : FinPres} {w : Word P.n}

def sIdx (k : Fin 4) : Fin 2 := if k.val % 2 = 0 then 0 else 1

def eIdx (k : Fin 4) : Fin 2 := if k.val % 2 = 0 then 1 else 0

theorem sIdx_ne_eIdx (k : Fin 4) : sIdx k ≠ eIdx k := by
  unfold sIdx eIdx
  split_ifs <;> decide

def chainStart : Side → Fin 4 → Coord p P w
  | .L, k => .r (sIdx k)
  | .R, k => .c (eIdx k)

def chainEnd : Side → Fin 4 → Coord p P w
  | .L, k => .r (eIdx k)
  | .R, k => .c (sIdx k)

def kap (σ : Side) (l : P.Letter) (k : Fin 4) (i : ℕ) : Coord p P w :=
  if h0 : i = 0 then chainStart σ k
  else if h : i ≤ p - 2 then .ci ⟨σ, l, k, ⟨i - 1, by omega⟩⟩ else chainEnd σ k

def tau (i : ℕ) : Coord p P w :=
  if h0 : i = 0 then .c 0 else if h : i ≤ p - 3 then .ri ⟨i - 1, by omega⟩ else .t

def kpath (ι : Inst P w) (j : ℕ) : Coord p P w :=
  match ι with
  | .chain (.left l k) => if j < p then kap .L l k j else .c 0
  | .chain (.right d k) => if j = 0 then .r 0 else kap .R (d.1.1.getLast d.2) k (j - 1)
  | .endpt _ => if j = 0 then .s else if j = 1 then .r 0 else tau (j - 2)

def lv (ι : Inst P w) (x : Coord p P w) : ℕ :=
  match ι, x with
  | .chain (.left _ k), .r i => if i = sIdx k then 0 else p - 1
  | .chain (.left _ _), .ci y => y.i.val + 1
  | .chain (.left _ _), .c _ => p
  | .chain (.right _ _), .r _ => 0
  | .chain (.right _ k), .c i => if i = eIdx k then 1 else p
  | .chain (.right _ _), .ci y => y.i.val + 2
  | .endpt _, .s => 0
  | .endpt _, .r _ => 1
  | .endpt _, .c _ => 2
  | .endpt _, .ri y => y.val + 3
  | .endpt _, .t => p
  | _, _ => p + 1

theorem lv_kpath (h3 : 3 ≤ p) (ι : Inst P w) {j : ℕ} (hj : j ≤ p) :
    lv (p := p) ι (kpath (p := p) ι j) = j := by
  have hse := sIdx_ne_eIdx
  cases ι with
  | chain c =>
    cases c with
    | left l k =>
      simp only [kpath]
      by_cases hjp : j < p
      · rw [ite_eq_left hjp]
        unfold kap
        by_cases h0 : j = 0
        · subst h0
          simp [chainStart, lv]
        · by_cases hm : j ≤ p - 2
          · simp [h0, hm, lv]
            omega
          · simp [h0, hm, chainEnd, lv, (hse k).symm]
            omega
      · rw [ite_eq_right hjp]
        simp [lv]
        omega
    | right d k =>
      simp only [kpath]
      by_cases h0 : j = 0
      · subst h0
        simp [lv]
      · rw [ite_eq_right h0]
        unfold kap
        by_cases h1 : j - 1 = 0
        · simp [h1, chainStart, lv]
          omega
        · by_cases hm : j - 1 ≤ p - 2
          · simp [h1, hm, lv]
            omega
          · simp [h1, hm, chainEnd, lv, hse k]
            omega
  | endpt β =>
    simp only [kpath]
    by_cases h0 : j = 0
    · subst h0
      simp [lv]
    · by_cases h1 : j = 1
      · subst h1
        simp [lv]
      · rw [ite_eq_right h0, ite_eq_right h1]
        unfold tau
        by_cases h2 : j - 2 = 0
        · simp [h2, lv]
          omega
        · by_cases hm : j - 2 ≤ p - 3
          · simp [h2, hm, lv]
            omega
          · simp [h2, hm, lv]
            omega

theorem kpath_inj (h3 : 3 ≤ p) (ι : Inst P w) {j j' : ℕ} (hj : j ≤ p) (hj' : j' ≤ p)
    (h : kpath (p := p) ι j = kpath (p := p) ι j') : j = j' := by
  rw [← lv_kpath h3 ι hj, ← lv_kpath h3 ι hj', h]

def PvFree : Coord p P w → Prop
  | .pv _ _ => False
  | _ => True

def StFree : Coord p P w → Prop
  | .pv _ _ => False
  | .s => False
  | .t => False
  | _ => True

theorem pvFree_of_stFree (x : Coord p P w) (h : StFree x) : PvFree x := by
  cases x <;> simp_all [StFree, PvFree]

theorem stFree_kap (σ : Side) (l : P.Letter) (k : Fin 4) (i : ℕ) :
    StFree (kap (p := p) (w := w) σ l k i) := by
  unfold kap
  cases σ <;> split_ifs <;> simp [StFree, chainStart, chainEnd]

theorem pvFree_tau (i : ℕ) : PvFree (tau (p := p) (w := w) i) := by
  unfold tau
  split_ifs <;> simp [PvFree]

theorem pvFree_kpath (ι : Inst P w) (j : ℕ) : PvFree (kpath (p := p) ι j) := by
  cases ι with
  | chain c =>
    cases c with
    | left l k =>
      simp only [kpath]
      split_ifs
      · exact pvFree_of_stFree _ (stFree_kap _ _ _ _)
      · simp [PvFree]
    | right d k =>
      simp only [kpath]
      split_ifs
      · simp [PvFree]
      · exact pvFree_of_stFree _ (stFree_kap _ _ _ _)
  | endpt β =>
    simp only [kpath]
    split_ifs
    · simp [PvFree]
    · simp [PvFree]
    · exact pvFree_tau _

theorem stFree_kpath_chain (c : CInst P w) (j : ℕ) : StFree (kpath (p := p) (.chain c) j) := by
  cases c with
  | left l k =>
    simp only [kpath]
    split_ifs
    · exact stFree_kap _ _ _ _
    · simp [StFree]
  | right d k =>
    simp only [kpath]
    split_ifs
    · simp [StFree]
    · exact stFree_kap _ _ _ _

theorem kpath_ne_pv (ι : Inst P w) (j : ℕ) (ι' : Inst P w) (S : Co p) :
    kpath (p := p) ι j ≠ .pv ι' S := fun h => by
  have := pvFree_kpath (p := p) ι j
  rw [h] at this
  exact this

theorem kpath_chain_ne_s (c : CInst P w) (j : ℕ) : kpath (p := p) (.chain c) j ≠ .s := fun h => by
  have := stFree_kpath_chain (p := p) c j
  rw [h] at this
  exact this

theorem kpath_chain_ne_t (c : CInst P w) (j : ℕ) : kpath (p := p) (.chain c) j ≠ .t := fun h => by
  have := stFree_kpath_chain (p := p) c j
  rw [h] at this
  exact this

def cmap (ι : Inst P w) (S : Co p) : Coord p P w :=
  if S = o p S.card then kpath ι S.card else .pv ι S

theorem cmap_injective (h3 : 3 ≤ p) (ι : Inst P w) : Function.Injective (cmap (p := p) ι) := by
  intro S S' h
  unfold cmap at h
  by_cases hS : S = o p S.card <;> by_cases hS' : S' = o p S'.card
  · rw [ite_eq_left hS, ite_eq_left hS'] at h
    have hc := kpath_inj h3 ι (card_le_p S) (card_le_p S') h
    calc S = o p S.card := hS
      _ = o p S'.card := by rw [hc]
      _ = S' := hS'.symm
  · rw [ite_eq_left hS, ite_eq_right hS'] at h
    exact absurd h (kpath_ne_pv ι _ ι S')
  · rw [ite_eq_right hS, ite_eq_left hS'] at h
    exact absurd h.symm (kpath_ne_pv ι _ ι S)
  · rw [ite_eq_right hS, ite_eq_right hS'] at h
    exact (Coord.pv.inj h).2

theorem cmap_o (ι : Inst P w) {j : ℕ} (hj : j ≤ p) : cmap ι (o p j) = kpath ι j := by
  have hc := card_o (p := p) hj
  unfold cmap
  rw [hc, ite_eq_left rfl]

theorem cmap_eq_kpath (ι : Inst P w) (S : Co p) {x : Coord p P w} (h : cmap ι S = x)
    (hx : ∀ ι' S', x ≠ .pv ι' S') : S = o p S.card ∧ kpath ι S.card = x := by
  unfold cmap at h
  by_cases hS : S = o p S.card
  · rw [ite_eq_left hS] at h
    exact ⟨hS, h⟩
  · rw [ite_eq_right hS] at h
    exact absurd h.symm (hx ι S)

end B0040
