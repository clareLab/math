module

public import B0015.Program.Count

@[expose] public section

namespace B0015.Poly

open B0015.Statements B0015 Polynomial

def maxE (a b : Ex) : Ex := .ifz (subE a b) b a

def foldMaxE (n e : Ex) : Ex := .fold n (.num 0) (maxE (.bv 1) (Ex.sh 1 1 e))

def foldCountE (n e : Ex) : Ex := .fold n (.num 0) (addE (.bv 1) (Ex.sh 1 1 e))

def clauseCountE : Ex := .get 0 (.num 0)

def clauseLenE : Ex := .get 0 (cposE 0 (.num 0) (.bv 0))

def litPosE : Ex := addE (cposE 0 (.num 0) (.bv 1)) (addE (.num 1) (mulE (.num 2) (.bv 0)))

def varE : Ex := .get 0 litPosE

def litSignE : Ex := .get 0 (addE litPosE (.num 1))

def varCountE : Ex := foldMaxE clauseCountE (foldMaxE clauseLenE (addE varE (.num 1)))

def litE (w : Ex) : Ex := eqE (letE varE (lift 1 (Ex.sh 1 2 w))) litSignE

def holdsE (w : Ex) : Ex :=
  foldCountE clauseCountE (eqE (foldCountE clauseLenE (litE w)) (.num 0))

theorem sem_maxE (a b : Ex) (L : ℕ → List ℕ) (β : List ℕ) :
    (maxE a b).sem L β = max (a.sem L β) (b.sem L β) := by
  show (if a.sem L β - b.sem L β = 0 then b.sem L β else a.sem L β) = _
  split_ifs with h
  · rw [max_eq_right (by omega)]
  · rw [max_eq_left (by omega)]

theorem sem_foldMaxE (n e : Ex) (L : ℕ → List ℕ) (β : List ℕ) :
    (foldMaxE n e).sem L β = dfold (fun i x => max x (e.sem L (i :: β))) (n.sem L β) 0 := by
  show dfold _ _ _ = _
  congr 1
  funext i x
  rw [sem_maxE, Ex.sem_sh]
  rfl

theorem sem_foldCountE (n e : Ex) (L : ℕ → List ℕ) (β : List ℕ) :
    (foldCountE n e).sem L β = dfold (fun i x => x + e.sem L (i :: β)) (n.sem L β) 0 := by
  show dfold _ _ _ = _
  congr 1
  funext i x
  rw [sem_addE, Ex.sem_sh]
  rfl

theorem dfold_max_le (g : ℕ → ℕ) (B : ℕ) : ∀ m a,
    dfold (fun i x => max x (g i)) m a ≤ B ↔ a ≤ B ∧ ∀ i < m, g i ≤ B
  | 0, a => by simp [dfold]
  | m + 1, a => by
    rw [dfold, dfold_max_le g B m, max_le_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h1, fun i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
      · exact h3 i h
      · subst h
        exact h2
    · rintro ⟨h1, h3⟩
      exact ⟨⟨h1, h3 m (by omega)⟩, fun i hi => h3 i (by omega)⟩

theorem foldMaxE_le_iff (n e : Ex) (L : ℕ → List ℕ) (β : List ℕ) {m : ℕ}
    (hn : n.sem L β = m) (B : ℕ) :
    (foldMaxE n e).sem L β ≤ B ↔ ∀ i < m, e.sem L (i :: β) ≤ B := by
  rw [sem_foldMaxE, hn, dfold_max_le]
  exact ⟨fun h => h.2, fun h => ⟨Nat.zero_le _, h⟩⟩

theorem sem_foldCountE_bits (n e : Ex) (L : ℕ → List ℕ) (β : List ℕ) {m : ℕ}
    (hn : n.sem L β = m) (p : ℕ → Bool) (he : ∀ i < m, e.sem L (i :: β) = bitNat (p i)) :
    (foldCountE n e).sem L β = (List.range m).countP p := by
  rw [sem_foldCountE, hn,
    dfold_congr (f := fun i x => x + e.sem L (i :: β)) (g := fun i x => x + bitNat (p i)) _ _
      (fun i hi x => by simp only [he i hi]),
    dfold_count, Nat.zero_add]

theorem forall_getD_iff {α : Type} (l : List α) (d : α) (P : α → Prop) :
    (∀ i < l.length, P (l.getD i d)) ↔ ∀ x ∈ l, P x := by
  constructor
  · intro h x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have := h i hi
    rwa [List.getD_eq_getElem _ _ hi] at this
  · intro h i hi
    rw [List.getD_eq_getElem _ _ hi]
    exact h _ (List.getElem_mem hi)

theorem map_range_getD {α : Type} (l : List α) (d : α) :
    (List.range l.length).map (fun i => l.getD i d) = l := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ h2]

theorem countP_range_getD {α : Type} (l : List α) (d : α) (p : α → Bool) :
    (List.range l.length).countP (fun i => p (l.getD i d)) = l.countP p := by
  conv_rhs => rw [← map_range_getD l d]
  rw [List.countP_map]
  rfl

theorem foldl_max_le_iff (l : List ℕ) (a B : ℕ) :
    l.foldl max a ≤ B ↔ a ≤ B ∧ ∀ x ∈ l, x ≤ B := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := le_foldl_max l a
    exact ⟨h1.trans h, fun x hx => (h2 x hx).trans h⟩
  · rintro ⟨h1, h2⟩
    exact foldl_max_le l a B h1 h2

theorem varCount_le_iff (G : CNF) (B : ℕ) :
    varCount G ≤ B ↔ ∀ c ∈ G, ∀ l ∈ c, l.1 + 1 ≤ B := by
  rw [varCount, foldl_max_le_iff]
  simp only [Nat.zero_le, true_and, List.mem_flatMap, List.mem_map]
  constructor
  · intro h c hc l hl
    exact h _ ⟨c, hc, l, hl, rfl⟩
  · rintro h x ⟨c, hc, l, hl, rfl⟩
    exact h c hc l hl

theorem eq_of_le_iff {a b : ℕ} (h : ∀ B, a ≤ B ↔ b ≤ B) : a = b :=
  le_antisymm ((h b).2 le_rfl) ((h a).1 le_rfl)

section Sem

variable {L : ℕ → List ℕ} {G : CNF} {post : List ℕ}

theorem lay_zero (hL : L 0 = serCNF G ++ post) : L 0 = [] ++ serCNF G ++ post := by
  rw [hL, List.nil_append]

theorem sem_clauseCountE (hL : L 0 = serCNF G ++ post) (β : List ℕ) :
    clauseCountE.sem L β = G.length := by
  show (L 0).getD 0 0 = _
  rw [lay_zero hL]
  exact lay_count [] post G

theorem sem_clauseLenE (hL : L 0 = serCNF G ++ post) {c : ℕ} (hc : c < G.length)
    (β : List ℕ) : clauseLenE.sem L (c :: β) = (G.getD c []).length := by
  have h := (cl_facts (b := .num 0) (lay_zero hL) (.bv 0) (c :: β) rfl hc).1
  rw [List.getD_eq_getElem _ _ hc]
  exact h

theorem sem_varE (hL : L 0 = serCNF G ++ post) {c j : ℕ} (hc : c < G.length)
    (hj : j < (G.getD c []).length) (β : List ℕ) :
    varE.sem L (j :: c :: β) = ((G.getD c []).getD j (0, true)).1 := by
  rw [List.getD_eq_getElem _ _ hc] at hj ⊢
  exact (cl_facts (b := .num 0) (lay_zero hL) (.bv 1) (j :: c :: β) rfl hc).2.1 j hj

theorem sem_litSignE (hL : L 0 = serCNF G ++ post) {c j : ℕ} (hc : c < G.length)
    (hj : j < (G.getD c []).length) (β : List ℕ) :
    litSignE.sem L (j :: c :: β) = bitNat ((G.getD c []).getD j (0, true)).2 := by
  rw [List.getD_eq_getElem _ _ hc] at hj ⊢
  refine Eq.trans ?_ ((cl_facts (b := .num 0) (lay_zero hL) (.bv 1) (j :: c :: β) rfl hc).2.2 j hj)
  show (L 0).getD ((cposE 0 (.num 0) (.bv 1)).sem L (j :: c :: β) + (1 + 2 * j) + 1) 0 = _
  congr 1
  omega

theorem varCountE_le_iff (hL : L 0 = serCNF G ++ post) (β : List ℕ) (B : ℕ) :
    varCountE.sem L β ≤ B ↔ ∀ c ∈ G, ∀ l ∈ c, l.1 + 1 ≤ B := by
  rw [varCountE, foldMaxE_le_iff _ _ L β (sem_clauseCountE hL β)]
  refine (forall₂_congr (fun c hc => ?_)).trans
    (forall_getD_iff G [] (fun cl => ∀ l ∈ cl, l.1 + 1 ≤ B))
  rw [foldMaxE_le_iff _ _ L (c :: β) (sem_clauseLenE hL hc β)]
  refine (forall₂_congr (fun j hj => ?_)).trans
    (forall_getD_iff (G.getD c []) (0, true) (fun l => l.1 + 1 ≤ B))
  rw [sem_addE, sem_varE hL hc hj]
  exact Iff.rfl

theorem sem_varCountE (hL : L 0 = serCNF G ++ post) (β : List ℕ) :
    varCountE.sem L β = varCount G :=
  eq_of_le_iff (fun B => (varCountE_le_iff hL β B).trans (varCount_le_iff G B).symm)

variable {w : Ex} {β : List ℕ} {z : ℕ → Bool}

theorem sem_litE (hL : L 0 = serCNF G ++ post) (hw : ∀ v, w.sem L (v :: β) = bitNat (z v))
    {c j : ℕ} (hc : c < G.length) (hj : j < (G.getD c []).length) :
    (litE w).sem L (j :: c :: β) = bitNat (litVal z ((G.getD c []).getD j (0, true))) := by
  rw [litE, sem_eqE, sem_letE, sem_lift1, Ex.sem_sh]
  show (if w.sem L (varE.sem L (j :: c :: β) :: β) = _ then 1 else 0) = _
  rw [hw, sem_varE hL hc hj, sem_litSignE hL hc hj, beq_bit]
  rfl

theorem sem_holdsE (hL : L 0 = serCNF G ++ post) (hw : ∀ v, w.sem L (v :: β) = bitNat (z v)) :
    (holdsE w).sem L β = G.countP (fun cl => decide (cl.countP (litVal z) = 0)) := by
  rw [holdsE, sem_foldCountE_bits _ _ L β (sem_clauseCountE hL β)
    (fun c => decide ((G.getD c []).countP (litVal z) = 0)) ?_]
  · exact countP_range_getD G [] (fun cl => decide (cl.countP (litVal z) = 0))
  · intro c hc
    rw [sem_eqE, sem_foldCountE_bits _ _ L (c :: β) (sem_clauseLenE hL hc β)
      (fun j => litVal z ((G.getD c []).getD j (0, true))) (fun j hj => sem_litE hL hw hc hj),
      countP_range_getD (G.getD c []) (0, true) (litVal z)]
    exact ite_bit _

theorem holdsE_eq_zero (hL : L 0 = serCNF G ++ post)
    (hw : ∀ v, w.sem L (v :: β) = bitNat (z v)) :
    (holdsE w).sem L β = 0 ↔ holds z G = true := by
  rw [sem_holdsE hL hw, List.countP_eq_zero]
  unfold holds
  rw [List.all_eq_true]
  refine forall₂_congr (fun cl _ => ?_)
  rw [decide_eq_true_iff, List.any_eq_true, ← List.countP_pos_iff]
  constructor <;> intro h <;> omega

end Sem

theorem poly_maxE {a b : Ex} (ha : a.PolyBounded) (hb : b.PolyBounded) : (maxE a b).PolyBounded :=
  poly_ifz (poly_subE ha hb) hb ha

theorem poly_foldMaxE {n e : Ex} (hn : n.PolyBounded) (he : e.PolyBounded) (B : Polynomial ℕ)
    (hb : ∀ V L β, ListBound L V → e.sem L β ≤ B.eval V) : (foldMaxE n e).PolyBounded := by
  refine poly_fold_le hn (poly_num 0) (poly_maxE (poly_bv 1) (poly_sh he 1 1)) B
    (fun _ _ _ _ _ => Nat.zero_le _) ?_
  intro V L β _ hL i _ a ha
  rw [sem_maxE, Ex.sem_sh]
  exact max_le ha (hb V L _ hL)

theorem foldMaxE_le (n e : Ex) (L : ℕ → List ℕ) (β : List ℕ) (B : ℕ)
    (hb : ∀ β', e.sem L β' ≤ B) : (foldMaxE n e).sem L β ≤ B := by
  rw [sem_foldMaxE, dfold_max_le]
  exact ⟨Nat.zero_le _, fun i _ => hb _⟩

theorem poly_foldCountE {n e : Ex} (hn : n.PolyBounded) (he : e.PolyBounded)
    (hb : ∀ L β, e.sem L β ≤ 1) : (foldCountE n e).PolyBounded := by
  refine poly_fold_add hn (poly_num 0) (poly_addE (poly_bv 1) (poly_sh he 1 1)) 1 ?_
  intro V L β _ _ i _ a
  rw [sem_addE, Ex.sem_sh, eval_one]
  exact Nat.add_le_add_left (hb _ _) a

theorem eqE_le_one (a b : Ex) (L : ℕ → List ℕ) (β : List ℕ) : (eqE a b).sem L β ≤ 1 := by
  rw [sem_eqE]
  split_ifs <;> omega

theorem poly_clauseCountE : clauseCountE.PolyBounded := poly_get 0 (poly_num 0)

theorem poly_clauseLenE : clauseLenE.PolyBounded :=
  poly_get 0 (poly_cposE 0 (poly_num 0) (poly_bv 0))

theorem poly_litPosE : litPosE.PolyBounded := by
  unfold litPosE
  have := poly_cposE 0 (poly_num 0) (poly_bv 1)
  poly_tac

theorem poly_varE : varE.PolyBounded := poly_get 0 poly_litPosE

theorem poly_litSignE : litSignE.PolyBounded := poly_get 0 (poly_addE poly_litPosE (poly_num 1))

theorem poly_varCountE : varCountE.PolyBounded := by
  have hv : ∀ V L β,
      ListBound L V → (addE varE (.num 1)).sem L β ≤ (X + 1 : Polynomial ℕ).eval V := by
    intro V L β hL
    have e : varE.sem L β = (L 0).getD (litPosE.sem L β) 0 := rfl
    rw [sem_addE, eval_add, eval_X, eval_one, e]
    exact Nat.add_le_add_right ((getD_le_enc _ _).trans (hL 0)) 1
  refine poly_foldMaxE poly_clauseCountE
    (poly_foldMaxE poly_clauseLenE (poly_addE poly_varE (poly_num 1)) _ hv) (X + 1) ?_
  intro V L β hL
  exact foldMaxE_le _ _ L β _ (fun β' => hv V L β' hL)

theorem poly_litE {w : Ex} (hw : w.PolyBounded) : (litE w).PolyBounded :=
  poly_eqE (poly_letE poly_varE (poly_lift (poly_sh hw 1 2) 1)) poly_litSignE

theorem poly_holdsE {w : Ex} (hw : w.PolyBounded) : (holdsE w).PolyBounded :=
  poly_foldCountE poly_clauseCountE
    (poly_eqE (poly_foldCountE poly_clauseLenE (poly_litE hw) (fun L β => eqE_le_one _ _ L β))
      (poly_num 0))
    (fun L β => eqE_le_one _ _ L β)

end B0015.Poly
