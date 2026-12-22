module

public import B0016.Poly.Closure
public import B0016.Poly.QueryFormula.Arith
public import B0016.Defs.Reduction

@[expose] public section

namespace B0016.Poly

open B0016.Statements B0016

def pairSer (P : Sampler × Sampler) : List ℕ := serSampler P.1 ++ serSampler P.2

section Seg

theorem getD_skip (pre rest : List ℕ) (i : ℕ) :
    (pre ++ rest).getD (i + pre.length) 0 = rest.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_left _ _),
    Nat.add_sub_cancel]

theorem segment (pre l rest : List ℕ) :
    (List.range l.length).flatMap (fun i => [(pre ++ (l ++ rest)).getD (i + pre.length) 0]) =
      l := by
  rw [flatMap_single_map]
  refine List.ext_getElem (by simp) (fun i h₁ h₂ => ?_)
  rw [List.getElem_map, List.getElem_range, getD_skip]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h₂, List.getElem?_eq_getElem h₂,
    Option.getD_some]

theorem segment0 (l : List ℕ) : (List.range l.length).flatMap (fun i => [l.getD i 0]) = l := by
  have h := segment [] l []
  simpa using h

end Seg

section Sel

def lenG : Gen := .app (.push (.len 0)) (.loop (.len 0) (.push (.get 0 (.bv 0))))

theorem gd_lenG : lenG.Gd := ggd_app (ggd_push (gd_len 0)) (ggd_loop (gd_len 0)
  (ggd_push (gd_get 0 (gd_bv 0))))

theorem sem_lenG (l : List ℕ) : lenG.sem (inL l) [] = l.length :: l := by
  simp only [lenG, Gen.sem, Ex.sem, inL, ↓reduceIte, List.getD_cons_zero, segment0,
    List.singleton_append]

theorem PolyMap.lenPre {X Y : Type} {sx : X → List ℕ} {sy : Y → List ℕ} {f : X → Y}
    (h : PolyMap sx sy f) : PolyMap sx (fun y => (sy y).length :: sy y) f :=
  h.comp (PolyMap.of_gd (f := id) lenG gd_lenG (fun y => sem_lenG (sy y)))

def selG : Gen :=
  .ifz (.get 0 (.num 0))
    (.loop (.get 0 (addE (.get 0 (.num 1)) (.num 2)))
      (.push (.get 0 (addE (.bv 0) (addE (.get 0 (.num 1)) (.num 3))))))
    (.loop (.get 0 (.num 1)) (.push (.get 0 (addE (.bv 0) (.num 2)))))

theorem gd_selG : selG.Gd :=
  ggd_ifz (gd_get 0 (gd_num 0))
    (ggd_loop (gd_get 0 (gd_addE (gd_get 0 (gd_num 1)) (gd_num 2)))
      (ggd_push (gd_get 0 (gd_addE (gd_bv 0) (gd_addE (gd_get 0 (gd_num 1)) (gd_num 3))))))
    (ggd_loop (gd_get 0 (gd_num 1)) (ggd_push (gd_get 0 (gd_addE (gd_bv 0) (gd_num 2)))))

theorem sem_selG (b : Bool) (A B : List ℕ) :
    selG.sem (inL ([bitNat b] ++ ((A.length :: A) ++ (B.length :: B)))) [] =
      if b then A else B := by
  cases b
  · have e : [bitNat false] ++ ((A.length :: A) ++ (B.length :: B)) =
        ([0, A.length] ++ A ++ [B.length]) ++ (B ++ []) := by simp [bitNat]
    have hl : ([0, A.length] ++ A ++ [B.length]).length = A.length + 3 := by
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    have h2 : (([0, A.length] ++ A ++ [B.length]) ++ (B ++ [])).getD (A.length + 2) 0 =
        B.length := by
      simp [List.getD_eq_getElem?_getD]
    have h1 : (([0, A.length] ++ A ++ [B.length]) ++ (B ++ [])).getD 1 0 = A.length := by
      simp [List.getD_eq_getElem?_getD]
    have h0 : (([0, A.length] ++ A ++ [B.length]) ++ (B ++ [])).getD 0 0 = 0 := by
      simp [List.getD_eq_getElem?_getD]
    rw [e]
    simp only [selG, Gen.sem, Ex.sem, sem_addE, inL, ↓reduceIte, List.getD_cons_zero, h0, h1, h2,
      Bool.false_eq_true]
    have h3 := segment ([0, A.length] ++ A ++ [B.length]) B []
    rw [hl] at h3
    exact h3
  · have e : [bitNat true] ++ ((A.length :: A) ++ (B.length :: B)) =
        [1, A.length] ++ (A ++ (B.length :: B)) := by simp [bitNat]
    have h1 : ([1, A.length] ++ (A ++ (B.length :: B))).getD 1 0 = A.length := by
      simp [List.getD_eq_getElem?_getD]
    have h0 : ([1, A.length] ++ (A ++ (B.length :: B))).getD 0 0 = 1 := by
      simp [List.getD_eq_getElem?_getD]
    rw [e]
    simp only [selG, Gen.sem, Ex.sem, sem_addE, inL, ↓reduceIte, List.getD_cons_zero, h0, h1,
      one_ne_zero]
    have h3 := segment [1, A.length] A (B.length :: B)
    simpa using h3

theorem PolyMap.ite {X Y : Type} {sx : X → List ℕ} {sy : Y → List ℕ} {p : X → Bool}
    {f g : X → Y} (hp : PolyMap sx (fun b : Bool => [bitNat b]) p) (hf : PolyMap sx sy f)
    (hg : PolyMap sx sy g) : PolyMap sx sy (fun x => if p x then f x else g x) := by
  have h₁ := hp.pair (hf.lenPre.pair hg.lenPre)
  have h₂ : PolyMap (fun t : Bool × Y × Y => [bitNat t.1] ++
      (((sy t.2.1).length :: sy t.2.1) ++ ((sy t.2.2).length :: sy t.2.2))) sy
      (fun t => if t.1 then t.2.1 else t.2.2) :=
    PolyMap.of_gd selG gd_selG (fun t => by
      rw [sem_selG]
      split_ifs <;> rfl)
  exact h₁.comp h₂

end Sel

section Empty

theorem dfold_iterate (h : ℕ → ℕ) : ∀ j a, dfold (fun _ a => h a) j a = h^[j] a
  | 0, _ => rfl
  | j + 1, a => by rw [dfold, dfold_iterate h j (h a), Function.iterate_succ_apply]

theorem dfold_add (g : ℕ → ℕ) : ∀ j a, dfold (fun i a => a + g i) j a =
    a + ∑ i ∈ Finset.range j, g i
  | 0, a => by simp [dfold]
  | j + 1, a => by
      rw [dfold, dfold_add g j, Finset.sum_range_succ]
      ring

def ptrE (n : Ex) : Ex :=
  .fold n (.num 1) (addE (addE (.bv 1) (.num 1)) (mulE (.num 2) (.get 0 (.bv 1))))

def blankE : Ex :=
  .fold (.get 0 (.num 0)) (.num 0) (addE (.bv 1) (eqE (.get 0 (ptrE (.bv 0))) (.num 0)))

def emptyG : Gen := .push (.ifz blankE (.num 0) (.num 1))

theorem gd_ptrE {n : Ex} (hn : n.Gd) : (ptrE n).Gd := by
  obtain ⟨pn, hpn⟩ := hn.bound
  refine gd_fold hn (gd_num 1) (gd_addE (gd_addE (gd_bv 1) (gd_num 1))
    (gd_mulE (gd_num 2) (gd_get 0 (gd_bv 1)))) ⟨1 + pn * (2 * Polynomial.X + 1),
      fun V L β hβ hL => ⟨fun i a => a + i * (2 * V + 1) ≤ 1 + n.sem L β * (2 * V + 1),
        by simp [Ex.sem], fun i a h => ?_, fun i hi a ha => ?_⟩⟩
  · have h1 := hpn V L β hβ hL
    have h2 : n.sem L β * (2 * V + 1) ≤ pn.eval V * (2 * V + 1) := Nat.mul_le_mul_right _ h1
    simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_ofNat]
    nlinarith
  · simp only [sem_addE, sem_mulE, Ex.sem, List.getD_cons_succ, List.getD_cons_zero]
    have hg : (L 0).getD a 0 ≤ V := le_trans (getD_le_enc _ _) (hL 0)
    nlinarith

theorem eqE_le (a b : Ex) (L : ℕ → List ℕ) (β : List ℕ) : (eqE a b).sem L β ≤ 1 := by
  simp only [eqE, Ex.sem]
  split_ifs <;> omega

theorem gd_blankE : blankE.Gd := by
  refine gd_fold (gd_get 0 (gd_num 0)) (gd_num 0) (gd_addE (gd_bv 1)
    (gd_eqE (gd_get 0 (gd_ptrE (gd_bv 0))) (gd_num 0))) ⟨Polynomial.X,
      fun V L β hβ hL => ⟨fun i a => a + i ≤ (L 0).getD 0 0, by simp [Ex.sem], fun i a h => ?_,
        fun i hi a ha => ?_⟩⟩
  · have hg : (L 0).getD 0 0 ≤ V := le_trans (getD_le_enc _ _) (hL 0)
    simp only [Polynomial.eval_X]
    omega
  · have h3 := eqE_le (.get 0 (ptrE (.bv 0))) (.num 0) L (i :: a :: β)
    simp only [sem_addE, Ex.sem, List.getD_cons_succ, List.getD_cons_zero]
    omega

theorem gd_emptyG : emptyG.Gd := ggd_push (gd_ifz gd_blankE (gd_num 0) (gd_num 1))

def stepP (l : List ℕ) (a : ℕ) : ℕ := a + 1 + 2 * l.getD a 0

theorem sem_ptrE (n : Ex) (L : ℕ → List ℕ) (β : List ℕ) :
    (ptrE n).sem L β = (stepP (L 0))^[n.sem L β] 1 := by
  simp only [ptrE, Ex.sem, sem_addE, sem_mulE, List.getD_cons_succ, List.getD_cons_zero]
  exact dfold_iterate (stepP (L 0)) _ _

theorem sem_emptyE (L : ℕ → List ℕ) (β : List ℕ) :
    blankE.sem L β = ∑ i ∈ Finset.range ((L 0).getD 0 0),
      (if (L 0).getD ((stepP (L 0))^[i] 1) 0 = 0 then 1 else 0) := by
  simp only [blankE, Ex.sem, sem_addE, sem_eqE, sem_ptrE, List.getD_cons_succ,
    List.getD_cons_zero]
  rw [dfold_add (fun i => if (L 0).getD ((stepP (L 0))^[i] 1) 0 = 0 then 1 else 0)]
  simp

theorem serClause_len_eq (c : Clause) : (serClause c).length = 1 + 2 * c.length := by
  rw [serClause, List.length_cons, pairs_length]
  omega

theorem flat_split (G : CNF) (j : ℕ) (hj : j < G.length) :
    G.flatMap serClause = (G.take j).flatMap serClause ++
      (serClause G[j] ++ (G.drop (j + 1)).flatMap serClause) := by
  conv_lhs => rw [← List.take_append_drop j G, List.drop_eq_getElem_cons hj]
  simp only [List.flatMap_append, List.flatMap_cons]

theorem getD_clauseStart (G : CNF) (j : ℕ) (hj : j < G.length) :
    (serCNF G).getD (1 + ((G.take j).flatMap serClause).length) 0 = G[j].length := by
  rw [serCNF, add_comm, List.getD_cons_succ, flat_split G j hj,
    ← zero_add ((G.take j).flatMap serClause).length, getD_skip]
  simp [serClause]

theorem ptr_serCNF (G : CNF) : ∀ j, j ≤ G.length →
    (stepP (serCNF G))^[j] 1 = 1 + ((G.take j).flatMap serClause).length
  | 0, _ => by simp
  | j + 1, hj => by
      have hj' : j < G.length := hj
      rw [Function.iterate_succ_apply', ptr_serCNF G j (by omega)]
      have e := getD_clauseStart G j hj'
      simp only [stepP] at e ⊢
      rw [e, List.take_add_one, List.getElem?_eq_getElem hj']
      simp only [List.flatMap_append, List.length_append, Option.toList_some, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, serClause_len_eq]
      omega

theorem getD_ptr (G : CNF) (j : ℕ) (hj : j < G.length) :
    (serCNF G).getD ((stepP (serCNF G))^[j] 1) 0 = G[j].length := by
  rw [ptr_serCNF G j (by omega), getD_clauseStart G j hj]

theorem inL0 (l : List ℕ) : inL l 0 = l := rfl

theorem sem_emptyG (G : CNF) : emptyG.sem (inL (serCNF G)) [] = [bitNat (decide ([] ∈ G))] := by
  have hzr : (∑ i ∈ Finset.range G.length,
      (if (serCNF G).getD ((stepP (serCNF G))^[i] 1) 0 = 0 then 1 else 0)) = 0 ↔ [] ∉ G := by
    rw [Finset.sum_eq_zero_iff, List.mem_iff_getElem]
    constructor
    · rintro h ⟨i, hi, hc⟩
      have := h i (Finset.mem_range.2 hi)
      rw [getD_ptr G i hi, hc] at this
      simp at this
    · intro h i hi
      rw [Finset.mem_range] at hi
      rw [getD_ptr G i hi]
      have hne : G[i] ≠ [] := fun hc => h ⟨i, hi, hc⟩
      simp [hne]
  show [if blankE.sem (inL (serCNF G)) [] = 0 then 0 else 1] = _
  rw [sem_emptyE, inL0]
  have h0 : (serCNF G).getD 0 0 = G.length := rfl
  rw [h0]
  split_ifs with hs
  · have hm := hzr.1 hs
    simp [hm, bitNat]
  · have hm : [] ∈ G := by
      by_contra hc
      exact hs (hzr.2 hc)
    simp [hm, bitNat]

theorem emptyTest : PolyMap serCNF (fun b : Bool => [bitNat b]) (fun G => decide ([] ∈ G)) :=
  PolyMap.of_gd emptyG gd_emptyG sem_emptyG

def nilG : Gen := .push (.ifz (.get 0 (.num 0)) (.num 1) (.num 0))

theorem nilTest : PolyMap serCNF (fun b : Bool => [bitNat b]) (fun G => decide (G = [])) :=
  PolyMap.of_gd nilG (ggd_push (gd_ifz (gd_get 0 (gd_num 0)) (gd_num 1) (gd_num 0)))
    (fun G => by
      show [if (serCNF G).getD 0 0 = 0 then 1 else 0] = _
      cases G <;> simp [serCNF, bitNat])

end Empty

section Top

def redBig (q : Polynomial ℕ) (s₀ N₀ : ℕ) (G : CNF) : Sampler × Sampler :=
  let p := paramsOf s₀ N₀ G
  let f := decodeFml G p.n₀ (2 ^ deg p.s) p.rounds
  let P := f.sd p.len (toSD p.len f.leaves.length) (p.edPair q)
  (closeS p.len P.1, closeS p.len P.2)

def fixG (G : CNF) : CNF := if G = [] ∨ [] ∈ G then [[(0, true)]] else G

theorem fixG_eq {G : CNF} (h₁ : G ≠ []) (h₂ : [] ∉ G) : fixG G = G := by
  simp [fixG, h₁, h₂]

def redLarge (q : Polynomial ℕ) (s₀ N₀ : ℕ) (G : CNF) : Sampler × Sampler :=
  if G = [] then farPair else if [] ∈ G then nearPair else redBig q s₀ N₀ G

theorem satB_nil : satB [] = true := rfl

theorem satB_of_mem {G : CNF} (h : [] ∈ G) : satB G = false := by
  rw [satB, Bool.eq_false_iff]
  intro hs
  rw [List.any_eq_true] at hs
  obtain ⟨a, -, ha⟩ := hs
  rw [holds, List.all_eq_true] at ha
  simpa using ha [] h

theorem red_eq {q : Polynomial ℕ} {s₀ N₀ L₀ : ℕ} {G : CNF} (h : L₀ ≤ (encCNF G).length) :
    red q s₀ N₀ L₀ G = redLarge q s₀ N₀ G := by
  have hl : ¬ (encCNF G).length < L₀ := by omega
  by_cases h1 : G = []
  · subst h1
    simp only [red, redLarge, hl, satB_nil, true_or, or_true, ↓reduceIte]
  · by_cases h2 : [] ∈ G
    · simp only [red, redLarge, hl, h1, h2, satB_of_mem h2, or_true, ↓reduceIte,
        Bool.false_eq_true]
    · simp only [red, redLarge, redBig, hl, h1, h2, or_self, ↓reduceIte]

theorem redLarge_polyMap {q : Polynomial ℕ} {s₀ N₀ : ℕ}
    (h : PolyMap serCNF pairSer (fun G => redBig q s₀ N₀ (fixG G))) :
    PolyMap serCNF pairSer (redLarge q s₀ N₀) :=
  (PolyMap.ite nilTest (PolyMap.const farPair)
    (PolyMap.ite emptyTest (PolyMap.const nearPair) h)).congr (fun G => by
      by_cases h₁ : G = []
      · simp [redLarge, h₁]
      · by_cases h₂ : [] ∈ G
        · simp [redLarge, h₁, h₂]
        · simp [redLarge, h₁, h₂, fixG_eq h₁ h₂])

theorem red_polyMap {q : Polynomial ℕ} {s₀ N₀ : ℕ} (L₀ : ℕ)
    (h : PolyMap serCNF pairSer (redLarge q s₀ N₀)) :
    PolyMap serCNF pairSer (red q s₀ N₀ L₀) := by
  obtain ⟨F, hF, e⟩ := h
  refine ⟨fun w => if L₀ ≤ w.length then F w else
      encNats (pairSer (red q s₀ N₀ L₀ (deCNF (decodeNats w)))),
    polyTimeFun_patch hF L₀ (fun x hx => by simp only [hx, ↓reduceIte]), fun G => ?_⟩
  by_cases hG : L₀ ≤ (encNats (serCNF G)).length
  · simp only [hG, ↓reduceIte]
    rw [e G, red_eq hG]
  · simp only [hG, ↓reduceIte]
    rw [decodeNats_encNats, deCNF_serCNF]

end Top

section Split

def balS {α : Type} (op : α → α → α) (d : α) : ℕ → List α → α
  | 0, _ => d
  | f + 1, l =>
    match l with
    | [] => d
    | [a] => a
    | _ => op (balS op d f (l.take (l.length / 2))) (balS op d f (l.drop (l.length / 2)))

theorem sd_bal (k : ℕ) (T : Sampler × Sampler → Sampler × Sampler) (L : ℕ → Sampler × Sampler)
    (op : Fml → Fml → Fml) (opS : Sampler × Sampler → Sampler × Sampler → Sampler × Sampler)
    (hop : ∀ a b, (op a b).sd k T L = opS (a.sd k T L) (b.sd k T L)) :
    ∀ f l, (Fml.bal op f l).sd k T L = balS opS (T (L 0)) f (l.map (Fml.sd k T L))
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | _ + 1, [_] => rfl
  | f + 1, a :: b :: rest => by
      have ih := sd_bal k T L op opS hop f
      simp only [Fml.bal, balS, hop, ih, List.map_take, List.map_drop, List.length_map,
        List.map_cons, List.length_cons]

def tabOf {α : Type} (G : CNF) (n q rounds : ℕ) (leaf : ℕ → Bool → α) : List (List (List α)) :=
  (List.range rounds).flatMap fun τ => (List.range q).flatMap fun u => (List.range q).map fun v =>
    G.map fun c => c.map fun l => leaf (leafIdx n q τ u v l.1) l.2

def nest (k : ℕ) (d : Sampler × Sampler) (t : List (List (List (Sampler × Sampler)))) :
    Sampler × Sampler :=
  balS (orS k) d t.length (t.map fun cls => balS (andS k) d cls.length
    (cls.map fun lits => balS (orS k) d lits.length lits))

theorem decode_tab (G : CNF) (n q rounds : ℕ) :
    decodeFml G n q rounds = Fml.ors ((tabOf G n q rounds Fml.lit).map fun cls =>
      Fml.ands (cls.map Fml.ors)) := by
  simp only [decodeFml, tabOf, List.map_flatMap, List.map_map, Function.comp_def]

theorem sd_decode (k : ℕ) (T : Sampler × Sampler → Sampler × Sampler)
    (L : ℕ → Sampler × Sampler) (G : CNF) (n q rounds : ℕ) :
    (decodeFml G n q rounds).sd k T L =
      nest k (T (L 0)) (tabOf G n q rounds (fun i b => (Fml.lit i b).sd k T L)) := by
  have hor := sd_bal k T L .or (orS k) (fun _ _ => rfl)
  have hand := sd_bal k T L .and (andS k) (fun _ _ => rfl)
  rw [decode_tab, Fml.ors, hor, nest]
  have e : tabOf G n q rounds (fun i b => (Fml.lit i b).sd k T L) =
      (tabOf G n q rounds Fml.lit).map (List.map (List.map (Fml.sd k T L))) := by
    simp only [tabOf, List.map_flatMap, List.map_map, Function.comp_def]
  rw [e, List.length_map, List.length_map, List.map_map, List.map_map]
  congr 2
  funext cls
  simp only [Function.comp_apply, Fml.ands, hand, List.length_map, List.map_map]
  congr 2
  funext lits
  simp only [Function.comp_apply, Fml.ors, hor, List.length_map]

def closeP (k : ℕ) (P : Sampler × Sampler) : Sampler × Sampler := (closeS k P.1, closeS k P.2)

def leafPair (p : Params) (q : Polynomial ℕ) (occ i : ℕ) (b : Bool) : Sampler × Sampler :=
  toSD p.len occ (if b then p.edPair q i else swapS (p.edPair q i))

def tabRed (q : Polynomial ℕ) (s₀ N₀ : ℕ) (G : CNF) :
    ℕ × (Sampler × Sampler) × List (List (List (Sampler × Sampler))) :=
  let p := paramsOf s₀ N₀ G
  let occ := (decodeFml G p.n₀ (2 ^ deg p.s) p.rounds).leaves.length
  (p.len, leafPair p q occ 0 true, tabOf G p.n₀ (2 ^ deg p.s) p.rounds (leafPair p q occ))

def tabRedG (q : Polynomial ℕ) (s₀ N₀ : ℕ) (G : CNF) :
    ℕ × (Sampler × Sampler) × List (List (List (Sampler × Sampler))) := tabRed q s₀ N₀ (fixG G)

theorem sd_decode_of (k : ℕ) (T : Sampler × Sampler → Sampler × Sampler)
    (L : ℕ → Sampler × Sampler) (G : CNF) (n q rounds : ℕ) (leaf : ℕ → Bool → Sampler × Sampler)
    (hleaf : ∀ i b, (Fml.lit i b).sd k T L = leaf i b) :
    (decodeFml G n q rounds).sd k T L = nest k (T (L 0)) (tabOf G n q rounds leaf) := by
  rw [sd_decode]
  congr 2
  funext i b
  exact hleaf i b

theorem redBig_eq (q : Polynomial ℕ) (s₀ N₀ : ℕ) (G : CNF) :
    redBig q s₀ N₀ G = closeP (tabRed q s₀ N₀ G).1
      (nest (tabRed q s₀ N₀ G).1 (tabRed q s₀ N₀ G).2.1 (tabRed q s₀ N₀ G).2.2) := by
  have h := sd_decode_of (paramsOf s₀ N₀ G).len
    (toSD (paramsOf s₀ N₀ G).len (decodeFml G (paramsOf s₀ N₀ G).n₀ (2 ^ deg (paramsOf s₀ N₀ G).s)
      (paramsOf s₀ N₀ G).rounds).leaves.length) ((paramsOf s₀ N₀ G).edPair q) G
    (paramsOf s₀ N₀ G).n₀ (2 ^ deg (paramsOf s₀ N₀ G).s) (paramsOf s₀ N₀ G).rounds
    (leafPair (paramsOf s₀ N₀ G) q (decodeFml G (paramsOf s₀ N₀ G).n₀ (2 ^ deg (paramsOf s₀ N₀ G).s)
      (paramsOf s₀ N₀ G).rounds).leaves.length) (fun i b => by cases b <;> rfl)
  simp only [redBig, tabRed, closeP]
  rw [h]
  rfl

def serKP (x : ℕ × (Sampler × Sampler)) : List ℕ := x.1 :: pairSer x.2

def serTab (x : ℕ × (Sampler × Sampler) × List (List (List (Sampler × Sampler)))) : List ℕ :=
  x.1 :: pairSer x.2.1 ++ x.2.2.length :: x.2.2.flatMap fun cls =>
    cls.length :: cls.flatMap fun lits => lits.length :: lits.flatMap pairSer

theorem redBig_polyMap {q : Polynomial ℕ} {s₀ N₀ : ℕ}
    (htab : PolyMap serCNF serTab (tabRedG q s₀ N₀))
    (hnest : PolyMap serTab serKP (fun x => (x.1, nest x.1 x.2.1 x.2.2)))
    (hclose : PolyMap serKP pairSer (fun x => closeP x.1 x.2)) :
    PolyMap serCNF pairSer (fun G => redBig q s₀ N₀ (fixG G)) :=
  ((htab.comp hnest).comp hclose).congr (fun G => by rw [redBig_eq]; rfl)

end Split

section Close

def estepF (l : List ℕ) (q : ℕ) : ℕ := q + 2 + 2 * l.getD q 0

def gstepF (l : List ℕ) (p : ℕ) : ℕ :=
  if l.getD p 0 = 0 then p + 1
  else if l.getD p 0 - 1 = 0 then p + 2
  else if l.getD p 0 - 2 = 0 then p + 3
  else dfold (fun _ q => q + 2 + 2 * l.getD q 0) (l.getD (p + 2) 0) (p + 3) + 1

theorem iter_ser {α : Type} (l : List ℕ) (st : ℕ → ℕ) (ser : α → List ℕ)
    (hloc : ∀ P x R, l = P ++ (ser x ++ R) → st P.length = P.length + (ser x).length)
    (pre rest : List ℕ) (xs : List α) (hl : l = pre ++ (xs.flatMap ser ++ rest)) :
    ∀ j, j ≤ xs.length → st^[j] pre.length = pre.length + ((xs.take j).flatMap ser).length
  | 0, _ => by simp
  | j + 1, hj => by
      have hj' : j < xs.length := hj
      rw [Function.iterate_succ_apply', iter_ser l st ser hloc pre rest xs hl j (by omega)]
      have e : l = (pre ++ (xs.take j).flatMap ser) ++
          (ser xs[j] ++ ((xs.drop (j + 1)).flatMap ser ++ rest)) := by
        rw [hl]
        conv_lhs => rw [← List.take_append_drop j xs, List.drop_eq_getElem_cons hj']
        simp only [List.flatMap_append, List.flatMap_cons, List.append_assoc]
      have h := hloc _ _ _ e
      rw [List.length_append] at h
      rw [h, List.take_add_one, List.getElem?_eq_getElem hj']
      simp only [List.flatMap_append, List.length_append, Option.toList_some, List.flatMap_cons,
        List.flatMap_nil, List.append_nil]
      omega

theorem getD_mid (l P R : List ℕ) (h : l = P ++ R) (i : ℕ) :
    l.getD (P.length + i) 0 = R.getD i 0 := by
  rw [h, add_comm, getD_skip]

theorem estep_loc (l P R : List ℕ) (e : Clause × ℕ) (h : l = P ++ ((serClause e.1 ++ [e.2]) ++ R)) :
    estepF l P.length = P.length + (serClause e.1 ++ [e.2]).length := by
  have hg := getD_mid l P _ h 0
  rw [Nat.add_zero] at hg
  rw [estepF, hg, List.length_append, serClause_len_eq]
  simp only [serClause, List.cons_append, List.getD_cons_zero, List.length_singleton]
  omega

theorem gstep_loc (l P R : List ℕ) (g : Instr) (h : l = P ++ (serInstr g ++ R)) :
    gstepF l P.length = P.length + (serInstr g).length := by
  have hg := getD_mid l P _ h
  cases g with
  | coin =>
      have h0 := hg 0
      simp only [Nat.add_zero, serInstr, List.cons_append, List.getD_cons_zero] at h0
      unfold gstepF
      rw [h0]
      simp [serInstr]
  | const b =>
      have h0 := hg 0
      simp only [Nat.add_zero, serInstr, List.cons_append, List.getD_cons_zero] at h0
      unfold gstepF
      rw [h0]
      simp [serInstr]
  | nand i j =>
      have h0 := hg 0
      simp only [Nat.add_zero, serInstr, List.cons_append, List.getD_cons_zero] at h0
      unfold gstepF
      rw [h0]
      simp [serInstr]
  | oracle N body r =>
      have h0 := hg 0
      have h2 := hg 2
      simp only [Nat.add_zero, serInstr, List.cons_append, List.getD_cons_zero,
        List.getD_cons_succ] at h0 h2
      have hb := iter_ser l (estepF l) (fun e : Clause × ℕ => serClause e.1 ++ [e.2])
        (fun P' x R' h' => estep_loc l P' R' x h') (P ++ [3, N, body.length]) (r :: R) body
        (by rw [h]; simp [serInstr]) body.length le_rfl
      rw [List.take_of_length_le le_rfl] at hb
      have hd : dfold (fun _ q => q + 2 + 2 * l.getD q 0) body.length (P.length + 3) =
          (estepF l)^[body.length] (P.length + 3) := dfold_iterate (estepF l) _ _
      simp only [List.length_append, List.length_cons, List.length_nil] at hb
      unfold gstepF
      rw [h0, h2, hd, hb]
      simp [serInstr]
      omega

theorem gptr_ser (l pre rest : List ℕ) (C : Sampler) (hl : l = pre ++ (serSampler C ++ rest))
    (j : ℕ) (hj : j ≤ C.instrs.length) :
    (gstepF l)^[j] (pre.length + 1) =
      pre.length + 1 + ((C.instrs.take j).flatMap serInstr).length := by
  have h := iter_ser l (gstepF l) serInstr (fun P g R h => gstep_loc l P R g h)
    (pre ++ [C.instrs.length]) ((C.out.length :: C.out) ++ rest) C.instrs
    (by rw [hl]; simp [serSampler]) j hj
  simpa using h

theorem dfold_le (l : List ℕ) (V : ℕ) (hV : ∀ i, l.getD i 0 ≤ V) :
    ∀ n z, dfold (fun _ q => q + 2 + 2 * l.getD q 0) n z ≤ z + n * (2 * V + 2)
  | 0, z => by simp [dfold]
  | n + 1, z => by
      rw [dfold]
      have h1 := dfold_le l V hV n (z + 2 + 2 * l.getD z 0)
      have h2 := hV z
      nlinarith

theorem gstep_le (l : List ℕ) (V : ℕ) (hV : ∀ i, l.getD i 0 ≤ V) (p : ℕ) :
    gstepF l p ≤ p + 4 + V * (2 * V + 2) := by
  unfold gstepF
  split_ifs
  · omega
  · omega
  · omega
  · have h1 := dfold_le l V hV (l.getD (p + 2) 0) (p + 3)
    have h2 := Nat.mul_le_mul_right (2 * V + 2) (hV (p + 2))
    omega

def estepE : Ex := addE (addE (.bv 1) (.num 2)) (mulE (.num 2) (.get 0 (.bv 1)))

def gbodyE : Ex :=
  .ifz (.get 0 (.bv 1)) (addE (.bv 1) (.num 1))
    (.ifz (subE (.get 0 (.bv 1)) (.num 1)) (addE (.bv 1) (.num 2))
      (.ifz (subE (.get 0 (.bv 1)) (.num 2)) (addE (.bv 1) (.num 3))
        (addE (.fold (.get 0 (addE (.bv 1) (.num 2))) (addE (.bv 1) (.num 3)) estepE)
          (.num 1))))

def gptrE (s c : Ex) : Ex := .fold c s gbodyE

theorem sem_gbodyE (L : ℕ → List ℕ) (i a : ℕ) (β : List ℕ) :
    gbodyE.sem L (i :: a :: β) = gstepF (L 0) a := by
  simp only [gbodyE, estepE, gstepF, Ex.sem, sem_addE, sem_subE, sem_mulE, List.getD_cons_succ,
    List.getD_cons_zero]

theorem sem_gptrE (s c : Ex) (L : ℕ → List ℕ) (β : List ℕ) :
    (gptrE s c).sem L β = (gstepF (L 0))^[c.sem L β] (s.sem L β) := by
  simp only [gptrE, Ex.sem, sem_gbodyE]
  exact dfold_iterate _ _ _

theorem getD_bound {L : ℕ → List ℕ} {V : ℕ} (hL : LB L V) (i : ℕ) : (L 0).getD i 0 ≤ V :=
  le_trans (getD_le_enc _ _) (hL 0)

theorem gd_gbodyE : gbodyE.Gd := by
  have he : estepE.Gd :=
    gd_addE (gd_addE (gd_bv 1) (gd_num 2)) (gd_mulE (gd_num 2) (gd_get 0 (gd_bv 1)))
  refine gd_ifz (gd_get 0 (gd_bv 1)) (gd_addE (gd_bv 1) (gd_num 1))
    (gd_ifz (gd_subE (gd_get 0 (gd_bv 1)) (gd_num 1)) (gd_addE (gd_bv 1) (gd_num 2))
      (gd_ifz (gd_subE (gd_get 0 (gd_bv 1)) (gd_num 2)) (gd_addE (gd_bv 1) (gd_num 3))
        (gd_addE (gd_fold (gd_get 0 (gd_addE (gd_bv 1) (gd_num 2)))
          (gd_addE (gd_bv 1) (gd_num 3)) he
          ⟨Polynomial.X + 3 + Polynomial.X * (2 * Polynomial.X + 2), fun V L β hβ hL => ?_⟩)
          (gd_num 1))))
  have hzr : β.getD 1 0 ≤ V := hβ.getD 1
  have hn := getD_bound hL (β.getD 1 0 + 2)
  refine ⟨fun i a => a + i * (2 * V + 2) ≤ β.getD 1 0 + 3 +
      (L 0).getD (β.getD 1 0 + 2) 0 * (2 * V + 2), ?_, fun i a h => ?_, fun i hi a ha => ?_⟩
  · simp [Ex.sem]
  · have h2 := Nat.mul_le_mul_right (2 * V + 2) hn
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_ofNat]
    nlinarith
  · have hg := getD_bound hL a
    simp only [estepE, sem_addE, sem_mulE, Ex.sem, List.getD_cons_succ, List.getD_cons_zero]
    nlinarith

theorem gd_gptrE {s c : Ex} (hs : s.Gd) (hc : c.Gd) : (gptrE s c).Gd := by
  obtain ⟨ps, hps⟩ := hs.bound
  obtain ⟨pc, hpc⟩ := hc.bound
  refine gd_fold hc hs gd_gbodyE ⟨ps + pc * (4 + Polynomial.X * (2 * Polynomial.X + 2)),
    fun V L β hβ hL => ?_⟩
  have h1 := hps V L β hβ hL
  have h2 := hpc V L β hβ hL
  refine ⟨fun i a => a + i * (4 + V * (2 * V + 2)) ≤
      s.sem L β + c.sem L β * (4 + V * (2 * V + 2)), le_refl _, fun i a h => ?_,
      fun i hi a ha => ?_⟩
  · dsimp only at h
    have h3 := Nat.mul_le_mul_right (4 + V * (2 * V + 2)) h2
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_ofNat]
    exact le_trans (le_trans (Nat.le_add_right _ _) h) (Nat.add_le_add h1 h3)
  · dsimp only at ha ⊢
    rw [sem_gbodyE]
    have := gstep_le (L 0) V (getD_bound hL) a
    nlinarith

def closeOne (kE o : Ex) : Gen :=
  .lett (.get 0 o)
    (.lett (gptrE (addE o (.num 1)) (minE kE (.bv 0)))
      (.lett (gptrE (addE o (.num 1)) (.bv 1))
        (.app (.push (addE kE (subE (.bv 2) kE)))
          (.app (.loop kE (.push (.num 0)))
            (.app (.loop (subE (.bv 0) (.bv 1)) (.push (.get 0 (addE (.bv 0) (.bv 2)))))
              (.app (.push (addE kE (.get 0 (.bv 0))))
                (.app (.loop kE (.push (.bv 0)))
                  (.loop (.get 0 (.bv 0))
                    (.push (.get 0 (addE (.bv 0) (addE (.bv 1) (.num 1)))))))))))))

theorem gd_closeOne {kE o : Ex} (hk : kE.Gd) (ho : o.Gd) : (closeOne kE o).Gd :=
  ggd_lett (gd_get 0 ho) (ggd_lett (gd_gptrE (gd_addE ho (gd_num 1)) (gd_minE hk (gd_bv 0)))
    (ggd_lett (gd_gptrE (gd_addE ho (gd_num 1)) (gd_bv 1))
      (ggd_app (ggd_push (gd_addE hk (gd_subE (gd_bv 2) hk)))
        (ggd_app (ggd_loop hk (ggd_push (gd_num 0)))
          (ggd_app (ggd_loop (gd_subE (gd_bv 0) (gd_bv 1))
              (ggd_push (gd_get 0 (gd_addE (gd_bv 0) (gd_bv 2)))))
            (ggd_app (ggd_push (gd_addE hk (gd_get 0 (gd_bv 0))))
              (ggd_app (ggd_loop hk (ggd_push (gd_bv 0)))
                (ggd_loop (gd_get 0 (gd_bv 0))
                  (ggd_push (gd_get 0 (gd_addE (gd_bv 0) (gd_addE (gd_bv 1)
                    (gd_num 1)))))))))))))

def closeOut (l : List ℕ) (k ov : ℕ) : List ℕ :=
  [k + (l.getD ov 0 - k)] ++ (((List.range k).flatMap fun _ => [0]) ++
    (((List.range ((gstepF l)^[l.getD ov 0] (ov + 1) -
        (gstepF l)^[min k (l.getD ov 0)] (ov + 1))).flatMap fun i =>
        [l.getD (i + (gstepF l)^[min k (l.getD ov 0)] (ov + 1)) 0]) ++
      ([k + l.getD ((gstepF l)^[l.getD ov 0] (ov + 1)) 0] ++
        (((List.range k).flatMap fun i => [i]) ++
          (List.range (l.getD ((gstepF l)^[l.getD ov 0] (ov + 1)) 0)).flatMap fun i =>
            [l.getD (i + ((gstepF l)^[l.getD ov 0] (ov + 1) + 1)) 0]))))

theorem sem_closeOne (kE o : Ex) (L : ℕ → List ℕ) (β : List ℕ) (k ov : ℕ)
    (hk : ∀ β, kE.sem L β = k) (ho : ∀ β, o.sem L β = ov) :
    (closeOne kE o).sem L β = closeOut (L 0) k ov := by
  simp only [closeOne, closeOut, Gen.sem, Ex.sem, sem_addE, sem_subE, sem_minE, sem_gptrE, hk, ho,
    List.getD_cons_zero, List.getD_cons_succ]

theorem seg_of (l pre mid rest : List ℕ) (hl : l = pre ++ (mid ++ rest)) (a : ℕ)
    (ha : a = pre.length) :
    (List.range mid.length).flatMap (fun i => [l.getD (i + a) 0]) = mid := by
  subst hl ha
  exact segment pre mid rest

theorem range_zeros (k : ℕ) : (List.range k).flatMap (fun _ => [0]) =
    (List.replicate k Instr.coin).flatMap serInstr := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [List.range_succ, List.flatMap_append, ih, List.replicate_succ', List.flatMap_append]
      rfl

theorem closeOut_eq (l pre rest : List ℕ) (C : Sampler) (k : ℕ)
    (hl : l = pre ++ (serSampler C ++ rest)) :
    closeOut l k pre.length = serSampler (closeS k C) := by
  have hn : l.getD pre.length 0 = C.instrs.length := by
    have := getD_mid l pre _ hl 0
    rw [Nat.add_zero] at this
    rw [this]
    simp [serSampler]
  have hS := gptr_ser l pre rest C hl (min k C.instrs.length) (min_le_right _ _)
  have hE := gptr_ser l pre rest C hl C.instrs.length le_rfl
  rw [List.take_of_length_le le_rfl] at hE
  have hsplit : C.instrs.flatMap serInstr =
      (C.instrs.take (min k C.instrs.length)).flatMap serInstr ++
        (C.instrs.drop (min k C.instrs.length)).flatMap serInstr := by
    rw [← List.flatMap_append, List.take_append_drop]
  have hdrop : C.instrs.drop (min k C.instrs.length) = C.instrs.drop k := by
    rcases le_total k C.instrs.length with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, List.drop_of_length_le le_rfl, List.drop_of_length_le h]
  have hl1 : l = (pre ++ C.instrs.length :: (C.instrs.take (min k C.instrs.length)).flatMap
      serInstr)
      ++ ((C.instrs.drop k).flatMap serInstr ++ ((C.out.length :: C.out) ++ rest)) := by
    rw [hl, ← hdrop]
    simp [serSampler, hsplit]
  have hl2 : l = (pre ++ C.instrs.length :: C.instrs.flatMap serInstr ++ [C.out.length]) ++
      (C.out ++ rest) := by
    rw [hl]
    simp [serSampler]
  have hm : l.getD (pre.length + 1 + (C.instrs.flatMap serInstr).length) 0 = C.out.length := by
    have := getD_mid l (pre ++ C.instrs.length :: C.instrs.flatMap serInstr)
      ((C.out.length :: C.out) ++ rest) (by rw [hl]; simp [serSampler]) 0
    simp only [List.length_append, List.length_cons, Nat.add_zero, List.cons_append,
      List.getD_cons_zero] at this
    rw [← this]
    congr 1
    omega
  have hcnt : pre.length + 1 + (C.instrs.flatMap serInstr).length -
      (pre.length + 1 + ((C.instrs.take (min k C.instrs.length)).flatMap serInstr).length) =
      ((C.instrs.drop k).flatMap serInstr).length := by
    rw [hsplit, hdrop, List.length_append]
    omega
  have g1 := seg_of l _ _ _ hl1
    (pre.length + 1 + ((C.instrs.take (min k C.instrs.length)).flatMap serInstr).length)
    (by simp; omega)
  have g2 := seg_of l _ _ _ hl2 (pre.length + 1 + (C.instrs.flatMap serInstr).length + 1)
    (by simp; omega)
  unfold closeOut
  rw [hn, hS, hE, hm, hcnt, g1, g2, flatMap_single, range_zeros]
  simp [serSampler, closeS]

def endE (o : Ex) : Ex :=
  addE (addE (gptrE (addE o (.num 1)) (.get 0 o)) (.num 1))
    (.get 0 (gptrE (addE o (.num 1)) (.get 0 o)))

theorem gd_endE {o : Ex} (ho : o.Gd) : (endE o).Gd :=
  gd_addE (gd_addE (gd_gptrE (gd_addE ho (gd_num 1)) (gd_get 0 ho)) (gd_num 1))
    (gd_get 0 (gd_gptrE (gd_addE ho (gd_num 1)) (gd_get 0 ho)))

theorem sem_endE (l pre rest : List ℕ) (C : Sampler) (hl : l = pre ++ (serSampler C ++ rest))
    (o : Ex) (β : List ℕ) (ho : o.sem (inL l) β = pre.length) :
    (endE o).sem (inL l) β = pre.length + (serSampler C).length := by
  have hn : l.getD pre.length 0 = C.instrs.length := by
    have := getD_mid l pre _ hl 0
    rw [Nat.add_zero] at this
    rw [this]
    simp [serSampler]
  have hE := gptr_ser l pre rest C hl C.instrs.length le_rfl
  rw [List.take_of_length_le le_rfl] at hE
  have hm : l.getD (pre.length + 1 + (C.instrs.flatMap serInstr).length) 0 = C.out.length := by
    have := getD_mid l (pre ++ C.instrs.length :: C.instrs.flatMap serInstr)
      ((C.out.length :: C.out) ++ rest) (by rw [hl]; simp [serSampler]) 0
    simp only [List.length_append, List.length_cons, Nat.add_zero, List.cons_append,
      List.getD_cons_zero] at this
    rw [← this]
    congr 1
    omega
  simp only [endE, sem_addE, sem_gptrE, Ex.sem, ho, inL0, hn, hE, hm]
  simp [serSampler]
  omega

def closeG : Gen :=
  .app (closeOne (.get 0 (.num 0)) (.num 1)) (closeOne (.get 0 (.num 0)) (endE (.num 1)))

theorem close_polyMap : PolyMap serKP pairSer (fun x => closeP x.1 x.2) := by
  refine PolyMap.of_gd closeG (ggd_app (gd_closeOne (gd_get 0 (gd_num 0)) (gd_num 1))
    (gd_closeOne (gd_get 0 (gd_num 0)) (gd_endE (gd_num 1)))) (fun x => ?_)
  have h1 : serKP x = [x.1] ++ (serSampler x.2.1 ++ serSampler x.2.2) := rfl
  have h2 : serKP x = (x.1 :: serSampler x.2.1) ++ (serSampler x.2.2 ++ []) := by
    simp [serKP, pairSer]
  have hk : ∀ β, (Ex.get 0 (.num 0)).sem (inL (serKP x)) β = x.1 := fun _ => rfl
  have he : ∀ β, (endE (.num 1)).sem (inL (serKP x)) β = (x.1 :: serSampler x.2.1).length :=
    fun β => by
      rw [sem_endE (serKP x) [x.1] (serSampler x.2.2) x.2.1 h1 (.num 1) β rfl]
      simp only [List.length_cons, List.length_nil]
      omega
  simp only [closeG, Gen.sem]
  rw [sem_closeOne _ _ _ _ x.1 1 hk (fun _ => rfl), sem_closeOne _ _ _ _ x.1 _ hk he, inL0]
  have c1 := closeOut_eq (serKP x) [x.1] (serSampler x.2.2) x.2.1 x.1 h1
  rw [List.length_singleton] at c1
  rw [c1, closeOut_eq (serKP x) _ [] x.2.2 x.1 h2]
  rfl

end Close

section Top2

theorem red_poly_of {q : Polynomial ℕ} {s₀ N₀ : ℕ} (L₀ : ℕ)
    (h : PolyMap serCNF pairSer (fun G => redBig q s₀ N₀ (fixG G))) :
    ∃ F : Word → Word, PolyTimeFun F ∧
      ∀ G, F (encCNF G) = encPair (red q s₀ N₀ L₀ G).1 (red q s₀ N₀ L₀ G).2 :=
  (uniform_of_polyMap (red_polyMap L₀ (redLarge_polyMap h))).1

theorem red_size_of {q : Polynomial ℕ} {s₀ N₀ : ℕ} (L₀ : ℕ)
    (h : PolyMap serCNF pairSer (fun G => redBig q s₀ N₀ (fixG G))) :
    ∃ p : Polynomial ℕ, ∀ G,
      (encPair (red q s₀ N₀ L₀ G).1 (red q s₀ N₀ L₀ G).2).length ≤
        p.eval (encCNF G).length :=
  (uniform_of_polyMap (red_polyMap L₀ (redLarge_polyMap h))).2

theorem red_poly_of_tab {q : Polynomial ℕ} {s₀ N₀ : ℕ} (L₀ : ℕ)
    (htab : PolyMap serCNF serTab (tabRedG q s₀ N₀))
    (hnest : PolyMap serTab serKP (fun x => (x.1, nest x.1 x.2.1 x.2.2))) :
    ∃ F : Word → Word, PolyTimeFun F ∧
      ∀ G, F (encCNF G) = encPair (red q s₀ N₀ L₀ G).1 (red q s₀ N₀ L₀ G).2 :=
  red_poly_of L₀ (redBig_polyMap htab hnest close_polyMap)

theorem red_size_of_tab {q : Polynomial ℕ} {s₀ N₀ : ℕ} (L₀ : ℕ)
    (htab : PolyMap serCNF serTab (tabRedG q s₀ N₀))
    (hnest : PolyMap serTab serKP (fun x => (x.1, nest x.1 x.2.1 x.2.2))) :
    ∃ p : Polynomial ℕ, ∀ G,
      (encPair (red q s₀ N₀ L₀ G).1 (red q s₀ N₀ L₀ G).2).length ≤
        p.eval (encCNF G).length :=
  red_size_of L₀ (redBig_polyMap htab hnest close_polyMap)

end Top2

end B0016.Poly
