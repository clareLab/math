module

public import B0016.Poly.LeafGen
public import B0016.Poly.ShiftGen
public import B0016.Poly.EdGen
public import B0016.Poly.PolarGen
public import B0016.Poly.ParamsGen

@[expose] public section

namespace B0016.Poly.TabAsm

open B0016.Statements B0016 B0016.Poly

section Lemmas

theorem tb_entShiftG_rd : entShiftG.rd ≤ 1 := by decide

set_option maxRecDepth 20000 in
theorem tb_entShiftG_bvd : entShiftG.bvd = 0 := by decide

def tbPush : List ℕ → Gen
  | [] => .nil
  | a :: as => .app (.push (.num a)) (tbPush as)

theorem sem_tbPush (L : ℕ → List ℕ) (β : List ℕ) : ∀ xs : List ℕ, (tbPush xs).sem L β = xs
  | [] => rfl
  | a :: as => by
      rw [tbPush, Gen.sem, sem_tbPush L β as]
      rfl

theorem gd_tbPush : ∀ xs : List ℕ, (tbPush xs).Gd
  | [] => ggd_nil
  | a :: as => ggd_app (ggd_push (gd_num a)) (gd_tbPush as)

theorem envOf_shift (Ls X : List (List ℕ)) (B : ℕ) (h : Ls.length = B) :
    (envOf (Ls ++ X) ∘ fun q => q + B) = envOf X := by
  funext q
  simp only [Function.comp_apply, envOf, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by omega)]
  congr 2
  omega

theorem fold_shift (c B : ℕ) : ∀ (gs : List Gen) (Ls X : List (List ℕ)), Ls.length = B →
    (gs.map (Gen.relist fun q => q + B)).foldl (fun Ls g => Ls ++ [g.sem (envOf Ls) [c]])
        (Ls ++ X) = Ls ++ gs.foldl (fun Ls g => Ls ++ [g.sem (envOf Ls) [c]]) X
  | [], _, _, _ => rfl
  | g :: gs, Ls, X, h => by
      simp only [List.map_cons, List.foldl_cons]
      rw [Gen.sem_relist, envOf_shift Ls X B h, List.append_assoc]
      exact fold_shift c B gs Ls _ h

theorem compose_app (gs hs : List Gen) (l : List ℕ) (c : ℕ) :
    composeLists (gs ++ hs) l c =
      hs.foldl (fun Ls g => Ls ++ [g.sem (envOf Ls) [c]]) (composeLists gs l c) := by
  rw [composeLists, List.foldl_append]
  rfl

theorem envOf_right (A B : List (List ℕ)) (k : ℕ) :
    envOf (A ++ B) (A.length + k) = envOf B k := by
  simp only [envOf, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

theorem sem_boolE' (a : Ex) (L : ℕ → List ℕ) (β : List ℕ) :
    (boolE a).sem L β = bitNat (decide (a.sem L β ≠ 0)) := by
  unfold boolE notE
  simp only [Ex.sem]
  by_cases h : a.sem L β = 0 <;> simp [h, bitNat]

theorem tb_roundOf_mod (n : ℕ) (F : CNF) (τ : ℕ) :
    roundOf n F (τ % (n + 1)) = roundOf n F τ := by
  simp only [roundOf, Nat.mod_mod]

end Lemmas

section Lay

variable {H : CNF} {s₀ N₀ : ℕ}

def tbLay (s₀ N₀ : ℕ) (H : CNF) : List ℕ := serCNF H ++ paramsSer s₀ N₀ H

def tbEnv (s₀ N₀ : ℕ) (H : CNF) : ℕ → List ℕ := fun _ => tbLay s₀ N₀ H

def tbO1E : Ex := cposE 0 (.num 0) (.get 0 (.num 0))

def tbF (k : ℕ) : Ex := .get 0 (addE tbO1E (.num k))

theorem tb_lay_cnf : tbLay s₀ N₀ H = [] ++ serCNF H ++ paramsSer s₀ N₀ H := by
  rw [tbLay, List.nil_append]

theorem sem_tbO1E {L : ℕ → List ℕ} (h0 : L 0 = tbLay s₀ N₀ H) (β : List ℕ) :
    tbO1E.sem L β = (serCNF H).length := by
  have hL : L 0 = [] ++ serCNF H ++ paramsSer s₀ N₀ H := by rw [h0, tb_lay_cnf]
  have h := cend_sem (b := .num 0) hL β rfl
  rw [tbO1E, h, List.length_nil, Nat.zero_add]

theorem sem_tbF {L : ℕ → List ℕ} (h0 : L 0 = tbLay s₀ N₀ H) (k : ℕ) (β : List ℕ) :
    (tbF k).sem L β = (paramsSer s₀ N₀ H).getD k 0 := by
  simp only [tbF, Ex.sem, sem_addE, sem_tbO1E h0, h0]
  exact getD_mid _ _ _ rfl k

theorem tb_gl {L : ℕ → List ℕ} (h0 : L 0 = tbLay s₀ N₀ H) (β : List ℕ) :
    (Ex.get 0 (.num 0)).sem L β = H.length := by
  simp only [Ex.sem, h0]
  have := lay_count [] (paramsSer s₀ N₀ H) H
  rw [List.nil_append] at this
  exact this

theorem tbP0 : (paramsSer s₀ N₀ H).getD 0 0 = (paramsOf s₀ N₀ H).len := rfl

theorem tbP1 : (paramsSer s₀ N₀ H).getD 1 0 = (paramsOf s₀ N₀ H).base := rfl

theorem tbP2 : (paramsSer s₀ N₀ H).getD 2 0 = (paramsOf s₀ N₀ H).jb := rfl

theorem tbP3 : (paramsSer s₀ N₀ H).getD 3 0 = (paramsOf s₀ N₀ H).R := rfl

theorem tbP4 : (paramsSer s₀ N₀ H).getD 4 0 = (paramsOf s₀ N₀ H).s := rfl

theorem tbP5 : (paramsSer s₀ N₀ H).getD 5 0 = deg (paramsOf s₀ N₀ H).s := rfl

theorem tbP6 : (paramsSer s₀ N₀ H).getD 6 0 = (paramsOf s₀ N₀ H).n₀ := rfl

theorem tbP7 : (paramsSer s₀ N₀ H).getD 7 0 = (paramsOf s₀ N₀ H).n := rfl

theorem tbP8 : (paramsSer s₀ N₀ H).getD 8 0 = (paramsOf s₀ N₀ H).rounds := rfl

theorem tbP9 : (paramsSer s₀ N₀ H).getD 9 0 = paramsOcc s₀ N₀ H := rfl

theorem tbP10 : (paramsSer s₀ N₀ H).getD 10 0 = 2 ^ deg (paramsOf s₀ N₀ H).s := rfl

theorem tb_rec_seg : PolarTab.Seg (tbLay s₀ N₀ H) ((serCNF H).length + 12)
    ((roundList (paramsOf s₀ N₀ H).n (paramsOf s₀ N₀ H).F).flatMap serRound) := by
  refine ⟨serCNF H ++ [(paramsOf s₀ N₀ H).len, (paramsOf s₀ N₀ H).base, (paramsOf s₀ N₀ H).jb,
    (paramsOf s₀ N₀ H).R, (paramsOf s₀ N₀ H).s, deg (paramsOf s₀ N₀ H).s, (paramsOf s₀ N₀ H).n₀,
    (paramsOf s₀ N₀ H).n, (paramsOf s₀ N₀ H).rounds, paramsOcc s₀ N₀ H,
    2 ^ deg (paramsOf s₀ N₀ H).s, (roundList (paramsOf s₀ N₀ H).n (paramsOf s₀ N₀ H).F).length],
    leafTabSer (leafTab s₀ N₀ H), ?_, ?_⟩
  · simp [tbLay, paramsSer, serRounds]
  · simp

theorem tb_walk {l : List ℕ} (f : ℕ → ℕ → ℕ)
    (hloc : ∀ i p x, PolarTab.Seg l p (serRound x) → f i p = p + (serRound x).length) :
    ∀ (j : ℕ) (xs : List (ℕ × CNF × List ℕ)) (p : ℕ),
      PolarTab.Seg l p (xs.flatMap serRound) → ∀ hj : j < xs.length,
        PolarTab.Seg l (dfold f j p) (serRound xs[j])
  | _, [], _, _, hj => absurd hj (by simp)
  | 0, x :: _, _, h, _ => by
      rw [List.flatMap_cons] at h
      exact h.left
  | j + 1, x :: xs, p, h, hj => by
      rw [List.flatMap_cons] at h
      rw [dfold, hloc j p x h.left]
      exact tb_walk f hloc j xs _ h.right (by simp only [List.length_cons] at hj; omega)

theorem tb_trStep {L : ℕ → List ℕ} {l : List ℕ} (h3 : L 3 = l) (i p : ℕ) (β : List ℕ)
    (x : ℕ × CNF × List ℕ) (hs : PolarTab.Seg l p (serRound x)) :
    trStep.sem L (i :: p :: β) = p + (serRound x).length := by
  obtain ⟨P, R, hl, hP⟩ := hs
  have hL : L 3 = P ++ serRound x ++ R := by rw [h3, hl, List.append_assoc]
  have he := rec_end hL (.bv 1) (i :: p :: β) (by simp [Ex.sem, hP])
  rw [trStep_eq]
  simp only [sem_addE, Ex.sem, he, rec_np hL]
  rw [serRound_length]
  omega

theorem tb_cl_le (j : ℕ) (hj : j < H.length) :
    (H.getD j []).length ≤ (tbLay s₀ N₀ H).length := by
  have hmem : H.getD j [] ∈ H := by
    rw [List.getD_eq_getElem _ _ hj]
    exact List.getElem_mem hj
  have h1 : (serClause (H.getD j [])).length ≤ (H.flatMap serClause).length := by
    rw [List.length_flatMap]
    exact List.le_sum_of_mem (List.mem_map.2 ⟨_, hmem, rfl⟩)
  have h2 := serClause_length (H.getD j [])
  simp only [tbLay, serCNF, List.length_append, List.length_cons]
  omega

end Lay

section Item

def tbLit (H : CNF) (j r : ℕ) : ℕ × Bool := (H.getD j []).getD r (0, true)

def tbTau (p : Params) (idx : ℕ) : ℕ := idx / p.n₀ / 2 ^ deg p.s / 2 ^ deg p.s

def tbTr (p : Params) (idx : ℕ) : ℕ × CNF × List ℕ := roundOf p.n p.F (tbTau p idx)

def tbMeta (p : Params) (z va hg hc idx : ℕ) (b : Bool) (rp gl cl : ℕ) : List ℕ :=
  [z, va, hg, hc, idx, bitNat b, idx % p.n₀, idx / p.n₀ / 2 ^ deg p.s % 2 ^ deg p.s,
    idx / p.n₀ % 2 ^ deg p.s, tbTau p idx, rp, (tbTr p idx).1,
    rp + 1 + (serCNF (tbTr p idx).2.1).length, randOff (deg p.s) p.n p.F (tbTau p idx), gl, cl]

def tbLeafIn (p : Params) (idx : ℕ) : LeafIn :=
  ⟨p.layout (tbTau p idx), p.s, (tbTr p idx).1, (tbTr p idx).2.1, (tbTr p idx).2.2, idx % p.n₀,
    idx / p.n₀ / 2 ^ deg p.s % 2 ^ deg p.s, idx / p.n₀ % 2 ^ deg p.s⟩

def tbLeaf (p : Params) (q : Polynomial ℕ) (idx : ℕ) (b : Bool) : Sampler × Sampler :=
  edOf p.len (if b then p.edPair q idx else swapS (p.edPair q idx))

def tbCellG (H : CNF) (g : ℕ × Bool → List ℕ) (j r : ℕ) : List ℕ :=
  if r < (H.getD j []).length then
    (if j = 0 ∧ r = 0 then [H.length] else []) ++
      (if r = 0 then [(H.getD j []).length] else []) ++ g (tbLit H j r)
  else []

def tbItemG (H : CNF) (M : ℕ) (hd : List ℕ) (G : ℕ → ℕ × Bool → List ℕ) (c : ℕ) : List ℕ :=
  if c = 0 then hd
  else tbCellG H (G ((c - 1) / M / H.length)) ((c - 1) / M % H.length) ((c - 1) % M)

def tbLf (q : Polynomial ℕ) (s₀ N₀ : ℕ) (H : CNF) (e : ℕ) : ℕ × Bool → List ℕ :=
  fun l => pairSer (tbLeaf (paramsOf s₀ N₀ H) q (e * (paramsOf s₀ N₀ H).n₀ + l.1) l.2)

theorem tbLf_eq (q : Polynomial ℕ) (s₀ N₀ : ℕ) (H : CNF) (e : ℕ) :
    tbLf q s₀ N₀ H e =
      fun l => pairSer (tbLeaf (paramsOf s₀ N₀ H) q (e * (paramsOf s₀ N₀ H).n₀ + l.1) l.2) := rfl

def tbHd (q : Polynomial ℕ) (s₀ N₀ : ℕ) (H : CNF) : List ℕ :=
  [paramsOcc s₀ N₀ H, (paramsOf s₀ N₀ H).len] ++ pairSer (tbLeaf (paramsOf s₀ N₀ H) q 0 true) ++
    [(paramsOf s₀ N₀ H).rounds * 2 ^ deg (paramsOf s₀ N₀ H).s * 2 ^ deg (paramsOf s₀ N₀ H).s]

end Item

section MetaProg

def tbCm : Ex := subE (.bv 0) (.num 1)

def tbR : Ex := modE tbCm (.len 0)

def tbJ : Ex := modE (divE tbCm (.len 0)) (.get 0 (.num 0))

def tbE : Ex := divE (divE tbCm (.len 0)) (.get 0 (.num 0))

def tbCp : Ex := cposE 0 (.num 0) tbJ

def tbCl : Ex := .get 0 tbCp

def tbLv : Ex := .get 0 (addE tbCp (addE (.num 1) (mulE (.num 2) tbR)))

def tbLb : Ex := .get 0 (addE tbCp (addE (.num 2) (mulE (.num 2) tbR)))

def tbZ : Ex := eqE (.bv 0) (.num 0)

def tbIdx : Ex := .ifz tbZ (addE (mulE tbE (tbF 6)) tbLv) (.num 0)

def tbB : Ex := .ifz tbZ tbLb (.num 1)

def tbTauE : Ex := divE (divE (divE tbIdx (tbF 6)) (tbF 10)) (tbF 10)

def tbRp : Ex := .fold (modE tbTauE (addE (tbF 7) (.num 1))) (addE tbO1E (.num 12)) trStep

def tbVa : Ex := ltE tbR tbCl

def tbHg : Ex := mulE (eqE tbJ (.num 0)) (eqE tbR (.num 0))

def tbHc : Ex := eqE tbR (.num 0)

def tbMetaG : Gen :=
  genCat [.push tbZ, .push tbVa, .push tbHg, .push tbHc, .push tbIdx, .push (boolE tbB),
    .push (modE tbIdx (tbF 6)), .push (modE (divE (divE tbIdx (tbF 6)) (tbF 10)) (tbF 10)),
    .push (modE (divE tbIdx (tbF 6)) (tbF 10)), .push tbTauE, .push tbRp, .push (.get 0 tbRp),
    .push (cnfEndE tbRp), .push (randSumE (tbF 5) (tbF 7) tbTauE), .push (.get 0 (.num 0)),
    .push tbCl]

end MetaProg

section MetaSem

variable {H : CNF} {s₀ N₀ : ℕ}

theorem tb_tau_sem (c : ℕ) : tbTauE.sem (tbEnv s₀ N₀ H) [c] =
    tbTau (paramsOf s₀ N₀ H) (tbIdx.sem (tbEnv s₀ N₀ H) [c]) := by
  have h0 : tbEnv s₀ N₀ H 0 = tbLay s₀ N₀ H := rfl
  simp only [tbTauE, sem_divE, sem_tbF h0, tbP6, tbP10, tbTau]

theorem tb_rp_seg (c : ℕ) : PolarTab.Seg (tbLay s₀ N₀ H) (tbRp.sem (tbEnv s₀ N₀ H) [c])
    (serRound (tbTr (paramsOf s₀ N₀ H) (tbIdx.sem (tbEnv s₀ N₀ H) [c]))) := by
  have h0 : tbEnv s₀ N₀ H 0 = tbLay s₀ N₀ H := rfl
  set τ := tbTau (paramsOf s₀ N₀ H) (tbIdx.sem (tbEnv s₀ N₀ H) [c]) with hτ
  have hlt : τ % ((paramsOf s₀ N₀ H).n + 1) <
      (roundList (paramsOf s₀ N₀ H).n (paramsOf s₀ N₀ H).F).length := by
    rw [roundList_length, roundCount]
    have := Nat.mod_lt τ (show 0 < (paramsOf s₀ N₀ H).n + 1 by omega)
    omega
  have hw := tb_walk (fun i a => trStep.sem (tbEnv s₀ N₀ H) (i :: a :: [c]))
    (fun i p x hs => tb_trStep rfl i p [c] x hs) _ _ _ tb_rec_seg hlt
  rw [roundList_get, tb_roundOf_mod] at hw
  simp only [tbRp, Ex.sem]
  rw [sem_modE, sem_addE, sem_addE, sem_tbO1E h0, sem_tbF h0, tbP7, tb_tau_sem]
  exact hw

theorem sem_tbMeta (c : ℕ) :
    (tbMetaG.relist fun _ => 0).sem (envOf [tbLay s₀ N₀ H]) [c] =
      tbMeta (paramsOf s₀ N₀ H) (tbZ.sem (tbEnv s₀ N₀ H) [c]) (tbVa.sem (tbEnv s₀ N₀ H) [c])
        (tbHg.sem (tbEnv s₀ N₀ H) [c]) (tbHc.sem (tbEnv s₀ N₀ H) [c])
        (tbIdx.sem (tbEnv s₀ N₀ H) [c]) (decide (tbB.sem (tbEnv s₀ N₀ H) [c] ≠ 0))
        (tbRp.sem (tbEnv s₀ N₀ H) [c]) H.length (tbCl.sem (tbEnv s₀ N₀ H) [c]) := by
  rw [Gen.sem_relist]
  have e : (envOf [tbLay s₀ N₀ H] ∘ fun _ => 0) = tbEnv s₀ N₀ H := rfl
  rw [e]
  have h0 : tbEnv s₀ N₀ H 0 = tbLay s₀ N₀ H := rfl
  obtain ⟨P, R, hl, hP⟩ := tb_rp_seg (s₀ := s₀) (N₀ := N₀) (H := H) c
  have hL : tbEnv s₀ N₀ H 3 = P ++ serRound (tbTr (paramsOf s₀ N₀ H)
      (tbIdx.sem (tbEnv s₀ N₀ H) [c])) ++ R := by
    show tbLay s₀ N₀ H = _
    rw [hl, List.append_assoc]
  have hce := rec_end hL tbRp [c] hP.symm
  have hnp : (Ex.get 0 tbRp).sem (tbEnv s₀ N₀ H) [c] =
      (tbTr (paramsOf s₀ N₀ H) (tbIdx.sem (tbEnv s₀ N₀ H) [c])).1 := by
    have := rec_t1 hL
    simp only [Ex.sem]
    rw [← hP]
    exact this
  have hso := randSumE_sem (F := (paramsOf s₀ N₀ H).F) (tbF 5) (tbF 7) tbTauE (tbEnv s₀ N₀ H) [c]
    (deg (paramsOf s₀ N₀ H).s) (paramsOf s₀ N₀ H).n (fun β' => by rw [sem_tbF h0]; rfl)
    (fun β' => by rw [sem_tbF h0]; rfl)
  simp only [tbMetaG, sem_genCat, List.flatMap_cons, List.flatMap_nil, List.append_nil, Gen.sem,
    sem_boolE', sem_modE, sem_divE, sem_tbF h0, tbP6, tbP10, hce, hnp, hso, tb_tau_sem,
    tb_gl h0, List.cons_append, List.nil_append, tbMeta, hP]

end MetaSem

section Stages

def tbM (k : ℕ) : Ex := .get 1 (.num k)

def tbLeafInG : Gen :=
  genCat [.push (tbF 0), .push (tbM 13), .push (addE (tbM 13) (mulE (tbM 11) (tbF 5))),
    .push (addE (tbM 13) (mulE (mulE (.num 2) (tbM 11)) (tbF 5))), .push (tbF 4), .push (tbF 5),
    .push (tbF 10), .push (tbM 11), .push (tbM 6), .push (tbM 7), .push (tbM 8),
    .push (.get 0 (tbM 12)), copyG 0 (addE (tbM 12) (.num 1)) (.get 0 (tbM 12)),
    copyG 0 (addE (tbM 10) (.num 1)) (subE (tbM 12) (addE (tbM 10) (.num 1)))]

def tbShiftInG : Gen :=
  genCat [.push (tbF 0), .push (tbF 2), .loop (tbF 2) (.push (addE (tbF 1) (.bv 0))),
    .push (tbF 3),
    .ifz (ltE (tbM 6) (tbM 11)) (tbPush (pairSer nearPair)) (copyG 14 (.num 0) (.len 14))]

def tbSplit : Ex := samEndE 16 (.num 0)

def tbEdInG : Gen :=
  genCat [.push (tbF 0), .ifz (tbM 5)
    (.app (copyG 16 tbSplit (subE (.len 16) tbSplit)) (copyG 16 (.num 0) tbSplit))
    (copyG 16 (.num 0) (.len 16))]

def tbFinG : Gen :=
  .ifz (tbM 0)
    (.ifz (tbM 1) .nil (genCat [.ifz (tbM 2) .nil (.push (tbM 14)),
      .ifz (tbM 3) .nil (.push (tbM 15)), copyG 24 (.num 0) (.len 24)]))
    (genCat [.push (tbF 9), .push (tbF 0), copyG 24 (.num 0) (.len 24),
      .push (mulE (mulE (tbF 8) (tbF 10)) (tbF 10))])

noncomputable def tbStages (q : Polynomial ℕ) : List Gen :=
  [tbMetaG.relist fun _ => 0, tbLeafInG] ++ (leafStages q).map (Gen.relist fun k => k + 2) ++
    [tbShiftInG, entShiftG.relist fun _ => 15, tbEdInG] ++
    edStages.map (Gen.relist fun k => k + 17) ++ [tbFinG]

def tbCnt : Ex :=
  addE (.num 1) (mulE (mulE (mulE (mulE (tbF 8) (tbF 10)) (tbF 10)) (.get 0 (.num 0))) (.len 0))

end Stages

section StageSem

variable {H : CNF} {s₀ N₀ : ℕ} {L : ℕ → List ℕ}

theorem tb_copy_all (q : ℕ) (X : List ℕ) (hX : L q = X) (β : List ℕ) :
    (copyG q (.num 0) (.len q)).sem L β = X :=
  sem_copyG q _ _ L β [] X [] (by rw [hX]; simp) rfl (by simp [Ex.sem, hX])

theorem sem_tbLeafInG {z va hg hc idx rp gl cl : ℕ} {b : Bool}
    (h0 : L 0 = tbLay s₀ N₀ H)
    (h1 : L 1 = tbMeta (paramsOf s₀ N₀ H) z va hg hc idx b rp gl cl)
    (hs : PolarTab.Seg (tbLay s₀ N₀ H) rp (serRound (tbTr (paramsOf s₀ N₀ H) idx)))
    (β : List ℕ) : tbLeafInG.sem L β = serLeafIn (tbLeafIn (paramsOf s₀ N₀ H) idx) := by
  obtain ⟨P, R, hl, hP⟩ := hs
  set t := tbTr (paramsOf s₀ N₀ H) idx with ht
  have hm : ∀ k, (tbM k).sem L β =
      (tbMeta (paramsOf s₀ N₀ H) z va hg hc idx b rp gl cl).getD k 0 := fun k => by
    simp only [tbM, Ex.sem, h1]
  have e1 : L 0 = (P ++ [t.1] ++ serCNF t.2.1 ++ [t.2.2.length]) ++ (t.2.2 ++ R) := by
    rw [h0, hl]
    simp [serRound]
  have e2 : L 0 = (P ++ [t.1]) ++ (serCNF t.2.1 ++ (t.2.2.length :: t.2.2 ++ R)) := by
    rw [h0, hl]
    simp [serRound]
  have hnp : (L 0).getD (rp + 1 + (serCNF t.2.1).length) 0 = t.2.2.length := by
    have := rec_np (L := fun _ => L 0) (A := P) (B := R) (t := t)
      (by show L 0 = _; rw [h0, hl, List.append_assoc])
    rw [← hP]
    exact this
  have hnp' : (Ex.get 0 (tbM 12)).sem L β = t.2.2.length := by
    simp only [Ex.sem, hm, tbMeta, ← ht]
    simpa using hnp
  have h12 : (tbM 12).sem L β = rp + 1 + (serCNF t.2.1).length := by
    simp only [hm, tbMeta, ← ht]
    rfl
  have h10 : (tbM 10).sem L β = rp := by
    simp only [hm, tbMeta]
    rfl
  have c1 : (copyG 0 (addE (tbM 12) (.num 1)) (.get 0 (tbM 12))).sem L β = t.2.2 :=
    sem_copyG 0 _ _ L β _ t.2.2 R e1
      (by simp only [sem_addE, h12, Ex.sem, List.length_append, List.length_singleton, hP])
      hnp'
  have c2 : (copyG 0 (addE (tbM 10) (.num 1)) (subE (tbM 12) (addE (tbM 10) (.num 1)))).sem L β =
      serCNF t.2.1 :=
    sem_copyG 0 _ _ L β _ (serCNF t.2.1) _ e2
      (by simp only [sem_addE, h10, Ex.sem, List.length_append, List.length_singleton, hP])
      (by simp only [sem_subE, sem_addE, h10, h12, Ex.sem]; omega)
  simp only [tbLeafInG, sem_genCat, List.flatMap_cons, List.flatMap_nil, List.append_nil, Gen.sem,
    c1, c2, hnp', sem_addE, sem_mulE, hm, sem_tbF h0, tbP0, tbP4, tbP5, tbP10]
  simp [Ex.sem, tbMeta, serLeafIn, tbLeafIn, Params.layout, ht, tbTr, tbTau]

theorem sem_tbShiftInG {z va hg hc idx rp gl cl : ℕ} {b : Bool} {Y : List ℕ}
    (q : Polynomial ℕ) (h0 : L 0 = tbLay s₀ N₀ H)
    (h1 : L 1 = tbMeta (paramsOf s₀ N₀ H) z va hg hc idx b rp gl cl) (h14 : L 14 = Y)
    (hY : idx % (paramsOf s₀ N₀ H).n₀ < (tbTr (paramsOf s₀ N₀ H) idx).1 →
      Y = pairSer ((paramsOf s₀ N₀ H).edLeaf q (tbTau (paramsOf s₀ N₀ H) idx)
        (idx % (paramsOf s₀ N₀ H).n₀)
        (idx / (paramsOf s₀ N₀ H).n₀ / 2 ^ deg (paramsOf s₀ N₀ H).s %
          2 ^ deg (paramsOf s₀ N₀ H).s)
        (idx / (paramsOf s₀ N₀ H).n₀ % 2 ^ deg (paramsOf s₀ N₀ H).s)))
    (β : List ℕ) :
    tbShiftInG.sem L β = (paramsOf s₀ N₀ H).len :: (paramsOf s₀ N₀ H).jw.length ::
      (paramsOf s₀ N₀ H).jw ++ (paramsOf s₀ N₀ H).R ::
        serSampler ((paramsOf s₀ N₀ H).edLeaf q (tbTau (paramsOf s₀ N₀ H) idx)
          (idx % (paramsOf s₀ N₀ H).n₀)
          (idx / (paramsOf s₀ N₀ H).n₀ / 2 ^ deg (paramsOf s₀ N₀ H).s %
            2 ^ deg (paramsOf s₀ N₀ H).s)
          (idx / (paramsOf s₀ N₀ H).n₀ % 2 ^ deg (paramsOf s₀ N₀ H).s)).1 ++
        serSampler ((paramsOf s₀ N₀ H).edLeaf q (tbTau (paramsOf s₀ N₀ H) idx)
          (idx % (paramsOf s₀ N₀ H).n₀)
          (idx / (paramsOf s₀ N₀ H).n₀ / 2 ^ deg (paramsOf s₀ N₀ H).s %
            2 ^ deg (paramsOf s₀ N₀ H).s)
          (idx / (paramsOf s₀ N₀ H).n₀ % 2 ^ deg (paramsOf s₀ N₀ H).s)).2 ++ [] := by
  have hm : ∀ k β', (tbM k).sem L β' =
      (tbMeta (paramsOf s₀ N₀ H) z va hg hc idx b rp gl cl).getD k 0 := fun k β' => by
    simp only [tbM, Ex.sem, h1]
  have hjw : (List.range (paramsOf s₀ N₀ H).jb).flatMap
      (fun i => [(paramsOf s₀ N₀ H).base + i]) = (paramsOf s₀ N₀ H).jw := by
    rw [flatMap_single_eq]
    rfl
  have hlen : (paramsOf s₀ N₀ H).jw.length = (paramsOf s₀ N₀ H).jb := by
    simp [Params.jw]
  simp only [tbShiftInG, sem_genCat, List.flatMap_cons, List.flatMap_nil, List.append_nil, Gen.sem,
    sem_addE, sem_ltE, hm, sem_tbF h0, tbP0, tbP1, tbP2, tbP3, Ex.sem, List.getD_cons_zero,
    hjw, hlen]
  by_cases hi : idx % (paramsOf s₀ N₀ H).n₀ < (tbTr (paramsOf s₀ N₀ H) idx).1
  · have hc :
        (if idx % (paramsOf s₀ N₀ H).n₀ < (tbTr (paramsOf s₀ N₀ H) idx).1 then 1 else 0) ≠ 0 := by
      simp [hi]
    simp only [tbMeta, List.getD_cons_succ, List.getD_cons_zero, hi, ↓reduceIte, one_ne_zero]
    rw [tb_copy_all 14 Y h14, hY hi]
    simp [pairSer]
  · have he : (paramsOf s₀ N₀ H).edLeaf q (tbTau (paramsOf s₀ N₀ H) idx)
        (idx % (paramsOf s₀ N₀ H).n₀)
        (idx / (paramsOf s₀ N₀ H).n₀ / 2 ^ deg (paramsOf s₀ N₀ H).s %
          2 ^ deg (paramsOf s₀ N₀ H).s)
        (idx / (paramsOf s₀ N₀ H).n₀ % 2 ^ deg (paramsOf s₀ N₀ H).s) = nearPair := by
      simp only [Params.edLeaf]
      split_ifs with h
      · exact absurd h hi
      · rfl
    simp only [tbMeta, List.getD_cons_succ, List.getD_cons_zero, hi, ↓reduceIte, sem_tbPush, he]
    simp [pairSer]

theorem sem_tbShift {k R : ℕ} {rw rest : List ℕ} {C₀ C₁ : Sampler}
    (h15 : L 15 = k :: rw.length :: rw ++ R :: serSampler C₀ ++ serSampler C₁ ++ rest)
    (β : List ℕ) : (entShiftG.relist fun _ => 15).sem L β =
      serSampler (entShiftS k rw R C₀ C₁).1 ++ serSampler (entShiftS k rw R C₀ C₁).2 := by
  rw [Gen.sem_relist, Gen.sem_bvd _ tb_entShiftG_bvd, Gen.sem_inL _ tb_entShiftG_rd]
  simp only [Function.comp_apply, h15]
  exact sem_entShiftG k rw R C₀ C₁ rest

theorem sem_tbEdInG {z va hg hc idx rp gl cl : ℕ} {b : Bool} {P : Sampler × Sampler}
    (h0 : L 0 = tbLay s₀ N₀ H)
    (h1 : L 1 = tbMeta (paramsOf s₀ N₀ H) z va hg hc idx b rp gl cl) (h16 : L 16 = pairSer P)
    (β : List ℕ) :
    tbEdInG.sem L β = (paramsOf s₀ N₀ H).len :: serSampler (if b then P else swapS P).1 ++
      serSampler (if b then P else swapS P).2 ++ [] := by
  have hs1 : tbSplit.sem L β = (serSampler P.1).length := by
    have := sem_samEndE_of 16 (.num 0) L β [] (serSampler P.2) P.1
      (by rw [h16]; rfl) rfl
    simpa [tbSplit] using this
  have h5 : (tbM 5).sem L β = bitNat b := by simp [tbM, Ex.sem, h1, tbMeta]
  cases b
  · have ca : (copyG 16 tbSplit (subE (.len 16) tbSplit)).sem L β = serSampler P.2 :=
      sem_copyG 16 _ _ L β (serSampler P.1) (serSampler P.2) [] (by rw [h16]; simp [pairSer])
        hs1 (by simp [Ex.sem, hs1, h16, pairSer])
    have cb : (copyG 16 (.num 0) tbSplit).sem L β = serSampler P.1 :=
      sem_copyG 16 _ _ L β [] (serSampler P.1) (serSampler P.2) (by rw [h16]; simp [pairSer])
        rfl hs1
    simp only [tbEdInG, sem_genCat, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      Gen.sem, h5, bitNat, ca, cb, sem_tbF h0, tbP0]
    simp [swapS]
  · simp only [tbEdInG, sem_genCat, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      Gen.sem, h5, bitNat, tb_copy_all 16 _ h16, sem_tbF h0, tbP0]
    simp [pairSer]

theorem sem_tbFinG {z va hg hc idx rp gl cl : ℕ} {b : Bool} {X : List ℕ}
    (h0 : L 0 = tbLay s₀ N₀ H)
    (h1 : L 1 = tbMeta (paramsOf s₀ N₀ H) z va hg hc idx b rp gl cl) (h24 : L 24 = X)
    (β : List ℕ) :
    tbFinG.sem L β = if z = 0 then (if va = 0 then [] else
        (if hg = 0 then [] else [gl]) ++ (if hc = 0 then [] else [cl]) ++ X)
      else [paramsOcc s₀ N₀ H, (paramsOf s₀ N₀ H).len] ++ X ++
        [(paramsOf s₀ N₀ H).rounds * 2 ^ deg (paramsOf s₀ N₀ H).s *
          2 ^ deg (paramsOf s₀ N₀ H).s] := by
  have hm : ∀ k, (tbM k).sem L β =
      (tbMeta (paramsOf s₀ N₀ H) z va hg hc idx b rp gl cl).getD k 0 := fun k => by
    simp only [tbM, Ex.sem, h1]
  simp only [tbFinG, Gen.sem, hm, tbMeta, List.getD_cons_succ, List.getD_cons_zero, sem_genCat,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, tb_copy_all 24 X h24, sem_mulE,
    sem_tbF h0, tbP0, tbP8, tbP9, tbP10]
  by_cases hzr : z = 0
  · by_cases hv : va = 0
    · simp [hzr, hv]
    · by_cases hg' : hg = 0 <;> by_cases hc' : hc = 0 <;> simp [hzr, hv, hg', hc']
  · simp [hzr]

end StageSem

section Chain

variable {H : CNF} {s₀ N₀ : ℕ}

theorem tb_len_leaf (q : Polynomial ℕ) : (leafStages q).length = 12 := rfl

theorem tb_len_ed : edStages.length = 7 := rfl

theorem tb_chain (q : Polynomial ℕ) (c : ℕ) {z va hg hc idx rp gl cl : ℕ} {b : Bool}
    (hs : PolarTab.Seg (tbLay s₀ N₀ H) rp (serRound (tbTr (paramsOf s₀ N₀ H) idx)))
    (hM : (tbMetaG.relist fun _ => 0).sem (envOf [tbLay s₀ N₀ H]) [c] =
      tbMeta (paramsOf s₀ N₀ H) z va hg hc idx b rp gl cl) :
    (composeLists (tbStages q) (tbLay s₀ N₀ H) c).getLastD [] =
      if z = 0 then (if va = 0 then [] else
        (if hg = 0 then [] else [gl]) ++ (if hc = 0 then [] else [cl]) ++
          pairSer (tbLeaf (paramsOf s₀ N₀ H) q idx b))
      else [paramsOcc s₀ N₀ H, (paramsOf s₀ N₀ H).len] ++
        pairSer (tbLeaf (paramsOf s₀ N₀ H) q idx b) ++
        [(paramsOf s₀ N₀ H).rounds * 2 ^ deg (paramsOf s₀ N₀ H).s *
          2 ^ deg (paramsOf s₀ N₀ H).s] := by
  set l := tbLay s₀ N₀ H with hl
  set M1 := (tbMetaG.relist fun _ => 0).sem (envOf [l]) [c] with hM1
  have hLI : tbLeafInG.sem (envOf [l, M1]) [c] = serLeafIn (tbLeafIn (paramsOf s₀ N₀ H) idx) :=
    sem_tbLeafInG (L := envOf [l, M1]) rfl hM hs [c]
  set PL := composeLists (leafStages q) (serLeafIn (tbLeafIn (paramsOf s₀ N₀ H) idx)) c with hPL
  set A2 := [l, M1] ++ PL with hA2
  have hPLl : PL.length = 13 := by rw [hPL, composeLists_length, tb_len_leaf]
  have hA2l : A2.length = 15 := by simp [hA2, hPLl]
  have hS2 : composeLists ([tbMetaG.relist fun _ => 0, tbLeafInG] ++
      (leafStages q).map (Gen.relist fun k => k + 2)) l c = A2 := by
    rw [compose_app]
    have e : composeLists [tbMetaG.relist fun _ => 0, tbLeafInG] l c =
        [l, M1] ++ [serLeafIn (tbLeafIn (paramsOf s₀ N₀ H) idx)] := by
      rw [← hLI]
      rfl
    rw [e, fold_shift c 2 (leafStages q) [l, M1] _ rfl]
    rfl
  set J15 := tbShiftInG.sem (envOf A2) [c] with hJ15
  set J16 := (entShiftG.relist fun _ => 15).sem (envOf (A2 ++ [J15])) [c] with hJ16
  set J17 := tbEdInG.sem (envOf (A2 ++ [J15] ++ [J16])) [c] with hJ17
  have hS3 : composeLists ([tbMetaG.relist fun _ => 0, tbLeafInG] ++
      (leafStages q).map (Gen.relist fun k => k + 2) ++
      [tbShiftInG, entShiftG.relist fun _ => 15, tbEdInG]) l c = A2 ++ [J15] ++ [J16] ++ [J17] := by
    rw [compose_app, hS2]
    rfl
  set PE := composeLists edStages J17 c with hPE
  have hPEl : PE.length = 8 := by rw [hPE, composeLists_length, tb_len_ed]
  have hS5 : composeLists ([tbMetaG.relist fun _ => 0, tbLeafInG] ++
      (leafStages q).map (Gen.relist fun k => k + 2) ++
      [tbShiftInG, entShiftG.relist fun _ => 15, tbEdInG] ++
      edStages.map (Gen.relist fun k => k + 17)) l c = A2 ++ [J15] ++ [J16] ++ PE := by
    rw [compose_app, hS3, fold_shift c 17 edStages (A2 ++ [J15] ++ [J16]) [J17] (by simp [hA2l])]
    rfl
  have hall : (composeLists (tbStages q) l c).getLastD [] =
      tbFinG.sem (envOf (A2 ++ [J15] ++ [J16] ++ PE)) [c] := by
    rw [tbStages, composeLists_last, hS5]
  have h14 : envOf A2 14 = PL.getLastD [] := by
    rw [hA2, show 14 = [l, M1].length + 12 from rfl, envOf_right]
    exact getD_eq_getLastD PL 12 hPLl
  have hY : idx % (paramsOf s₀ N₀ H).n₀ < (tbTr (paramsOf s₀ N₀ H) idx).1 →
      PL.getLastD [] = pairSer ((paramsOf s₀ N₀ H).edLeaf q (tbTau (paramsOf s₀ N₀ H) idx)
        (idx % (paramsOf s₀ N₀ H).n₀)
        (idx / (paramsOf s₀ N₀ H).n₀ / 2 ^ deg (paramsOf s₀ N₀ H).s %
          2 ^ deg (paramsOf s₀ N₀ H).s)
        (idx / (paramsOf s₀ N₀ H).n₀ % 2 ^ deg (paramsOf s₀ N₀ H).s)) := by
    intro hi
    rw [hPL, sem_leafStages q _ hi c]
    simp only [Params.edLeaf]
    split_ifs with h
    · rfl
    · exact absurd hi h
  have hJ15v := sem_tbShiftInG (L := envOf A2) q rfl hM h14 hY [c]
  rw [← hJ15] at hJ15v
  have hJ16v : J16 = pairSer ((paramsOf s₀ N₀ H).edPair q idx) := by
    rw [hJ16, sem_tbShift (L := envOf (A2 ++ [J15]))
      (by rw [show 15 = A2.length + 0 by rw [hA2l], envOf_right]; exact hJ15v) [c]]
    rfl
  have hJ17v := sem_tbEdInG (L := envOf (A2 ++ [J15] ++ [J16]))
    (P := (paramsOf s₀ N₀ H).edPair q idx)
    (b := b) rfl hM
    (by rw [show 16 = (A2 ++ [J15]).length + 0 by simp [hA2l], envOf_right]; exact hJ16v) [c]
  rw [← hJ17] at hJ17v
  have hPEv : PE.getLastD [] = pairSer (tbLeaf (paramsOf s₀ N₀ H) q idx b) := by
    rw [hPE, hJ17v, sem_edStages]
    rfl
  have h24 :
      envOf (A2 ++ [J15] ++ [J16] ++ PE) 24 = pairSer (tbLeaf (paramsOf s₀ N₀ H) q idx b) := by
    rw [show 24 = (A2 ++ [J15] ++ [J16]).length + 7 by simp [hA2l], envOf_right, ← hPEv]
    exact getD_eq_getLastD PE 7 hPEl
  rw [hall, sem_tbFinG (L := envOf (A2 ++ [J15] ++ [J16] ++ PE)) rfl hM h24 [c]]

end Chain

section ItemSem

variable {H : CNF} {s₀ N₀ : ℕ}

theorem tb_getD_eq (j : ℕ) (hj : j < H.length) : H[j] = H.getD j [] :=
  (List.getD_eq_getElem _ _ hj).symm

theorem tb_hgl : (tbLay s₀ N₀ H).getD 0 0 = H.length := tb_gl (L := tbEnv s₀ N₀ H) rfl []

theorem tb_sem_r (c : ℕ) :
    tbR.sem (tbEnv s₀ N₀ H) [c] = (c - 1) % (tbLay s₀ N₀ H).length := by
  simp only [tbR, tbCm, sem_modE, sem_subE, Ex.sem, List.getD_cons_zero]
  rfl

theorem tb_sem_j (c : ℕ) :
    tbJ.sem (tbEnv s₀ N₀ H) [c] = (c - 1) / (tbLay s₀ N₀ H).length % H.length := by
  simp only [tbJ, tbCm, sem_modE, sem_divE, sem_subE, Ex.sem, List.getD_cons_zero]
  exact congrArg _ tb_hgl

theorem tb_sem_e (c : ℕ) :
    tbE.sem (tbEnv s₀ N₀ H) [c] = (c - 1) / (tbLay s₀ N₀ H).length / H.length := by
  simp only [tbE, tbCm, sem_divE, sem_subE, Ex.sem, List.getD_cons_zero]
  exact congrArg _ tb_hgl

theorem tb_sem_z (c : ℕ) : tbZ.sem (tbEnv s₀ N₀ H) [c] = if c = 0 then 1 else 0 := by
  simp only [tbZ, sem_eqE, Ex.sem, List.getD_cons_zero]

theorem tb_item_zero (q : Polynomial ℕ) :
    (composeLists (tbStages q) (tbLay s₀ N₀ H) 0).getLastD [] = tbHd q s₀ N₀ H := by
  rw [tb_chain q 0 (tb_rp_seg 0) (sem_tbMeta 0)]
  have hzr : tbZ.sem (tbEnv s₀ N₀ H) [0] = 1 := by rw [tb_sem_z]; rfl
  have hidx : tbIdx.sem (tbEnv s₀ N₀ H) [0] = 0 := by
    simp only [tbIdx, Ex.sem, hzr, one_ne_zero, ↓reduceIte]
  have hb : decide (tbB.sem (tbEnv s₀ N₀ H) [0] ≠ 0) = true := by
    simp only [tbB, Ex.sem, hzr, one_ne_zero, ↓reduceIte]
    rfl
  rw [hzr, hidx, hb]
  rfl

theorem tb_item_pos (q : Polynomial ℕ) (hH : H ≠ []) (c : ℕ) (hc0 : c ≠ 0) :
    (composeLists (tbStages q) (tbLay s₀ N₀ H) c).getLastD [] =
      tbCellG H (tbLf q s₀ N₀ H ((c - 1) / (tbLay s₀ N₀ H).length / H.length))
        ((c - 1) / (tbLay s₀ N₀ H).length % H.length) ((c - 1) % (tbLay s₀ N₀ H).length) := by
  rw [tb_chain q c (tb_rp_seg c) (sem_tbMeta c)]
  have hL : tbEnv s₀ N₀ H 0 = [] ++ serCNF H ++ paramsSer s₀ N₀ H := tb_lay_cnf
  have hHl : 0 < H.length := List.length_pos_iff.2 hH
  have hjlt : tbJ.sem (tbEnv s₀ N₀ H) [c] < H.length := by
    rw [tb_sem_j]
    exact Nat.mod_lt _ hHl
  obtain ⟨hcl, hlv, hlb⟩ := cl_facts hL tbJ [c] (b := .num 0) rfl hjlt
  rw [tb_getD_eq _ hjlt, tb_sem_j] at hcl hlv hlb
  have hz0 : tbZ.sem (tbEnv s₀ N₀ H) [c] = 0 := by
    rw [tb_sem_z]
    exact ite_eq_right hc0
  have hcl' : tbCl.sem (tbEnv s₀ N₀ H) [c] =
      (H.getD ((c - 1) / (tbLay s₀ N₀ H).length % H.length) []).length := hcl
  have hidx0 : tbIdx.sem (tbEnv s₀ N₀ H) [c] =
      tbE.sem (tbEnv s₀ N₀ H) [c] * (tbF 6).sem (tbEnv s₀ N₀ H) [c] +
        tbLv.sem (tbEnv s₀ N₀ H) [c] := by
    show (if tbZ.sem (tbEnv s₀ N₀ H) [c] = 0 then _ else _) = _
    rw [hz0]
    rfl
  have hb0 : tbB.sem (tbEnv s₀ N₀ H) [c] = tbLb.sem (tbEnv s₀ N₀ H) [c] := by
    show (if tbZ.sem (tbEnv s₀ N₀ H) [c] = 0 then _ else _) = _
    rw [hz0]
    rfl
  have hlv0 : tbLv.sem (tbEnv s₀ N₀ H) [c] = (tbEnv s₀ N₀ H 0).getD
      ((cposE 0 (.num 0) tbJ).sem (tbEnv s₀ N₀ H) [c] +
        (1 + 2 * tbR.sem (tbEnv s₀ N₀ H) [c])) 0 := rfl
  have hlb0 : tbLb.sem (tbEnv s₀ N₀ H) [c] = (tbEnv s₀ N₀ H 0).getD
      ((cposE 0 (.num 0) tbJ).sem (tbEnv s₀ N₀ H) [c] +
        (2 + 2 * tbR.sem (tbEnv s₀ N₀ H) [c])) 0 := rfl
  have hva0 : tbVa.sem (tbEnv s₀ N₀ H) [c] =
      if tbR.sem (tbEnv s₀ N₀ H) [c] < tbCl.sem (tbEnv s₀ N₀ H) [c] then 1 else 0 :=
    sem_ltE _ _ _ _
  have hhg : tbHg.sem (tbEnv s₀ N₀ H) [c] =
      (if tbJ.sem (tbEnv s₀ N₀ H) [c] = 0 then 1 else 0) *
        (if tbR.sem (tbEnv s₀ N₀ H) [c] = 0 then 1 else 0) := by
    simp only [tbHg, sem_mulE, sem_eqE, Ex.sem]
    rfl
  have hhc : tbHc.sem (tbEnv s₀ N₀ H) [c] =
      if tbR.sem (tbEnv s₀ N₀ H) [c] = 0 then 1 else 0 := by
    simp only [tbHc, sem_eqE, Ex.sem]
    rfl
  rw [hz0, ite_eq_left rfl, hva0, hhg, hhc, hidx0, hb0, hlv0, hlb0, hcl',
    tb_sem_e, tb_sem_r, tb_sem_j, sem_tbF rfl, tbP6]
  generalize hj : (c - 1) / (tbLay s₀ N₀ H).length % H.length = j at hlv hlb ⊢
  generalize hr : (c - 1) % (tbLay s₀ N₀ H).length = r
  generalize (c - 1) / (tbLay s₀ N₀ H).length / H.length = e
  unfold tbCellG
  by_cases hv : r < (H.getD j []).length
  · rw [hlv r hv, hlb r hv, ite_eq_left hv,
      ite_eq_right one_ne_zero, ite_eq_left hv]
    have hb : decide (bitNat ((H.getD j []).getD r (0, true)).2 ≠ 0) =
        ((H.getD j []).getD r (0, true)).2 := by
      cases ((H.getD j []).getD r (0, true)).2 <;> rfl
    rw [hb, tbLf_eq]
    congr 1
    by_cases h1 : j = 0 <;> by_cases h2 : r = 0 <;> simp [h1, h2]
  · rw [ite_eq_right hv, ite_eq_left rfl,
      ite_eq_right hv]

theorem tb_item (q : Polynomial ℕ) (hH : H ≠ []) (c : ℕ) :
    (composeLists (tbStages q) (tbLay s₀ N₀ H) c).getLastD [] =
      tbItemG H (tbLay s₀ N₀ H).length (tbHd q s₀ N₀ H) (tbLf q s₀ N₀ H) c := by
  by_cases hc0 : c = 0
  · subst hc0
    rw [tb_item_zero]
    rfl
  · rw [tb_item_pos q hH c hc0, tbItemG, ite_eq_right hc0]

end ItemSem

section Range

theorem tb_range_mul {α : Type} (a b : ℕ) (f : ℕ → List α) :
    (List.range (a * b)).flatMap f =
      (List.range a).flatMap (fun x => (List.range b).flatMap (fun y => f (x * b + y))) := by
  induction a with
  | zero => simp
  | succ a ih =>
      rw [Nat.succ_mul, List.range_add, List.flatMap_append, ih, List.range_succ,
        List.flatMap_append, List.flatMap_map]
      simp

theorem tb_range_cut {α : Type} (k M : ℕ) (hk : k ≤ M) (F : ℕ → List α) :
    (List.range M).flatMap (fun r => if r < k then F r else []) = (List.range k).flatMap F := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [List.range_add, List.flatMap_append, List.flatMap_map]
  have h1 : (List.range k).flatMap (fun r => if r < k then F r else []) =
      (List.range k).flatMap F :=
    List.flatMap_congr (fun r hr => ite_eq_left (List.mem_range.1 hr))
  have h2 : (List.range d).flatMap (fun y => if k + y < k then F (k + y) else []) = [] := by
    simp
  rw [h1, h2, List.append_nil]

theorem tb_range_head {α : Type} (k : ℕ) (hk : 0 < k) (a : α) (F : ℕ → List α) :
    (List.range k).flatMap (fun r => (if r = 0 then [a] else []) ++ F r) =
      a :: (List.range k).flatMap F := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_cons, List.flatMap_map,
    List.flatMap_map]
  simp

theorem tb_dm (M g x y z : ℕ) (hy : y < g) (hzr : z < M) :
    ((x * g + y) * M + z) % M = z ∧ ((x * g + y) * M + z) / M % g = y ∧
      ((x * g + y) * M + z) / M / g = x := by
  have hM : 0 < M := by omega
  have hg : 0 < g := by omega
  have e1 : ((x * g + y) * M + z) / M = x * g + y := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hM, Nat.div_eq_of_lt hzr, Nat.zero_add]
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hzr]
  · rw [e1, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy]
  · rw [e1, Nat.add_comm, Nat.add_mul_div_right _ _ hg, Nat.div_eq_of_lt hy, Nat.zero_add]

theorem tb_tabSer (f : ℕ × Bool → List ℕ) (G : CNF) (n₀ Q T : ℕ) :
    tabSer f (tabOf G n₀ Q T (fun i b => (i, b))) = (T * Q * Q) ::
      (List.range (T * Q * Q)).flatMap (fun e => G.length :: G.flatMap (fun cls =>
        cls.length :: cls.flatMap (fun l => f (e * n₀ + l.1, l.2)))) := by
  rw [tb_range_mul (T * Q) Q, tb_range_mul T Q]
  unfold tabSer
  rw [tabOf_length]
  congr 1
  simp [tabOf, List.flatMap_assoc, List.flatMap_map, leafIdx]

theorem tb_cells (H : CNF) (hne : [] ∉ H) (hH : H ≠ []) (M : ℕ)
    (hM : ∀ j < H.length, (H.getD j []).length ≤ M) (g : ℕ × Bool → List ℕ) :
    (List.range H.length).flatMap (fun j => (List.range M).flatMap (fun r => tbCellG H g j r)) =
      H.length :: H.flatMap (fun cls => cls.length :: cls.flatMap g) := by
  have hrow : ∀ j ∈ List.range H.length, (List.range M).flatMap (fun r => tbCellG H g j r) =
      (if j = 0 then [H.length] else []) ++ ((H.getD j []).length :: (H.getD j []).flatMap g) := by
    intro j hj
    rw [List.mem_range] at hj
    have hm : H.getD j [] ∈ H := by
      rw [List.getD_eq_getElem _ _ hj]
      exact List.getElem_mem hj
    have hlen : 0 < (H.getD j []).length :=
      List.length_pos_iff.2 (fun h => hne (h ▸ hm))
    unfold tbCellG
    rw [tb_range_cut _ _ (hM j hj), ← flatMap_range_getD (H.getD j []) (0, true) g]
    obtain ⟨k, hk⟩ : ∃ k, (H.getD j []).length = k + 1 :=
      ⟨_, (Nat.succ_pred_eq_of_pos hlen).symm⟩
    rw [hk, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_cons, List.flatMap_map,
      List.flatMap_map]
    simp [tbLit]
  rw [List.flatMap_congr hrow, tb_range_head _ (List.length_pos_iff.2 hH)]
  congr 1
  exact flatMap_range_getD H [] (fun cls => cls.length :: cls.flatMap g)

theorem tb_tail (H : CNF) (hne : [] ∉ H) (hH : H ≠ []) (M E : ℕ)
    (hM : ∀ j < H.length, (H.getD j []).length ≤ M) (hd : List ℕ)
    (G : ℕ → ℕ × Bool → List ℕ) :
    (List.range (E * H.length * M)).flatMap (fun c => tbItemG H M hd G (c + 1)) =
      (List.range E).flatMap (fun e => H.length :: H.flatMap (fun cls =>
        cls.length :: cls.flatMap (G e))) := by
  rw [tb_range_mul _ M, tb_range_mul _ H.length]
  refine List.flatMap_congr (fun x _ => ?_)
  rw [← tb_cells H hne hH M hM (G x)]
  refine List.flatMap_congr (fun y hy => List.flatMap_congr (fun z hzr => ?_))
  rw [List.mem_range] at hy hzr
  obtain ⟨d1, d2, d3⟩ := tb_dm _ _ x y z hy hzr
  rw [tbItemG, ite_eq_right (Nat.add_one_ne_zero _), Nat.add_sub_cancel, d1,
    d2, d3]

end Range

section Main

variable {H : CNF} {s₀ N₀ : ℕ}

def tbPre (q : Polynomial ℕ) (s₀ N₀ : ℕ) (H : CNF) :
    ℕ × ℕ × (Sampler × Sampler) × List (List (List (Sampler × Sampler))) :=
  ((paramsOf s₀ N₀ H).len, paramsOcc s₀ N₀ H, tbLeaf (paramsOf s₀ N₀ H) q 0 true,
    (leafTab s₀ N₀ H).map (List.map (List.map fun x => tbLeaf (paramsOf s₀ N₀ H) q x.1 x.2)))

theorem tb_cnt : tbCnt.sem (inL (tbLay s₀ N₀ H)) [] =
    (paramsOf s₀ N₀ H).rounds * 2 ^ deg (paramsOf s₀ N₀ H).s * 2 ^ deg (paramsOf s₀ N₀ H).s *
      H.length * (tbLay s₀ N₀ H).length + 1 := by
  have h0 : inL (tbLay s₀ N₀ H) 0 = tbLay s₀ N₀ H := rfl
  simp only [tbCnt, sem_addE, sem_mulE, sem_tbF h0, tbP8, tbP10, Ex.sem, h0, tb_hgl]
  omega

theorem tb_main (q : Polynomial ℕ) (hH : H ≠ []) (hne : [] ∉ H) :
    composeOut (tbStages q) tbCnt (tbLay s₀ N₀ H) = (tbPre q s₀ N₀ H).2.1 ::
      serTab ((tbPre q s₀ N₀ H).1, (tbPre q s₀ N₀ H).2.2.1, (tbPre q s₀ N₀ H).2.2.2) := by
  have hfun : (fun c => (composeLists (tbStages q) (tbLay s₀ N₀ H) c).getLastD []) =
      tbItemG H (tbLay s₀ N₀ H).length (tbHd q s₀ N₀ H) (tbLf q s₀ N₀ H) :=
    funext (tb_item q hH)
  have hM : ∀ j < H.length, (H.getD j []).length ≤ (tbLay s₀ N₀ H).length :=
    fun j hj => tb_cl_le j hj
  have hR : (tbPre q s₀ N₀ H).2.1 ::
      serTab ((tbPre q s₀ N₀ H).1, (tbPre q s₀ N₀ H).2.2.1, (tbPre q s₀ N₀ H).2.2.2) =
      tbHd q s₀ N₀ H ++ (List.range ((paramsOf s₀ N₀ H).rounds * 2 ^ deg (paramsOf s₀ N₀ H).s *
        2 ^ deg (paramsOf s₀ N₀ H).s)).flatMap (fun e => H.length :: H.flatMap (fun cls =>
          cls.length :: cls.flatMap (tbLf q s₀ N₀ H e))) := by
    rw [serTab_tabSer]
    simp only [tbPre, tabSer_map, leafTab, tb_tabSer, tbHd, tbLf_eq]
    simp
  rw [hR, composeOut, hfun, tb_cnt, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map,
    tbItemG, ite_eq_left rfl]
  congr 1
  exact tb_tail H hne hH _ _ hM _ _

theorem tb_fix_ne (G : CNF) : fixG G ≠ [] := by
  unfold fixG
  split_ifs with h
  · simp
  · exact fun e => h (Or.inl e)

theorem tb_fix_mem (G : CNF) : [] ∉ fixG G := by
  unfold fixG
  split_ifs with h
  · simp
  · exact fun e => h (Or.inr e)

theorem tb_fix_polyMap : PolyMap serCNF serCNF fixG :=
  (PolyMap.ite nilTest (PolyMap.const [[(0, true)]])
    (PolyMap.ite emptyTest (PolyMap.const [[(0, true)]]) PolyMap.id')).congr (fun G => by
      by_cases h1 : G = []
      · simp [fixG, h1]
      · by_cases h2 : [] ∈ G
        · simp [fixG, h1, h2]
        · simp [fixG, h1, h2])

theorem tb_final_eq (q : Polynomial ℕ) (s₀ N₀ : ℕ) (H : CNF) :
    ((tbPre q s₀ N₀ H).1, polar (tbPre q s₀ N₀ H).1 (polarExp (tbPre q s₀ N₀ H).2.1)
      (tbPre q s₀ N₀ H).2.2.1, tabMap (polar (tbPre q s₀ N₀ H).1
        (polarExp (tbPre q s₀ N₀ H).2.1)) (tbPre q s₀ N₀ H).2.2.2) = tabRed q s₀ N₀ H := by
  rw [tabRed_leafTab]
  simp only [tbPre, tabMap, List.map_map, Function.comp_def, leafPair, toSD_eq, tbLeaf]

end Main

section Gd

open Polynomial

theorem gd_tbO1E : tbO1E.Gd := gd_cposE 0 (gd_num 0) (gd_get 0 (gd_num 0))

theorem gd_tbF (k : ℕ) : (tbF k).Gd := gd_get 0 (gd_addE gd_tbO1E (gd_num k))

theorem gd_tbM (k : ℕ) : (tbM k).Gd := gd_get 1 (gd_num k)

theorem gd_tbCm : tbCm.Gd := by unfold tbCm; gdt

theorem gd_tbR : tbR.Gd := by unfold tbR; have := gd_tbCm; gdt

theorem gd_tbJ : tbJ.Gd := by unfold tbJ; have := gd_tbCm; gdt

theorem gd_tbE : tbE.Gd := by unfold tbE; have := gd_tbCm; gdt

theorem gd_tbCp : tbCp.Gd := gd_cposE 0 (gd_num 0) gd_tbJ

theorem gd_tbCl : tbCl.Gd := gd_get 0 gd_tbCp

theorem gd_tbLv : tbLv.Gd := by unfold tbLv; have := gd_tbCp; have := gd_tbR; gdt

theorem gd_tbLb : tbLb.Gd := by unfold tbLb; have := gd_tbCp; have := gd_tbR; gdt

theorem gd_tbZ : tbZ.Gd := by unfold tbZ; gdt

theorem gd_tbIdx : tbIdx.Gd := by
  unfold tbIdx
  have := gd_tbZ
  have := gd_tbE
  have := gd_tbF 6
  have := gd_tbLv
  gdt

theorem gd_tbB : tbB.Gd := by unfold tbB; have := gd_tbZ; have := gd_tbLb; gdt

theorem gd_tbTauE : tbTauE.Gd := by
  unfold tbTauE
  have := gd_tbIdx
  have := gd_tbF 6
  have := gd_tbF 10
  gdt

theorem gd_tbRp : tbRp.Gd :=
  gd_fold_add (gd_modE gd_tbTauE (gd_addE (gd_tbF 7) (gd_num 1))) (gd_addE gd_tbO1E (gd_num 12))
    gd_trStep (3 + X * (1 + 2 * X) + X) (fun V L β _ hL i _ a => by
      have := trStep_le L V i a β hL
      simpa using this)

theorem tb_bvd5 : (tbF 5).bvd = 0 := by decide

theorem tb_bvd7 : (tbF 7).bvd = 0 := by decide

theorem gd_tbSo : (randSumE (tbF 5) (tbF 7) tbTauE).Gd :=
  gd_randSumE (gd_tbF 5) (gd_tbF 7) gd_tbTauE
    (fun L β β' => by rw [Ex.sem_bvd _ tb_bvd5 L β, Ex.sem_bvd _ tb_bvd5 L β'])
    (fun L β β' => by rw [Ex.sem_bvd _ tb_bvd7 L β, Ex.sem_bvd _ tb_bvd7 L β'])

theorem gd_tbMetaG : tbMetaG.Gd := by
  unfold tbMetaG
  refine gd_genCat _ ?_
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
  have := gd_tbF 6
  have := gd_tbF 10
  have := gd_tbIdx
  exact ⟨ggd_push gd_tbZ, ggd_push (gd_ltE gd_tbR gd_tbCl),
    ggd_push (gd_mulE (gd_eqE gd_tbJ (gd_num 0)) (gd_eqE gd_tbR (gd_num 0))),
    ggd_push (gd_eqE gd_tbR (gd_num 0)), ggd_push gd_tbIdx, ggd_push (gd_boolE gd_tbB),
    ggd_push (by gdt), ggd_push (by gdt), ggd_push (by gdt), ggd_push gd_tbTauE, ggd_push gd_tbRp,
    ggd_push (gd_get 0 gd_tbRp), ggd_push (gd_cnfEndE gd_tbRp), ggd_push gd_tbSo,
    ggd_push (gd_get 0 (gd_num 0)), ggd_push gd_tbCl⟩

theorem gd_tbLeafInG : tbLeafInG.Gd := by
  unfold tbLeafInG
  refine gd_genCat _ ?_
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
  have hF := gd_tbF
  have hM := gd_tbM
  have := gd_tbO1E
  exact ⟨ggd_push (hF 0), ggd_push (hM 13), ggd_push (by gdt), ggd_push (by gdt),
    ggd_push (hF 4), ggd_push (hF 5), ggd_push (hF 10), ggd_push (hM 11), ggd_push (hM 6),
    ggd_push (hM 7), ggd_push (hM 8), ggd_push (gd_get 0 (hM 12)),
    gd_copyG 0 (by gdt) (by gdt), gd_copyG 0 (by gdt) (by gdt)⟩

theorem gd_tbShiftInG : tbShiftInG.Gd := by
  unfold tbShiftInG
  refine gd_genCat _ ?_
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨ggd_push (gd_tbF 0), ggd_push (gd_tbF 2),
    ggd_loop (gd_tbF 2) (ggd_push (gd_addE (gd_tbF 1) (gd_bv 0))), ggd_push (gd_tbF 3),
    ggd_ifz (gd_ltE (gd_tbM 6) (gd_tbM 11)) (gd_tbPush _) (gd_copyG 14 (gd_num 0) (gd_len 14))⟩

theorem gd_tbSplit : tbSplit.Gd := gd_samEndE 16 (gd_num 0)

theorem gd_tbEdInG : tbEdInG.Gd := by
  unfold tbEdInG
  refine gd_genCat _ ?_
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨ggd_push (gd_tbF 0), ggd_ifz (gd_tbM 5)
    (ggd_app (gd_copyG 16 gd_tbSplit (gd_subE (gd_len 16) gd_tbSplit))
      (gd_copyG 16 (gd_num 0) gd_tbSplit)) (gd_copyG 16 (gd_num 0) (gd_len 16))⟩

theorem gd_tbFinG : tbFinG.Gd := by
  unfold tbFinG
  refine ggd_ifz (gd_tbM 0) (ggd_ifz (gd_tbM 1) ggd_nil (gd_genCat _ ?_)) (gd_genCat _ ?_)
  · simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨ggd_ifz (gd_tbM 2) ggd_nil (ggd_push (gd_tbM 14)),
      ggd_ifz (gd_tbM 3) ggd_nil (ggd_push (gd_tbM 15)), gd_copyG 24 (gd_num 0) (gd_len 24)⟩
  · simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨ggd_push (gd_tbF 9), ggd_push (gd_tbF 0), gd_copyG 24 (gd_num 0) (gd_len 24),
      ggd_push (gd_mulE (gd_mulE (gd_tbF 8) (gd_tbF 10)) (gd_tbF 10))⟩

theorem gd_tbCnt : tbCnt.Gd := by
  unfold tbCnt
  have := gd_tbF 8
  have := gd_tbF 10
  gdt

theorem gd_tbStages (q : Polynomial ℕ) : ∀ g ∈ tbStages q, g.Gd := by
  intro g hg
  simp only [tbStages, List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil,
    or_false] at hg
  rcases hg with ((((rfl | rfl) | ⟨a, ha, rfl⟩) | (rfl | rfl | rfl)) | ⟨a, ha, rfl⟩) | rfl
  · exact Gen.gd_relist _ gd_tbMetaG
  · exact gd_tbLeafInG
  · exact Gen.gd_relist _ (gd_leafStages q a ha)
  · exact gd_tbShiftInG
  · exact Gen.gd_relist _ gd_entShiftG
  · exact gd_tbEdInG
  · exact Gen.gd_relist _ (gd_edStages a ha)
  · exact gd_tbFinG

end Gd

end B0016.Poly.TabAsm

namespace B0016.Poly

open B0016.Statements B0016

theorem tabRedG_polyMap (q : Polynomial ℕ) (s₀ N₀ : ℕ) :
    PolyMap serCNF serTab (tabRedG q s₀ N₀) := by
  have h1 : PolyMap serCNF (fun l : List ℕ => l) (fun G => TabAsm.tbLay s₀ N₀ (fixG G)) :=
    (TabAsm.tb_fix_polyMap.pair (TabAsm.tb_fix_polyMap.comp (params_polyMap s₀ N₀))).congr
      (fun _ => rfl)
  have h2 := h1.comp (compose_polyMap (TabAsm.tbStages q) (TabAsm.gd_tbStages q) TabAsm.tbCnt
    TabAsm.gd_tbCnt)
  have h3 : PolyMap serCNF
      (fun x : ℕ × ℕ × (Sampler × Sampler) × List (List (List (Sampler × Sampler))) =>
        x.2.1 :: serTab (x.1, x.2.2.1, x.2.2.2))
      (fun G => TabAsm.tbPre q s₀ N₀ (fixG G)) :=
    h2.congr (fun G => TabAsm.tb_main q (TabAsm.tb_fix_ne G) (TabAsm.tb_fix_mem G))
  exact (h3.comp polarTab_polyMap).congr
    (fun G => congrArg serTab (TabAsm.tb_final_eq q s₀ N₀ (fixG G)))

end B0016.Poly
