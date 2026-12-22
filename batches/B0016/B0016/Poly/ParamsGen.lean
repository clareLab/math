module

public import B0016.Poly.Oracle.Split
public import B0016.Poly.Reduction

@[expose] public section

namespace B0016.Poly

open B0016.Statements B0016

section Defs

def tabSer {α : Type} (f : α → List ℕ) (t : List (List (List α))) : List ℕ :=
  t.length :: t.flatMap fun cls => cls.length :: cls.flatMap fun lits =>
    lits.length :: lits.flatMap f

def leafTabSer (t : List (List (List (ℕ × Bool)))) : List ℕ :=
  tabSer (fun x : ℕ × Bool => [x.1, bitNat x.2]) t

def leafTab (s₀ N₀ : ℕ) (G : CNF) : List (List (List (ℕ × Bool))) :=
  tabOf G (paramsOf s₀ N₀ G).n₀ (2 ^ deg (paramsOf s₀ N₀ G).s) (paramsOf s₀ N₀ G).rounds
    (fun i b => (i, b))

def paramsOcc (s₀ N₀ : ℕ) (G : CNF) : ℕ :=
  (decodeFml G (paramsOf s₀ N₀ G).n₀ (2 ^ deg (paramsOf s₀ N₀ G).s)
    (paramsOf s₀ N₀ G).rounds).leaves.length

def paramsSer (s₀ N₀ : ℕ) (G : CNF) : List ℕ :=
  [(paramsOf s₀ N₀ G).len, (paramsOf s₀ N₀ G).base, (paramsOf s₀ N₀ G).jb, (paramsOf s₀ N₀ G).R,
    (paramsOf s₀ N₀ G).s, deg (paramsOf s₀ N₀ G).s, (paramsOf s₀ N₀ G).n₀, (paramsOf s₀ N₀ G).n,
    (paramsOf s₀ N₀ G).rounds, paramsOcc s₀ N₀ G, 2 ^ deg (paramsOf s₀ N₀ G).s] ++
    serRounds (roundList (paramsOf s₀ N₀ G).n (paramsOf s₀ N₀ G).F) ++ leafTabSer (leafTab s₀ N₀ G)

def clauseW (c : Clause) : ℕ := if c.length = 0 then 1 else c.length

def cnfW (G : CNF) : ℕ := if G.length = 0 then 1 else (G.map clauseW).sum

def sBase (s₀ N₀ : ℕ) : ℕ := max (max s₀ 2) (Nat.clog 2 N₀)

def jbOf (s vc n : ℕ) (F : CNF) : ℕ :=
  Nat.clog 2 (1000 * (roundCount n * 2 ^ deg (sV s n F) * 2 ^ deg (sV s n F) * vc + 1))

def clSer (n₀ q τ u v : ℕ) (c : Clause) : List ℕ :=
  c.length :: c.flatMap fun l => [leafIdx n₀ q τ u v l.1, bitNat l.2]

def entSer (n₀ q τ u v : ℕ) (G : CNF) : List ℕ :=
  G.length :: G.flatMap (clSer n₀ q τ u v)

def paramsOut (s : ℕ) (G : CNF) (vc n : ℕ) (F : CNF) (Z : List ℕ) : List ℕ :=
  [randOff (deg (sV s n F)) n F (roundCount n) + jbOf s vc n F,
    randOff (deg (sV s n F)) n F (roundCount n), jbOf s vc n F, 2 ^ jbOf s vc n F, sV s n F,
    deg (sV s n F), vc, n, roundCount n,
    roundCount n * 2 ^ deg (sV s n F) * 2 ^ deg (sV s n F) * cnfW G, 2 ^ deg (sV s n F)] ++
    Z ++ leafTabSer (tabOf G vc (2 ^ deg (sV s n F)) (roundCount n) (fun i b => (i, b)))

end Defs

section Prog

def JE (s : ℕ) : Ex := mulE (mulE (mulE TH (qH s)) (qH s)) (.get 0 vOE)

def jbE (s : ℕ) : Ex := clogE (mulE (.num 1000) (addE (JE s) (.num 1)))

def RE (s : ℕ) : Ex := cpowE (jbE s) (mulE (.num 2000) (addE (JE s) (.num 1)))

def clWE : Ex :=
  .ifz (.get 0 (cposE 0 (.num 0) (.bv 0))) (.num 1) (.get 0 (cposE 0 (.num 0) (.bv 0)))

def cnfWE : Ex :=
  .ifz (.get 0 (.num 0)) (.num 1) (.fold (.get 0 (.num 0)) (.num 0) (addE (.bv 1) clWE))

def occE (s : ℕ) : Ex := mulE (mulE (mulE TH (qH s)) (qH s)) cnfWE

def roundsG : Gen := .loop (subE (.len 0) tOE) (.push (.get 0 (addE tOE (.bv 0))))

def idxE : Ex :=
  addE (mulE (addE (mulE (addE (mulE (.bv 5) (.bv 8)) (.bv 4)) (.bv 8)) (.bv 3)) (.bv 7))
    (.get 0 (addE (.bv 1) (addE (.num 1) (mulE (.num 2) (.bv 0)))))

def litBE : Ex := .get 0 (addE (.bv 1) (addE (.num 2) (mulE (.num 2) (.bv 0))))

def litG : Gen := genCat [.push idxE, .push litBE]

def clsG : Gen :=
  .lett (cposE 0 (.num 0) (.bv 0)) (genCat [.push (.get 0 (.bv 0)), .loop (.get 0 (.bv 0)) litG])

def entG : Gen := genCat [.push (.get 0 (.num 0)), .loop (.get 0 (.num 0)) clsG]

def leafTabG (s : ℕ) : Gen :=
  .lett (qH s) (.lett (.get 0 vOE) (.lett TH (genCat [.push (mulE (mulE (.bv 0) (.bv 2)) (.bv 2)),
    .loop (.bv 0) (.loop (.bv 3) (.loop (.bv 4) entG))])))

def paramsG (s : ℕ) : Gen :=
  genCat [.push (addE (baseH s) (jbE s)), .push (baseH s), .push (jbE s), .push (RE s),
    .push (sH s), .push (dH s), .push (.get 0 vOE), .push nH, .push TH, .push (occE s),
    .push (qH s), roundsG, leafTabG s]

def nilW : Gen := genCat [.loop (.len 0) (.push (.get 0 (.bv 0))), .push (.num 0)]

end Prog

section Gd

open Polynomial

theorem gd_JE (s : ℕ) : (JE s).Gd := by
  unfold JE; have := gd_TH; have := gd_qH s; have := gd_vOE; gdt

theorem gd_jbE (s : ℕ) : (jbE s).Gd := by
  unfold jbE; have := gd_JE s; exact gd_clogE (by gdt)

theorem gd_RE (s : ℕ) : (RE s).Gd :=
  gd_cpowE (gd_jbE s) (gd_mulE (gd_num _) (gd_addE (gd_JE s) (gd_num 1)))

theorem gd_clWE : clWE.Gd := by
  unfold clWE
  have := gd_cposE 0 (b := .num 0) (c := .bv 0) (gd_num 0) (gd_bv 0)
  gdt

theorem ite_zero_le (w V : ℕ) (h : w ≤ V) : (if w = 0 then 1 else w) ≤ V + 1 := by
  split_ifs <;> omega

theorem gd_cnfWE : cnfWE.Gd := by
  unfold cnfWE
  have hc := gd_clWE
  refine gd_ifz (by gdt) (gd_num 1) (gd_fold_add (by gdt) (gd_num 0) (by gdt) (X + 1)
    (fun V L β _ hL i _ a => ?_))
  have hg := le_trans (getD_le_enc (L 0) ((cposE 0 (.num 0) (.bv 0)).sem L (i :: a :: β)))
    (hL 0)
  have hw : clWE.sem L (i :: a :: β) ≤ V + 1 := by
    simp only [clWE, Ex.sem]
    exact ite_zero_le _ _ hg
  simp only [sem_addE, Ex.sem, List.getD_cons_succ, List.getD_cons_zero, eval_add, eval_X,
    eval_one]
  omega

theorem gd_occE (s : ℕ) : (occE s).Gd := by
  unfold occE; have := gd_TH; have := gd_qH s; have := gd_cnfWE; gdt

theorem gd_roundsG : roundsG.Gd := by
  unfold roundsG; have := gd_tOE; exact ggd_loop (by gdt) (ggd_push (by gdt))

theorem gd_litG : litG.Gd := by
  unfold litG idxE litBE
  refine gd_genCat _ ?_
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨ggd_push (by gdt), ggd_push (by gdt)⟩

theorem gd_clsG : clsG.Gd := by
  unfold clsG
  refine ggd_lett (gd_cposE 0 (gd_num 0) (gd_bv 0)) (gd_genCat _ ?_)
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨ggd_push (by gdt), ggd_loop (by gdt) gd_litG⟩

theorem gd_entG : entG.Gd := by
  unfold entG
  refine gd_genCat _ ?_
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨ggd_push (by gdt), ggd_loop (by gdt) gd_clsG⟩

theorem gd_leafTabG (s : ℕ) : (leafTabG s).Gd := by
  unfold leafTabG
  have := gd_vOE
  refine ggd_lett (gd_qH s) (ggd_lett (by gdt) (ggd_lett gd_TH (gd_genCat _ ?_)))
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨ggd_push (by gdt), ggd_loop (gd_bv 0) (ggd_loop (gd_bv 3) (ggd_loop (gd_bv 4)
    gd_entG))⟩

theorem gd_paramsG (s : ℕ) : (paramsG s).Gd := by
  unfold paramsG
  refine gd_genCat _ ?_
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
  have := gd_vOE
  exact ⟨ggd_push (gd_addE (gd_baseH s) (gd_jbE s)), ggd_push (gd_baseH s), ggd_push (gd_jbE s),
    ggd_push (gd_RE s), ggd_push (gd_sH s), ggd_push (gd_dH s), ggd_push (by gdt),
    ggd_push gd_nH, ggd_push gd_TH, ggd_push (gd_occE s), ggd_push (gd_qH s), gd_roundsG,
    gd_leafTabG s⟩

theorem gd_nilW : nilW.Gd := by
  unfold nilW
  refine gd_genCat _ ?_
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨ggd_loop (gd_len 0) (ggd_push (by gdt)), ggd_push (gd_num 0)⟩

end Gd

section Leaves

theorem bal_leaves (op : Fml → Fml → Fml) (hop : ∀ a b, (op a b).leaves = a.leaves ++ b.leaves) :
    ∀ (f : ℕ) (l : List Fml), l.length ≤ f → l ≠ [] →
      (Fml.bal op f l).leaves = l.flatMap Fml.leaves
  | 0, l, h, hne => absurd (List.length_eq_zero_iff.1 (by omega)) hne
  | _ + 1, [], _, hne => absurd rfl hne
  | _ + 1, [a], _, _ => by simp [Fml.bal]
  | f + 1, a :: b :: rest, h, _ => by
      have ht := bal_leaves op hop f ((a :: b :: rest).take ((a :: b :: rest).length / 2))
        (by simp only [List.length_take, List.length_cons] at h ⊢; omega)
        (by simp)
      have hd := bal_leaves op hop f ((a :: b :: rest).drop ((a :: b :: rest).length / 2))
        (by simp only [List.length_drop, List.length_cons] at h ⊢; omega)
        (by
          intro e
          have := congrArg List.length e
          simp only [List.length_drop, List.length_cons, List.length_nil] at this
          omega)
      have e : Fml.bal op (f + 1) (a :: b :: rest) =
          op (Fml.bal op f ((a :: b :: rest).take ((a :: b :: rest).length / 2)))
            (Fml.bal op f ((a :: b :: rest).drop ((a :: b :: rest).length / 2))) := rfl
      rw [e, hop, ht, hd, ← List.flatMap_append, List.take_append_drop]

theorem length_flatMap_eq {α β : Type} (f : α → List β) (k : ℕ) :
    ∀ l : List α, (∀ a ∈ l, (f a).length = k) → (l.flatMap f).length = l.length * k
  | [], _ => by simp
  | a :: l, h => by
      rw [List.flatMap_cons, List.length_append, h a (by simp),
        length_flatMap_eq f k l (fun x hx => h x (by simp [hx])), List.length_cons]
      ring

theorem tabOf_length {α : Type} (G : CNF) (n q T : ℕ) (leaf : ℕ → Bool → α) :
    (tabOf G n q T leaf).length = T * q * q := by
  unfold tabOf
  rw [length_flatMap_eq _ (q * q) _ (fun τ _ => by
    rw [length_flatMap_eq _ q _ (fun u _ => by simp)]
    simp)]
  simp [Nat.mul_assoc]

theorem ors_leaves (l : List Fml) (h : l ≠ []) : (Fml.ors l).leaves = l.flatMap Fml.leaves :=
  bal_leaves .or (fun _ _ => rfl) _ _ le_rfl h

theorem ands_leaves (l : List Fml) (h : l ≠ []) : (Fml.ands l).leaves = l.flatMap Fml.leaves :=
  bal_leaves .and (fun _ _ => rfl) _ _ le_rfl h

theorem leaves_ors_lits (c : Clause) (g : ℕ → ℕ) :
    (Fml.ors (c.map fun l => Fml.lit (g l.1) l.2)).leaves.length = clauseW c := by
  by_cases hc : c = []
  · subst hc
    rfl
  · rw [ors_leaves _ (by simpa using hc), length_flatMap_eq _ 1 _ (fun a ha => by
      obtain ⟨l, _, rfl⟩ := List.mem_map.1 ha
      rfl)]
    have : c.length ≠ 0 := fun h => hc (List.length_eq_zero_iff.1 h)
    simp [clauseW, this]

theorem leaves_item (G : CNF) (g : ℕ → ℕ) :
    (Fml.ands ((G.map fun c => c.map fun l => Fml.lit (g l.1) l.2).map Fml.ors)).leaves.length =
      cnfW G := by
  by_cases hG : G = []
  · subst hG
    rfl
  · have hne : (G.map fun c => c.map fun l => Fml.lit (g l.1) l.2).map Fml.ors ≠ [] := by
      simpa using hG
    rw [ands_leaves _ hne, List.length_flatMap]
    have : G.length ≠ 0 := fun h => hG (List.length_eq_zero_iff.1 h)
    simp only [cnfW, this, ite_false, List.map_map]
    congr 1
    apply List.map_congr_left
    intro c _
    exact leaves_ors_lits c g

theorem leaves_decode (G : CNF) (n q T : ℕ) (hT : 0 < T) (hq : 0 < q) :
    (decodeFml G n q T).leaves.length = T * q * q * cnfW G := by
  rw [decode_tab]
  have hl : ((tabOf G n q T Fml.lit).map fun cls => Fml.ands (cls.map Fml.ors)).length =
      T * q * q := by
    rw [List.length_map, tabOf_length]
  have hne : ((tabOf G n q T Fml.lit).map fun cls => Fml.ands (cls.map Fml.ors)) ≠ [] := by
    intro e
    rw [e, List.length_nil] at hl
    have : 0 < T * q * q := Nat.mul_pos (Nat.mul_pos hT hq) hq
    omega
  have hall : ∀ a ∈ (tabOf G n q T Fml.lit).map (fun cls => Fml.ands (cls.map Fml.ors)),
      a.leaves.length = cnfW G := by
    intro a ha
    simp only [tabOf, List.mem_map, List.mem_flatMap, List.mem_range] at ha
    obtain ⟨cls, ⟨τ, _, u, _, v, _, rfl⟩, rfl⟩ := ha
    exact leaves_item G (fun i => leafIdx n q τ u v i)
  rw [ors_leaves _ hne, length_flatMap_eq _ (cnfW G) _ hall, hl]

end Leaves

section Sem

theorem tail_copy (K P Z : List ℕ) (hK : K = P ++ Z) :
    (List.range (K.length - P.length)).flatMap (fun i => [K.getD (P.length + i) 0]) = Z := by
  subst hK
  rw [List.length_append, Nat.add_sub_cancel_left]
  exact copy_range (P ++ Z) Z P.length (fun j hj => by simpa using getD_split P Z [] j hj)

variable {L : ℕ → List ℕ} {G : CNF} {post : List ℕ}

theorem clause_sem (hL0 : L 0 = serCNF G ++ post) (c : ℕ) (hc : c < G.length)
    (v u τ T n₀ q : ℕ) (β : List ℕ) :
    clsG.sem L (c :: v :: u :: τ :: T :: n₀ :: q :: β) = clSer n₀ q τ u v (G.getD c []) := by
  have hL' : L 0 = [] ++ serCNF G ++ post := by rw [hL0, List.nil_append]
  obtain ⟨h1, h2, h3⟩ := cl_facts hL' (.bv 0) (c :: v :: u :: τ :: T :: n₀ :: q :: β)
    (b := .num 0) rfl (by simpa [Ex.sem] using hc)
  simp only [Ex.sem, List.getD_cons_zero] at h1 h2 h3
  rw [List.getD_eq_getElem _ _ hc]
  generalize hp : (cposE 0 (.num 0) (.bv 0)).sem L (c :: v :: u :: τ :: T :: n₀ :: q :: β) = p
    at h1 h2 h3
  simp only [clsG, litG, idxE, litBE, Gen.sem, sem_genCat, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, Ex.sem, sem_addE, sem_mulE, List.getD_cons_zero,
    List.getD_cons_succ, hp, h1, clSer]
  rw [← flatMap_range_getD G[c] (0, true)]
  refine congrArg _ (List.flatMap_congr (fun j hj => ?_))
  rw [List.mem_range] at hj
  rw [h2 j hj, h3 j hj]
  simp only [List.cons_append, List.nil_append, leafIdx]

theorem entry_sem (hL0 : L 0 = serCNF G ++ post) (v u τ T n₀ q : ℕ) (β : List ℕ) :
    entG.sem L (v :: u :: τ :: T :: n₀ :: q :: β) = entSer n₀ q τ u v G := by
  have hc : (L 0).getD 0 0 = G.length := by
    have := lay_count [] post G
    rw [List.nil_append] at this
    rw [hL0]
    exact this
  simp only [entG, Gen.sem, sem_genCat, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    Ex.sem, hc, entSer, List.cons_append, List.nil_append]
  rw [← flatMap_range_getD G []]
  refine congrArg _ (List.flatMap_congr (fun c hc' => ?_))
  rw [List.mem_range] at hc'
  exact clause_sem hL0 c hc' v u τ T n₀ q β

theorem leafTabSer_tabOf (n₀ q T : ℕ) :
    leafTabSer (tabOf G n₀ q T (fun i b => (i, b))) =
      (T * q * q) :: (List.range T).flatMap (fun τ => (List.range q).flatMap (fun u =>
        (List.range q).flatMap (fun v => entSer n₀ q τ u v G))) := by
  unfold leafTabSer tabSer
  rw [tabOf_length]
  congr 1
  simp [tabOf, List.flatMap_assoc, List.flatMap_map, entSer]
  rfl

end Sem

section HeadSem

variable {L : ℕ → List ℕ} {G : CNF} {r : Word} {vc n : ℕ} {C F : CNF} {Z : List ℕ}
variable (hL : L 0 = A2gen G r vc C n F Z)
include hL

theorem vc_sem (β : List ℕ) : (Ex.get 0 vOE).sem L β = vc := by
  simp only [Ex.sem, hs_vO hL, hs_vc hL]

theorem JE_sem (s : ℕ) (β : List ℕ) :
    (JE s).sem L β = roundCount n * 2 ^ deg (sV s n F) * 2 ^ deg (sV s n F) * vc := by
  simp only [JE, sem_mulE, hs_T hL, hs_q hL, vc_sem hL]

theorem jbE_sem (s : ℕ) (β : List ℕ) : (jbE s).sem L β = jbOf s vc n F := by
  simp only [jbE, clogE_sem, sem_mulE, sem_addE, Ex.sem, JE_sem hL, jbOf]

theorem RE_sem (s : ℕ) (β : List ℕ) : (RE s).sem L β = 2 ^ jbOf s vc n F := by
  simp only [RE, sem_cpowE, jbE_sem hL, sem_mulE, sem_addE, Ex.sem, JE_sem hL]
  rw [min_eq_left]
  have h := two_pow_clog_le (1000 * (roundCount n * 2 ^ deg (sV s n F) * 2 ^ deg (sV s n F) *
    vc + 1)) (by omega)
  exact h.trans (le_of_eq (by ring))

theorem cnfWE_sem (β : List ℕ) : cnfWE.sem L β = cnfW G := by
  have hL' : L 0 = [] ++ serCNF G ++ (serBits r ++ (vc :: serCNF C) ++ (n :: serCNF F) ++ Z) := by
    rw [hL]; simp [A2gen]
  have e : ∀ i < G.length, ∀ a, (addE (.bv 1) clWE).sem L (i :: a :: β) =
      a + clauseW (G.getD i []) := by
    intro i hi a
    have hf := (cl_facts hL' (.bv 0) (i :: a :: β) (b := .num 0) rfl
      (by simpa [Ex.sem] using hi)).1
    simp only [Ex.sem, List.getD_cons_zero] at hf
    simp only [clWE, sem_addE, Ex.sem, List.getD_cons_succ, List.getD_cons_zero, hf,
      List.getD_eq_getElem _ _ hi, clauseW]
  simp only [cnfWE, Ex.sem, hs_cnt hL]
  rw [dfold_congr _ _ _ e, dfold_sum, zero_add, sum_range_getD G [] clauseW, cnfW]

theorem occE_sem (s : ℕ) (β : List ℕ) :
    (occE s).sem L β = roundCount n * 2 ^ deg (sV s n F) * 2 ^ deg (sV s n F) * cnfW G := by
  simp only [occE, sem_mulE, hs_T hL, hs_q hL, cnfWE_sem hL]

theorem roundsG_sem (β : List ℕ) : roundsG.sem L β = Z := by
  have hP : (serCNF G ++ serBits r ++ (vc :: serCNF C) ++ (n :: serCNF F)).length =
      (serCNF G).length + 1 + r.length + 1 + (serCNF C).length + 1 + (serCNF F).length := by
    simp [serBits]
    omega
  have hK : L 0 = (serCNF G ++ serBits r ++ (vc :: serCNF C) ++ (n :: serCNF F)) ++ Z := by
    rw [hL]; rfl
  simp only [roundsG, Gen.sem, Ex.sem, sem_subE, sem_addE, hs_tO hL, List.getD_cons_zero]
  rw [← hP]
  exact tail_copy _ _ _ hK

theorem leafTabG_sem (s : ℕ) :
    (leafTabG s).sem L [] =
      leafTabSer (tabOf G vc (2 ^ deg (sV s n F)) (roundCount n) (fun i b => (i, b))) := by
  have hL0 : L 0 = serCNF G ++ (serBits r ++ (vc :: serCNF C) ++ (n :: serCNF F) ++ Z) := by
    rw [hL]; simp [A2gen]
  simp only [leafTabG, Gen.sem, hs_q hL, hs_vO hL, hs_vc hL, hs_T hL, sem_genCat, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, sem_mulE, Ex.sem, List.getD_cons_zero,
    List.getD_cons_succ, entry_sem hL0, leafTabSer_tabOf, List.cons_append, List.nil_append]

theorem paramsG_sem (s : ℕ) : (paramsG s).sem L [] = paramsOut s G vc n F Z := by
  simp only [paramsG, sem_genCat, List.flatMap_cons, List.flatMap_nil, List.append_nil, Gen.sem,
    sem_addE, hs_base hL, jbE_sem hL, RE_sem hL, hs_s hL, hs_d hL, vc_sem hL, hs_n hL, hs_T hL,
    occE_sem hL, hs_q hL, roundsG_sem hL, leafTabG_sem hL, paramsOut, List.cons_append,
    List.nil_append]

end HeadSem

section Params

theorem paramsOf_eq (s₀ N₀ : ℕ) (G : CNF) :
    paramsOf s₀ N₀ G = ⟨sV (sBase s₀ N₀) (norm3 G).1 (norm3 G).2, varCount G, (norm3 G).1,
      (norm3 G).2, roundCount (norm3 G).1,
      randOff (deg (sV (sBase s₀ N₀) (norm3 G).1 (norm3 G).2)) (norm3 G).1 (norm3 G).2
        (roundCount (norm3 G).1),
      jbOf (sBase s₀ N₀) (varCount G) (norm3 G).1 (norm3 G).2,
      2 ^ jbOf (sBase s₀ N₀) (varCount G) (norm3 G).1 (norm3 G).2⟩ := by
  have h : max (max (max s₀ 2) (Nat.clog 2 N₀)) 2 = max (max s₀ 2) (Nat.clog 2 N₀) :=
    max_eq_left (le_trans (le_max_right _ _) (le_max_left _ _))
  simp only [paramsOf, sOf, sV, topV, sBase, jbOf, h, Nat.log_pow (by norm_num : 1 < 2)]

theorem paramsOcc_eq (s₀ N₀ : ℕ) (G : CNF) :
    paramsOcc s₀ N₀ G = (paramsOf s₀ N₀ G).rounds * 2 ^ deg (paramsOf s₀ N₀ G).s *
      2 ^ deg (paramsOf s₀ N₀ G).s * cnfW G :=
  leaves_decode G _ _ _ (by rw [paramsOf_eq]; simp [roundCount]) (Nat.two_pow_pos _)

theorem paramsOut_eq (s₀ N₀ : ℕ) (G : CNF) :
    paramsOut (sBase s₀ N₀) G (varCount G) (norm3 G).1 (norm3 G).2
      (serRounds (roundList (norm3 G).1 (norm3 G).2)) = paramsSer s₀ N₀ G := by
  rw [paramsSer, paramsOcc_eq, Params.len, leafTab, paramsOf_eq]
  rfl

theorem nilW_sem (G : CNF) : nilW.sem (inL (serCNF G)) [] = oracleIn (G, []) := by
  have := copy_range (serCNF G) (serCNF G) 0 (fun j _ => by rw [zero_add])
  simp only [nilW, sem_genCat, List.flatMap_cons, List.flatMap_nil, List.append_nil, Gen.sem,
    Ex.sem, inL, ite_true, List.getD_cons_zero, oracleIn, serBits, List.length_nil, List.map_nil]
  simpa using this

theorem params_polyMap (s₀ N₀ : ℕ) : PolyMap serCNF (fun l : List ℕ => l) (paramsSer s₀ N₀) := by
  have h1 : PolyMap serCNF oracleIn (fun G : CNF => (G, ([] : Word))) :=
    PolyMap.of_gd nilW gd_nilW nilW_sem
  have h3 : PolyMap preSer (fun l : List ℕ => l)
      (fun y : (CNF × Word) × ((ℕ × CNF) × ((ℕ × CNF) × List (ℕ × CNF × List ℕ))) =>
        paramsOut (sBase s₀ N₀) y.1.1 y.2.1.1 y.2.2.1.1 y.2.2.1.2 (serRounds y.2.2.2)) :=
    PolyMap.of_gd (paramsG (sBase s₀ N₀)) (gd_paramsG _) (fun y =>
      paramsG_sem (r := y.1.2) (C := y.2.1.2) (by simp [inL, preSer_eq, A2ser]) _)
  exact ((h1.comp (pre_polyMap split_poly)).comp h3).congr (fun G => paramsOut_eq s₀ N₀ G)

theorem tabRed_leafTab (q : Polynomial ℕ) (s₀ N₀ : ℕ) (G : CNF) :
    tabRed q s₀ N₀ G = ((paramsOf s₀ N₀ G).len,
      leafPair (paramsOf s₀ N₀ G) q (paramsOcc s₀ N₀ G) 0 true,
      (leafTab s₀ N₀ G).map (List.map (List.map fun x =>
        leafPair (paramsOf s₀ N₀ G) q (paramsOcc s₀ N₀ G) x.1 x.2))) := by
  simp only [tabRed, leafTab, paramsOcc, tabOf, List.map_flatMap, List.map_map, Function.comp_def]

theorem tabSer_map {α β : Type} (f : β → List ℕ) (g : α → β) (t : List (List (List α))) :
    tabSer f (t.map (List.map (List.map g))) = tabSer (fun x => f (g x)) t := by
  simp [tabSer, List.flatMap_map]

theorem serTab_tabSer (x : ℕ × (Sampler × Sampler) × List (List (List (Sampler × Sampler)))) :
    serTab x = x.1 :: pairSer x.2.1 ++ tabSer pairSer x.2.2 := rfl

end Params

end B0016.Poly
