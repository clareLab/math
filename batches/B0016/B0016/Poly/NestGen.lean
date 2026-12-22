module

public import B0016.Poly.PolarGen

@[expose] public section

namespace B0016.Poly

open B0016.Statements B0016

namespace NestTab

open B0016.Poly.PolarTab

section Tree

inductive Tr : Type
  | lf (T : Sampler × Sampler)
  | dd
  | nd (o : ℕ) (a b : Tr)

def opT (k o : ℕ) (P Q : Sampler × Sampler) : Sampler × Sampler :=
  if o = 2 then orS k P Q else andS k P Q

def Tr.val (k : ℕ) (d : Sampler × Sampler) : Tr → Sampler × Sampler
  | .lf T => T
  | .dd => d
  | .nd o a b => opT k o (a.val k d) (b.val k d)

def Tr.code : Tr → List ℕ
  | .lf T => 0 :: pairSer T
  | .dd => [1]
  | .nd o a b => a.code ++ b.code ++ [o]

def Tr.steps : Tr → ℕ
  | .lf _ => 1
  | .dd => 1
  | .nd _ a b => a.steps + b.steps + 1

def balT (o : ℕ) : ℕ → List Tr → Tr
  | 0, _ => .dd
  | f + 1, l =>
    match l with
    | [] => .dd
    | [a] => a
    | _ => .nd o (balT o f (l.take (l.length / 2))) (balT o f (l.drop (l.length / 2)))

def litsT (lits : List (Sampler × Sampler)) : Tr := balT 2 lits.length (lits.map .lf)

def clsT (cls : List (List (Sampler × Sampler))) : Tr := balT 3 cls.length (cls.map litsT)

def nestT (t : List (List (List (Sampler × Sampler)))) : Tr := balT 2 t.length (t.map clsT)

theorem balT_split (o f : ℕ) (l : List Tr) (hl : 2 ≤ l.length) :
    balT o (f + 1) l =
      .nd o (balT o f (l.take (l.length / 2))) (balT o f (l.drop (l.length / 2))) := by
  match l, hl with
  | _ :: _ :: _, _ => rfl

theorem balT_nil (o f : ℕ) : balT o f [] = .dd := by
  cases f <;> rfl

theorem val_balT (k o : ℕ) (d : Sampler × Sampler) :
    ∀ f l, (balT o f l).val k d = balS (opT k o) d f (l.map (Tr.val k d))
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | _ + 1, [_] => rfl
  | f + 1, a :: b :: rest => by
      have ih := val_balT k o d f
      simp only [balT, balS, Tr.val, ih, List.map_take, List.map_drop, List.length_map,
        List.map_cons, List.length_cons]

theorem opT_or (k : ℕ) : opT k 2 = orS k := by
  funext P Q
  simp [opT]

theorem opT_and (k : ℕ) : opT k 3 = andS k := by
  funext P Q
  simp [opT]

theorem map_val_lf (k : ℕ) (d : Sampler × Sampler) :
    ∀ lits : List (Sampler × Sampler), (lits.map Tr.lf).map (Tr.val k d) = lits
  | [] => rfl
  | T :: lits => by
      simp only [List.map_cons, Tr.val, map_val_lf k d lits]

theorem val_litsT (k : ℕ) (d : Sampler × Sampler) (lits : List (Sampler × Sampler)) :
    (litsT lits).val k d = balS (orS k) d lits.length lits := by
  rw [litsT, val_balT, opT_or, map_val_lf]

theorem val_clsT (k : ℕ) (d : Sampler × Sampler) (cls : List (List (Sampler × Sampler))) :
    (clsT cls).val k d =
      balS (andS k) d cls.length (cls.map fun lits => balS (orS k) d lits.length lits) := by
  rw [clsT, val_balT, opT_and, List.map_map]
  congr 1
  apply List.map_congr_left
  intro lits _
  exact val_litsT k d lits

theorem val_nestT (k : ℕ) (d : Sampler × Sampler) (t : List (List (List (Sampler × Sampler)))) :
    (nestT t).val k d = nest k d t := by
  rw [nestT, val_balT, opT_or, List.map_map, nest]
  congr 1
  apply List.map_congr_left
  intro cls _
  exact val_clsT k d cls

theorem code_ne : ∀ x : Tr, 1 ≤ x.code.length
  | .lf _ => by simp [Tr.code]
  | .dd => by simp [Tr.code]
  | .nd _ a _ => by
      have := code_ne a
      simp only [Tr.code, List.length_append, List.length_singleton]
      omega

theorem steps_pos : ∀ x : Tr, 1 ≤ x.steps
  | .lf _ => le_rfl
  | .dd => le_rfl
  | .nd _ _ _ => by simp [Tr.steps]

theorem steps_le : ∀ x : Tr, x.steps ≤ x.code.length
  | .lf _ => by simp [Tr.steps, Tr.code]
  | .dd => by simp [Tr.steps, Tr.code]
  | .nd _ a b => by
      have h1 := steps_le a
      have h2 := steps_le b
      simp only [Tr.steps, Tr.code, List.length_append, List.length_singleton]
      omega

theorem balT_ind (P : Tr → Prop) (o : ℕ) (hd : P .dd) (hn : ∀ a b, P a → P b → P (.nd o a b)) :
    ∀ f l, (∀ x ∈ l, P x) → P (balT o f l)
  | 0, _, _ => hd
  | _ + 1, [], _ => hd
  | _ + 1, [a], h => h a (by simp)
  | f + 1, a :: b :: rest, h => by
      rw [balT_split o f _ (by simp)]
      exact hn _ _ (balT_ind P o hd hn f _ (fun x hx => h x (List.mem_of_mem_take hx)))
        (balT_ind P o hd hn f _ (fun x hx => h x (List.mem_of_mem_drop hx)))

end Tree

section Close

def descF (x : ℕ × ℕ) : ℕ × ℕ :=
  if x.2 ≤ 1 then x else if x.1 < x.2 / 2 then (x.1, x.2 / 2) else (x.1 - x.2 / 2, x.2 - x.2 / 2)

def cndF (x : ℕ × ℕ) : ℕ := if 2 ≤ x.2 ∧ x.1 + 1 = x.2 then 1 else 0

def closeN (r n : ℕ) : ℕ := ((List.range n).map fun j => cndF (descF^[j] (r, n))).sum

theorem descF_len (x : ℕ × ℕ) : (descF x).2 ≤ 1 ∨ (descF x).2 + 1 ≤ x.2 := by
  unfold descF
  split_ifs <;> (try dsimp only) <;> omega

theorem iter_len : ∀ (j : ℕ) (x : ℕ × ℕ), (descF^[j] x).2 ≤ 1 ∨ (descF^[j] x).2 + j ≤ x.2
  | 0, x => Or.inr (by simp)
  | j + 1, x => by
      rw [Function.iterate_succ_apply]
      have h1 := iter_len j (descF x)
      have h2 := descF_len x
      omega

theorem cnd_late (r n j : ℕ) (hj : n ≤ j + 1) : cndF (descF^[j] (r, n)) = 0 := by
  have h := iter_len j (r, n)
  dsimp only at h
  unfold cndF
  split_ifs with hc
  · omega
  · rfl

theorem sum_stop (F : ℕ → ℕ) (n : ℕ) (h : ∀ j, n ≤ j → F j = 0) :
    ∀ d, ((List.range (n + d)).map F).sum = ((List.range n).map F).sum
  | 0 => rfl
  | d + 1 => by
      rw [← Nat.add_assoc, List.range_succ, List.map_append, List.sum_append, sum_stop F n h d,
        List.map_singleton, List.sum_singleton, h (n + d) (by omega), Nat.add_zero]

theorem closeN_ext (r n N : ℕ) (hN : n - 1 ≤ N) :
    ((List.range N).map fun j => cndF (descF^[j] (r, n))).sum = closeN r n := by
  have h : ∀ j, n - 1 ≤ j → cndF (descF^[j] (r, n)) = 0 := fun j hj => cnd_late r n j (by omega)
  have e1 := sum_stop _ (n - 1) h (N - (n - 1))
  have e2 := sum_stop _ (n - 1) h (n - (n - 1))
  rw [Nat.add_sub_cancel' hN] at e1
  rw [Nat.add_sub_cancel' (Nat.sub_le n 1)] at e2
  rw [closeN, e1, e2]

theorem closeN_step (r n : ℕ) (hn : 2 ≤ n) :
    closeN r n = (if r + 1 = n then 1 else 0) + closeN (descF (r, n)).1 (descF (r, n)).2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hl := descF_len (r, m + 1)
  dsimp only at hl
  have h0 : cndF (descF^[0] (r, m + 1)) = if r + 1 = m + 1 then 1 else 0 := by
    show (if 2 ≤ m + 1 ∧ r + 1 = m + 1 then 1 else 0) = if r + 1 = m + 1 then 1 else 0
    by_cases hr : r + 1 = m + 1
    · rw [ite_eq_left ⟨hn, hr⟩, ite_eq_left hr]
    · rw [ite_eq_right (fun h => hr h.2), ite_eq_right hr]
  have e2 : ((List.range m).map ((fun j => cndF (descF^[j] (r, m + 1))) ∘ Nat.succ)).sum =
      closeN (descF (r, m + 1)).1 (descF (r, m + 1)).2 := by
    rw [← closeN_ext _ _ m (by omega)]
    congr 1
  rw [closeN, List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map, h0, e2]

theorem closeN_left (i n : ℕ) (hn : 2 ≤ n) (hi : i < n / 2) : closeN i n = closeN i (n / 2) := by
  rw [closeN_step i n hn]
  have e : descF (i, n) = (i, n / 2) := by
    simp only [descF, show ¬ n ≤ 1 by omega, hi, ↓reduceIte]
  rw [e, ite_eq_right (by omega), Nat.zero_add]

theorem closeN_right (i n : ℕ) (hn : 2 ≤ n) (hi : n / 2 ≤ i) :
    closeN i n = (if i + 1 = n then 1 else 0) + closeN (i - n / 2) (n - n / 2) := by
  rw [closeN_step i n hn]
  have e : descF (i, n) = (i - n / 2, n - n / 2) := by
    simp only [descF, show ¬ n ≤ 1 by omega, show ¬ i < n / 2 by omega, ↓reduceIte]
  rw [e]

theorem closeN_one : closeN 0 1 = 0 := rfl

def codeL (o : ℕ) (l : List Tr) : List ℕ :=
  (List.range l.length).flatMap fun i =>
    (l.getD i .dd).code ++ List.replicate (closeN i l.length) o

theorem getD_take_of {α : Type} (l : List α) (h i : ℕ) (d : α) (hi : i < h) :
    (l.take h).getD i d = l.getD i d := by
  simp [List.getD_eq_getElem?_getD, hi]

theorem getD_drop_of {α : Type} (l : List α) (h i : ℕ) (d : α) :
    (l.drop h).getD i d = l.getD (h + i) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem flatMap_last_op (F : ℕ → List ℕ) (c : ℕ → ℕ) (o q : ℕ) :
    (List.range (q + 1)).flatMap
        (fun i => F i ++ List.replicate ((if i + 1 = q + 1 then 1 else 0) + c i) o) =
      (List.range (q + 1)).flatMap (fun i => F i ++ List.replicate (c i) o) ++ [o] := by
  rw [List.range_succ, List.flatMap_append, List.flatMap_append,
    flatMap_range_congr q (fun r hr => by rw [ite_eq_right (by omega), Nat.zero_add])]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, ↓reduceIte]
  rw [Nat.add_comm 1 (c q), List.replicate_succ']
  simp only [List.append_assoc]

theorem codeL_split (o : ℕ) (l : List Tr) (hl : 2 ≤ l.length) :
    codeL o l = codeL o (l.take (l.length / 2)) ++ codeL o (l.drop (l.length / 2)) ++ [o] := by
  obtain ⟨m, hm⟩ : ∃ m, l.length = m := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, m - m / 2 = q + 1 := ⟨m - m / 2 - 1, by omega⟩
  have h1 : (l.take (m / 2)).length = m / 2 := by simp [List.length_take]; omega
  have h2 : (l.drop (m / 2)).length = q + 1 := by simp [hm, hq]
  have er : List.range m = List.range (m / 2) ++ (List.range (q + 1)).map (m / 2 + ·) := by
    rw [← List.range_add]
    congr 1
    omega
  unfold codeL
  rw [hm, h1, h2, er, List.flatMap_append, List.flatMap_map]
  have eA : (List.range (m / 2)).flatMap (fun i => (l.getD i .dd).code ++
      List.replicate (closeN i m) o) =
      (List.range (m / 2)).flatMap (fun i => ((l.take (m / 2)).getD i .dd).code ++
        List.replicate (closeN i (m / 2)) o) :=
    flatMap_range_congr _ (fun i hi => by
      rw [getD_take_of _ _ _ _ hi, closeN_left i m (by omega) hi])
  have eB : (List.range (q + 1)).flatMap (fun i => (l.getD (m / 2 + i) .dd).code ++
      List.replicate (closeN (m / 2 + i) m) o) =
      (List.range (q + 1)).flatMap (fun i => ((l.drop (m / 2)).getD i .dd).code ++
        List.replicate ((if i + 1 = q + 1 then 1 else 0) + closeN i (q + 1)) o) :=
    flatMap_range_congr _ (fun i hi => by
      rw [getD_drop_of, closeN_right (m / 2 + i) m (by omega) (by omega),
        show m / 2 + i - m / 2 = i by omega, hq]
      congr 3
      by_cases hA : i + 1 = q + 1
      · rw [ite_eq_left hA, ite_eq_left (by omega : m / 2 + i + 1 = m)]
      · rw [ite_eq_right hA, ite_eq_right (by omega : ¬ m / 2 + i + 1 = m)])
  rw [eA, eB, flatMap_last_op, List.append_assoc]

theorem code_balT (o : ℕ) : ∀ (f : ℕ) (l : List Tr), l ≠ [] → l.length ≤ f →
    (balT o f l).code = codeL o l
  | 0, l, hl, hf => absurd (List.eq_nil_of_length_eq_zero (by omega)) hl
  | f + 1, [a], _, _ => by
      show a.code = _
      simp [codeL, closeN_one]
  | f + 1, a :: b :: rest, _, hf => by
      have hm : 2 ≤ (a :: b :: rest).length := by simp
      have ht : ((a :: b :: rest).take ((a :: b :: rest).length / 2)).length =
          (a :: b :: rest).length / 2 := by
        simp only [List.length_take]
        omega
      have hd : ((a :: b :: rest).drop ((a :: b :: rest).length / 2)).length =
          (a :: b :: rest).length - (a :: b :: rest).length / 2 := List.length_drop
      rw [balT_split o f _ hm, Tr.code,
        code_balT o f _ (fun h0 => by rw [h0] at ht; simp at ht; omega) (by omega),
        code_balT o f _ (fun h0 => by rw [h0] at hd; simp at hd; omega) (by omega),
        codeL_split o _ hm]

end Close

section CloseEx

def sumX (n f : Ex) : Ex := .fold n (.num 0) (addE (.bv 1) f)

theorem gd_sumX {n f : Ex} (hn : n.Gd) (hf : f.Gd) (G : Polynomial ℕ)
    (hG : ∀ V L β, BL β V → LB L V → ∀ i < n.sem L β, ∀ a, f.sem L (i :: a :: β) ≤ G.eval V) :
    (sumX n f).Gd :=
  gd_fold_add hn (gd_num 0) (gd_addE (gd_bv 1) hf) G (fun V L β hβ hL i hi a => by
    have := hG V L β hβ hL i hi a
    simp only [sem_addE, Ex.sem, List.getD_cons_succ, List.getD_cons_zero]
    omega)

def descE (M a : Ex) : Ex :=
  .ifz (ltE (.num 1) (modE a M)) a
    (.ifz (ltE (divE a M) (divE (modE a M) (.num 2)))
      (addE (mulE (subE (divE a M) (divE (modE a M) (.num 2))) M)
        (subE (modE a M) (divE (modE a M) (.num 2))))
      (addE (mulE (divE a M) M) (divE (modE a M) (.num 2))))

def cndE (M a : Ex) : Ex :=
  .ifz (ltE (.num 1) (modE a M)) (.num 0) (eqE (addE (divE a M) (.num 1)) (modE a M))

def closeE (i m : Ex) : Ex :=
  sumX m (cndE (lift 2 (addE m (.num 1)))
    (.fold (.bv 0) (lift 2 (addE (mulE i (addE m (.num 1))) m))
      (descE (lift 4 (addE m (.num 1))) (.bv 1))))

def descN (M a : ℕ) : ℕ :=
  if 1 < a % M then
    (if a / M < a % M / 2 then a / M * M + a % M / 2
      else (a / M - a % M / 2) * M + (a % M - a % M / 2))
  else a

def cndN (M a : ℕ) : ℕ := if 1 < a % M then (if a / M + 1 = a % M then 1 else 0) else 0

theorem sem_descE (M a : Ex) (L : ℕ → List ℕ) (β : List ℕ) :
    (descE M a).sem L β = descN (M.sem L β) (a.sem L β) := by
  simp only [descE, descN, Ex.sem, sem_ltE, sem_modE, sem_divE, sem_addE, sem_subE, sem_mulE]
  by_cases h1 : 1 < a.sem L β % M.sem L β <;>
    by_cases h2 : a.sem L β / M.sem L β < a.sem L β % M.sem L β / 2 <;> simp [h1, h2]

theorem sem_cndE (M a : Ex) (L : ℕ → List ℕ) (β : List ℕ) :
    (cndE M a).sem L β = cndN (M.sem L β) (a.sem L β) := by
  simp only [cndE, cndN, Ex.sem, sem_ltE, sem_modE, sem_divE, sem_addE, sem_eqE]
  by_cases h1 : 1 < a.sem L β % M.sem L β <;> simp [h1]

theorem descN_le (M a : ℕ) : descN M a ≤ a := by
  have e := Nat.div_add_mod' a M
  have h1 := Nat.mul_le_mul_right M (Nat.sub_le (a / M) (a % M / 2))
  unfold descN
  generalize a / M * M = X at e h1 ⊢
  generalize (a / M - a % M / 2) * M = Y at e h1 ⊢
  split_ifs <;> omega

theorem cndN_le (M a : ℕ) : cndN M a ≤ 1 := by
  unfold cndN
  split_ifs <;> omega

theorem enc_div (r n M : ℕ) (hn : n < M) : (r * M + n) / M = r := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < M), Nat.div_eq_of_lt hn,
    Nat.zero_add]

theorem enc_mod (r n M : ℕ) (hn : n < M) : (r * M + n) % M = n := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hn]

theorem descN_enc (M : ℕ) (x : ℕ × ℕ) (h2 : x.2 < M) :
    descN M (x.1 * M + x.2) = (descF x).1 * M + (descF x).2 := by
  unfold descN descF
  rw [enc_div _ _ _ h2, enc_mod _ _ _ h2]
  split_ifs <;> first | rfl | omega

theorem descF_lt (M : ℕ) (x : ℕ × ℕ) (h1 : x.1 < M) (h2 : x.2 < M) :
    (descF x).1 < M ∧ (descF x).2 < M := by
  unfold descF
  split_ifs <;> (try dsimp only) <;> omega

theorem cndN_enc (M : ℕ) (x : ℕ × ℕ) (h2 : x.2 < M) : cndN M (x.1 * M + x.2) = cndF x := by
  unfold cndN cndF
  rw [enc_div _ _ _ h2, enc_mod _ _ _ h2]
  split_ifs <;> omega

theorem iter_enc (M : ℕ) : ∀ (j : ℕ) (x : ℕ × ℕ), x.1 < M → x.2 < M →
    (descN M)^[j] (x.1 * M + x.2) = (descF^[j] x).1 * M + (descF^[j] x).2 ∧
      (descF^[j] x).1 < M ∧ (descF^[j] x).2 < M
  | 0, x, h1, h2 => ⟨rfl, h1, h2⟩
  | j + 1, x, h1, h2 => by
      have hl := descF_lt M x h1 h2
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, descN_enc M x h2]
      exact iter_enc M j (descF x) hl.1 hl.2

theorem sem_inner (M Z : Ex) (L : ℕ → List ℕ) (β : List ℕ) (i a : ℕ) :
    (Ex.fold (.bv 0) (lift 2 Z) (descE (lift 4 M) (.bv 1))).sem L (i :: a :: β) =
      (descN (M.sem L β))^[i] (Z.sem L β) := by
  simp only [Ex.sem, sem_descE, sem_lift, List.drop_succ_cons, List.drop_zero,
    List.getD_cons_succ, List.getD_cons_zero]
  exact dfold_iterate _ _ _

theorem sem_closeE (i m : Ex) (L : ℕ → List ℕ) (β : List ℕ) (h : i.sem L β ≤ m.sem L β) :
    (closeE i m).sem L β = closeN (i.sem L β) (m.sem L β) := by
  have hf : ∀ j a, (cndE (lift 2 (addE m (.num 1)))
      (Ex.fold (.bv 0) (lift 2 (addE (mulE i (addE m (.num 1))) m))
        (descE (lift 4 (addE m (.num 1))) (.bv 1)))).sem L (j :: a :: β) =
      cndF (descF^[j] (i.sem L β, m.sem L β)) := by
    intro j a
    rw [sem_cndE, sem_inner, sem_lift2]
    simp only [sem_addE, sem_mulE, Ex.sem]
    have he := iter_enc (m.sem L β + 1) j (i.sem L β, m.sem L β) (by dsimp only; omega)
      (by dsimp only; omega)
    dsimp only at he
    rw [he.1, cndN_enc _ _ he.2.2]
  simp only [closeE, sumX, Ex.sem, sem_addE, List.getD_cons_succ, List.getD_cons_zero, hf]
  rw [dfold_sum, Nat.zero_add]
  rfl

theorem gd_descE {M a : Ex} (hM : M.Gd) (ha : a.Gd) : (descE M a).Gd := by
  unfold descE
  gdt

theorem gd_cndE {M a : Ex} (hM : M.Gd) (ha : a.Gd) : (cndE M a).Gd := by
  unfold cndE
  gdt

theorem gd_closeE {i m : Ex} (hi : i.Gd) (hm : m.Gd) : (closeE i m).Gd := by
  have hM : (addE m (.num 1)).Gd := gd_addE hm (gd_num 1)
  have hZr : (addE (mulE i (addE m (.num 1))) m).Gd := gd_addE (gd_mulE hi hM) hm
  have hin : (Ex.fold (.bv 0) (lift 2 (addE (mulE i (addE m (.num 1))) m))
      (descE (lift 4 (addE m (.num 1))) (.bv 1))).Gd := by
    refine gd_fold_add (gd_bv 0) (gd_lift hZr 2) (gd_descE (gd_lift hM 4) (gd_bv 1)) 0
      (fun V L β _ _ j _ a => ?_)
    rw [sem_descE]
    simp only [Ex.sem, List.getD_cons_succ, List.getD_cons_zero, Polynomial.eval_zero,
      Nat.add_zero]
    exact descN_le _ _
  refine gd_sumX hm (gd_cndE (gd_lift hM 2) hin) 1 (fun V L β _ _ j _ a => ?_)
  rw [sem_cndE, Polynomial.eval_one]
  exact cndN_le _ _

end CloseEx

section CodeGen

def repG (n : Ex) (c : ℕ) : Gen := .loop n (.push (.num c))

theorem sem_repG (n : Ex) (c : ℕ) (L : ℕ → List ℕ) (β : List ℕ) :
    (repG n c).sem L β = List.replicate (n.sem L β) c := by
  simp only [repG, Gen.sem, Ex.sem]
  generalize n.sem L β = N
  induction N with
  | zero => rfl
  | succ N ih => rw [List.range_succ, List.flatMap_append, ih, List.replicate_succ']; rfl

theorem gd_repG {n : Ex} (hn : n.Gd) (c : ℕ) : (repG n c).Gd :=
  ggd_loop hn (ggd_push (gd_num c))

def tE0 : Ex := skip2E (.num 1)

def m1E : Ex := .get 0 tE0

def leafC : Gen :=
  genCat [.push (.num 0), cpPair (.bv 0), repG (closeE (.bv 1) (.get 0 (.bv 2))) 2]

def leafB : Gen := .lett (.fold (.bv 0) (addE (.bv 1) (.num 1)) (skip2E (.bv 1))) leafC

def litsC : Gen :=
  .app (.ifz (.get 0 (.bv 0)) (.push (.num 1)) (.loop (.get 0 (.bv 0)) leafB))
    (repG (closeE (.bv 1) (.get 0 (.bv 2))) 3)

def litsB : Gen := .lett (.fold (.bv 0) (addE (.bv 1) (.num 1)) (litsE (.bv 1))) litsC

def clsC : Gen :=
  .app (.ifz (.get 0 (.bv 0)) (.push (.num 1)) (.loop (.get 0 (.bv 0)) litsB))
    (repG (closeE (.bv 1) m1E) 2)

def clsB : Gen := .lett (.fold (.bv 0) (addE (.num 1) tE0) (clsE (.bv 1))) clsC

def codeG : Gen := .ifz m1E (.push (.num 1)) (.loop m1E clsB)

theorem gd_tE0 : tE0.Gd := gd_skip2E (gd_num 1)

theorem gd_m1E : m1E.Gd := gd_get 0 gd_tE0

theorem gd_leafC : leafC.Gd :=
  gd_genCat_cons (ggd_push (gd_num 0)) (gd_genCat_cons (gd_cpPair (gd_bv 0))
    (gd_genCat_cons (gd_repG (gd_closeE (gd_bv 1) (gd_get 0 (gd_bv 2))) 2) gd_genCat_nil))

theorem gd_leafB : leafB.Gd := by
  have hf : (Ex.fold (.bv 0) (addE (.bv 1) (.num 1)) (skip2E (.bv 1))).Gd := by
    refine gd_fold_add (gd_bv 0) (gd_addE (gd_bv 1) (gd_num 1)) (gd_skip2E (gd_bv 1))
      (Polynomial.C 2 * gEp) (fun V L β _ hL i _ a => ?_)
    rw [sem_skip2E]
    have := skip2_le (lb_getD hL) a
    simpa [gEp_eval, Ex.sem] using this
  exact ggd_lett hf gd_leafC

theorem gd_litsC : litsC.Gd :=
  ggd_app (ggd_ifz (gd_get 0 (gd_bv 0)) (ggd_push (gd_num 1)) (ggd_loop (gd_get 0 (gd_bv 0))
    gd_leafB)) (gd_repG (gd_closeE (gd_bv 1) (gd_get 0 (gd_bv 2))) 3)

theorem gd_litsB : litsB.Gd := by
  have hf : (Ex.fold (.bv 0) (addE (.bv 1) (.num 1)) (litsE (.bv 1))).Gd := by
    refine gd_fold_add (gd_bv 0) (gd_addE (gd_bv 1) (gd_num 1)) (gd_litsE (gd_bv 1))
      (1 + Polynomial.X * (Polynomial.C 2 * gEp)) (fun V L β _ hL i _ a => ?_)
    rw [sem_litsE]
    have := litsF_le (lb_getD hL) a
    simpa [gEp_eval, Ex.sem] using this
  exact ggd_lett hf gd_litsC

theorem gd_clsC : clsC.Gd :=
  ggd_app (ggd_ifz (gd_get 0 (gd_bv 0)) (ggd_push (gd_num 1)) (ggd_loop (gd_get 0 (gd_bv 0))
    gd_litsB)) (gd_repG (gd_closeE (gd_bv 1) gd_m1E) 2)

theorem gd_clsB : clsB.Gd := by
  have hf : (Ex.fold (.bv 0) (addE (.num 1) tE0) (clsE (.bv 1))).Gd := by
    refine gd_fold_add (gd_bv 0) (gd_addE (gd_num 1) gd_tE0) (gd_clsE (gd_bv 1))
      (1 + Polynomial.X * (1 + Polynomial.X * (Polynomial.C 2 * gEp)))
      (fun V L β _ hL i _ a => ?_)
    rw [sem_clsE]
    have := clsF_le (lb_getD hL) a
    simpa [gEp_eval, Ex.sem] using this
  exact ggd_lett hf gd_clsC

theorem gd_codeG : codeG.Gd :=
  ggd_ifz gd_m1E (ggd_push (gd_num 1)) (ggd_loop gd_m1E gd_clsB)

theorem getD_map_of {α : Type} (l : List α) (g : α → Tr) (j : ℕ) (hj : j < l.length) :
    (l.map g).getD j .dd = g l[j] := by
  simp [List.getD_eq_getElem?_getD, hj]

theorem sem_m1E (L : ℕ → List ℕ) (β : List ℕ) :
    m1E.sem L β = (L 0).getD (skip2F (L 0) 1) 0 := by
  simp only [m1E, tE0, Ex.sem, sem_skip2E]

theorem leafC_at {L : ℕ → List ℕ} {pc j pb : ℕ} {E : List ℕ} {T : Sampler × Sampler}
    (h : Seg (L 0) pc (pairSer T)) (hj : j ≤ (L 0).getD pb 0) :
    leafC.sem L (pc :: j :: pb :: E) =
      (Tr.lf T).code ++ List.replicate (closeN j ((L 0).getD pb 0)) 2 := by
  have hc : (closeE (.bv 1) (.get 0 (.bv 2))).sem L (pc :: j :: pb :: E) =
      closeN j ((L 0).getD pb 0) := by
    have := sem_closeE (.bv 1) (.get 0 (.bv 2)) L (pc :: j :: pb :: E) hj
    exact this
  simp only [leafC, sem_genCat, List.flatMap_cons, List.flatMap_nil, List.append_nil, Gen.sem,
    Ex.sem, cpPair_at (o := .bv 0) (β := pc :: j :: pb :: E) h, sem_repG, hc, Tr.code,
    List.cons_append, List.nil_append]

theorem leafB_at {L : ℕ → List ℕ} {pb j : ℕ} {E : List ℕ} {lits : List (Sampler × Sampler)}
    (h : Seg (L 0) (pb + 1) (lits.flatMap pairSer)) (hj : j < lits.length)
    (hm : (L 0).getD pb 0 = lits.length) :
    leafB.sem L (j :: pb :: E) =
      ((lits.map Tr.lf).getD j .dd).code ++ List.replicate (closeN j lits.length) 2 := by
  simp only [leafB, Gen.sem]
  rw [sem_fold_it _ (skip2F (L 0)) L (fun i a β' => by rw [sem_skip2E]; rfl)]
  simp only [Ex.sem, sem_addE, List.getD_cons_zero, List.getD_cons_succ]
  rw [leafC_at (seg_walk_at (ser := pairSer) (fun p x hx => skip2_at hx) lits (pb + 1) h j hj)
    (by rw [hm]; omega), hm, getD_map_of _ _ _ hj]

theorem litsC_at {L : ℕ → List ℕ} {pb j pa : ℕ} {E : List ℕ} {lits : List (Sampler × Sampler)}
    (h : Seg (L 0) pb (serLits lits)) (hj : j ≤ (L 0).getD pa 0) :
    litsC.sem L (pb :: j :: pa :: E) =
      (litsT lits).code ++ List.replicate (closeN j ((L 0).getD pa 0)) 3 := by
  have hh := h.head
  have ht := h.tail
  have hc : (closeE (.bv 1) (.get 0 (.bv 2))).sem L (pb :: j :: pa :: E) =
      closeN j ((L 0).getD pa 0) := by
    have := sem_closeE (.bv 1) (.get 0 (.bv 2)) L (pb :: j :: pa :: E) hj
    exact this
  simp only [litsC, Gen.sem, Ex.sem, List.getD_cons_zero, hh, sem_repG, hc]
  congr 1
  by_cases h0 : lits = []
  · subst h0
    simp [litsT, balT_nil, Tr.code]
  · rw [ite_eq_right (by simpa using h0), litsT,
      code_balT 2 _ _ (by simpa using h0) (by simp)]
    unfold codeL
    rw [List.length_map]
    exact flatMap_range_congr _ (fun i hi => leafB_at ht hi hh)

theorem clsC_at {L : ℕ → List ℕ} {pa j : ℕ} {E : List ℕ}
    {cls : List (List (Sampler × Sampler))} (h : Seg (L 0) pa (serCls cls))
    (hj : j ≤ (L 0).getD (skip2F (L 0) 1) 0) :
    clsC.sem L (pa :: j :: E) =
      (clsT cls).code ++ List.replicate (closeN j ((L 0).getD (skip2F (L 0) 1) 0)) 2 := by
  have hh := h.head
  have ht := h.tail
  have hc : (closeE (.bv 1) m1E).sem L (pa :: j :: E) =
      closeN j ((L 0).getD (skip2F (L 0) 1) 0) := by
    have := sem_closeE (.bv 1) m1E L (pa :: j :: E) (by rw [sem_m1E]; exact hj)
    rw [sem_m1E] at this
    exact this
  simp only [clsC, Gen.sem, Ex.sem, List.getD_cons_zero, hh, sem_repG, hc]
  congr 1
  by_cases h0 : cls = []
  · subst h0
    simp [clsT, balT_nil, Tr.code]
  · rw [ite_eq_right (by simpa using h0), clsT,
      code_balT 3 _ _ (by simpa using h0) (by simp)]
    unfold codeL
    rw [List.length_map]
    refine flatMap_range_congr _ (fun i hi => ?_)
    simp only [litsB, Gen.sem]
    rw [sem_fold_it _ (litsF (L 0)) L (fun i a β' => by rw [sem_litsE]; rfl)]
    simp only [Ex.sem, sem_addE, List.getD_cons_zero, List.getD_cons_succ]
    rw [litsC_at (seg_walk_at (ser := serLits) (fun p x hx => lits_at hx) cls (pa + 1) ht i hi)
      (by rw [hh]; omega), hh, getD_map_of _ _ _ hi]

theorem codeG_at (k : ℕ) (d : Sampler × Sampler) (t : List (List (List (Sampler × Sampler))))
    (β : List ℕ) : codeG.sem (inL (serTab (k, d, t))) β = (nestT t).code := by
  obtain ⟨L, hL⟩ : ∃ L, L = inL (serTab (k, d, t)) := ⟨_, rfl⟩
  rw [← hL]
  have hinp : serTab (k, d, t) = [k] ++ (pairSer d ++ (t.length :: t.flatMap serCls)) := rfl
  have hall : Seg (L 0) 1 (pairSer d ++ (t.length :: t.flatMap serCls)) :=
    ⟨[k], [], by rw [hL, inL0, hinp]; simp, rfl⟩
  have hs1 : skip2F (L 0) 1 = 1 + (pairSer d).length := skip2_at hall.left
  have hT := hall.right
  have hh : (L 0).getD (skip2F (L 0) 1) 0 = t.length := by rw [hs1]; exact hT.head
  have hm : m1E.sem L β = t.length := by rw [sem_m1E, hh]
  simp only [codeG, Gen.sem, hm]
  by_cases h0 : t = []
  · subst h0
    simp [nestT, balT_nil, Tr.code, Ex.sem]
  · rw [ite_eq_right (by simpa using h0), nestT,
      code_balT 2 _ _ (by simpa using h0) (by simp)]
    unfold codeL
    rw [List.length_map]
    refine flatMap_range_congr _ (fun i hi => ?_)
    simp only [clsB, Gen.sem]
    rw [sem_fold_it _ (clsF (L 0)) L (fun i a β' => by rw [sem_clsE]; rfl)]
    simp only [Ex.sem, sem_addE, List.getD_cons_zero, tE0, sem_skip2E, hs1]
    rw [clsC_at (seg_walk_at (ser := serCls) (fun p x hx => cls_at hx) t _
      (seg_eq hT.tail (by omega)) i hi) (by rw [hh]; omega), hh, getD_map_of _ _ _ hi]

end CodeGen

section Machine

def stN (k S : ℕ) (cd : List ℕ) (d : Sampler × Sampler) (st : List (Sampler × Sampler)) :
    List ℕ :=
  k :: S :: cd.length :: (cd ++ (pairSer d ++ st.flatMap pairSer))

def xcE : Ex := .get 0 (.num 2)

def xdE : Ex := addE (.num 3) xcE

def xbE : Ex := skip2E xdE

def xoE : Ex := .get 0 (.num 3)

def xeE : Ex := .ifz xoE (skip2E (.num 4)) (.num 4)

def xo2 : Ex := samEndE 0 xbE

def xo3 : Ex := samEndE 0 xo2

def xo4 : Ex := samEndE 0 xo3

def xo5 : Ex := samEndE 0 xo4

def xkE : Ex := .get 0 (.num 0)

def tailG (o : Ex) : Gen := copyG 0 o (subE (.len 0) o)

def orStk : Gen := genCat [prodSInstr 0 xkE xo3 xbE, prodSInstr 0 xkE xo4 xo2, tailG xo5]

def andStk : Gen :=
  genCat [mixSInstr 0 xkE xo3 xo4 xbE xo2 false, mixSInstr 0 xkE xo3 xo4 xbE xo2 true, tailG xo5]

def stackG : Gen :=
  .ifz xoE (.app (cpPair (.num 4)) (tailG xbE))
    (.ifz (subE xoE (.num 1)) (.app (cpPair xdE) (tailG xbE))
      (.ifz (subE xoE (.num 2)) orStk andStk))

def activeG : Gen :=
  genCat [.push xkE, .push (.get 0 (.num 1)), .push (subE xdE xeE), copyG 0 xeE (subE xdE xeE),
    cpPair xdE, stackG]

def stepG : Gen := .ifz xcE (cpAll 0) activeG

theorem gd_xcE : xcE.Gd := gd_get 0 (gd_num 2)

theorem gd_xdE : xdE.Gd := gd_addE (gd_num 3) gd_xcE

theorem gd_xbE : xbE.Gd := gd_skip2E gd_xdE

theorem gd_xoE : xoE.Gd := gd_get 0 (gd_num 3)

theorem gd_xeE : xeE.Gd := gd_ifz gd_xoE (gd_skip2E (gd_num 4)) (gd_num 4)

theorem gd_xo2 : xo2.Gd := gd_samEndE 0 gd_xbE

theorem gd_xo3 : xo3.Gd := gd_samEndE 0 gd_xo2

theorem gd_xo4 : xo4.Gd := gd_samEndE 0 gd_xo3

theorem gd_xo5 : xo5.Gd := gd_samEndE 0 gd_xo4

theorem gd_xkE : xkE.Gd := gd_get 0 (gd_num 0)

theorem gd_tailG {o : Ex} (ho : o.Gd) : (tailG o).Gd := gd_copyG 0 ho (gd_subE (gd_len 0) ho)

theorem gd_orStk : orStk.Gd :=
  gd_genCat_cons (gd_prodSInstr 0 gd_xkE gd_xo3 gd_xbE)
    (gd_genCat_cons (gd_prodSInstr 0 gd_xkE gd_xo4 gd_xo2)
      (gd_genCat_cons (gd_tailG gd_xo5) gd_genCat_nil))

theorem gd_andStk : andStk.Gd :=
  gd_genCat_cons (gd_mixSInstr 0 gd_xkE gd_xo3 gd_xo4 gd_xbE gd_xo2 false)
    (gd_genCat_cons (gd_mixSInstr 0 gd_xkE gd_xo3 gd_xo4 gd_xbE gd_xo2 true)
      (gd_genCat_cons (gd_tailG gd_xo5) gd_genCat_nil))

theorem gd_stackG : stackG.Gd :=
  ggd_ifz gd_xoE (ggd_app (gd_cpPair (gd_num 4)) (gd_tailG gd_xbE))
    (ggd_ifz (gd_subE gd_xoE (gd_num 1)) (ggd_app (gd_cpPair gd_xdE) (gd_tailG gd_xbE))
      (ggd_ifz (gd_subE gd_xoE (gd_num 2)) gd_orStk gd_andStk))

theorem gd_activeG : activeG.Gd :=
  gd_genCat_cons (ggd_push gd_xkE) (gd_genCat_cons (ggd_push (gd_get 0 (gd_num 1)))
    (gd_genCat_cons (ggd_push (gd_subE gd_xdE gd_xeE))
      (gd_genCat_cons (gd_copyG 0 gd_xeE (gd_subE gd_xdE gd_xeE))
        (gd_genCat_cons (gd_cpPair gd_xdE) (gd_genCat_cons gd_stackG gd_genCat_nil)))))

theorem gd_stepG : stepG.Gd := ggd_ifz gd_xcE (gd_cpAll 0) gd_activeG

theorem stN_seg (k S : ℕ) (cd : List ℕ) (d : Sampler × Sampler)
    (st : List (Sampler × Sampler)) :
    Seg (stN k S cd d st) 3 (cd ++ (pairSer d ++ st.flatMap pairSer)) :=
  ⟨[k, S, cd.length], [], by simp [stN], rfl⟩

theorem stN_len (k S : ℕ) (cd : List ℕ) (d : Sampler × Sampler)
    (st : List (Sampler × Sampler)) :
    (stN k S cd d st).length =
      3 + cd.length + (pairSer d).length + (st.flatMap pairSer).length := by
  simp only [stN, List.length_cons, List.length_append]
  omega

theorem pos_at {L : ℕ → List ℕ} {β : List ℕ} {k S : ℕ} {cd : List ℕ} {d : Sampler × Sampler}
    {st : List (Sampler × Sampler)} (hL : L 0 = stN k S cd d st) :
    xcE.sem L β = cd.length ∧ xdE.sem L β = 3 + cd.length ∧
      xbE.sem L β = 3 + cd.length + (pairSer d).length ∧
      Seg (L 0) (3 + cd.length) (pairSer d) ∧
      Seg (L 0) (3 + cd.length + (pairSer d).length) (st.flatMap pairSer) ∧
      (L 0).length = 3 + cd.length + (pairSer d).length + (st.flatMap pairSer).length := by
  have hseg := stN_seg k S cd d st
  rw [← hL] at hseg
  have s1 : Seg (L 0) (3 + cd.length) (pairSer d) := hseg.right.left
  have hc : xcE.sem L β = cd.length := by
    simp only [xcE, Ex.sem]
    rw [hL]
    rfl
  have hd : xdE.sem L β = 3 + cd.length := by
    simp only [xdE, sem_addE, hc, Ex.sem]
  exact ⟨hc, hd, by rw [xbE, sem_skip2E, hd, skip2_at s1], s1, hseg.right.right,
    by rw [hL, stN_len]⟩

theorem tail_at {L : ℕ → List ℕ} {β : List ℕ} {o : Ex} {p : ℕ} {s : List ℕ} (h : Seg (L 0) p s)
    (hl : (L 0).length = p + s.length) (ho : o.sem L β = p) : (tailG o).sem L β = s := by
  obtain ⟨P, R, hL, hP⟩ := h
  exact sem_copyG 0 o _ L β P s R hL (by rw [ho, hP])
    (by simp only [sem_subE, Ex.sem, ho]; omega)

theorem step_core {L : ℕ → List ℕ} {β : List ℕ} {k S : ℕ} {ins cr : List ℕ}
    {d : Sampler × Sampler} {st st' : List (Sampler × Sampler)}
    (hL : L 0 = stN k S (ins ++ cr) d st) (hins : ins ≠ [])
    (he : xeE.sem L β = 3 + ins.length) (hs : stackG.sem L β = st'.flatMap pairSer) :
    stepG.sem L β = stN k S cr d st' := by
  obtain ⟨hc, hd, -, s1, -, -⟩ := pos_at (β := β) hL
  have hne : xcE.sem L β ≠ 0 := by
    rw [hc]
    have := List.length_pos_of_ne_nil hins
    simp only [List.length_append]
    omega
  have hk : xkE.sem L β = k := by
    simp only [xkE, Ex.sem]
    rw [hL]
    rfl
  have hS : (Ex.get 0 (.num 1)).sem L β = S := by
    simp only [Ex.sem]
    rw [hL]
    rfl
  have hn : (subE xdE xeE).sem L β = cr.length := by
    simp only [sem_subE, hd, he, List.length_append]
    omega
  have hcp : (copyG 0 xeE (subE xdE xeE)).sem L β = cr :=
    sem_copyG 0 _ _ L β ([k, S, (ins ++ cr).length] ++ ins) cr (pairSer d ++ st.flatMap pairSer)
      (by rw [hL]; simp [stN])
      (by rw [he]; simp only [List.length_append, List.length_cons, List.length_nil]) hn
  have hpd : (cpPair xdE).sem L β = pairSer d := cpPair_at (by rw [hd]; exact s1)
  simp only [stepG, Gen.sem, hne, ↓reduceIte, activeG, sem_genCat, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, hk, hS, hn, hcp, hpd, hs]
  simp [stN]

theorem stack_lf {L : ℕ → List ℕ} {β : List ℕ} {k S : ℕ} {T d : Sampler × Sampler}
    {cr : List ℕ} {st : List (Sampler × Sampler)}
    (hL : L 0 = stN k S ((Tr.lf T).code ++ cr) d st) :
    xeE.sem L β = 3 + (Tr.lf T).code.length ∧ stackG.sem L β = (T :: st).flatMap pairSer := by
  have hseg := stN_seg k S ((Tr.lf T).code ++ cr) d st
  rw [← hL] at hseg
  have hins : Seg (L 0) 4 (pairSer T) := hseg.left.left.tail
  have h0 : xoE.sem L β = 0 := by
    simp only [xoE, Ex.sem]
    rw [hL]
    rfl
  obtain ⟨-, -, hb, -, s2, hlen⟩ := pos_at (β := β) hL
  have ht := tail_at s2 hlen hb
  refine ⟨?_, ?_⟩
  · simp only [xeE, Ex.sem, h0, ↓reduceIte, sem_skip2E]
    rw [skip2_at hins]
    simp only [Tr.code, List.length_cons]
    omega
  · simp only [stackG, Gen.sem, h0, ↓reduceIte, cpPair_at (o := .num 4) (β := β) hins, ht,
      List.flatMap_cons]

theorem stack_dd {L : ℕ → List ℕ} {β : List ℕ} {k S : ℕ} {d : Sampler × Sampler}
    {cr : List ℕ} {st : List (Sampler × Sampler)} (hL : L 0 = stN k S (Tr.dd.code ++ cr) d st) :
    xeE.sem L β = 3 + Tr.dd.code.length ∧ stackG.sem L β = (d :: st).flatMap pairSer := by
  have h0 : xoE.sem L β = 1 := by
    simp only [xoE, Ex.sem]
    rw [hL]
    rfl
  obtain ⟨-, hd, hb, s1, s2, hlen⟩ := pos_at (β := β) hL
  have ht := tail_at s2 hlen hb
  refine ⟨?_, ?_⟩
  · simp only [xeE, Ex.sem, h0, Tr.code]
    rfl
  · simp only [stackG, Gen.sem, h0, sem_subE, Ex.sem, one_ne_zero, ↓reduceIte, Nat.sub_self,
      cpPair_at (o := xdE) (β := β) (by rw [hd]; exact s1), ht, List.flatMap_cons]

theorem two_at {L : ℕ → List ℕ} {β : List ℕ} {p : ℕ} {a b : Sampler × Sampler} {R : List ℕ}
    (h : Seg (L 0) p (pairSer b ++ (pairSer a ++ R))) (hp : xbE.sem L β = p) :
    SamAt (L 0) (xbE.sem L β) b.1 ∧ SamAt (L 0) (xo2.sem L β) b.2 ∧
      SamAt (L 0) (xo3.sem L β) a.1 ∧ SamAt (L 0) (xo4.sem L β) a.2 ∧
      xo5.sem L β = p + (pairSer b).length + (pairSer a).length := by
  have hB : Seg (L 0) p (serSampler b.1 ++ serSampler b.2) := h.left
  have hA : Seg (L 0) (p + (pairSer b).length) (serSampler a.1 ++ serSampler a.2) := h.right.left
  have s1 : SamAt (L 0) (xbE.sem L β) b.1 := by rw [hp]; exact hB.left.samAt
  have e2 : xo2.sem L β = p + (serSampler b.1).length := by rw [xo2, at_end s1, hp]
  have s2 : SamAt (L 0) (xo2.sem L β) b.2 := by rw [e2]; exact hB.right.samAt
  have e3 : xo3.sem L β = p + (pairSer b).length := by
    rw [xo3, at_end s2, e2, pairSer, List.length_append]
    omega
  have s3 : SamAt (L 0) (xo3.sem L β) a.1 := by rw [e3]; exact hA.left.samAt
  have e4 : xo4.sem L β = p + (pairSer b).length + (serSampler a.1).length := by
    rw [xo4, at_end s3, e3]
  have s4 : SamAt (L 0) (xo4.sem L β) a.2 := by rw [e4]; exact hA.right.samAt
  have e5 : xo5.sem L β = p + (pairSer b).length + (pairSer a).length := by
    rw [xo5, at_end s4, e4]
    simp only [pairSer, List.length_append]
    omega
  exact ⟨s1, s2, s3, s4, e5⟩

theorem stack_op {L : ℕ → List ℕ} {β : List ℕ} {k S o : ℕ} (ho : o = 2 ∨ o = 3)
    {a b d : Sampler × Sampler} {cr : List ℕ} {st : List (Sampler × Sampler)}
    (hL : L 0 = stN k S ([o] ++ cr) d (b :: a :: st)) :
    xeE.sem L β = 3 + [o].length ∧
      stackG.sem L β = (opT k o a b :: st).flatMap pairSer := by
  have h0 : xoE.sem L β = o := by
    simp only [xoE, Ex.sem]
    rw [hL]
    rfl
  have hk : xkE.sem L β = k := by
    simp only [xkE, Ex.sem]
    rw [hL]
    rfl
  obtain ⟨-, -, hb, -, s2, hlen⟩ := pos_at (β := β) hL
  set p := 3 + ([o] ++ cr).length + (pairSer d).length with hp
  have hs : Seg (L 0) p (pairSer b ++ (pairSer a ++ st.flatMap pairSer)) := by
    simpa [List.flatMap_cons] using s2
  obtain ⟨t1, t2, t3, t4, e5⟩ := two_at hs hb
  have ht : (tailG xo5).sem L β = st.flatMap pairSer := by
    refine tail_at (p := p + (pairSer b).length + (pairSer a).length) hs.right.right ?_ e5
    rw [hlen]
    simp only [List.flatMap_cons, List.length_append]
    omega
  have hne : ¬ o = 0 := by omega
  refine ⟨?_, ?_⟩
  · simp only [xeE, Ex.sem, h0, hne, ↓reduceIte, List.length_singleton]
  · rcases ho with rfl | rfl
    · obtain ⟨pC, rC, hC, hpC⟩ := samAt_split t3
      obtain ⟨pD, rD, hD, hpD⟩ := samAt_split t1
      obtain ⟨pC', rC', hC', hpC'⟩ := samAt_split t4
      obtain ⟨pD', rD', hD', hpD'⟩ := samAt_split t2
      simp only [stackG, Gen.sem, h0, sem_subE, Ex.sem, ↓reduceIte, orStk, sem_genCat,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, ht]
      rw [sem_prodSInstr 0 xkE xo3 xbE L β a.1 b.1 pC rC pD rD hC hpC.symm hD hpD.symm,
        sem_prodSInstr 0 xkE xo4 xo2 L β a.2 b.2 pC' rC' pD' rD' hC' hpC'.symm hD' hpD'.symm, hk]
      simp [opT, orS, pairSer]
    · simp only [stackG, Gen.sem, h0, sem_subE, Ex.sem, andStk, sem_genCat,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, ht]
      rw [sem_mixSInstr 0 xkE xo3 xo4 xbE xo2 false L β a b t3 t4 t1 t2,
        sem_mixSInstr 0 xkE xo3 xo4 xbE xo2 true L β a b t3 t4 t1 t2, hk]
      simp [opT, andS, pairSer]

theorem step_lf {L : ℕ → List ℕ} {β : List ℕ} {k S : ℕ} {T d : Sampler × Sampler}
    {cr : List ℕ} {st : List (Sampler × Sampler)}
    (hL : L 0 = stN k S ((Tr.lf T).code ++ cr) d st) :
    stepG.sem L β = stN k S cr d (T :: st) := by
  obtain ⟨he, hs⟩ := stack_lf (β := β) hL
  exact step_core hL (by simp [Tr.code]) he hs

theorem step_dd {L : ℕ → List ℕ} {β : List ℕ} {k S : ℕ} {d : Sampler × Sampler}
    {cr : List ℕ} {st : List (Sampler × Sampler)} (hL : L 0 = stN k S (Tr.dd.code ++ cr) d st) :
    stepG.sem L β = stN k S cr d (d :: st) := by
  obtain ⟨he, hs⟩ := stack_dd (β := β) hL
  exact step_core hL (by simp [Tr.code]) he hs

theorem step_op {L : ℕ → List ℕ} {β : List ℕ} {k S o : ℕ} (ho : o = 2 ∨ o = 3)
    {a b d : Sampler × Sampler} {cr : List ℕ} {st : List (Sampler × Sampler)}
    (hL : L 0 = stN k S ([o] ++ cr) d (b :: a :: st)) :
    stepG.sem L β = stN k S cr d (opT k o a b :: st) := by
  obtain ⟨he, hs⟩ := stack_op (β := β) ho hL
  exact step_core hL (by simp) he hs

theorem step_idle {L : ℕ → List ℕ} {β : List ℕ} {k S : ℕ} {d : Sampler × Sampler}
    {st : List (Sampler × Sampler)} (hL : L 0 = stN k S [] d st) : stepG.sem L β = L 0 := by
  have hc : xcE.sem L β = 0 := by
    simp only [xcE, Ex.sem]
    rw [hL]
    rfl
  simp only [stepG, Gen.sem, hc, ↓reduceIte, sem_cpAll]

end Machine

section Cap

def nCapV (n : ℕ) : ℕ := 2 ^ 8 * (n + 1) ^ 32

def nCapE (x : Ex) : Ex := mulE (.num (2 ^ 8)) (natPowE (addE x (.num 1)) 32)

theorem sem_nCapE (x : Ex) (L : ℕ → List ℕ) (β : List ℕ) :
    (nCapE x).sem L β = nCapV (x.sem L β) := by
  simp only [nCapE, sem_mulE, sem_natPowE, sem_addE, Ex.sem, nCapV]

theorem gd_nCapE {x : Ex} (hx : x.Gd) : (nCapE x).Gd :=
  gd_mulE (gd_num _) (gd_natPowE (gd_addE hx (gd_num 1)) 32)

theorem nCapV_mono {a b : ℕ} (h : a ≤ b) : nCapV a ≤ nCapV b :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 32)

def nCapG : Gen := .ifz (leE (sizeE 1) (nCapE (.get 0 (.num 1)))) (cpAll 0) (cpAll 1)

theorem sem_nCapG (L : ℕ → List ℕ) (β : List ℕ) :
    nCapG.sem L β =
      if (encNats (L 1)).length ≤ nCapV ((L 0).getD 1 0) then L 1 else L 0 := by
  have e : (leE (sizeE 1) (nCapE (.get 0 (.num 1)))).sem L β =
      if (encNats (L 1)).length ≤ nCapV ((L 0).getD 1 0) then 1 else 0 := by
    rw [sem_leE, sem_sizeE, sem_nCapE]
    rfl
  have e2 : nCapG.sem L β = if (leE (sizeE 1) (nCapE (.get 0 (.num 1)))).sem L β = 0
      then (cpAll 0).sem L β else (cpAll 1).sem L β := rfl
  rw [e2, e, sem_cpAll, sem_cpAll]
  by_cases hc : (encNats (L 1)).length ≤ nCapV ((L 0).getD 1 0)
  · rw [ite_eq_left hc, ite_eq_left hc, ite_eq_right (by decide : ¬ ((1 : ℕ) = 0))]
  · rw [ite_eq_right hc, ite_eq_right hc, ite_eq_left (rfl : (0 : ℕ) = 0)]

theorem gd_nCapG : nCapG.Gd :=
  ggd_ifz (gd_leE (gd_sizeE 1) (gd_nCapE (gd_get 0 (gd_num 1)))) (gd_cpAll 0) (gd_cpAll 1)

def stepGs : List Gen := [stepG, nCapG]

theorem gd_stepGs : ∀ g ∈ stepGs, g.Gd := by
  simp only [stepGs, List.mem_cons, List.not_mem_nil, or_false]
  rintro g (rfl | rfl)
  · exact gd_stepG
  · exact gd_nCapG

theorem compose_step (l : List ℕ) :
    composeOut stepGs (.num 1) l =
      if (encNats (stepG.sem (inL l) [0])).length ≤ nCapV (l.getD 1 0) then
        stepG.sem (inL l) [0] else l := by
  have e1 : composeLists [stepG] l 0 = [l, stepG.sem (inL l) [0]] := by
    rw [show [stepG] = ([] : List Gen) ++ [stepG] from rfl, composeLists_snoc, composeLists_nil,
      envOf_single]
    rfl
  have e2 : (composeLists stepGs l 0).getLastD [] =
      nCapG.sem (envOf [l, stepG.sem (inL l) [0]]) [0] := by
    rw [show stepGs = [stepG] ++ [nCapG] from rfl, composeLists_last, e1]
  simp only [composeOut, Ex.sem, List.range_one, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, e2, sem_nCapG]
  simp [envOf]

theorem step_head (l : List ℕ) (β : List ℕ) :
    (stepG.sem (inL l) β).getD 1 0 = l.getD 1 0 := by
  by_cases hc : xcE.sem (inL l) β = 0
  · simp only [stepG, Gen.sem, hc, ↓reduceIte, sem_cpAll, inL0]
  · simp only [stepG, Gen.sem, hc, ↓reduceIte, activeG, sem_genCat, List.flatMap_cons,
      List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero, Ex.sem, inL0]

theorem iter_hdr2 (l : List ℕ) : ∀ i,
    ((composeOut stepGs (.num 1))^[i] l).getD 1 0 = l.getD 1 0 ∧
      (encNats ((composeOut stepGs (.num 1))^[i] l)).length ≤
        nCapV (l.getD 1 0) + (encNats l).length
  | 0 => ⟨rfl, by simp⟩
  | i + 1 => by
      obtain ⟨h1, h2⟩ := iter_hdr2 l i
      rw [Function.iterate_succ_apply', compose_step]
      split_ifs with hc
      · refine ⟨by rw [step_head, h1], ?_⟩
        rw [h1] at hc
        omega
      · exact ⟨h1, h2⟩

open Polynomial in
noncomputable def nCapP : Polynomial ℕ := C (2 ^ 8) * (X + 1) ^ 32 + X

theorem nCapP_eval (n : ℕ) : nCapP.eval n = nCapV n + n := by
  simp [nCapP, nCapV]

theorem iter_bound2 (l : List ℕ) (i : ℕ) :
    (encNats ((composeOut stepGs (.num 1))^[i] l)).length ≤ nCapP.eval (encNats l).length := by
  rw [nCapP_eval]
  have h1 := (iter_hdr2 l i).2
  have h2 := nCapV_mono (getD_le_enc l 1)
  omega

theorem one_step {l l' : List ℕ} {S : ℕ} (hstep : stepG.sem (inL l) [0] = l')
    (hS : l.getD 1 0 = S) (hfit : (encNats l').length ≤ nCapV S) :
    composeOut stepGs (.num 1) l = l' := by
  rw [compose_step, hstep, hS, ite_eq_left hfit]

theorem idle_step (k S : ℕ) (d : Sampler × Sampler) (st : List (Sampler × Sampler)) :
    composeOut stepGs (.num 1) (stN k S [] d st) = stN k S [] d st := by
  rw [compose_step, step_idle (L := inL (stN k S [] d st)) (inL0 _), inL0]
  simp

end Cap

section Run

def WP (P : Sampler × Sampler) (B : ℕ) : Prop := Within P.1 B ∧ Within P.2 B

theorem WP.mono {P : Sampler × Sampler} {B B' : ℕ} (h : WP P B) (hB : B ≤ B') : WP P B' :=
  ⟨h.1.mono hB, h.2.mono hB⟩

def Tr.ok (k : ℕ) (d : Sampler × Sampler) (U : ℕ) : Tr → Prop
  | .lf T => WP T U
  | .dd => WP d U
  | .nd o a b =>
    (o = 2 ∨ o = 3) ∧ a.ok k d U ∧ b.ok k d U ∧ WP (opT k o (a.val k d) (b.val k d)) U

def isz (U : ℕ) : ℕ := 2 * (U + 2) ^ 2

theorem enc_pair_le {P : Sampler × Sampler} {U : ℕ} (h : WP P U) :
    (encNats (pairSer P)).length ≤ isz U := by
  have h1 := size_le_of_within h.1
  have h2 := size_le_of_within h.2
  unfold Sampler.size at h1 h2
  unfold pairSer isz
  rw [encNats_append_length]
  omega

theorem size_stN (k S : ℕ) (cr : List ℕ) (d : Sampler × Sampler)
    (st : List (Sampler × Sampler)) (U : ℕ) (hst : ∀ P ∈ st, WP P U) :
    (encNats (stN k S cr d st)).length ≤
      k + S + 3 + 2 * (encNats cr).length + (encNats (pairSer d)).length + st.length * isz U := by
  have h1 := length_le_encNats cr
  have h2 := encNats_flatMap_le pairSer st (fun P hP => enc_pair_le (hst P hP))
  simp only [stN, B0016.encNats_cons_length, encNats_append_length]
  omega

theorem run (k S : ℕ) (d : Sampler × Sampler) (U A K : ℕ)
    (hcap : k + S + 3 + 2 * A + (encNats (pairSer d)).length + K * isz U ≤ nCapV S) :
    ∀ (x : Tr), x.ok k d U → ∀ (cr : List ℕ) (st : List (Sampler × Sampler)),
      (∀ P ∈ st, WP P U) → (encNats (x.code ++ cr)).length ≤ A → st.length + x.steps ≤ K →
      (composeOut stepGs (.num 1))^[x.steps] (stN k S (x.code ++ cr) d st) =
        stN k S cr d (x.val k d :: st) := by
  have fit : ∀ (cr : List ℕ) (st : List (Sampler × Sampler)), (∀ P ∈ st, WP P U) →
      (encNats cr).length ≤ A → st.length ≤ K →
        (encNats (stN k S cr d st)).length ≤ nCapV S := by
    intro cr st hst hA hK
    have h1 := size_stN k S cr d st U hst
    have h2 := Nat.mul_le_mul_right (isz U) hK
    omega
  have hS : ∀ cd st, (stN k S cd d st).getD 1 0 = S := fun _ _ => rfl
  have cons_wp : ∀ (P : Sampler × Sampler) (st : List (Sampler × Sampler)), WP P U →
      (∀ Q ∈ st, WP Q U) → ∀ Q ∈ P :: st, WP Q U := by
    intro P st hP hst Q hQ
    rcases List.mem_cons.1 hQ with rfl | hQ
    · exact hP
    · exact hst Q hQ
  intro x
  induction x with
  | lf T =>
      intro hx cr st hst hA hK
      have hA' : (encNats cr).length ≤ A := by
        rw [encNats_append_length] at hA
        omega
      simp only [Tr.steps] at hK
      simp only [Tr.steps, Function.iterate_one]
      exact one_step (step_lf (inL0 _)) (hS _ _)
        (fit cr (T :: st) (cons_wp T st hx hst) hA' (by simp only [List.length_cons]; omega))
  | dd =>
      intro hx cr st hst hA hK
      have hA' : (encNats cr).length ≤ A := by
        rw [encNats_append_length] at hA
        omega
      simp only [Tr.steps] at hK
      simp only [Tr.steps, Function.iterate_one]
      exact one_step (step_dd (inL0 _)) (hS _ _)
        (fit cr (d :: st) (cons_wp d st hx hst) hA' (by simp only [List.length_cons]; omega))
  | nd o a b iha ihb =>
      intro hx cr st hst hA hK
      obtain ⟨ho, hxa, hxb, hw⟩ := hx
      have ha1 := steps_pos a
      have e1 : (Tr.nd o a b).code ++ cr = a.code ++ (b.code ++ ([o] ++ cr)) := by
        simp [Tr.code]
      have hsteps : (Tr.nd o a b).steps = 1 + (b.steps + a.steps) := by
        simp only [Tr.steps]
        omega
      simp only [Tr.steps] at hK
      rw [e1] at hA
      have hB : (encNats (b.code ++ ([o] ++ cr))).length ≤ A := by
        have := encNats_append_length a.code (b.code ++ ([o] ++ cr))
        omega
      have hC : (encNats cr).length ≤ A := by
        have h1 := encNats_append_length b.code ([o] ++ cr)
        have h2 := encNats_append_length [o] cr
        omega
      rw [e1, hsteps, Function.iterate_add_apply, Function.iterate_add_apply,
        iha hxa (b.code ++ ([o] ++ cr)) st hst hA (by omega),
        ihb hxb ([o] ++ cr) (a.val k d :: st) (cons_wp _ st (ok_val a hxa) hst) hB
          (by simp only [List.length_cons]; omega), Function.iterate_one]
      exact one_step (step_op ho (inL0 _)) (hS _ _)
        (fit cr _ (cons_wp _ st hw hst) hC (by simp only [List.length_cons]; omega))
where
  ok_val {k : ℕ} {d : Sampler × Sampler} {U : ℕ} : ∀ x : Tr, x.ok k d U → WP (x.val k d) U
    | .lf _, h => h
    | .dd, h => h
    | .nd _ _ _, h => h.2.2.2

end Run

section Bounds

theorem wp_of_enc {P : Sampler × Sampler} {B : ℕ} (h : (encNats (pairSer P)).length ≤ B) :
    WP P B := by
  have e : (encNats (pairSer P)).length = Sampler.size P.1 + Sampler.size P.2 := by
    unfold pairSer Sampler.size
    rw [encNats_append_length]
  exact ⟨(within_size P.1).mono (by omega), (within_size P.2).mono (by omega)⟩

theorem take_half {α : Type} (l : List α) (hm : 2 ≤ l.length) :
    (l.take (l.length / 2)).length = l.length / 2 ∧
      (l.drop (l.length / 2)).length = l.length - l.length / 2 ∧
      l.take (l.length / 2) ≠ [] ∧ l.drop (l.length / 2) ≠ [] := by
  have h1 : (l.take (l.length / 2)).length = l.length / 2 := by
    simp only [List.length_take]
    omega
  have h2 : (l.drop (l.length / 2)).length = l.length - l.length / 2 := List.length_drop
  refine ⟨h1, h2, fun h0 => ?_, fun h0 => ?_⟩
  · rw [h0] at h1
    simp at h1
    omega
  · rw [h0] at h2
    simp at h2
    omega

theorem orT (k : ℕ) (d : Sampler × Sampler) (U B : ℕ) (hd : WP d B) (hBU : B ≤ U) :
    ∀ (f : ℕ) (l : List Tr), l ≠ [] → (∀ x ∈ l, x.ok k d U ∧ WP (x.val k d) B) →
      l.length * B ≤ U → (balT 2 f l).ok k d U ∧ WP ((balT 2 f l).val k d) (l.length * B)
  | 0, l, hl, _, _ => by
      have h1 : 1 ≤ l.length := List.length_pos_of_ne_nil hl
      exact ⟨WP.mono hd hBU, WP.mono hd (Nat.le_mul_of_pos_left B h1)⟩
  | _ + 1, [], hl, _, _ => absurd rfl hl
  | _ + 1, [a], _, h, _ => by
      obtain ⟨h1, h2⟩ := h a (by simp)
      exact ⟨h1, WP.mono h2 (by simp)⟩
  | f + 1, a :: b :: rest, _, h, hU => by
      have hm : 2 ≤ (a :: b :: rest).length := by simp
      obtain ⟨ht, hd', n1, n2⟩ := take_half (a :: b :: rest) hm
      have iA := orT k d U B hd hBU f _ n1 (fun x hx => h x (List.mem_of_mem_take hx))
        (le_trans (Nat.mul_le_mul_right B (by rw [ht]; omega)) hU)
      have iB := orT k d U B hd hBU f _ n2 (fun x hx => h x (List.mem_of_mem_drop hx))
        (le_trans (Nat.mul_le_mul_right B (by rw [hd']; omega)) hU)
      rw [ht] at iA
      rw [hd'] at iB
      have hsum : (a :: b :: rest).length / 2 * B +
          ((a :: b :: rest).length - (a :: b :: rest).length / 2) * B =
          (a :: b :: rest).length * B := by
        rw [← Nat.add_mul]
        congr 1
        omega
      have hw := within_orS iA.2.1 iA.2.2 iB.2.1 iB.2.2 k
      rw [hsum] at hw
      rw [balT_split 2 f _ hm]
      simp only [Tr.ok, Tr.val, opT_or]
      exact ⟨⟨by simp, iA.1, iB.1, WP.mono hw hU⟩, hw⟩

theorem pow_split (m : ℕ) (hm : 2 ≤ m) : 34 * (m - m / 2) ^ 10 + 12 ≤ m ^ 10 := by
  have h1 : 3 * (m - m / 2) ≤ 2 * m := by omega
  have h2 := Nat.pow_le_pow_left h1 10
  rw [Nat.mul_pow, Nat.mul_pow] at h2
  have h3 : 2 ^ 10 ≤ m ^ 10 := Nat.pow_le_pow_left hm 10
  generalize (m - m / 2) ^ 10 = X at h2 ⊢
  generalize m ^ 10 = Y at h2 h3 ⊢
  norm_num at h2 h3
  omega

theorem andT (k : ℕ) (d : Sampler × Sampler) (U B : ℕ) (hd : WP d B) (hBU : B ≤ U) :
    ∀ (f : ℕ) (l : List Tr), l ≠ [] → (∀ x ∈ l, x.ok k d U ∧ WP (x.val k d) B) →
      l.length ^ 10 * (B + 1) ≤ U →
      (balT 3 f l).ok k d U ∧ WP ((balT 3 f l).val k d) (l.length ^ 10 * (B + 1))
  | 0, l, hl, _, _ => by
      have h1 : 1 ≤ l.length := List.length_pos_of_ne_nil hl
      have h2 : 1 ≤ l.length ^ 10 := Nat.one_le_pow _ _ h1
      have h3 : B ≤ l.length ^ 10 * (B + 1) := by
        have := Nat.mul_le_mul_right (B + 1) h2
        omega
      exact ⟨WP.mono hd hBU, WP.mono hd h3⟩
  | _ + 1, [], hl, _, _ => absurd rfl hl
  | _ + 1, [a], _, h, _ => by
      obtain ⟨h1, h2⟩ := h a (by simp)
      exact ⟨h1, WP.mono h2 (by simp)⟩
  | f + 1, a :: b :: rest, _, h, hU => by
      have hm : 2 ≤ (a :: b :: rest).length := by simp
      obtain ⟨ht, hd', n1, n2⟩ := take_half (a :: b :: rest) hm
      have iA := andT k d U B hd hBU f _ n1 (fun x hx => h x (List.mem_of_mem_take hx))
        (le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by rw [ht]; omega) 10)) hU)
      have iB := andT k d U B hd hBU f _ n2 (fun x hx => h x (List.mem_of_mem_drop hx))
        (le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by rw [hd']; omega) 10)) hU)
      rw [ht] at iA
      rw [hd'] at iB
      have hw := within_andS iA.2.1 iA.2.2 iB.2.1 iB.2.2 k
      have hle : 17 * (((a :: b :: rest).length / 2) ^ 10 * (B + 1) +
          ((a :: b :: rest).length - (a :: b :: rest).length / 2) ^ 10 * (B + 1)) + 12 ≤
          (a :: b :: rest).length ^ 10 * (B + 1) := by
        generalize (a :: b :: rest).length = m at hm ⊢
        have q1 : (m / 2) ^ 10 * (B + 1) ≤ (m - m / 2) ^ 10 * (B + 1) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 10)
        have q2 : (34 * (m - m / 2) ^ 10 + 12) * (B + 1) ≤ m ^ 10 * (B + 1) :=
          Nat.mul_le_mul_right _ (pow_split m hm)
        have q3 : (34 * (m - m / 2) ^ 10 + 12) * (B + 1) =
            34 * ((m - m / 2) ^ 10 * (B + 1)) + 12 * (B + 1) := by ring
        omega
      rw [balT_split 3 f _ hm]
      simp only [Tr.ok, Tr.val, opT_and]
      exact ⟨⟨by simp, iA.1, iB.1, WP.mono hw (hle.trans hU)⟩, WP.mono hw hle⟩

theorem tab_facts (k : ℕ) (d : Sampler × Sampler) (t : List (List (List (Sampler × Sampler))))
    (S : ℕ) (hS : (encNats (serTab (k, d, t))).length = S) :
    k ≤ S ∧ (encNats (pairSer d)).length ≤ S ∧ t.length ≤ S ∧ 4 ≤ S ∧
      ∀ cls ∈ t, cls.length ≤ S ∧ ∀ lits ∈ cls, lits.length ≤ S ∧
        ∀ T ∈ lits, (encNats (pairSer T)).length ≤ S := by
  have e : serTab (k, d, t) = k :: (pairSer d ++ (t.length :: t.flatMap serCls)) := rfl
  rw [e, B0016.encNats_cons_length, encNats_append_length, B0016.encNats_cons_length] at hS
  have h4 : 4 ≤ (pairSer d).length := by
    simp only [pairSer, serSampler, List.length_append, List.length_cons]
    omega
  have h5 := length_le_encNats (pairSer d)
  refine ⟨by omega, by omega, by omega, by omega, fun cls hc => ?_⟩
  have h1 := encNats_mem_le serCls t cls hc
  rw [show serCls cls = cls.length :: cls.flatMap serLits from rfl,
    B0016.encNats_cons_length] at h1
  refine ⟨by omega, fun lits hl => ?_⟩
  have h2 := encNats_mem_le serLits cls lits hl
  rw [show serLits lits = lits.length :: lits.flatMap pairSer from rfl,
    B0016.encNats_cons_length] at h2
  refine ⟨by omega, fun T hT => ?_⟩
  have h3 := encNats_mem_le pairSer lits T hT
  omega

theorem code_len_pos (o X : ℕ) : ∀ (f : ℕ) (l : List Tr), l ≠ [] →
    (∀ x ∈ l, x.code.length ≤ X) → (balT o f l).code.length + 1 ≤ l.length * (X + 1)
  | 0, l, hl, h => by
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil l hl
      have h1 := h x hx
      have h2 := code_ne x
      have h3 : 1 ≤ l.length := List.length_pos_of_ne_nil hl
      have h4 : 1 * (X + 1) ≤ l.length * (X + 1) := Nat.mul_le_mul_right _ h3
      show [1].length + 1 ≤ _
      simp only [List.length_singleton]
      omega
  | _ + 1, [], hl, _ => absurd rfl hl
  | _ + 1, [a], _, h => by
      have := h a (by simp)
      show a.code.length + 1 ≤ [a].length * (X + 1)
      simp only [List.length_singleton, Nat.one_mul]
      omega
  | f + 1, a :: b :: rest, _, h => by
      have hm : 2 ≤ (a :: b :: rest).length := by simp
      obtain ⟨ht, hd', n1, n2⟩ := take_half (a :: b :: rest) hm
      have iA := code_len_pos o X f _ n1 (fun x hx => h x (List.mem_of_mem_take hx))
      have iB := code_len_pos o X f _ n2 (fun x hx => h x (List.mem_of_mem_drop hx))
      rw [ht] at iA
      rw [hd'] at iB
      have hsum : (a :: b :: rest).length / 2 * (X + 1) +
          ((a :: b :: rest).length - (a :: b :: rest).length / 2) * (X + 1) =
          (a :: b :: rest).length * (X + 1) := by
        rw [← Nat.add_mul]
        congr 1
        omega
      rw [balT_split o f _ hm]
      simp only [Tr.code, List.length_append, List.length_singleton]
      omega

theorem code_len_le (o X f : ℕ) (l : List Tr) (h : ∀ x ∈ l, x.code.length ≤ X) :
    (balT o f l).code.length ≤ l.length * (X + 1) + 1 := by
  by_cases h0 : l = []
  · subst h0
    simp [balT_nil, Tr.code]
  · have := code_len_pos o X f l h0 h
    omega

theorem lvl (S n C j : ℕ) (hj : 1 ≤ j) (hn : n ≤ S) (hC : C ≤ (S + 1) ^ j) :
    n * (C + 1) + 1 ≤ (S + 1) ^ (j + 1) := by
  have h1 : n * (C + 1) ≤ S * ((S + 1) ^ j + 1) := Nat.mul_le_mul hn (by omega)
  have h2 : S + 1 ≤ (S + 1) ^ j := Nat.le_self_pow (by omega) _
  have h3 : (S + 1) ^ (j + 1) = S * (S + 1) ^ j + (S + 1) ^ j := by ring
  have h4 : S * ((S + 1) ^ j + 1) = S * (S + 1) ^ j + S := by ring
  omega

theorem code_len_nest (k : ℕ) (d : Sampler × Sampler) (t : List (List (List (Sampler × Sampler))))
    (S : ℕ) (hS : (encNats (serTab (k, d, t))).length = S) :
    (nestT t).code.length ≤ (S + 1) ^ 4 := by
  obtain ⟨-, -, ht, -, hc⟩ := tab_facts k d t S hS
  have hlits : ∀ cls ∈ t, ∀ lits ∈ cls, (litsT lits).code.length ≤ (S + 1) ^ 2 := by
    intro cls hcl lits hl
    have h := code_len_le 2 (S + 1) lits.length (lits.map Tr.lf) (fun x hx => by
      obtain ⟨T, hT, rfl⟩ := List.mem_map.1 hx
      have h1 := ((hc cls hcl).2 lits hl).2 T hT
      have h2 := length_le_encNats (pairSer T)
      simp only [Tr.code, List.length_cons]
      omega)
    rw [List.length_map] at h
    exact h.trans (lvl S _ _ 1 le_rfl ((hc cls hcl).2 lits hl).1 (by simp))
  have hcls : ∀ cls ∈ t, (clsT cls).code.length ≤ (S + 1) ^ 3 := by
    intro cls hcl
    have h := code_len_le 3 ((S + 1) ^ 2) cls.length (cls.map litsT) (fun x hx => by
      obtain ⟨lits, hl, rfl⟩ := List.mem_map.1 hx
      exact hlits cls hcl lits hl)
    rw [List.length_map] at h
    exact h.trans (lvl S _ _ 2 (by norm_num) (hc cls hcl).1 le_rfl)
  have h := code_len_le 2 ((S + 1) ^ 3) t.length (t.map clsT) (fun x hx => by
    obtain ⟨cls, hcl, rfl⟩ := List.mem_map.1 hx
    exact hcls cls hcl)
  rw [List.length_map] at h
  exact h.trans (lvl S _ _ 3 (by norm_num) ht le_rfl)

theorem code_mem_balT (V o : ℕ) (hV : 3 ≤ V) (ho : o ≤ V) (f : ℕ) (l : List Tr)
    (h : ∀ x ∈ l, ∀ a ∈ x.code, a ≤ V) : ∀ a ∈ (balT o f l).code, a ≤ V := by
  refine balT_ind (fun x => ∀ a ∈ x.code, a ≤ V) o ?_ ?_ f l h
  · intro a ha
    simp only [Tr.code, List.mem_singleton] at ha
    omega
  · intro x y hx hy a ha
    simp only [Tr.code, List.mem_append, List.mem_singleton] at ha
    rcases ha with (ha | ha) | ha
    · exact hx a ha
    · exact hy a ha
    · omega

theorem code_mem_nest (k : ℕ) (d : Sampler × Sampler) (t : List (List (List (Sampler × Sampler))))
    (S : ℕ) (hS : (encNats (serTab (k, d, t))).length = S) :
    ∀ a ∈ (nestT t).code, a ≤ S := by
  obtain ⟨-, -, -, h4, hc⟩ := tab_facts k d t S hS
  refine code_mem_balT S 2 (by omega) (by omega) _ _ (fun x hx => ?_)
  obtain ⟨cls, hcl, rfl⟩ := List.mem_map.1 hx
  refine code_mem_balT S 3 (by omega) (by omega) _ _ (fun x hx => ?_)
  obtain ⟨lits, hl, rfl⟩ := List.mem_map.1 hx
  refine code_mem_balT S 2 (by omega) (by omega) _ _ (fun x hx => ?_)
  obtain ⟨T, hT, rfl⟩ := List.mem_map.1 hx
  intro a ha
  simp only [Tr.code, List.mem_cons] at ha
  rcases ha with rfl | ha
  · omega
  · have h1 := lt_encNats_length _ a ha
    have h2 := ((hc cls hcl).2 lits hl).2 T hT
    omega

theorem ok_nest (k : ℕ) (d : Sampler × Sampler) (t : List (List (List (Sampler × Sampler))))
    (S : ℕ) (hS : (encNats (serTab (k, d, t))).length = S) :
    (nestT t).ok k d ((S + 1) ^ 13) := by
  obtain ⟨-, hdz, ht, -, hc⟩ := tab_facts k d t S hS
  have hd : WP d S := wp_of_enc hdz
  have y1 : S + 1 ≤ (S + 1) ^ 13 := Nat.le_self_pow (by norm_num) _
  have y2 : (S + 1) ^ 12 ≤ (S + 1) ^ 13 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have y3 : S * S + S + 1 ≤ (S + 1) ^ 2 := by nlinarith
  have y4 : (S + 1) ^ 2 ≤ (S + 1) ^ 12 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have y5 : S ≤ (S + 1) ^ 12 := by
    have := Nat.le_self_pow (show 12 ≠ 0 by norm_num) (S + 1)
    omega
  have hlits : ∀ cls ∈ t, ∀ lits ∈ cls,
      (litsT lits).ok k d ((S + 1) ^ 13) ∧ WP ((litsT lits).val k d) (S * S + S) := by
    intro cls hcl lits hl
    by_cases h0 : lits = []
    · subst h0
      exact ⟨WP.mono hd (by omega), WP.mono hd (by omega)⟩
    · have h := orT k d ((S + 1) ^ 13) S hd (by omega) lits.length (lits.map Tr.lf)
        (by simpa using h0)
        (fun x hx => by
          obtain ⟨T, hT, rfl⟩ := List.mem_map.1 hx
          have hw := wp_of_enc (((hc cls hcl).2 lits hl).2 T hT)
          exact ⟨WP.mono hw (by omega), hw⟩)
        (by
          rw [List.length_map]
          have := Nat.mul_le_mul_right S ((hc cls hcl).2 lits hl).1
          nlinarith)
      rw [List.length_map] at h
      refine ⟨h.1, WP.mono h.2 ?_⟩
      have := Nat.mul_le_mul_right S ((hc cls hcl).2 lits hl).1
      omega
  have hcls : ∀ cls ∈ t,
      (clsT cls).ok k d ((S + 1) ^ 13) ∧ WP ((clsT cls).val k d) ((S + 1) ^ 12) := by
    intro cls hcl
    have hb : cls.length ^ 10 * (S * S + S + 1) ≤ (S + 1) ^ 12 := by
      have p1 : cls.length ^ 10 ≤ (S + 1) ^ 10 :=
        Nat.pow_le_pow_left (by have := (hc cls hcl).1; omega) 10
      have p2 := Nat.mul_le_mul p1 y3
      rw [← pow_add] at p2
      exact p2
    by_cases h0 : cls = []
    · subst h0
      exact ⟨WP.mono hd (by omega), WP.mono hd (by omega)⟩
    · have h := andT k d ((S + 1) ^ 13) (S * S + S) (WP.mono hd (by nlinarith)) (by nlinarith)
        cls.length (cls.map litsT) (by simpa using h0)
        (fun x hx => by
          obtain ⟨lits, hl, rfl⟩ := List.mem_map.1 hx
          exact hlits cls hcl lits hl)
        (by rw [List.length_map]; omega)
      rw [List.length_map] at h
      exact ⟨h.1, WP.mono h.2 hb⟩
  by_cases h0 : t = []
  · subst h0
    exact WP.mono hd (by omega)
  · have h := orT k d ((S + 1) ^ 13) ((S + 1) ^ 12) (WP.mono hd y5) y2 t.length (t.map clsT)
      (by simpa using h0)
      (fun x hx => by
        obtain ⟨cls, hcl, rfl⟩ := List.mem_map.1 hx
        exact hcls cls hcl)
      (by
        rw [List.length_map, pow_succ]
        rw [Nat.mul_comm]
        exact Nat.mul_le_mul_left _ (by omega))
    exact h.1

theorem cap_nest (k : ℕ) (d : Sampler × Sampler) (t : List (List (List (Sampler × Sampler))))
    (S : ℕ) (hS : (encNats (serTab (k, d, t))).length = S) :
    k + S + 3 + 2 * (encNats (nestT t).code).length + (encNats (pairSer d)).length +
      (nestT t).steps * isz ((S + 1) ^ 13) ≤ nCapV S := by
  obtain ⟨hk, hdz, -, -, -⟩ := tab_facts k d t S hS
  have hlen := code_len_nest k d t S hS
  have hA := encNats_le_of_forall_le _ S (code_mem_nest k d t S hS)
  have hK := steps_le (nestT t)
  have y1 : 1 ≤ S + 1 := by omega
  have hA' : (encNats (nestT t).code).length ≤ (S + 1) ^ 5 := by
    have := Nat.mul_le_mul_right (S + 1) hlen
    have e : (S + 1) ^ 4 * (S + 1) = (S + 1) ^ 5 := by ring
    omega
  have hI : isz ((S + 1) ^ 13) ≤ 18 * (S + 1) ^ 26 := by
    unfold isz
    have h1 : 1 ≤ (S + 1) ^ 13 := Nat.one_le_pow _ _ y1
    have h2 := Nat.pow_le_pow_left (show (S + 1) ^ 13 + 2 ≤ 3 * (S + 1) ^ 13 by omega) 2
    have e : (3 * (S + 1) ^ 13) ^ 2 = 9 * (S + 1) ^ 26 := by ring
    omega
  have hKI : (nestT t).steps * isz ((S + 1) ^ 13) ≤ 18 * (S + 1) ^ 30 := by
    have := Nat.mul_le_mul (hK.trans hlen) hI
    have e : (S + 1) ^ 4 * (18 * (S + 1) ^ 26) = 18 * (S + 1) ^ 30 := by ring
    omega
  have p5 : (S + 1) ^ 5 ≤ (S + 1) ^ 30 := Nat.pow_le_pow_right y1 (by norm_num)
  have p1 : S + 1 ≤ (S + 1) ^ 30 := Nat.le_self_pow (by norm_num) (S + 1)
  have p30 : (S + 1) ^ 30 ≤ (S + 1) ^ 32 := Nat.pow_le_pow_right y1 (by norm_num)
  unfold nCapV
  omega

theorem iter_nest (k : ℕ) (d : Sampler × Sampler) (t : List (List (List (Sampler × Sampler)))) :
    (composeOut stepGs (.num 1))^[(nestT t).code.length]
        (stN k (encNats (serTab (k, d, t))).length (nestT t).code d []) =
      stN k (encNats (serTab (k, d, t))).length [] d [nest k d t] := by
  obtain ⟨S, hS⟩ : ∃ S, (encNats (serTab (k, d, t))).length = S := ⟨_, rfl⟩
  rw [hS]
  have hrun := run k S d ((S + 1) ^ 13) (encNats (nestT t).code).length (nestT t).steps
    (cap_nest k d t S hS) (nestT t) (ok_nest k d t S hS) [] [] (by simp) (by simp) (by simp)
  rw [List.append_nil, val_nestT] at hrun
  have hsl := steps_le (nestT t)
  rw [show (nestT t).code.length = ((nestT t).code.length - (nestT t).steps) + (nestT t).steps
    by omega, Function.iterate_add_apply, hrun]
  exact Function.iterate_fixed (idle_step k S d _) _

end Bounds

section Ends

def asmG : Gen :=
  genCat [.push (.get 0 (.num 0)), .push (sizeE 0), .push (.len 1), cpAll 1, cpPair (.num 1)]

def setGs : List Gen := [codeG, asmG]

theorem gd_asmG : asmG.Gd :=
  gd_genCat_cons (ggd_push (gd_get 0 (gd_num 0))) (gd_genCat_cons (ggd_push (gd_sizeE 0))
    (gd_genCat_cons (ggd_push (gd_len 1)) (gd_genCat_cons (gd_cpAll 1)
      (gd_genCat_cons (gd_cpPair (gd_num 1)) gd_genCat_nil))))

theorem gd_setGs : ∀ g ∈ setGs, g.Gd := by
  simp only [setGs, List.mem_cons, List.not_mem_nil, or_false]
  rintro g (rfl | rfl)
  · exact gd_codeG
  · exact gd_asmG

theorem compose_set (k : ℕ) (d : Sampler × Sampler) (t : List (List (List (Sampler × Sampler)))) :
    composeOut setGs (.num 1) (serTab (k, d, t)) =
      stN k (encNats (serTab (k, d, t))).length (nestT t).code d [] := by
  obtain ⟨l, hl⟩ : ∃ l, l = serTab (k, d, t) := ⟨_, rfl⟩
  rw [← hl]
  have e1 : composeLists [codeG] l 0 = [l, codeG.sem (inL l) [0]] := by
    rw [show [codeG] = ([] : List Gen) ++ [codeG] from rfl, composeLists_snoc, composeLists_nil,
      envOf_single]
    rfl
  have e2 : (composeLists setGs l 0).getLastD [] =
      asmG.sem (envOf [l, codeG.sem (inL l) [0]]) [0] := by
    rw [show setGs = [codeG] ++ [asmG] from rfl, composeLists_last, e1]
  have hc : codeG.sem (inL l) [0] = (nestT t).code := by rw [hl]; exact codeG_at k d t [0]
  have h0 : envOf [l, (nestT t).code] 0 = l := rfl
  have h1 : envOf [l, (nestT t).code] 1 = (nestT t).code := rfl
  have hP : Seg (envOf [l, (nestT t).code] 0) ((Ex.num 1).sem (envOf [l, (nestT t).code]) [0])
      (pairSer d) :=
    ⟨[k], t.length :: t.flatMap serCls, by rw [h0, hl]; rfl, rfl⟩
  simp only [composeOut, Ex.sem, List.range_one, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, e2, hc]
  have hk : l.getD 0 0 = k := by rw [hl]; rfl
  simp only [asmG, sem_genCat, List.flatMap_cons, List.flatMap_nil, List.append_nil, Gen.sem,
    Ex.sem, sem_sizeE, sem_cpAll, cpPair_at hP, h0, h1, hk]
  simp [stN]

def finNG : Gen := genCat [.push (.get 0 (.num 0)), cpPair xbE]

theorem gd_finNG : finNG.Gd :=
  gd_genCat_cons (ggd_push (gd_get 0 (gd_num 0))) (gd_genCat_cons (gd_cpPair gd_xbE)
    gd_genCat_nil)

theorem fin_at (k S : ℕ) (d v : Sampler × Sampler) :
    finNG.sem (inL (stN k S [] d [v])) [] = serKP (k, v) := by
  obtain ⟨-, -, hb, -, s2, -⟩ := pos_at (β := []) (L := inL (stN k S [] d [v])) (inL0 _)
  have hv : Seg (inL (stN k S [] d [v]) 0) (xbE.sem (inL (stN k S [] d [v])) []) (pairSer v) := by
    rw [hb]
    simpa using s2
  simp only [finNG, sem_genCat, List.flatMap_cons, List.flatMap_nil, List.append_nil, Gen.sem,
    cpPair_at hv]
  simp [stN, serKP, Ex.sem, inL0]

end Ends

end NestTab

open NestTab

theorem nest_key (x : ℕ × (Sampler × Sampler) × List (List (List (Sampler × Sampler)))) :
    finNG.sem (inL (iterOut stepGs (.num 1) xcE (composeOut setGs (.num 1) (serTab x)))) [] =
      serKP (x.1, nest x.1 x.2.1 x.2.2) := by
  obtain ⟨k, d, t⟩ := x
  have hj := (pos_at (β := []) (L := inL (stN k (encNats (serTab (k, d, t))).length
    (nestT t).code d [])) (inL0 _)).1
  rw [compose_set, iterOut, hj, iter_nest, fin_at]

theorem nest_compose :
    PolyMap serTab (fun l : List ℕ => l) (composeOut setGs (.num 1) ∘ serTab) := by
  have h0 : PolyMap (fun l : List ℕ => l) (fun l : List ℕ => l) (composeOut setGs (.num 1)) :=
    compose_polyMap setGs gd_setGs (.num 1) (gd_num 1)
  exact h0.pre serTab serTab (fun v => rfl)

theorem nest_iter :
    PolyMap (fun l : List ℕ => l) (fun l : List ℕ => l) (iterOut stepGs (.num 1) xcE) :=
  iter_polyMap stepGs gd_stepGs (.num 1) xcE (gd_num 1) gd_xcE nCapP
    (fun l i _ => iter_bound2 l i)

theorem nest_fin :
    PolyMap (fun l : List ℕ => l) (fun l : List ℕ => l) (fun l => finNG.sem (inL l) []) :=
  PolyMap.of_gd finNG gd_finNG (fun _ => rfl)

theorem nest_polyMap :
    PolyMap serTab serKP (fun x => (x.1, nest x.1 x.2.1 x.2.2)) := by
  refine ((nest_compose.comp nest_iter).comp nest_fin).congr (fun x => ?_)
  simp only [Function.comp_apply]
  exact nest_key x

end B0016.Poly
