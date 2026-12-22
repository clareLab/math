module

public import B0016.Poly.Prep
public import B0016.Poly.QueryFormula.Size
public import B0016.Poly.QueryFormula.Mul

@[expose] public section

namespace B0016.Poly

open B0016.Statements B0016

section Reads

def Ex.rd : Ex → ℕ
  | .num _ => 0
  | .bv _ => 0
  | .bin _ a b => max a.rd b.rd
  | .ifz c a b => max c.rd (max a.rd b.rd)
  | .get q a => max (q + 1) a.rd
  | .idx q a => max (q + 1) a.rd
  | .len q => q + 1
  | .fold n z f => max n.rd (max z.rd f.rd)

def Gen.rd : Gen → ℕ
  | .nil => 0
  | .push a => a.rd
  | .app g h => max g.rd h.rd
  | .loop n g => max n.rd g.rd
  | .ifz c g h => max c.rd (max g.rd h.rd)
  | .lett a g => max a.rd g.rd

def Agree (L L' : ℕ → List ℕ) (k : ℕ) : Prop := ∀ q < k, L q = L' q

theorem Agree.mono {L L' : ℕ → List ℕ} {k k' : ℕ} (h : Agree L L' k) (hk : k' ≤ k) :
    Agree L L' k' := fun q hq => h q (by omega)

theorem Ex.sem_rd : ∀ (e : Ex) (L L' : ℕ → List ℕ), Agree L L' e.rd →
    ∀ β, e.sem L β = e.sem L' β
  | .num _, _, _, _, _ => rfl
  | .bv _, _, _, _, _ => rfl
  | .bin _ a b, L, L', h, β => by
      simp only [Ex.sem]
      rw [Ex.sem_rd a L L' (h.mono (by simp [Ex.rd])) β,
        Ex.sem_rd b L L' (h.mono (by simp [Ex.rd])) β]
  | .ifz c a b, L, L', h, β => by
      simp only [Ex.sem]
      rw [Ex.sem_rd c L L' (h.mono (by simp [Ex.rd])) β,
        Ex.sem_rd a L L' (h.mono (by simp [Ex.rd])) β,
        Ex.sem_rd b L L' (h.mono (by simp [Ex.rd])) β]
  | .get q a, L, L', h, β => by
      simp only [Ex.sem]
      rw [Ex.sem_rd a L L' (h.mono (by simp [Ex.rd])) β, h q (by simp [Ex.rd])]
  | .idx q a, L, L', h, β => by
      simp only [Ex.sem]
      rw [Ex.sem_rd a L L' (h.mono (by simp [Ex.rd])) β, h q (by simp [Ex.rd])]
  | .len q, L, L', h, β => by
      simp only [Ex.sem]
      rw [h q (by simp [Ex.rd])]
  | .fold n z f, L, L', h, β => by
      simp only [Ex.sem]
      rw [Ex.sem_rd n L L' (h.mono (by simp [Ex.rd])) β,
        Ex.sem_rd z L L' (h.mono (by simp [Ex.rd])) β]
      have e : (fun i a => f.sem L (i :: a :: β)) = (fun i a => f.sem L' (i :: a :: β)) := by
        funext i a
        exact Ex.sem_rd f L L' (h.mono (by simp [Ex.rd])) _
      rw [e]

theorem Gen.sem_rd : ∀ (g : Gen) (L L' : ℕ → List ℕ), Agree L L' g.rd →
    ∀ β, g.sem L β = g.sem L' β
  | .nil, _, _, _, _ => rfl
  | .push a, L, L', h, β => by
      simp only [Gen.sem]
      rw [Ex.sem_rd a L L' (h.mono (by simp [Gen.rd])) β]
  | .app g k, L, L', h, β => by
      simp only [Gen.sem]
      rw [Gen.sem_rd g L L' (h.mono (by simp [Gen.rd])) β,
        Gen.sem_rd k L L' (h.mono (by simp [Gen.rd])) β]
  | .loop n g, L, L', h, β => by
      simp only [Gen.sem]
      rw [Ex.sem_rd n L L' (h.mono (by simp [Gen.rd])) β]
      have e : (fun i => g.sem L (i :: β)) = (fun i => g.sem L' (i :: β)) := by
        funext i
        exact Gen.sem_rd g L L' (h.mono (by simp [Gen.rd])) _
      rw [e]
  | .ifz c g k, L, L', h, β => by
      simp only [Gen.sem]
      rw [Ex.sem_rd c L L' (h.mono (by simp [Gen.rd])) β,
        Gen.sem_rd g L L' (h.mono (by simp [Gen.rd])) β,
        Gen.sem_rd k L L' (h.mono (by simp [Gen.rd])) β]
  | .lett a g, L, L', h, β => by
      simp only [Gen.sem]
      rw [Ex.sem_rd a L L' (h.mono (by simp [Gen.rd])) β,
        Gen.sem_rd g L L' (h.mono (by simp [Gen.rd])) _]

theorem Gen.sem_inL (g : Gen) (hg : g.rd ≤ 1) (L : ℕ → List ℕ) (β : List ℕ) :
    g.sem L β = g.sem (inL (L 0)) β :=
  Gen.sem_rd g L _ (fun q hq => by
    obtain rfl : q = 0 := by omega
    rfl) β

end Reads

section Folds

open Polynomial

theorem gd_fold_add {n z f : Ex} (hn : n.Gd) (hzr : z.Gd) (hf : f.Gd) (G : Polynomial ℕ)
    (hf' : ∀ V L β, BL β V → LB L V → ∀ i < n.sem L β, ∀ a,
      f.sem L (i :: a :: β) ≤ a + G.eval V) : (Ex.fold n z f).Gd := by
  refine gd_fold hn hzr hf ?_
  obtain ⟨pn, hpn⟩ := hn.bound
  obtain ⟨pz, hpz⟩ := hzr.bound
  refine ⟨pz + pn * G, fun V L β hβ hL => ?_⟩
  have h1 := hpn V L β hβ hL
  have h2 := hpz V L β hβ hL
  generalize hn0 : n.sem L β = n0 at h1
  refine ⟨fun i a => a ≤ z.sem L β + (n0 - i) * G.eval V, by simp, fun i a h => ?_,
    fun i hi a ha => ?_⟩
  · have : (n0 - i) * G.eval V ≤ pn.eval V * G.eval V := Nat.mul_le_mul_right _ (by omega)
    simp only [eval_add, eval_mul]
    omega
  · have := hf' V L β hβ hL i (by omega) a
    dsimp only at ha ⊢
    have e1 : n0 - i = (n0 - (i + 1)) + 1 := by omega
    rw [e1, Nat.add_mul, one_mul]
    omega

end Folds

section Layout

open Polynomial

def stepE (q : ℕ) : Ex := addE (.bv 1) (addE (.num 1) (mulE (.num 2) (.get q (.bv 1))))

def cposE (q : ℕ) (b c : Ex) : Ex := .fold c (addE b (.num 1)) (stepE q)

theorem gd_stepE (q : ℕ) : (stepE q).Gd := by unfold stepE; gdt

theorem gd_cposE (q : ℕ) {b c : Ex} (hb : b.Gd) (hc : c.Gd) : (cposE q b c).Gd := by
  refine gd_fold_add hc (by gdt) (gd_stepE q) (1 + 2 * X) (fun V L β _ hL i _ a => ?_)
  simp only [stepE, sem_addE, sem_mulE, Ex.sem, List.getD_cons_succ, List.getD_cons_zero,
    eval_add, eval_mul, eval_X, eval_one, eval_ofNat]
  have hg : (L q).getD a 0 ≤ V := le_trans (getD_le_enc _ _) (hL q)
  omega

theorem serClauses_length_take_succ (G : CNF) (c : ℕ) (hc : c < G.length) :
    (serClauses (G.take (c + 1))).length =
      (serClauses (G.take c)).length + 1 + 2 * G[c].length := take_succ_flat G c hc

theorem lay_cl (pre post : List ℕ) (G : CNF) (c : ℕ) (hc : c < G.length) (i : ℕ)
    (hi : i < (serClause G[c]).length) :
    (pre ++ serCNF G ++ post).getD (pre.length + 1 + (serClauses (G.take c)).length + i) 0 =
      (serClause G[c]).getD i 0 := by
  have hf : serClauses G = serClauses (G.take c) ++ serClause G[c] ++
      serClauses (G.drop (c + 1)) := by
    unfold serClauses
    conv_lhs => rw [← List.take_append_drop c G]
    rw [List.flatMap_append, List.drop_eq_getElem_cons hc, List.flatMap_cons, List.append_assoc]
  have e : pre ++ serCNF G ++ post = (pre ++ [G.length] ++ serClauses (G.take c)) ++
      serClause G[c] ++ (serClauses (G.drop (c + 1)) ++ post) := by
    have : serCNF G = G.length :: serClauses G := rfl
    rw [this, hf]
    simp
  rw [e, show pre.length + 1 + (serClauses (G.take c)).length + i =
    (pre ++ [G.length] ++ serClauses (G.take c)).length + i by simp; omega, getD_at _ _ _ _ hi]

theorem lay_count (pre post : List ℕ) (G : CNF) :
    (pre ++ serCNF G ++ post).getD pre.length 0 = G.length := by
  have : pre ++ serCNF G ++ post = pre ++ [G.length] ++ (serClauses G ++ post) := by
    simp [serCNF, serClauses]
  rw [this, show pre.length = pre.length + 0 by rfl, getD_at _ _ _ _ (by simp)]
  rfl

section Pos

variable {L : ℕ → List ℕ} {q : ℕ} {pre post : List ℕ} {G : CNF} {b : Ex}

theorem cposE_sem (hL : L q = pre ++ serCNF G ++ post) (c : Ex) (β : List ℕ)
    (hb : b.sem L β = pre.length) (hc : c.sem L β ≤ G.length) :
    (cposE q b c).sem L β = pre.length + 1 + (serClauses (G.take (c.sem L β))).length := by
  simp only [cposE, stepE, Ex.sem, sem_addE, sem_mulE, List.getD_cons_succ, List.getD_cons_zero,
    hb]
  rw [dfold_const (fun a => a + (1 + 2 * (L q).getD a 0))]
  generalize c.sem L β = k at hc
  induction k with
  | zero => simp [serClauses]
  | succ k ih =>
      rw [Function.iterate_succ_apply', ih (by omega),
        serClauses_length_take_succ _ _ (by omega)]
      have hl := lay_cl pre post G k (by omega) 0 (by simp [serClause_length])
      rw [hL]
      simp only [Nat.add_zero] at hl
      rw [hl]
      simp [serClause]
      omega

theorem cl_facts (hL : L q = pre ++ serCNF G ++ post) (c : Ex) (β : List ℕ)
    (hb : b.sem L β = pre.length) (hc : c.sem L β < G.length) :
    (L q).getD ((cposE q b c).sem L β) 0 = G[c.sem L β].length ∧
    (∀ j < G[c.sem L β].length,
      (L q).getD ((cposE q b c).sem L β + (1 + 2 * j)) 0 = (G[c.sem L β].getD j (0, true)).1) ∧
    (∀ j < G[c.sem L β].length,
      (L q).getD ((cposE q b c).sem L β + (2 + 2 * j)) 0 =
        bitNat (G[c.sem L β].getD j (0, true)).2) := by
  rw [cposE_sem hL c β hb hc.le, hL]
  refine ⟨?_, fun j hj => ?_, fun j hj => ?_⟩
  · have hl := lay_cl pre post G _ hc 0 (by simp [serClause_length])
    rw [Nat.add_zero] at hl
    rw [hl]
    rfl
  · have hl := lay_cl pre post G _ hc (1 + 2 * j) (by simp [serClause_length]; omega)
    rw [hl, show 1 + 2 * j = 2 * j + 1 by omega, serClause, List.getD_cons_succ]
    exact (lits_getD _ j hj).1
  · have hl := lay_cl pre post G _ hc (2 + 2 * j) (by simp [serClause_length]; omega)
    rw [hl, show 2 + 2 * j = 2 * j + 1 + 1 by omega, serClause, List.getD_cons_succ]
    exact (lits_getD _ j hj).2

theorem cend_sem (hL : L q = pre ++ serCNF G ++ post) (β : List ℕ)
    (hb : b.sem L β = pre.length) :
    (cposE q b (.get q b)).sem L β = pre.length + (serCNF G).length := by
  have hcnt : (Ex.get q b).sem L β = G.length := by
    simp only [Ex.sem, hb, hL, lay_count]
  rw [cposE_sem hL _ β hb (by rw [hcnt]), hcnt, List.take_length]
  simp [serCNF, serClauses]
  omega

end Pos

end Layout

end B0016.Poly

namespace B0016.Poly

open B0016.Statements B0016

theorem cposE_le (q : ℕ) (b c : Ex) (L : ℕ → List ℕ) (β : List ℕ) (V : ℕ) (hL : LB L V) :
    (cposE q b c).sem L β ≤ b.sem L β + 1 + c.sem L β * (1 + 2 * V) := by
  simp only [cposE, stepE, Ex.sem, sem_addE, sem_mulE, List.getD_cons_succ, List.getD_cons_zero]
  rw [dfold_const (fun a => a + (1 + 2 * (L q).getD a 0))]
  generalize c.sem L β = k
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      have hg := le_trans (getD_le_enc (L q) (((fun a => a + (1 + 2 * (L q).getD a 0))^[k])
        (b.sem L β + 1))) (hL q)
      have e : (k + 1) * (1 + 2 * V) = k * (1 + 2 * V) + (1 + 2 * V) := Nat.succ_mul _ _
      omega

end B0016.Poly
