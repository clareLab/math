module

public import B0016.Poly.QueryFormula.Desc

@[expose] public section

namespace B0016.Poly

open B0016.Statements B0016

structure Par : Type where
  S : Ex
  N : Ex
  M : Ex
  P : Ex
  cv : Ex → ℕ → Ex
  cs : Ex → ℕ → Ex

structure ParOK (p : Par) (L : ℕ → List ℕ) (s n m : ℕ) (cl : ℕ → Clause) : Prop where
  hS : ∀ β, p.S.sem L β = s
  hN : ∀ β, p.N.sem L β = n
  hM : ∀ β, p.M.sem L β = m
  hP : ∀ β, p.P.sem L β = 2 ^ deg s
  hv : ∀ (c : Ex) (j : ℕ) β, c.sem L β < m →
    (p.cv c j).sem L β = ((cl (c.sem L β)).getD j (0, true)).1
  hs : ∀ (c : Ex) (j : ℕ) β, c.sem L β < m →
    decide ((p.cs c j).sem L β ≠ 0) = ((cl (c.sem L β)).getD j (0, true)).2

structure ParGd (p : Par) : Prop where
  gS : p.S.Gd
  gN : p.N.Gd
  gM : p.M.Gd
  gP : p.P.Gd
  gv : ∀ (c : Ex) (j : ℕ), c.Gd → (p.cv c j).Gd
  gs : ∀ (c : Ex) (j : ℕ), c.Gd → (p.cs c j).Gd

def Par.two (p : Par) (x : Ex) : Ex := cpowE x p.P

def Par.dg (p : Par) : Ex := subE (mulE (.num 6) p.S) (.num 1)

def Par.sd (p : Par) : Ex := p.two p.S

def Par.l2 (p : Par) : Ex := subE (mulE (.num 2) p.S) (.num 1)

def Par.m2 (p : Par) : Ex := p.two p.l2

def Par.cc (p : Par) : Ex := addE p.sd (.num 1)

def Par.n1 (p : Par) : Ex := subE p.N (.num 1)

section Facts

variable {p : Par} {L : ℕ → List ℕ} {s n m : ℕ} {cl : ℕ → Clause}

theorem two_le_P (s x : ℕ) (h : x ≤ deg s) : 2 ^ x ≤ 2 ^ deg s :=
  Nat.pow_le_pow_right (by omega) h

theorem ParOK.two (hp : ParOK p L s n m cl) (x : Ex) (β : List ℕ) (h : x.sem L β ≤ deg s) :
    (p.two x).sem L β = 2 ^ x.sem L β := by
  simp [Par.two, hp.hP, two_le_P s _ h]

theorem ParOK.dg (hp : ParOK p L s n m cl) (β : List ℕ) : p.dg.sem L β = deg s := by
  simp [Par.dg, hp.hS, deg, Ex.sem]

theorem ParOK.l2 (hp : ParOK p L s n m cl) (β : List ℕ) : p.l2.sem L β = 2 * s - 1 := by
  simp [Par.l2, hp.hS, Ex.sem]

theorem ParOK.sd (hp : ParOK p L s n m cl) (β : List ℕ) : p.sd.sem L β = side s := by
  rw [Par.sd, hp.two _ _ (by rw [hp.hS]; unfold deg; omega), hp.hS]
  rfl

theorem ParOK.m2 (hp : ParOK p L s n m cl) (β : List ℕ) : p.m2.sem L β = 2 ^ (2 * s - 1) := by
  rw [Par.m2, hp.two _ _ (by rw [hp.l2]; unfold deg; omega), hp.l2]

theorem ParOK.cc (hp : ParOK p L s n m cl) (β : List ℕ) : p.cc.sem L β = side s + 1 := by
  simp [Par.cc, hp.sd, Ex.sem]

theorem ParOK.n1 (hp : ParOK p L s n m cl) (β : List ℕ) : p.n1.sem L β = n - 1 := by
  simp [Par.n1, hp.hN, Ex.sem]

theorem ParOK.bit (hp : ParOK p L s n m cl) (x k : Ex) (β : List ℕ) (h : k.sem L β ≤ deg s) :
    decide ((bitE x k p.P).sem L β ≠ 0) = (x.sem L β).testBit (k.sem L β) := by
  rw [sem_bitE, hp.hP, bit_eq _ _ _ (two_le_P s _ h)]
  split_ifs with hb <;> simp [hb]

end Facts

theorem ParGd.two {p : Par} (hp : ParGd p) {x : Ex} (hx : x.Gd) : (p.two x).Gd := gd_cpowE hx hp.gP

theorem ParGd.dg {p : Par} (hp : ParGd p) : p.dg.Gd := gd_subE (gd_mulE (gd_num _) hp.gS) (gd_num _)

theorem ParGd.l2 {p : Par} (hp : ParGd p) : p.l2.Gd := gd_subE (gd_mulE (gd_num _) hp.gS) (gd_num _)

theorem ParGd.sd {p : Par} (hp : ParGd p) : p.sd.Gd := hp.two hp.gS

theorem ParGd.m2 {p : Par} (hp : ParGd p) : p.m2.Gd := hp.two hp.l2

theorem ParGd.cc {p : Par} (hp : ParGd p) : p.cc.Gd := gd_addE hp.sd (gd_num _)

theorem ParGd.n1 {p : Par} (hp : ParGd p) : p.n1.Gd := gd_subE hp.gN (gd_num _)

theorem ParGd.bit {p : Par} (hp : ParGd p) {x k : Ex} (hx : x.Gd) (hk : k.Gd) :
    (bitE x k p.P).Gd := gd_bitE hx hk hp.gP

def HGd (h : CellD → Gen) : Prop := ∀ c : CellD, c.Ok → (h c).Gd

def clauseG (p : Par) (h : CellD → Gen) : Gen :=
  .loop p.M (h (instr1D (.chk (.bv 0)) (orDD (.var (p.cv (.bv 0) 0), p.cs (.bv 0) 0)
    (.var (p.cv (.bv 0) 1), p.cs (.bv 0) 1))))

theorem sem_clauseG {p : Par} {L : ℕ → List ℕ} {s n m : ℕ} {cl : ℕ → Clause}
    (hp : ParOK p L s n m cl) {h : CellD → Gen} {Φ : (ℕ → List ℕ) → Cell → List ℕ}
    (hh : HOK h Φ L) (β : List ℕ) :
    (clauseG p h).sem L β = (clauseCells m cl).flatMap (Φ L) := by
  have hh' : ∀ c β, (h c).sem L β = Φ L (c.val L β) := fun c β => hh c β
  simp only [clauseG, Gen.sem, hp.hM, clauseCells, List.flatMap_map, hh']
  apply List.flatMap_congr
  intro c hc
  rw [List.mem_range] at hc
  congr 1
  have h0 : (Ex.bv 0).sem L (c :: β) = c := rfl
  simp only [val_instr1D, val_orDD, LitD.val, NodeD.val, h0]
  rw [hp.hv _ _ _ (by rw [h0]; exact hc), hp.hv _ _ _ (by rw [h0]; exact hc),
    hp.hs _ _ _ (by rw [h0]; exact hc), hp.hs _ _ _ (by rw [h0]; exact hc), h0]

def accG (p : Par) (h : CellD → Gen) : Gen :=
  let i1 : Ex := addE (.bv 0) (.num 1)
  .app (h (.acc (.bv 0) (.num 0),
      [((.coef (.num 0) (.bv 0), .num 1), .copy (.var (.num 0), .num 1) .mask),
        ((.coef (.num 0) (.bv 0), .num 0), .copy zeroLD (.var (.num 0)))]))
    (.loop p.n1 (genCat
      [h (instr1D (.lor (.bv 1) i1) (orDD (.acc (.bv 1) (.bv 0), .num 1) (.var i1, .num 1))),
        h (instr1D (.land (.bv 1) i1) (andDD (.acc (.bv 1) (.bv 0), .num 1) (.var i1, .num 1))),
        h (.acc (.bv 1) i1,
          [((.coef i1 (.bv 1), .num 1),
              .maj (.lor (.bv 1) i1, .num 1) (.land (.bv 1) i1, .num 0) zeroLD),
            ((.coef i1 (.bv 1), .num 0), .copy (.acc (.bv 1) (.bv 0), .num 1) .mask)])]))

def chainBlockG (p : Par) (h : CellD → Gen) : Gen := .loop p.dg (accG p h)

theorem sem_chainBlockG {p : Par} {L : ℕ → List ℕ} {s n m : ℕ} {cl : ℕ → Clause}
    (hp : ParOK p L s n m cl) {h : CellD → Gen} {Φ : (ℕ → List ℕ) → Cell → List ℕ}
    (hh : HOK h Φ L) (β : List ℕ) :
    (chainBlockG p h).sem L β = (chainBlock s n).flatMap (Φ L) := by
  have hh' : ∀ c β, (h c).sem L β = Φ L (c.val L β) := fun c β => hh c β
  simp only [chainBlockG, Gen.sem, hp.dg, chainBlock, List.flatMap_assoc]
  apply List.flatMap_congr
  intro k _
  simp only [accG, Gen.sem, hh', hp.n1, accCells, List.flatMap_cons, sem_genCat,
    List.flatMap_assoc, List.flatMap_nil, List.append_nil]
  congr 1

def chainG (len : Ex) (nm : Ex → NodeD) (el : Ex → LitD) (op : LitD → LitD → DefD)
    (h : CellD → Gen) : Gen :=
  .loop (subE len (.num 1)) (h (instr1D (nm (.bv 0))
    (op (.ite (.bv 0) (el (.num 0)).1 (nm (subE (.bv 0) (.num 1))),
        .ifz (.bv 0) (el (.num 0)).2 (.num 1))
      (el (addE (.bv 0) (.num 1))))))

theorem chainOut_range (name : ℕ → Node) (unit : NLit) (f : ℕ → NLit) (k : ℕ) :
    chainOut name unit ((List.range k).map f) =
      if k = 0 then unit else if k = 1 then f 0 else (name (k - 2), true) := by
  rcases k with _ | _ | k
  · rfl
  · rfl
  · rw [List.range_succ_eq_map, List.range_succ_eq_map]
    simp [chainOut]

theorem sem_chainG {len : Ex} {nm : Ex → NodeD} {el : Ex → LitD} {op : LitD → LitD → DefD}
    {h : CellD → Gen} {Φ : (ℕ → List ℕ) → Cell → List ℕ} {L : ℕ → List ℕ} (hh : HOK h Φ L)
    {β : List ℕ} (l : List NLit) (nmL : ℕ → Node) (opL : NLit → NLit → Def)
    (hlen : len.sem L β = l.length)
    (hnm : ∀ r (x : Ex), (nm x).val L (r :: β) = nmL (x.sem L (r :: β)))
    (hel : ∀ r (x : Ex), x.sem L (r :: β) < l.length →
      (el x).val L (r :: β) = l.getD (x.sem L (r :: β)) zeroL)
    (hop : ∀ u v L' β', (op u v).val L' β' = opL (u.val L' β') (v.val L' β')) :
    (chainG len nm el op h).sem L β = (chainCells nmL opL l).flatMap (Φ L) := by
  have hh' : ∀ c β, (h c).sem L β = Φ L (c.val L β) := fun c β => hh c β
  simp only [chainG, Gen.sem, hh', sem_subE, hlen, chainCells, List.flatMap_map]
  apply List.flatMap_congr
  intro r hr
  rw [List.mem_range] at hr
  simp only [Ex.sem] at hr
  congr 1
  rw [val_instr1D, hop, hnm]
  have e0 : (Ex.bv 0).sem L (r :: β) = r := rfl
  have hf : LitD.val L (r :: β) (NodeD.ite (.bv 0) (el (.num 0)).1 (nm (subE (.bv 0) (.num 1))),
      Ex.ifz (.bv 0) (el (.num 0)).2 (.num 1)) =
      if r = 0 then l.getD 0 zeroL else (nmL (r - 1), true) := by
    by_cases hr0 : r = 0
    · subst hr0
      have h0 := hel 0 (.num 0) (by simp [Ex.sem]; omega)
      simp only [Ex.sem] at h0
      rw [ite_eq_left rfl, ← h0]
      simp [LitD.val, NodeD.val, Ex.sem]
    · rw [ite_eq_right hr0]
      simp only [LitD.val, NodeD.val, Ex.sem, hnm, sem_subE]
      simp [hr0]
  have hs : LitD.val L (r :: β) (el (addE (.bv 0) (.num 1))) = l.getD (r + 1) zeroL := by
    rw [hel r _ (by simp [Ex.sem]; omega)]
    simp [Ex.sem]
  rw [hf, hs, e0]

def indOutD (p : Par) (g : Ex) : LitD :=
  (.ite p.l2 .mask (.ite (subE p.l2 (.num 1)) (.acc (.num 0) p.n1)
      (.ind g (subE p.l2 (.num 2)))),
    .ifz p.l2 (.num 0) (.ifz (subE p.l2 (.num 1)) (bitE g (.num 0) p.P) (.num 1)))

theorem val_indOutD {p : Par} {L : ℕ → List ℕ} {s n m : ℕ} {cl : ℕ → Clause}
    (hp : ParOK p L s n m cl) (g : Ex) (β : List ℕ) :
    (indOutD p g).val L β = indOut s n (g.sem L β) := by
  have hb := hp.bit g (.num 0) β (by simp [Ex.sem])
  simp only [Ex.sem] at hb
  simp only [indOut, indLits, chainOut_range]
  simp only [indOutD, LitD.val, NodeD.val, hp.l2, hp.n1, Ex.sem, sem_subE]
  by_cases h0 : 2 * s - 1 = 0
  · simp [h0, oneL]
  · by_cases h1 : 2 * s - 1 = 1
    · rw [h1]
      simp only [one_ne_zero, ite_false, Nat.sub_self, ite_true, labelL, hb]
    · simp [h0, h1, show 2 * s - 1 - 1 ≠ 0 by omega]

theorem getD_map_range (f : ℕ → NLit) (k i : ℕ) (h : i < k) :
    ((List.range k).map f).getD i zeroL = f i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]
  rfl

def indBlockG (p : Par) (h : CellD → Gen) : Gen :=
  .loop p.m2 (chainG p.l2 (fun x => .ind (.bv 1) x) (fun x => (.acc x p.n1, bitE (.bv 1) x p.P))
    andDD h)

theorem sem_indBlockG {p : Par} {L : ℕ → List ℕ} {s n m : ℕ} {cl : ℕ → Clause}
    (hp : ParOK p L s n m cl) {h : CellD → Gen} {Φ : (ℕ → List ℕ) → Cell → List ℕ}
    (hh : HOK h Φ L) (β : List ℕ) :
    (indBlockG p h).sem L β = (indBlock s n).flatMap (Φ L) := by
  simp only [indBlockG, Gen.sem, hp.m2, indBlock, List.flatMap_assoc]
  apply List.flatMap_congr
  intro g _
  refine sem_chainG hh (indLits s n g) (Node.ind g) andD (by simp [hp.l2, indLits])
    (fun r x => by simp [NodeD.val, Ex.sem]) (fun r x hx => ?_) (fun u v L' β' => val_andDD _ _ _ _)
  simp only [indLits, List.length_map, List.length_range] at hx
  rw [indLits, getD_map_range _ _ _ hx]
  have hb := hp.bit (.bv 1) x (r :: g :: β) (by unfold deg; omega)
  simp only [LitD.val, NodeD.val, hp.n1, labelL, hb]
  rfl

def hotBlockG (p : Par) (h : CellD → Gen) : Gen :=
  .loop (.num 4) (.loop p.sd (chainG p.S (fun x => .hot (.bv 2) (.bv 1) x)
    (fun x => (.acc (addE (addE p.l2 (mulE (.bv 2) p.S)) x) p.n1, bitE (.bv 1) x p.P)) andDD h))

theorem sem_hotBlockG {p : Par} {L : ℕ → List ℕ} {s n m : ℕ} {cl : ℕ → Clause}
    (hp : ParOK p L s n m cl) {h : CellD → Gen} {Φ : (ℕ → List ℕ) → Cell → List ℕ}
    (hh : HOK h Φ L) (β : List ℕ) :
    (hotBlockG p h).sem L β = (hotBlock s n).flatMap (Φ L) := by
  simp only [hotBlockG, Gen.sem, hp.sd, hotBlock, List.flatMap_assoc, Ex.sem]
  apply List.flatMap_congr
  intro e _
  apply List.flatMap_congr
  intro l _
  refine sem_chainG hh (hotLits s n e l) (Node.hot e l) andD (by simp [hp.hS, hotLits])
    (fun r x => by simp [NodeD.val, Ex.sem]) (fun r x hx => ?_) (fun u v L' β' => val_andDD _ _ _ _)
  simp only [hotLits, List.length_map, List.length_range] at hx
  rw [hotLits, getD_map_range _ _ _ hx]
  have hb := hp.bit (.bv 1) x (r :: l :: e :: β) (by unfold deg; omega)
  simp only [LitD.val, NodeD.val, hp.n1, labelL, hb, sem_addE, sem_mulE, hp.l2, hp.hS]
  rfl

def vtxBlockG (p : Par) (h : CellD → Gen) : Gen :=
  .loop (addE p.sd (.num 1)) (.loop p.sd (.loop p.sd (h (instr1D (.vtx (.bv 2) (.bv 1) (.bv 0))
    (andDD (.sel (.num 0) (.bv 2) (.bv 1) (.num 2), .num 1)
      (.sel (.num 1) (.bv 2) (.bv 0) (.num 2), .num 1))))))

theorem sem_vtxBlockG {p : Par} {L : ℕ → List ℕ} {s n m : ℕ} {cl : ℕ → Clause}
    (hp : ParOK p L s n m cl) {h : CellD → Gen} {Φ : (ℕ → List ℕ) → Cell → List ℕ}
    (hh : HOK h Φ L) (β : List ℕ) :
    (vtxBlockG p h).sem L β = (vtxBlock s).flatMap (Φ L) := by
  have hh' : ∀ c β, (h c).sem L β = Φ L (c.val L β) := fun c β => hh c β
  simp only [vtxBlockG, Gen.sem, hp.sd, vtxBlock, List.flatMap_assoc, sem_addE, Ex.sem, hh',
    List.flatMap_map]
  rfl

theorem filter_range_eq (M K : ℕ) (Pp : ℕ → Bool) (φ : ℕ → ℕ) (hm : StrictMono φ)
    (h1 : ∀ r < K, φ r < M ∧ Pp (φ r) = true) (h2 : ∀ g < M, Pp g = true → ∃ r < K, φ r = g) :
    (List.range M).filter Pp = (List.range K).map φ := by
  apply List.Pairwise.eq_of_mem_iff (r := (· < ·))
  · exact List.pairwise_lt_range.filter _
  · rw [List.pairwise_map]
    exact List.pairwise_lt_range.imp (fun h => hm h)
  · intro g
    simp only [List.mem_filter, List.mem_range, List.mem_map]
    constructor
    · rintro ⟨hg, hp⟩
      obtain ⟨r, hr, rfl⟩ := h2 g hg hp
      exact ⟨r, hr, rfl⟩
    · rintro ⟨r, hr, rfl⟩
      exact h1 r hr

def cA (s : ℕ) : ℕ := side s + 1

def kF (s G : ℕ) : ℕ := (2 ^ (2 * s - 1) + cA s - 1 - G) / cA s

def aS (s G r : ℕ) : ℕ := (G + cA s - 1 - r % cA s) % cA s

def φS (s G r : ℕ) : ℕ := r * cA s + aS s G r

def kS (s G : ℕ) : ℕ :=
  ((List.range (2 ^ (2 * s - 1))).map fun r => if φS s G r < 2 ^ (2 * s - 1) then 1 else 0).sum

theorem cA_pos (s : ℕ) : 2 ≤ cA s := by
  have : 1 ≤ side s := Nat.one_le_two_pow
  unfold cA
  omega

theorem mod_two_c (x c : ℕ) (_hc : 0 < c) (hx : x < 2 * c) :
    x % c = if x < c then x else x - c := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

theorem pairB_iff (c G a r : ℕ) (hc : 0 < c) (hG : G < c) (ha : a < c) :
    (a + 1 + r) % c = G ↔ a = (G + c - 1 - r % c) % c := by
  have ht := Nat.mod_lt r hc
  rw [← Nat.add_mod_mod (a + 1) r c]
  generalize r % c = t at *
  rw [mod_two_c (a + 1 + t) c hc (by omega), mod_two_c (G + c - 1 - t) c hc (by omega)]
  split_ifs <;> omega

theorem fstLits_eq (s n G : ℕ) (hG : G < cA s) :
    fstLits s n G = (List.range (kF s G)).map fun r => indOut s n (G + r * cA s) := by
  have := cA_pos s
  rw [fstLits, show (fun r => indOut s n (G + r * cA s)) =
    indOut s n ∘ (fun r => G + r * cA s) from rfl, ← List.map_map]
  congr 1
  apply filter_range_eq
  · intro a b hab
    simp only
    nlinarith
  · intro r hr
    have := (Nat.le_div_iff_mul_le (by omega)).1 (show r + 1 ≤ kF s G by unfold kF at hr ⊢; omega)
    have e1 : (r + 1) * cA s = r * cA s + cA s := by ring
    refine ⟨by omega, ?_⟩
    apply decide_eq_true
    show (G + r * cA s) % cA s = G
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hG]
  · intro g hg hp
    have hp' : g % cA s = G := of_decide_eq_true hp
    have h1 := Nat.div_add_mod g (cA s)
    rw [hp'] at h1
    refine ⟨g / cA s, ?_, ?_⟩
    · have : g / cA s + 1 ≤ kF s G := by
        unfold kF
        rw [Nat.le_div_iff_mul_le (by omega)]
        have e1 : (g / cA s + 1) * cA s = cA s * (g / cA s) + cA s := by ring
        omega
      omega
    · have e1 : G + g / cA s * cA s = cA s * (g / cA s) + G := by ring
      omega

theorem aS_lt (s G r : ℕ) : aS s G r < cA s := Nat.mod_lt _ (by have := cA_pos s; omega)

theorem φS_mono (s G : ℕ) : StrictMono (φS s G) := by
  apply strictMono_nat_of_lt_succ
  intro r
  have := aS_lt s G r
  unfold φS
  nlinarith

theorem φS_mod (s G r : ℕ) : φS s G r % cA s = aS s G r := by
  unfold φS
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (aS_lt s G r)]

theorem φS_div (s G r : ℕ) : φS s G r / cA s = r := by
  unfold φS
  rw [Nat.mul_comm, Nat.mul_add_div (by have := cA_pos s; omega),
    Nat.div_eq_of_lt (aS_lt s G r), Nat.add_zero]

theorem sum_prefix (Q : ℕ → Prop) [DecidablePred Q] (hQ : ∀ r, Q (r + 1) → Q r) :
    ∀ M, ((List.range M).map fun r => if Q r then 1 else 0).sum ≤ M ∧
      ∀ r < M, (Q r ↔ r < ((List.range M).map fun r => if Q r then 1 else 0).sum)
  | 0 => by simp
  | M + 1 => by
      obtain ⟨h1, h2⟩ := sum_prefix Q hQ M
      rw [List.range_succ, List.map_append, List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      by_cases hM : Q M
      · have hall : ∀ r ≤ M, Q r := by
          intro r hr
          induction hr using Nat.decreasingInduction with
          | self => exact hM
          | of_succ k _ ih => exact hQ k ih
        have e : ((List.range M).map fun r => if Q r then 1 else 0).sum = M := by
          by_contra hne
          have hlt : ((List.range M).map fun r => if Q r then 1 else 0).sum < M := by omega
          have := (h2 _ hlt).1 (hall _ (by omega))
          omega
        rw [ite_eq_left hM, e]
        exact ⟨le_rfl, fun r hr => ⟨fun _ => hr, fun _ => hall r (by omega)⟩⟩
      · rw [ite_eq_right hM, add_zero]
        refine ⟨by omega, fun r hr => ?_⟩
        rcases Nat.lt_or_ge r M with h | h
        · exact h2 r h
        · have : r = M := by omega
          subst this
          constructor
          · exact fun h => absurd h hM
          · intro h
            omega

theorem kS_spec (s G : ℕ) : kS s G ≤ 2 ^ (2 * s - 1) ∧
    ∀ r < 2 ^ (2 * s - 1), (φS s G r < 2 ^ (2 * s - 1) ↔ r < kS s G) :=
  sum_prefix (fun r => φS s G r < 2 ^ (2 * s - 1))
    (fun r h => lt_of_le_of_lt ((φS_mono s G).monotone (Nat.le_succ r)) h) _

theorem sndLits_eq (s n G : ℕ) (hG : G < cA s) :
    sndLits s n G = (List.range (kS s G)).map fun r => indOut s n (φS s G r) := by
  have hc := cA_pos s
  obtain ⟨hk, hpre⟩ := kS_spec s G
  rw [sndLits, show (fun r => indOut s n (φS s G r)) = indOut s n ∘ (φS s G) from rfl,
    ← List.map_map]
  congr 1
  apply filter_range_eq _ _ _ _ (φS_mono s G)
  · intro r hr
    refine ⟨(hpre r (by omega)).2 hr, ?_⟩
    apply decide_eq_true
    show (φS s G r % cA s + 1 + φS s G r / cA s) % cA s = G
    rw [φS_mod, φS_div]
    exact (pairB_iff _ G _ r (by omega) hG (aS_lt s G r)).2 rfl
  · intro g hg hp
    have hp' : (g % cA s + 1 + g / cA s) % cA s = G := of_decide_eq_true hp
    have ha := (pairB_iff _ G _ (g / cA s) (by omega) hG (Nat.mod_lt _ (by omega))).1 hp'
    have he : φS s G (g / cA s) = g := by
      unfold φS aS
      rw [← ha]
      have := Nat.div_add_mod g (cA s)
      linarith
    refine ⟨g / cA s, ?_, he⟩
    have hr : g / cA s < 2 ^ (2 * s - 1) := lt_of_le_of_lt (Nat.div_le_self _ _) hg
    exact (hpre _ hr).1 (by rw [he]; exact hg)

theorem dfold_sum (f : ℕ → ℕ) :
    ∀ m z, dfold (fun i a => a + f i) m z = z + ((List.range m).map f).sum
  | 0, z => by simp [dfold]
  | m + 1, z => by
      rw [dfold, dfold_sum f m, List.range_succ, List.map_append, List.sum_append]
      simp
      omega

def kFE (p : Par) (G : Ex) : Ex := divE (subE (subE (addE p.m2 p.cc) (.num 1)) G) p.cc

def aSE (p : Par) (G r : Ex) : Ex := modE (subE (subE (addE G p.cc) (.num 1)) (modE r p.cc)) p.cc

def φSE (p : Par) (G r : Ex) : Ex := addE (mulE r p.cc) (aSE p G r)

def kSE (p : Par) (G : Ex) : Ex :=
  .fold p.m2 (.num 0) (addE (.bv 1) (ltE (φSE p (lift 2 G) (.bv 0)) p.m2))

section Group

variable {p : Par} {L : ℕ → List ℕ} {s n m : ℕ} {cl : ℕ → Clause}

theorem ParOK.kFv (hp : ParOK p L s n m cl) (G : Ex) (β : List ℕ) :
    (kFE p G).sem L β = Poly.kF s (G.sem L β) := by
  simp only [kFE, sem_divE, sem_subE, sem_addE, hp.m2, hp.cc, Ex.sem, Poly.kF, Poly.cA]

theorem ParOK.φSv (hp : ParOK p L s n m cl) (G r : Ex) (β : List ℕ) :
    (φSE p G r).sem L β = Poly.φS s (G.sem L β) (r.sem L β) := by
  simp only [φSE, aSE, sem_addE, sem_mulE, sem_modE, sem_subE, hp.cc, Ex.sem, Poly.φS, Poly.aS,
    Poly.cA]

theorem ParOK.kSv (hp : ParOK p L s n m cl) (G : Ex) (β : List ℕ) :
    (kSE p G).sem L β = Poly.kS s (G.sem L β) := by
  simp only [kSE, Ex.sem, sem_addE, sem_ltE, hp.m2, hp.φSv, sem_lift2, List.getD_cons_succ,
    List.getD_cons_zero]
  rw [dfold_sum (fun i => if Poly.φS s (G.sem L β) i < 2 ^ (2 * s - 1) then 1 else 0)]
  simp [Poly.kS]

end Group

def fstOutD (p : Par) (G : Ex) : LitD :=
  (.ite (kFE p G) .mask (.ite (subE (kFE p G) (.num 1)) (indOutD p G).1
      (.fst G (subE (kFE p G) (.num 2)))),
    .ifz (kFE p G) (.num 1) (.ifz (subE (kFE p G) (.num 1)) (indOutD p G).2 (.num 1)))

def sndOutD (p : Par) (G : Ex) : LitD :=
  (.ite (kSE p G) .mask (.ite (subE (kSE p G) (.num 1)) (indOutD p (φSE p G (.num 0))).1
      (.snd G (subE (kSE p G) (.num 2)))),
    .ifz (kSE p G) (.num 1) (.ifz (subE (kSE p G) (.num 1)) (indOutD p (φSE p G (.num 0))).2
      (.num 1)))

def hotOutD (p : Par) (e l : Ex) : LitD :=
  (.ite p.S .mask (.ite (subE p.S (.num 1)) (.acc (addE p.l2 (mulE e p.S)) p.n1)
      (.hot e l (subE p.S (.num 2)))),
    .ifz p.S (.num 0) (.ifz (subE p.S (.num 1)) (bitE l (.num 0) p.P) (.num 1)))

theorem val_fstOutD {p : Par} {L : ℕ → List ℕ} {s n m : ℕ} {cl : ℕ → Clause}
    (hp : ParOK p L s n m cl) (G : Ex) (β : List ℕ) (hG : G.sem L β < cA s) :
    (fstOutD p G).val L β = fstOut s n (G.sem L β) := by
  rw [fstOut, fstLits_eq _ _ _ hG, chainOut_range]
  have hi := val_indOutD hp G β
  simp only [LitD.val] at hi
  simp only [fstOutD, LitD.val, NodeD.val, hp.kFv, sem_subE, Ex.sem]
  rcases (show Poly.kF s (G.sem L β) = 0 ∨ Poly.kF s (G.sem L β) = 1 ∨
      2 ≤ Poly.kF s (G.sem L β) by omega) with h | h | h
  · rw [h]
    simp [zeroL]
  · rw [h]
    simp only [one_ne_zero, ite_false, Nat.sub_self, ite_true, zero_mul, add_zero]
    exact hi
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    simp

theorem val_sndOutD {p : Par} {L : ℕ → List ℕ} {s n m : ℕ} {cl : ℕ → Clause}
    (hp : ParOK p L s n m cl) (G : Ex) (β : List ℕ) (hG : G.sem L β < cA s) :
    (sndOutD p G).val L β = sndOut s n (G.sem L β) := by
  rw [sndOut, sndLits_eq _ _ _ hG, chainOut_range]
  have hi := val_indOutD hp (φSE p G (.num 0)) β
  simp only [LitD.val, hp.φSv] at hi
  simp only [sndOutD, LitD.val, NodeD.val, hp.kSv, sem_subE, Ex.sem]
  rcases (show Poly.kS s (G.sem L β) = 0 ∨ Poly.kS s (G.sem L β) = 1 ∨
      2 ≤ Poly.kS s (G.sem L β) by omega) with h | h | h
  · rw [h]
    simp [zeroL]
  · rw [h]
    simp only [one_ne_zero, ite_false, Nat.sub_self, ite_true]
    simpa [Ex.sem] using hi
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    simp

theorem val_hotOutD {p : Par} {L : ℕ → List ℕ} {s n m : ℕ} {cl : ℕ → Clause}
    (hp : ParOK p L s n m cl) (e l : Ex) (β : List ℕ) :
    (hotOutD p e l).val L β = hotOut s n (e.sem L β) (l.sem L β) := by
  rw [hotOut, hotLits, chainOut_range]
  have hb := hp.bit l (.num 0) β (by simp [Ex.sem])
  simp only [Ex.sem] at hb
  simp only [hotOutD, LitD.val, NodeD.val, hp.hS, hp.l2, hp.n1, sem_subE, sem_addE, sem_mulE,
    Ex.sem]
  rcases (show s = 0 ∨ s = 1 ∨ 2 ≤ s by omega) with h | h | h
  · subst h
    simp [oneL]
  · subst h
    simp only [one_ne_zero, ite_false, Nat.sub_self, ite_true, labelL, add_zero, hb]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    simp

def groupBlockG (p : Par) (h : CellD → Gen) : Gen :=
  .loop (addE p.sd (.num 1)) (.app
    (chainG (kFE p (.bv 0)) (fun x => .fst (.bv 1) x)
      (fun x => indOutD p (addE (.bv 1) (mulE x p.cc))) orDD h)
    (chainG (kSE p (.bv 0)) (fun x => .snd (.bv 1) x) (fun x => indOutD p (φSE p (.bv 1) x))
      orDD h))

theorem sem_groupBlockG {p : Par} {L : ℕ → List ℕ} {s n m : ℕ} {cl : ℕ → Clause}
    (hp : ParOK p L s n m cl) {h : CellD → Gen} {Φ : (ℕ → List ℕ) → Cell → List ℕ}
    (hh : HOK h Φ L) (β : List ℕ) :
    (groupBlockG p h).sem L β = (groupBlock s n).flatMap (Φ L) := by
  simp only [groupBlockG, Gen.sem, hp.sd, sem_addE, Ex.sem, groupBlock, List.flatMap_assoc,
    List.flatMap_append]
  apply List.flatMap_congr
  intro G hG
  rw [List.mem_range] at hG
  have hG' : G < cA s := hG
  congr 1
  · refine sem_chainG hh (fstLits s n G) (Node.fst G) orD ?_
      (fun r x => by simp [NodeD.val, Ex.sem])
      (fun r x hx => ?_) (fun u v L' β' => val_orDD _ _ _ _)
    · rw [hp.kFv, fstLits_eq _ _ _ hG']
      simp [Ex.sem]
    · rw [fstLits_eq _ _ _ hG'] at hx ⊢
      simp only [List.length_map, List.length_range] at hx
      rw [getD_map_range _ _ _ hx, val_indOutD hp]
      simp [Ex.sem, hp.cc, cA]
  · refine sem_chainG hh (sndLits s n G) (Node.snd G) orD ?_
      (fun r x => by simp [NodeD.val, Ex.sem])
      (fun r x hx => ?_) (fun u v L' β' => val_orDD _ _ _ _)
    · rw [hp.kSv, sndLits_eq _ _ _ hG']
      simp [Ex.sem]
    · rw [sndLits_eq _ _ _ hG'] at hx ⊢
      simp only [List.length_map, List.length_range] at hx
      rw [getD_map_range _ _ _ hx, val_indOutD hp, hp.φSv]
      simp [Ex.sem]

def selBlockG (p : Par) (h : CellD → Gen) : Gen :=
  .loop (.num 2) (.loop (addE p.sd (.num 1)) (.loop p.sd (genCat
    [h (instr1D (.sel (.bv 2) (.bv 1) (.bv 0) (.num 0))
        (andDD (fstOutD p (.bv 1)) (hotOutD p (.bv 2) (.bv 0)))),
      h (instr1D (.sel (.bv 2) (.bv 1) (.bv 0) (.num 1))
        (andDD (sndOutD p (.bv 1)) (hotOutD p (addE (.bv 2) (.num 2)) (.bv 0)))),
      h (instr1D (.sel (.bv 2) (.bv 1) (.bv 0) (.num 2))
        (orDD (.sel (.bv 2) (.bv 1) (.bv 0) (.num 0), .num 1)
          (.sel (.bv 2) (.bv 1) (.bv 0) (.num 1), .num 1)))])))

theorem sem_selBlockG {p : Par} {L : ℕ → List ℕ} {s n m : ℕ} {cl : ℕ → Clause}
    (hp : ParOK p L s n m cl) {h : CellD → Gen} {Φ : (ℕ → List ℕ) → Cell → List ℕ}
    (hh : HOK h Φ L) (β : List ℕ) :
    (selBlockG p h).sem L β = (selBlock s n).flatMap (Φ L) := by
  have hh' : ∀ c β, (h c).sem L β = Φ L (c.val L β) := fun c β => hh c β
  simp only [selBlockG, Gen.sem, hp.sd, sem_addE, Ex.sem, selBlock, List.flatMap_assoc,
    sem_genCat]
  apply List.flatMap_congr
  intro e _
  apply List.flatMap_congr
  intro G hG
  rw [List.mem_range] at hG
  have hG' : G < cA s := hG
  apply List.flatMap_congr
  intro l _
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hh', val_instr1D, val_andDD,
    val_orDD]
  rw [val_fstOutD hp _ _ (by simpa [Ex.sem] using hG'),
    val_sndOutD hp _ _ (by simpa [Ex.sem] using hG'),
    val_hotOutD hp, val_hotOutD hp]
  simp [NodeD.val, LitD.val, Ex.sem]

def coreG (p : Par) (h : CellD → Gen) : Gen :=
  genCat [clauseG p h, chainBlockG p h, indBlockG p h, groupBlockG p h, hotBlockG p h,
    selBlockG p h, vtxBlockG p h]

theorem sem_coreG {p : Par} {L : ℕ → List ℕ} {s n m : ℕ} {cl : ℕ → Clause}
    (hp : ParOK p L s n m cl) {h : CellD → Gen} {Φ : (ℕ → List ℕ) → Cell → List ℕ}
    (hh : HOK h Φ L) (β : List ℕ) :
    (coreG p h).sem L β = (coreCells s n m cl).flatMap (Φ L) := by
  simp only [coreG, sem_genCat, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    sem_clauseG hp hh, sem_chainBlockG hp hh, sem_indBlockG hp hh, sem_groupBlockG hp hh,
    sem_hotBlockG hp hh, sem_selBlockG hp hh, sem_vtxBlockG hp hh, coreCells,
    List.flatMap_append, List.append_assoc]

end B0016.Poly
