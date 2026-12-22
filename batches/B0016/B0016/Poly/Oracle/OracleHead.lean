module

public import B0016.Poly.Oracle.ListLemmas

@[expose] public section

namespace B0016.Poly

open B0016.Statements B0016

section Defs

def e0E : Ex := cposE 0 (.num 0) (.get 0 (.num 0))

def vOE : Ex := addE (addE e0E (.num 1)) (.get 0 e0E)

def nOE : Ex := cposE 0 (addE vOE (.num 1)) (.get 0 (addE vOE (.num 1)))

def nH : Ex := .get 0 nOE

def mH : Ex := .get 0 (addE nOE (.num 1))

def tOE : Ex := cposE 0 (addE nOE (.num 1)) (.get 0 (addE nOE (.num 1)))

def ckE : Ex :=
  addE (addE (mulE (.num 5) nH) (mulE (.num 4) (subE nH (.num 1)))) (.num 4)

def topE : Ex :=
  addE (addE (addE (addE (addE nH (mulE (addE nH (.num 1)) nH)) (addE nH (.num 1)))
    (mulE (addE nH (.num 1)) (subE (mulE (.num 2) nH) (.num 1))))
    (addE mH (mulE (addE nH (.num 1)) ckE))) (.num 2)

def sH (s₀ : ℕ) : Ex := maxE (.num (max s₀ 2)) (clogE topE)

def dH (s₀ : ℕ) : Ex := subE (mulE (.num 6) (sH s₀)) (.num 1)

def capH (s₀ : ℕ) : Ex := mulE (.num (2 ^ (6 * max s₀ 2))) (powE (mulE (.num 2) topE) 6)

def qH (s₀ : ℕ) : Ex := cpowE (dH s₀) (capH s₀)

def TH : Ex := mulE (.num 80) (addE nH (.num 1))

def baseH (s₀ : ℕ) : Ex := randSumE (dH s₀) nH TH

def projG : Gen := .loop e0E (.push (.get 0 (.bv 0)))

end Defs

section Gd

open Polynomial

theorem gd_e0E : e0E.Gd := gd_cposE 0 (gd_num 0) (by gdt)

theorem gd_vOE : vOE.Gd := by unfold vOE; have := gd_e0E; gdt

theorem gd_nOE : nOE.Gd := by unfold nOE; have := gd_vOE; exact gd_cposE 0 (by gdt) (by gdt)

theorem gd_nH : nH.Gd := by unfold nH; have := gd_nOE; gdt

theorem gd_mH : mH.Gd := by unfold mH; have := gd_nOE; gdt

theorem gd_tOE : tOE.Gd := by unfold tOE; have := gd_nOE; exact gd_cposE 0 (by gdt) (by gdt)

theorem gd_ckE : ckE.Gd := by unfold ckE; have := gd_nH; gdt

theorem gd_topE : topE.Gd := by unfold topE; have := gd_nH; have := gd_mH; have := gd_ckE; gdt

theorem gd_sH (s₀ : ℕ) : (sH s₀).Gd := gd_maxE (gd_num _) (gd_clogE gd_topE)

theorem gd_dH (s₀ : ℕ) : (dH s₀).Gd := by unfold dH; have := gd_sH s₀; gdt

theorem gd_capH (s₀ : ℕ) : (capH s₀).Gd := by
  unfold capH
  exact gd_mulE (gd_num _) (gd_powE (gd_mulE (gd_num 2) gd_topE) 6)

theorem gd_qH (s₀ : ℕ) : (qH s₀).Gd := gd_cpowE (gd_dH s₀) (gd_capH s₀)

theorem gd_TH : TH.Gd := by unfold TH; have := gd_nH; gdt

theorem gd_baseH (s₀ : ℕ) : (baseH s₀).Gd :=
  gd_randSumE (gd_dH s₀) gd_nH gd_TH (fun _ _ _ => rfl) (fun _ _ _ => rfl)

theorem gd_projG : projG.Gd := by
  unfold projG
  exact ggd_loop gd_e0E (ggd_push (by gdt))

end Gd

section Math

theorem sum_lt_count : ∀ X c : ℕ,
    ((List.range X).map (fun i => if i < c then 1 else 0)).sum = min X c
  | 0, c => by simp
  | X + 1, c => by
      rw [List.range_succ, List.map_append, List.sum_append, sum_lt_count X c]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      split_ifs <;> omega

theorem clogE_sem (x : Ex) (L : ℕ → List ℕ) (β : List ℕ) :
    (clogE x).sem L β = Nat.clog 2 (x.sem L β) := by
  simp only [clogE, Ex.sem]
  have e : (fun i a => (addE (.bv 1) (ltE (cpowE (.bv 0) (lift 2 x)) (lift 2 x))).sem L
      (i :: a :: β)) = fun i a => a + (if i < Nat.clog 2 (x.sem L β) then 1 else 0) := by
    funext i a
    simp only [sem_addE, sem_ltE, sem_cpowE, sem_lift2, Ex.sem, List.getD_cons_succ,
      List.getD_cons_zero]
    congr 1
    have h1 : min (2 ^ i) (x.sem L β) < x.sem L β ↔ 2 ^ i < x.sem L β := by
      constructor
      · intro h
        by_contra h'
        rw [min_eq_right (by omega)] at h
        omega
      · intro h
        rw [min_eq_left (by omega)]
        exact h
    rw [← Nat.lt_clog_iff_pow_lt (by norm_num)] at h1
    by_cases h : i < Nat.clog 2 (x.sem L β)
    · rw [ite_eq_left (h1.2 h), ite_eq_left h]
    · rw [ite_eq_right (fun h' => h (h1.1 h')), ite_eq_right h]
  rw [e, dfold_sum, sum_lt_count]
  have : Nat.clog 2 (x.sem L β) ≤ x.sem L β := by
    rw [Nat.clog_le_iff_le_pow (by norm_num)]
    exact le_of_lt Nat.lt_two_pow_self
  omega

theorem powE_sem (e : Ex) (L : ℕ → List ℕ) (β : List ℕ) :
    ∀ k, (powE e k).sem L β = e.sem L β ^ k
  | 0 => by simp [powE, Ex.sem]
  | k + 1 => by rw [powE, sem_mulE, powE_sem e L β k, pow_succ]

theorem two_pow_clog_le (Y : ℕ) (hY : 2 ≤ Y) : 2 ^ Nat.clog 2 Y ≤ 2 * Y := by
  have h := Nat.pow_pred_clog_lt_self 2 (show 1 < Y by omega)
  rcases Nat.eq_zero_or_pos (Nat.clog 2 Y) with h0 | h0
  · rw [h0]; omega
  · have : 2 ^ Nat.clog 2 Y = 2 * 2 ^ (Nat.clog 2 Y).pred := by
      rw [← pow_succ']
      congr 1
      rw [Nat.pred_eq_sub_one]
      omega
    omega

theorem cap_ok (s₀ Y : ℕ) (hY : 2 ≤ Y) :
    2 ^ (6 * max (max s₀ 2) (Nat.clog 2 Y) - 1) ≤ 2 ^ (6 * max s₀ 2) * (2 * Y) ^ 6 := by
  set a := max s₀ 2
  set c := Nat.clog 2 Y
  have h1 : 2 ^ (6 * max a c - 1) ≤ 2 ^ (6 * (a + c)) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 2 ^ (6 * (a + c)) = 2 ^ (6 * a) * (2 ^ c) ^ 6 := by
    rw [Nat.mul_add, pow_add, ← pow_mul, Nat.mul_comm c 6]
  have h3 : (2 ^ c) ^ 6 ≤ (2 * Y) ^ 6 := Nat.pow_le_pow_left (two_pow_clog_le Y hY) 6
  calc 2 ^ (6 * max a c - 1) ≤ 2 ^ (6 * a) * (2 ^ c) ^ 6 := h2 ▸ h1
    _ ≤ 2 ^ (6 * a) * (2 * Y) ^ 6 := Nat.mul_le_mul_left _ h3

end Math

section HeadSem

def A2gen (G : CNF) (r : Word) (vc : ℕ) (C : CNF) (n : ℕ) (F : CNF) (Z : List ℕ) : List ℕ :=
  serCNF G ++ serBits r ++ (vc :: serCNF C) ++ (n :: serCNF F) ++ Z

def A2ser (G : CNF) (r : Word) (vc : ℕ) (C : CNF) (n : ℕ) (F : CNF)
    (TL : List (ℕ × CNF × List ℕ)) : List ℕ :=
  A2gen G r vc C n F (serRounds TL)

def topV (n : ℕ) (F : CNF) : ℕ := (roundOf n F n).1 + (roundOf n F n).2.1.length + 2

def sV (s₀ n : ℕ) (F : CNF) : ℕ := max (max s₀ 2) (Nat.clog 2 (topV n F))

theorem serBits_length (r : Word) : (serBits r).length = r.length + 1 := by
  simp [serBits]

theorem pre_vc {G : CNF} {r : Word} :
    (serCNF G ++ serBits r).length = (serCNF G).length + 1 + r.length := by
  simp [serBits]
  omega

theorem pre_n {G : CNF} {r : Word} {vc : ℕ} {C : CNF} :
    (serCNF G ++ serBits r ++ (vc :: serCNF C)).length =
    (serCNF G).length + 1 + r.length + 1 + (serCNF C).length := by
  simp [serBits]
  omega

theorem checkLen_eq (m : ℕ) : 5 * m + 4 * (m - 1) + 4 = checkLen m := by
  simp [checkLen]
  omega

theorem roundOf_top (m : ℕ) (H : CNF) :
    (roundOf m H m).1 = m + (m + 1) * m + (m + 1) + (m + 1) * (2 * m - 1) ∧
      (roundOf m H m).2.1.length = H.length + (m + 1) * checkLen m := by
  have hk : m % (m + 1) + 1 = m + 1 := by rw [Nat.mod_eq_of_lt (by omega)]
  have hf : ∀ k, ((List.range k).flatMap (checkCl m k)).length = k * checkLen m := by
    intro k
    rw [List.length_flatMap]
    simp [checkCl_length]
  refine ⟨?_, ?_⟩
  · simp only [roundOf, isoForm, hk]
  · simp only [roundOf, isoForm, hk, List.length_append, hf]

variable {L : ℕ → List ℕ} {G : CNF} {r : Word} {vc n : ℕ} {C F : CNF} {Z : List ℕ}
variable (hL : L 0 = A2gen G r vc C n F Z)
include hL

theorem hs_e0 (β : List ℕ) : e0E.sem L β = (serCNF G).length := by
  have h := cend_sem (L := L) (q := 0) (pre := []) (G := G) (b := .num 0)
    (post := serBits r ++ (vc :: serCNF C) ++ (n :: serCNF F) ++ Z)
    (by rw [hL]; simp [A2gen]) β rfl
  simpa [e0E] using h

theorem hs_rl : (L 0).getD (serCNF G).length 0 = r.length := by
  rw [hL, show A2gen G r vc C n F Z = serCNF G ++ [r.length] ++
    (r.map bitNat ++ (vc :: serCNF C) ++ (n :: serCNF F) ++ Z) by
    simp [A2gen, serBits], show (serCNF G).length = (serCNF G).length + 0 from rfl,
    getD_split _ _ _ _ (by simp)]
  rfl

theorem hs_vO (β : List ℕ) : vOE.sem L β = (serCNF G).length + 1 + r.length := by
  simp only [vOE, sem_addE, Ex.sem, hs_e0 hL, hs_rl hL]

theorem hs_vc : (L 0).getD ((serCNF G).length + 1 + r.length) 0 = vc := by
  rw [hL, show A2gen G r vc C n F Z = (serCNF G ++ serBits r) ++ [vc] ++
    (serCNF C ++ (n :: serCNF F) ++ Z) by simp [A2gen],
    show (serCNF G).length + 1 + r.length = (serCNF G ++ serBits r).length + 0 by
      rw [pre_vc]; rfl, getD_split _ _ _ _ (by simp)]
  rfl

theorem hs_nO (β : List ℕ) :
    nOE.sem L β = (serCNF G).length + 1 + r.length + 1 + (serCNF C).length := by
  have h := cend_sem (L := L) (q := 0) (pre := serCNF G ++ serBits r ++ [vc]) (G := C)
    (b := addE vOE (.num 1)) (post := (n :: serCNF F) ++ Z)
    (by rw [hL]; simp [A2gen]) β (by simp [Ex.sem, hs_vO hL, serBits_length]; omega)
  simp only [nOE]
  rw [h]
  simp [serBits_length]
  omega

theorem hs_n (β : List ℕ) : nH.sem L β = n := by
  simp only [nH, Ex.sem, hs_nO hL]
  rw [hL, show A2gen G r vc C n F Z = (serCNF G ++ serBits r ++ (vc :: serCNF C)) ++ [n] ++
    (serCNF F ++ Z) by simp [A2gen], ← pre_n,
    show (serCNF G ++ serBits r ++ (vc :: serCNF C)).length =
      (serCNF G ++ serBits r ++ (vc :: serCNF C)).length + 0 from rfl,
    getD_split _ _ _ _ (by simp)]
  rfl

theorem hs_m (β : List ℕ) : mH.sem L β = F.length := by
  simp only [mH, Ex.sem, sem_addE, hs_nO hL]
  rw [hL, show A2gen G r vc C n F Z = (serCNF G ++ serBits r ++ (vc :: serCNF C) ++ [n]) ++
    serCNF F ++ Z by simp [A2gen],
    show (serCNF G).length + 1 + r.length + 1 + (serCNF C).length + 1 =
      (serCNF G ++ serBits r ++ (vc :: serCNF C) ++ [n]).length by simp [serBits_length]; omega,
    lay_count]

theorem hs_tO (β : List ℕ) : tOE.sem L β =
    (serCNF G).length + 1 + r.length + 1 + (serCNF C).length + 1 + (serCNF F).length := by
  have h := cend_sem (L := L) (q := 0) (pre := serCNF G ++ serBits r ++ (vc :: serCNF C) ++ [n])
    (G := F)
    (b := addE nOE (.num 1)) (post := Z)
    (by rw [hL]; simp [A2gen]) β (by simp [Ex.sem, hs_nO hL, serBits_length]; omega)
  simp only [tOE]
  rw [h]
  simp [serBits_length]
  omega

theorem hs_cnt : (L 0).getD 0 0 = G.length := by
  rw [hL, show A2gen G r vc C n F Z = [] ++ serCNF G ++ (serBits r ++ (vc :: serCNF C) ++
    (n :: serCNF F) ++ Z) by simp [A2gen]]
  exact lay_count [] _ G

theorem hs_top (β : List ℕ) : topE.sem L β = topV n F := by
  obtain ⟨t1, t2⟩ := roundOf_top n F
  simp only [topE, ckE, sem_addE, sem_mulE, sem_subE, Ex.sem, hs_n hL, hs_m hL, topV, t1, t2,
    ← checkLen_eq]

theorem hs_s (s₀ : ℕ) (β : List ℕ) : (sH s₀).sem L β = sV s₀ n F := by
  simp only [sH, maxE, Ex.sem, sem_leE, clogE_sem, hs_top hL, sV]
  by_cases h : max s₀ 2 ≤ Nat.clog 2 (topV n F)
  · simp [h]
  · simp [h, max_eq_left (le_of_lt (not_le.mp h))]

theorem hs_d (s₀ : ℕ) (β : List ℕ) : (dH s₀).sem L β = deg (sV s₀ n F) := by
  simp only [dH, sem_subE, sem_mulE, Ex.sem, hs_s hL, deg]

theorem hs_q (s₀ : ℕ) (β : List ℕ) : (qH s₀).sem L β = 2 ^ deg (sV s₀ n F) := by
  simp only [qH, sem_cpowE, hs_d hL]
  rw [min_eq_left]
  simp only [capH, sem_mulE, Ex.sem, powE_sem, hs_top hL]
  have h2 : 2 ≤ topV n F := by simp [topV]
  exact cap_ok s₀ _ h2

theorem hs_T (β : List ℕ) : TH.sem L β = roundCount n := by
  simp only [TH, sem_mulE, sem_addE, Ex.sem, hs_n hL, roundCount]

theorem hs_base (s₀ : ℕ) (β : List ℕ) : (baseH s₀).sem L β =
    randOff (deg (sV s₀ n F)) n F (roundCount n) := by
  rw [baseH, randSumE_sem (F := F) _ _ _ L β (deg (sV s₀ n F)) n (fun β' => hs_d hL s₀ β')
    (fun β' => hs_n hL β'), hs_T hL]

end HeadSem

end B0016.Poly
