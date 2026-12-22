module

public import B0040.Main.LinM
public import B0040.Reduction.Construction
public import Mathlib.Algebra.Order.Star.Int

@[expose] public section

namespace B0040

theorem sum_len_succ {k : ℕ} (L : List (Word k)) :
    (L.map fun v => v.length + 1).sum = (L.map List.length).sum + L.length := by
  induction L with
  | nil => simp
  | cons v L ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    omega

theorem sum_len_inv {k : ℕ} (l : List (Fin k)) :
    ((l.flatMap fun i => [[(i, true), (i, false)], [(i, false), (i, true)]]).map
      fun v : Word k => v.length + 1).sum = 6 * l.length := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
      List.length_nil]
    omega

theorem card_pref_le (P : FinPres) (w : Word P.n) :
    Fintype.card (P.Pref w) ≤ 6 * P.size w := by
  have h1 : Fintype.card (P.Pref w) ≤ ((P.relWords ++ [w]).flatMap List.inits).length := by
    rw [Fintype.card_coe]
    show (((P.relWords ++ [w]).flatMap List.inits : List (Word P.n)).toFinset).card ≤ _
    exact List.toFinset_card_le _
  rw [List.length_flatMap] at h1
  simp only [List.length_inits] at h1
  rw [FinPres.relWords, List.map_append, List.map_append, List.sum_append, List.sum_append,
    sum_len_succ, sum_len_inv, List.length_finRange] at h1
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h1
  unfold FinPres.size
  omega

theorem two_pow_ge {p : ℕ} (h3 : 3 ≤ p) : 8 ≤ 2 ^ p :=
  calc 8 = 2 ^ 3 := by norm_num
    _ ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) h3

theorem two_pow_four (p : ℕ) : 2 ^ (4 * p + 6) = 64 * (2 ^ p * 2 ^ p * (2 ^ p * 2 ^ p)) := by
  rw [pow_add, mul_comm 4 p, pow_mul]
  ring

theorem reduce_size_arith {p x : ℕ} (hx : 8 ≤ x) (hpx : p ≤ x) :
    704 + 117 * p + 132 * (p * p) + 34 * (x * x) + 102 * (x * (x * x)) +
      34 * (x * x * (x * x)) ≤ 64 * (x * x * (x * x)) := by
  have hx2 : 8 * x ≤ x * x := Nat.mul_le_mul_right x hx
  have hx3 : 8 * (x * x) ≤ x * (x * x) := Nat.mul_le_mul_right (x * x) hx
  have hx4 : 8 * (x * (x * x)) ≤ x * x * (x * x) := by
    calc 8 * (x * (x * x)) = 8 * x * (x * x) := by ring
      _ ≤ x * x * (x * x) := Nat.mul_le_mul_right _ hx2
  have hp2 : p * p ≤ x * x := Nat.mul_le_mul hpx hpx
  linarith

theorem sum_card_le {R : Type*} [Fintype R] (f : R → ℕ) (b : ℕ) (h : ∀ r, f r ≤ b) :
    Finset.univ.sum f ≤ Fintype.card R * b := by
  calc Finset.univ.sum f ≤ Finset.univ.sum fun _ : R => b := Finset.sum_le_sum fun r _ => h r
    _ = Fintype.card R * b := by simp

section Cards

variable {p : ℕ} {P : FinPres} {w : Word P.n}

theorem card_side : Fintype.card Side = 2 := rfl

theorem card_co : Fintype.card (Co p) = 2 ^ p := by
  simp [Co, Fintype.card_finset]

theorem card_prefVar : Fintype.card (PrefVar P w) ≤ 2 * (2 * Fintype.card (P.Pref w)) := by
  have e : Fintype.card (Fin 2 × Fin 2 × P.Pref w) = 2 * (2 * Fintype.card (P.Pref w)) := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
  rw [← e]
  refine Fintype.card_le_of_injective (fun x : PrefVar P w => (x.i, x.j, x.b)) ?_
  intro a b h
  cases a
  cases b
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  rfl

theorem card_prefVarPair :
    Fintype.card (PrefVarPair P w) ≤ Fintype.card (PrefVar P w) * Fintype.card (PrefVar P w) := by
  have h := Fintype.card_subtype_le (fun xx : PrefVar P w × PrefVar P w => xx.1 ≠ xx.2)
  rwa [Fintype.card_prod] at h

theorem card_chainIdx : Fintype.card (ChainIdx P p) ≤ P.n * 2 * (4 * (p - 1)) := by
  have e : Fintype.card (P.Letter × Fin 4 × Fin (p - 1)) = P.n * 2 * (4 * (p - 1)) := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  rw [← e]
  refine Fintype.card_le_of_injective (fun x : ChainIdx P p => (x.l, x.k, x.i)) ?_
  intro a b h
  cases a
  cases b
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  rfl

def cinstSum : CInst P w → (P.Letter × Fin 4) ⊕ (P.NPref w × Fin 4)
  | .left l k => .inl (l, k)
  | .right d k => .inr (d, k)

theorem card_cinst : Fintype.card (CInst P w) ≤ 8 * P.n + 4 * Fintype.card (P.Pref w) := by
  have h1 := Fintype.card_le_of_injective (cinstSum (P := P) (w := w)) (by
    intro a b h
    cases a <;> cases b <;> simp_all [cinstSum])
  have h2 : Fintype.card (P.NPref w) ≤ Fintype.card (P.Pref w) := Fintype.card_subtype_le _
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at h1
  omega

def instSum : Inst P w → CInst P w ⊕ Bool
  | .chain c => .inl c
  | .endpt β => .inr β

theorem card_inst : Fintype.card (Inst P w) ≤ Fintype.card (CInst P w) + 2 := by
  have h := Fintype.card_le_of_injective (instSum (P := P) (w := w)) (by
    intro a b h
    cases a <;> cases b <;> simp_all [instSum])
  rwa [Fintype.card_sum, Fintype.card_bool] at h

theorem card_arr : Fintype.card (Arr p) ≤ 2 ^ p * 2 ^ p := by
  have h := Fintype.card_subtype_le (fun e : Co p × Co p => e.2.card = e.1.card + 1)
  rwa [Fintype.card_prod, card_co] at h

theorem card_cmIdx : Fintype.card (CmIdx p) ≤ 2 ^ p * 2 ^ p * (2 ^ p * 2 ^ p) := by
  have h := Fintype.card_subtype_le
    (fun ee : Arr p × Arr p => ee.1 ≠ ee.2 ∧ ¬ Adjacent ee.1.1 ee.2.1)
  rw [Fintype.card_prod] at h
  exact h.trans (Nat.mul_le_mul card_arr card_arr)

theorem card_tri : Fintype.card (Tri p) ≤ 2 ^ p * (2 ^ p * 2 ^ p) := by
  have h := Fintype.card_subtype_le (fun t : Co p × Co p × Co p =>
    t.2.1.card = t.1.card + 1 ∧ t.2.2.card = t.2.1.card + 1 ∧ t.2.1 ≠ o p (t.1.card + 1))
  rwa [Fintype.card_prod, Fintype.card_prod, card_co] at h

def cubeVarSum : CubeVar p → Arr p ⊕ CmIdx p ⊕ Tri p ⊕ Tri p ⊕ Tri p ⊕ (Bool × Fin p × Fin p) ⊕
    (Bool × Fin p) ⊕ Bool ⊕ Fin 1
  | .arr e => .inl e
  | .cm e => .inr (.inl e)
  | .rr t => .inr (.inr (.inl t))
  | .ss t => .inr (.inr (.inr (.inl t)))
  | .tt t => .inr (.inr (.inr (.inr (.inl t))))
  | .bk f i k => .inr (.inr (.inr (.inr (.inr (.inl (f, i, k))))))
  | .cb f i => .inr (.inr (.inr (.inr (.inr (.inr (.inl (f, i)))))))
  | .fm f => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl f)))))))
  | .z => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr 0)))))))

theorem card_cubeVar : Fintype.card (CubeVar p) ≤ 2 ^ p * 2 ^ p + 2 ^ p * 2 ^ p * (2 ^ p * 2 ^ p) +
    3 * (2 ^ p * (2 ^ p * 2 ^ p)) + 2 * (p * p) + 2 * p + 3 := by
  have h := Fintype.card_le_of_injective (cubeVarSum (p := p)) (by
    intro a b h
    cases a <;> cases b <;> simp_all [cubeVarSum])
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] at h
  have h1 := card_arr (p := p)
  have h2 := card_cmIdx (p := p)
  have h3 := card_tri (p := p)
  linarith

def cubeRowSum : CubeRow p → CmIdx p ⊕ Tri p ⊕ Tri p ⊕ Tri p ⊕ (Bool × Fin p × Fin p) ⊕
    (Bool × Fin p) ⊕ Bool ⊕ Fin 1
  | .cm e => .inl e
  | .rr t => .inr (.inl t)
  | .ss t => .inr (.inr (.inl t))
  | .tt t => .inr (.inr (.inr (.inl t)))
  | .bk f i k => .inr (.inr (.inr (.inr (.inl (f, i, k)))))
  | .cb f i => .inr (.inr (.inr (.inr (.inr (.inl (f, i))))))
  | .fm f => .inr (.inr (.inr (.inr (.inr (.inr (.inl f))))))
  | .z => .inr (.inr (.inr (.inr (.inr (.inr (.inr 0))))))

theorem card_cubeRow : Fintype.card (CubeRow p) ≤ 2 ^ p * 2 ^ p + 2 ^ p * 2 ^ p * (2 ^ p * 2 ^ p) +
    3 * (2 ^ p * (2 ^ p * 2 ^ p)) + 2 * (p * p) + 2 * p + 3 := by
  have h := Fintype.card_le_of_injective (cubeRowSum (p := p)) (by
    intro a b h
    cases a <;> cases b <;> simp_all [cubeRowSum])
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] at h
  have h2 := card_cmIdx (p := p)
  have h3 := card_tri (p := p)
  have h4 : 0 ≤ 2 ^ p * 2 ^ p := Nat.zero_le _
  linarith

def gvarSum : GVar p P w → PrefVar P w ⊕ PrefVarPair P w ⊕ (Side × ChainIdx P p) ⊕
    (CInst P w × Fin (p - 1)) ⊕ (ChainIdx P p × ChainIdx P p) ⊕ Fin p ⊕ Bool ⊕
      (Inst P w × CubeVar p)
  | .pref x => .inl x
  | .lc xx => .inr (.inl xx)
  | .chain σ c => .inr (.inr (.inl (σ, c)))
  | .fx ι i => .inr (.inr (.inr (.inl (ι, i))))
  | .lr c c' => .inr (.inr (.inr (.inr (.inl (c, c')))))
  | .endv i => .inr (.inr (.inr (.inr (.inr (.inl i)))))
  | .endpt β => .inr (.inr (.inr (.inr (.inr (.inr (.inl β))))))
  | .copy ι v => .inr (.inr (.inr (.inr (.inr (.inr (.inr (ι, v)))))))

theorem gvarSum_injective : Function.Injective (gvarSum (p := p) (P := P) (w := w)) := by
  intro a b h
  cases a <;> cases b <;> simp_all [gvarSum]

def growSum : GRow p P w → PrefVarPair P w ⊕ P.RelIdx w ⊕ (CInst P w × Fin (p - 1)) ⊕
    (ChainIdx P p × ChainIdx P p) ⊕ (Inst P w × CubeRow p) ⊕ Inst P w ⊕ Fin 1
  | .lc xx => .inl xx
  | .rel r => .inr (.inl r)
  | .fx ι i => .inr (.inr (.inl (ι, i)))
  | .lr c c' => .inr (.inr (.inr (.inl (c, c'))))
  | .cube ι t => .inr (.inr (.inr (.inr (.inl (ι, t)))))
  | .link ι => .inr (.inr (.inr (.inr (.inr (.inl ι)))))
  | .final => .inr (.inr (.inr (.inr (.inr (.inr 0)))))

theorem growSum_injective : Function.Injective (growSum (p := p) (P := P) (w := w)) := by
  intro a b h
  cases a <;> cases b <;> simp_all [growSum]

end Cards

theorem reduce_card_V {p : ℕ} (h3 : 3 ≤ p) (P : FinPres) (w : Word P.n) :
    Fintype.card (reduce p P w).V ≤ 2 ^ (4 * p + 6) * P.size w ^ 2 := by
  show Fintype.card (GVar p P w) ≤ _
  have h := Fintype.card_le_of_injective (gvarSum (p := p) (P := P) (w := w)) gvarSum_injective
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    card_side] at h
  have hN : 1 ≤ P.size w := by unfold FinPres.size; omega
  have hn : P.n ≤ P.size w := by unfold FinPres.size; omega
  have hPr := card_pref_le P w
  have hL := card_prefVar (P := P) (w := w)
  have hLP := card_prefVarPair (P := P) (w := w)
  have hC := card_chainIdx (p := p) (P := P)
  have hCI := card_cinst (P := P) (w := w)
  have hI := card_inst (P := P) (w := w)
  have hCV := card_cubeVar (p := p)
  have hx := two_pow_ge h3
  have hpx : p ≤ 2 ^ p := Nat.lt_two_pow_self.le
  rw [two_pow_four p]
  set N := P.size w
  set x := 2 ^ p
  have hL' : Fintype.card (PrefVar P w) ≤ 24 * N := by omega
  have hC' : Fintype.card (ChainIdx P p) ≤ 8 * (N * p) :=
    hC.trans (by
      calc P.n * 2 * (4 * (p - 1)) = 8 * (P.n * (p - 1)) := by ring
        _ ≤ 8 * (N * p) := Nat.mul_le_mul_left 8 (Nat.mul_le_mul hn (Nat.sub_le p 1)))
  have hCI' : Fintype.card (CInst P w) ≤ 32 * N := by omega
  have hI' : Fintype.card (Inst P w) ≤ 34 * N := by omega
  have p1 := Nat.mul_le_mul hL' hL'
  have p2 := Nat.mul_le_mul hCI' (Nat.sub_le p 1)
  have p3 := Nat.mul_le_mul hC' hC'
  have p4 := Nat.mul_le_mul_right (Fintype.card (CubeVar p)) hI'
  have hK := reduce_size_arith hx hpx
  have hNN : N ≤ N ^ 2 := Nat.le_self_pow (by norm_num) N
  have e1 : N * (24 + 48 * p + 34 * Fintype.card (CubeVar p)) ≤
      N ^ 2 * (24 + 48 * p + 34 * Fintype.card (CubeVar p)) := Nat.mul_le_mul_right _ hNN
  have e2 : p + 2 ≤ N ^ 2 * (p + 2) := Nat.le_mul_of_pos_left _ (pow_pos (by omega) 2)
  have e3 : N ^ 2 * (602 + 49 * p + 64 * (p * p) + 34 * Fintype.card (CubeVar p)) ≤
      N ^ 2 * (64 * (x * x * (x * x))) := Nat.mul_le_mul_left _ (by linarith)
  linarith

theorem reduce_card_R {p : ℕ} (h3 : 3 ≤ p) (P : FinPres) (w : Word P.n) :
    Fintype.card (reduce p P w).R ≤ 2 ^ (4 * p + 6) * P.size w ^ 2 := by
  show Fintype.card (GRow p P w) ≤ _
  have h := Fintype.card_le_of_injective (growSum (p := p) (P := P) (w := w)) growSum_injective
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h
  have hN : 1 ≤ P.size w := by unfold FinPres.size; omega
  have hn : P.n ≤ P.size w := by unfold FinPres.size; omega
  have hPr := card_pref_le P w
  have hRel : Fintype.card (P.RelIdx w) ≤ Fintype.card (P.Pref w) := Fintype.card_subtype_le _
  have hL := card_prefVar (P := P) (w := w)
  have hLP := card_prefVarPair (P := P) (w := w)
  have hC := card_chainIdx (p := p) (P := P)
  have hCI := card_cinst (P := P) (w := w)
  have hI := card_inst (P := P) (w := w)
  have hCR := card_cubeRow (p := p)
  have hx := two_pow_ge h3
  have hpx : p ≤ 2 ^ p := Nat.lt_two_pow_self.le
  rw [two_pow_four p]
  set N := P.size w
  set x := 2 ^ p
  have hL' : Fintype.card (PrefVar P w) ≤ 24 * N := by omega
  have hC' : Fintype.card (ChainIdx P p) ≤ 8 * (N * p) :=
    hC.trans (by
      calc P.n * 2 * (4 * (p - 1)) = 8 * (P.n * (p - 1)) := by ring
        _ ≤ 8 * (N * p) := Nat.mul_le_mul_left 8 (Nat.mul_le_mul hn (Nat.sub_le p 1)))
  have hCI' : Fintype.card (CInst P w) ≤ 32 * N := by omega
  have hI' : Fintype.card (Inst P w) ≤ 34 * N := by omega
  have p1 := Nat.mul_le_mul hL' hL'
  have p2 := Nat.mul_le_mul hCI' (Nat.sub_le p 1)
  have p3 := Nat.mul_le_mul hC' hC'
  have p4 := Nat.mul_le_mul_right (Fintype.card (CubeRow p)) hI'
  have hK := reduce_size_arith hx hpx
  have hNN : N ≤ N ^ 2 := Nat.le_self_pow (by norm_num) N
  have e1 : N * (40 + 32 * p + 34 * Fintype.card (CubeRow p)) ≤
      N ^ 2 * (40 + 32 * p + 34 * Fintype.card (CubeRow p)) := Nat.mul_le_mul_right _ hNN
  have e2 : 0 < N ^ 2 := pow_pos (by omega) 2
  have e3 : N ^ 2 * (617 + 32 * p + 64 * (p * p) + 34 * Fintype.card (CubeRow p)) ≤
      N ^ 2 * (64 * (x * x * (x * x))) := Nat.mul_le_mul_left _ (by linarith)
  linarith

theorem minFac_three_le {m : ℕ} (hm : Odd m) (h3 : 3 ≤ m) : 3 ≤ Nat.minFac m := by
  have hp := Nat.minFac_prime (show m ≠ 1 by omega)
  rcases hp.eq_two_or_odd' with h | h
  · exact absurd (h ▸ Nat.minFac_dvd m)
      (by rw [← even_iff_two_dvd]; exact Nat.not_even_iff_odd.mpr hm)
  · have := hp.two_le
    rcases h with ⟨k, hk⟩
    omega

namespace LinSys

variable {q : ℕ} (S : LinSys q) {m : ℕ}

def lvarSum : LVar S → S.V ⊕ Fin 1 ⊕
    (Σ r : S.R, {ii : Fin (S.row r).length × Fin (S.row r).length // ii.1 ≠ ii.2}) ⊕
    (Σ r : S.R, Fin (S.expand r).length) ⊕ (Σ r : S.R, Fin (S.expand r).length) ⊕
    (S.V × Fin q) ⊕ (S.V × Fin q)
  | .base v => .inl v
  | .o => .inr (.inl 0)
  | .pr x => .inr (.inr (.inl x))
  | .sm x => .inr (.inr (.inr (.inl x)))
  | .ng x => .inr (.inr (.inr (.inr (.inl x))))
  | .sm' v i => .inr (.inr (.inr (.inr (.inr (.inl (v, i))))))
  | .ng' v i => .inr (.inr (.inr (.inr (.inr (.inr (v, i))))))

theorem lvarSum_injective : Function.Injective S.lvarSum := by
  intro a b h
  cases a <;> cases b <;> simp_all [lvarSum]

theorem sum_val_le {V : Type*} [NeZero q] :
    ∀ l : List (V × ZMod q), (l.map fun x => x.2.val).sum ≤ l.length * q
  | [] => by simp
  | x :: l => by
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := ZMod.val_lt x.2
    have h2 := sum_val_le l
    linarith

theorem expand_length_le (hq : 0 < q) (r : S.R) : (S.expand r).length ≤ (S.row r).length * q := by
  have : NeZero q := ⟨by omega⟩
  unfold LinSys.expand
  rw [List.length_flatMap]
  simp only [List.length_replicate]
  exact sum_val_le (S.row r)

theorem card_pairs_le (r : S.R) {k : ℕ} (hk : (S.row r).length ≤ k) :
    Fintype.card {ii : Fin (S.row r).length × Fin (S.row r).length // ii.1 ≠ ii.2} ≤ k * k := by
  have h := Fintype.card_subtype_le
    (fun ii : Fin (S.row r).length × Fin (S.row r).length => ii.1 ≠ ii.2)
  rw [Fintype.card_prod, Fintype.card_fin] at h
  exact h.trans (Nat.mul_le_mul hk hk)

theorem linOf_card_V (hq : 0 < q) (k : ℕ) (hk : ∀ r, (S.row r).length ≤ k) :
    Fintype.card (linOf m S).V ≤
      Fintype.card S.V * (2 * q + 1) + 1 + Fintype.card S.R * (k * k + 2 * (k * q)) := by
  show Fintype.card (LVar S) ≤ _
  have h := Fintype.card_le_of_injective S.lvarSum S.lvarSum_injective
  simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin] at h
  have s1 := sum_card_le (fun r : S.R =>
    Fintype.card {ii : Fin (S.row r).length × Fin (S.row r).length // ii.1 ≠ ii.2}) (k * k)
    fun r => S.card_pairs_le r (hk r)
  have s2 := sum_card_le (fun r : S.R => (S.expand r).length) (k * q)
    fun r => (S.expand_length_le hq r).trans (Nat.mul_le_mul_right q (hk r))
  linarith

theorem linOf_cons_length (hq : 0 < q) (k : ℕ) (hk : ∀ r, (S.row r).length ≤ k) :
    (linOf m S).cons.length ≤
      1 + Fintype.card S.R * (k * k + 2 * (k * q) + 1) + Fintype.card S.V * (2 * q + 1) := by
  show (LinCons.zero LVar.o :: ((Finset.univ : Finset S.R).toList.flatMap (S.rowCons m) ++
    (Finset.univ : Finset S.V).toList.flatMap (S.varCons m))).length ≤ _
  rw [List.length_cons, List.length_append, List.length_flatMap, List.length_flatMap,
    Finset.sum_map_toList, Finset.sum_map_toList]
  have hr : ∀ r, (S.rowCons m r).length ≤ k * k + 2 * (k * q) + 1 := by
    intro r
    have h1 := S.card_pairs_le r (hk r)
    have h2 := S.expand_length_le hq r
    have h3 : (S.row r).length * q ≤ k * q := Nat.mul_le_mul_right q (hk r)
    have e : (S.rowCons m r).length ≤ Fintype.card
        {ii : Fin (S.row r).length × Fin (S.row r).length // ii.1 ≠ ii.2} +
        2 * (S.expand r).length + 1 := by
      simp [LinSys.rowCons, List.length_flatMap]
      omega
    omega
  have hv : ∀ v, (S.varCons m v).length ≤ 2 * q + 1 := by
    intro v
    simp [LinSys.varCons, List.length_flatMap]
    omega
  have s1 := sum_card_le (fun r : S.R => (S.rowCons m r).length) _ hr
  have s2 := sum_card_le (fun v : S.V => (S.varCons m v).length) _ hv
  omega

end LinSys

theorem lin_size_arith {V R q x B : ℕ} (hx : 8 ≤ x) (hqx : q ≤ x) (hV : V ≤ B) (hR : R ≤ B) :
    V * (2 * q + 1) + 1 + R * ((x * x + 1) * (x * x + 1) + 2 * ((x * x + 1) * q) + 1) ≤
      2 * B * (x * x * (x * x)) + 1 := by
  have hx2 : 8 * x ≤ x * x := Nat.mul_le_mul_right x hx
  have hx3 : 8 * (x * x) ≤ x * (x * x) := Nat.mul_le_mul_right (x * x) hx
  have hx4 : 8 * (x * (x * x)) ≤ x * x * (x * x) := by
    calc 8 * (x * (x * x)) = 8 * x * (x * x) := by ring
      _ ≤ x * x * (x * x) := Nat.mul_le_mul_right _ hx2
  have hqx2 : (x * x + 1) * q ≤ (x * x + 1) * x := Nat.mul_le_mul_left _ hqx
  have hk : (x * x + 1) * (x * x + 1) + 2 * ((x * x + 1) * q) + 1 + (2 * q + 1) ≤
      2 * (x * x * (x * x)) := by
    linarith
  have e1 : V * (2 * q + 1) ≤ B * (2 * q + 1) := Nat.mul_le_mul_right _ hV
  have e2 : R * ((x * x + 1) * (x * x + 1) + 2 * ((x * x + 1) * q) + 1) ≤
      B * ((x * x + 1) * (x * x + 1) + 2 * ((x * x + 1) * q) + 1) := Nat.mul_le_mul_right _ hR
  have e3 : B * ((x * x + 1) * (x * x + 1) + 2 * ((x * x + 1) * q) + 1 + (2 * q + 1)) ≤
      B * (2 * (x * x * (x * x))) := Nat.mul_le_mul_left _ hk
  linarith

theorem cubeRow_row_length {p : ℕ} (h3 : 3 ≤ p) (t : CubeRow p) :
    t.row.length ≤ 2 ^ p * 2 ^ p + 1 := by
  have hx := two_pow_ge h3
  have h64 : 64 ≤ 2 ^ p * 2 ^ p := Nat.mul_le_mul hx hx
  have hpx : p ≤ 2 ^ p * 2 ^ p :=
    (Nat.lt_two_pow_self.le : p ≤ 2 ^ p).trans (Nat.le_mul_of_pos_left _ (by omega))
  have harr : (arrList p).length ≤ 2 ^ p * 2 ^ p :=
    (List.Nodup.length_le_card (List.nodup_dedup _)).trans card_arr
  cases t with
  | cm e => simp only [CubeRow.row, List.length_cons, List.length_nil]; omega
  | rr t => simp only [CubeRow.row, List.length_cons, List.length_nil]; omega
  | ss t => simp only [CubeRow.row, List.length_cons, List.length_nil]; omega
  | tt t => simp only [CubeRow.row, List.length_cons, List.length_nil]; omega
  | bk f i k =>
    simp only [CubeRow.row, List.length_append, List.length_map, List.length_singleton]
    exact Nat.add_le_add_right ((List.length_filter_le _ _).trans harr) 1
  | cb f i =>
    simp only [CubeRow.row, List.length_append, List.length_map, List.length_finRange,
      List.length_singleton]
    omega
  | fm f =>
    simp only [CubeRow.row, List.length_append, List.length_map, List.length_finRange,
      List.length_singleton]
    omega
  | z => simp only [CubeRow.row, List.length_cons, List.length_nil]; omega

theorem grow_row_length {p : ℕ} {P : FinPres} {w : Word P.n} (h3 : 3 ≤ p) (r : GRow p P w) :
    r.row.length ≤ 2 ^ p * 2 ^ p + 1 := by
  have hx := two_pow_ge h3
  have h64 : 64 ≤ 2 ^ p * 2 ^ p := Nat.mul_le_mul hx hx
  cases r with
  | lc xx => simp only [GRow.row, List.length_cons, List.length_nil]; omega
  | rel r => simp only [GRow.row, List.length_cons, List.length_nil]; omega
  | fx ι i => simp only [GRow.row, List.length_cons, List.length_nil]; omega
  | lr c c' => simp only [GRow.row, List.length_cons, List.length_nil]; omega
  | cube ι t =>
    simp only [GRow.row, List.length_map]
    exact cubeRow_row_length h3 t
  | link ι => cases ι <;> simp only [GRow.row, List.length_cons, List.length_nil] <;> omega
  | final => simp only [GRow.row, List.length_cons, List.length_nil]; omega

theorem lin_bound {m : ℕ} (hm : Odd m) (h3 : 3 ≤ m) (P : FinPres) (w : Word P.n) {T : ℕ}
    (hT : T ≤ Fintype.card (reduce (Nat.minFac m) P w).V * (2 * Nat.minFac m + 1) + 1 +
      Fintype.card (reduce (Nat.minFac m) P w).R *
        ((2 ^ Nat.minFac m * 2 ^ Nat.minFac m + 1) * (2 ^ Nat.minFac m * 2 ^ Nat.minFac m + 1) +
          2 * ((2 ^ Nat.minFac m * 2 ^ Nat.minFac m + 1) * Nat.minFac m) + 1)) :
    T ≤ 2 ^ (8 * m + 8) * P.size w ^ 2 := by
  have hq3 := minFac_three_le hm h3
  have hqm : Nat.minFac m ≤ m := Nat.minFac_le (by omega)
  have hV := reduce_card_V hq3 P w
  have hR := reduce_card_R hq3 P w
  have hx := two_pow_ge hq3
  have hqx : Nat.minFac m ≤ 2 ^ Nat.minFac m := Nat.lt_two_pow_self.le
  have key := lin_size_arith hx hqx hV hR
  rw [two_pow_four] at key
  have hN : 1 ≤ P.size w := by unfold FinPres.size; omega
  have hpow : 2 ^ (8 * Nat.minFac m + 8) ≤ 2 ^ (8 * m + 8) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpow' : 2 ^ (8 * Nat.minFac m + 8) =
      256 * ((2 ^ Nat.minFac m * 2 ^ Nat.minFac m * (2 ^ Nat.minFac m * 2 ^ Nat.minFac m)) *
        (2 ^ Nat.minFac m * 2 ^ Nat.minFac m * (2 ^ Nat.minFac m * 2 ^ Nat.minFac m))) := by
    rw [pow_add, mul_comm 8 (Nat.minFac m), pow_mul]
    ring
  set x := 2 ^ Nat.minFac m
  set N := P.size w
  have hx0 : 0 < x := by omega
  have hN0 : 0 < N := by omega
  have hx2 : 0 < x * x := Nat.mul_pos hx0 hx0
  have hx4 : 0 < x * x * (x * x) := Nat.mul_pos hx2 hx2
  have h1 : 0 < x * x * (x * x) * (x * x * (x * x)) * N ^ 2 :=
    Nat.mul_pos (Nat.mul_pos hx4 hx4) (pow_pos hN0 2)
  have e : 2 ^ (8 * Nat.minFac m + 8) * N ^ 2 ≤ 2 ^ (8 * m + 8) * N ^ 2 :=
    Nat.mul_le_mul_right _ hpow
  rw [hpow'] at e
  linarith

theorem toLin_card_V {m : ℕ} (hm : Odd m) (h3 : 3 ≤ m) (P : FinPres) (w : Word P.n) :
    Fintype.card (toLin m P w).V ≤ 2 ^ (8 * m + 8) * P.size w ^ 2 := by
  have hq3 := minFac_three_le hm h3
  have : Fact (Nat.minFac m).Prime := ⟨Nat.minFac_prime (by omega)⟩
  have hk : ∀ r, ((reduce (Nat.minFac m) P w).row r).length ≤
      2 ^ Nat.minFac m * 2 ^ Nat.minFac m + 1 := fun r => by
    rw [reduce_row hq3 r]
    exact grow_row_length hq3 r
  have h := LinSys.linOf_card_V (m := m) (reduce (Nat.minFac m) P w) (by omega) _ hk
  exact lin_bound hm h3 P w
    (h.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_succ _)) _))

theorem toLin_card_cons {m : ℕ} (hm : Odd m) (h3 : 3 ≤ m) (P : FinPres) (w : Word P.n) :
    (toLin m P w).cons.length ≤ 2 ^ (8 * m + 8) * P.size w ^ 2 := by
  have hq3 := minFac_three_le hm h3
  have : Fact (Nat.minFac m).Prime := ⟨Nat.minFac_prime (by omega)⟩
  have hk : ∀ r, ((reduce (Nat.minFac m) P w).row r).length ≤
      2 ^ Nat.minFac m * 2 ^ Nat.minFac m + 1 := fun r => by
    rw [reduce_row hq3 r]
    exact grow_row_length hq3 r
  have h := LinSys.linOf_cons_length (m := m) (reduce (Nat.minFac m) P w) (by omega) _ hk
  exact lin_bound hm h3 P w (h.trans (le_of_eq (by ring)))

end B0040
