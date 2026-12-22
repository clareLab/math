module

public import B0040.Gadget.CubeTop
public import B0040.Gadget.Injective

@[expose] public section

namespace B0040

open scoped commutatorElement

variable {p : ℕ}

theorem neZero_of_prime [hp : Fact p.Prime] : NeZero p := ⟨hp.out.ne_zero⟩

theorem val_one_of (hp : 2 ≤ p) : (1 : ZMod p).val = 1 := by
  rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)]

theorem val_neg_one_of (hp : 1 ≤ p) : (-1 : ZMod p).val = p - 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  exact ZMod.val_neg_one n

theorem pow_pred_eq_inv {G : Type*} [Group G] (hp : 1 ≤ p) {b : G} (hb : b ^ p = 1) :
    b ^ (p - 1) = b⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← pow_succ, Nat.sub_add_cancel hp, hb]

theorem eq_of_mul_pow_pred {G : Type*} [Group G] (hp : 1 ≤ p) {a b : G} (hb : b ^ p = 1)
    (h : a * b ^ (p - 1) = 1) : a = b := by
  rw [pow_pred_eq_inv hp hb, mul_inv_eq_one] at h
  exact h

theorem coe_list_prod {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [Ring R]
    (l : List (GL n R)) :
    ((l.prod : GL n R) : Matrix n n R) = (l.map Units.val).prod :=
  map_list_prod (Units.coeHom (Matrix n n R)) l

theorem xg_pow_val [NeZero p] (e : Arr p) (c : ZMod p) :
    xg e.1.1 e.1.2 (1 : ZMod p) ^ c.val = xg e.1.1 e.1.2 c := by
  rw [xg_pow (arr_ne e), nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]

theorem xg_pow_p (e : Arr p) (c : ZMod p) : xg e.1.1 e.1.2 c ^ p = 1 := by
  rw [xg_pow (arr_ne e), nsmul_eq_mul, ZMod.natCast_self, zero_mul, xg_zero]

def bkU (p : ℕ) (f : Bool) (i k : Fin p) : GL (Co p) (ZMod p) :=
  (((arrList p).filter fun e => e.1.1.card = k.val ∧ cubeM p f i e.1.1 e.1.2 ≠ 0).map
    fun e => xg e.1.1 e.1.2 (cubeM p f i e.1.1 e.1.2)).prod

def cbU (p : ℕ) (f : Bool) (i : Fin p) : GL (Co p) (ZMod p) :=
  ((List.finRange p).map fun k => bkU p f i k).prod

def fmU (p : ℕ) (f : Bool) : GL (Co p) (ZMod p) :=
  ((List.finRange p).map fun i => cbU p f i).prod

def canon (p : ℕ) : TV p → GL (Co p) (ZMod p)
  | .arr e => xg e.1.1 e.1.2 1
  | .cm e => xg e.1.1.1.1 e.1.1.1.2 1 * xg e.1.2.1.1 e.1.2.1.2 1
  | .rr t => xg t.ao.1.1 t.ao.1.2 1 * xg t.ab.1.1 t.ab.1.2 1
  | .ss t => xg t.od.1.1 t.od.1.2 1 * xg t.bd.1.1 t.bd.1.2 (-1)
  | .tt t => xg t.ao.1.1 t.ao.1.2 1 * xg t.ab.1.1 t.ab.1.2 1 *
      (xg t.od.1.1 t.od.1.2 1 * xg t.bd.1.1 t.bd.1.2 (-1))
  | .bk f i k => bkU p f i k
  | .cb f i => cbU p f i
  | .fm f => fmU p f
  | .z => fmU p false ^ (eta p).val * fmU p true ^ (-eta p).val

theorem coe_bkU (f : Bool) (i k : Fin p) :
    (bkU p f i k : Matrix (Co p) (Co p) (ZMod p)) = 1 + seg (cubeM p f i) k := by
  rw [bkU, coe_list_prod, List.map_map, ← seg_factor (oneStep_cubeM f i) k]
  congr 1
  refine List.map_congr_left fun e _ => ?_
  exact coe_xg (arr_ne e) _

theorem coe_cbU [Fact p.Prime] (f : Bool) (i : Fin p) :
    (cbU p f i : Matrix (Co p) (Co p) (ZMod p)) = 1 + cubeM p f i := by
  rw [cbU, coe_list_prod, List.map_map, ← segment_factor (oneStep_cubeM f i) (cubeM_sq f i)]
  congr 1
  refine List.map_congr_left fun k _ => ?_
  exact coe_bkU f i k

theorem coe_fmU [Fact p.Prime] (f : Bool) : (fmU p f : Matrix (Co p) (Co p) (ZMod p)) =
    ((List.finRange p).map fun i => 1 + cubeM p f i).prod := by
  rw [fmU, coe_list_prod, List.map_map]
  congr 1
  exact List.map_congr_left fun i _ => coe_cbU f i

theorem coe_fmU_false [Fact p.Prime] : (fmU p false : Matrix (Co p) (Co p) (ZMod p)) = sigX p :=
  coe_fmU false

theorem coe_fmU_true [Fact p.Prime] : (fmU p true : Matrix (Co p) (Co p) (ZMod p)) = sigY p :=
  coe_fmU true

theorem eta_val (h3 : 3 ≤ p) : (eta p).val = (p + 1) / 2 := by
  rw [eta, ZMod.val_cast_of_lt (by omega)]

theorem neg_eta_val [hp : Fact p.Prime] (h3 : 3 ≤ p) : (-eta p).val = (p - 1) / 2 := by
  have := neZero_of_prime (p := p)
  have hne : eta p ≠ 0 := by
    intro h
    have h' := eta_val h3
    rw [h, ZMod.val_zero] at h'
    omega
  rw [ZMod.neg_val, ite_eq_right hne, eta_val h3]
  obtain ⟨k, hk⟩ := hp.out.odd_of_ne_two (by omega)
  omega

theorem empty_ne_univ [hp : Fact p.Prime] : (∅ : Co p) ≠ Finset.univ := by
  have : Nonempty (Fin p) := ⟨⟨0, hp.out.pos⟩⟩
  exact Finset.univ_nonempty.ne_empty.symm

theorem canon_z [Fact p.Prime] (h3 : 3 ≤ p) : canon p .z = xg ∅ Finset.univ 1 := by
  refine Units.ext ?_
  have e : canon p .z = fmU p false ^ (eta p).val * fmU p true ^ (-eta p).val := rfl
  rw [e, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, coe_fmU_false,
    coe_fmU_true, eta_val h3, neg_eta_val h3, top_identity h3, coe_xg empty_ne_univ, xm, tMat]

theorem sigX_comm_one_sub_two_tMat [Fact p.Prime] :
    sigX p * (1 - 2 • tMat p) = (1 - 2 • tMat p) * sigX p := by
  rw [mul_sub, sub_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, sigX_tMat, tMat_sigX]

theorem fmU_commute [Fact p.Prime] (h3 : 3 ≤ p) : Commute (fmU p false) (fmU p true) := by
  refine Units.ext ?_
  rw [Units.val_mul, Units.val_mul, coe_fmU_false, coe_fmU_true, sigY_eq_mul h3]
  calc sigX p * (sigX p * (1 - 2 • tMat p)) = sigX p * ((1 - 2 • tMat p) * sigX p) := by
        rw [sigX_comm_one_sub_two_tMat]
    _ = sigX p * (1 - 2 • tMat p) * sigX p := by rw [mul_assoc]

theorem bkU_commute [Fact p.Prime] (f : Bool) (i k k' : Fin p) :
    Commute (bkU p f i k) (bkU p f i k') := by
  refine Units.ext ?_
  rw [Units.val_mul, Units.val_mul, coe_bkU, coe_bkU]
  exact commute_one_add' (seg_mul_seg (oneStep_cubeM f i) (cubeM_sq f i) _ _)
    (seg_mul_seg (oneStep_cubeM f i) (cubeM_sq f i) _ _)

theorem cbU_commute [Fact p.Prime] (f : Bool) (i j : Fin p) :
    Commute (cbU p f i) (cbU p f j) := by
  refine Units.ext ?_
  rw [Units.val_mul, Units.val_mul, coe_cbU, coe_cbU]
  exact (commute_one_add_of (cubeM_commute f i j)).eq

theorem arr_commute_layer {e e' : Arr p} (h : e.1.1.card = e'.1.1.card) (c c' : ZMod p) :
    Commute (xg e.1.1 e.1.2 c) (xg e'.1.1 e'.1.2 c') :=
  xg_commute (arr_ne e) (arr_ne e')
    (ne_of_card_ne (by have := e.2; omega)) (ne_of_card_ne (by have := e'.2; omega)) c c'

theorem same_src_commute {e e' : Arr p} (h : e.1.1 = e'.1.1) (c c' : ZMod p) :
    Commute (xg e.1.1 e.1.2 c) (xg e'.1.1 e'.1.2 c') :=
  arr_commute_layer (congrArg Finset.card h) c c'

theorem same_tgt_commute {e e' : Arr p} (h : e.1.2 = e'.1.2) (c c' : ZMod p) :
    Commute (xg e.1.1 e.1.2 c) (xg e'.1.1 e'.1.2 c') := by
  have h1 := e.2
  have h2 := e'.2
  have h3 := congrArg Finset.card h
  exact xg_commute (arr_ne e) (arr_ne e') (ne_of_card_ne (by omega)) (ne_of_card_ne (by omega))
    c c'

theorem list_prod_pow_eq_one {M : Type*} [Monoid M] (n : ℕ) (l : List M)
    (hc : l.Pairwise Commute) (h : ∀ x ∈ l, x ^ n = 1) : l.prod ^ n = 1 := by
  rw [list_prod_pow_comm n l hc]
  refine List.prod_eq_one fun x hx => ?_
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  exact h y hy

theorem pairwise_map_of {α M : Type*} [Monoid M] (l : List α) (g : α → M)
    (h : ∀ a ∈ l, ∀ b ∈ l, Commute (g a) (g b)) : (l.map g).Pairwise Commute := by
  refine List.pairwise_of_forall_mem_list fun x hx y hy => ?_
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
  exact h a ha b hb

theorem bkU_pow [Fact p.Prime] (f : Bool) (i k : Fin p) : bkU p f i k ^ p = 1 := by
  rw [bkU]
  refine list_prod_pow_eq_one p _ (pairwise_map_of _ _ fun e he e' he' => ?_) fun x hx => ?_
  · have h1 := (List.mem_filter.mp he).2
    have h2 := (List.mem_filter.mp he').2
    simp only [decide_eq_true_eq] at h1 h2
    exact arr_commute_layer (h1.1.trans h2.1.symm) _ _
  · obtain ⟨e, -, rfl⟩ := List.mem_map.mp hx
    exact xg_pow_p e _

theorem cbU_pow [Fact p.Prime] (f : Bool) (i : Fin p) : cbU p f i ^ p = 1 := by
  rw [cbU]
  refine list_prod_pow_eq_one p _ (pairwise_map_of _ _ fun k _ k' _ => bkU_commute f i k k')
    fun x hx => ?_
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp hx
  exact bkU_pow f i k

theorem fmU_pow [Fact p.Prime] (f : Bool) : fmU p f ^ p = 1 := by
  rw [fmU]
  refine list_prod_pow_eq_one p _ (pairwise_map_of _ _ fun i _ j _ => cbU_commute f i j)
    fun x hx => ?_
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
  exact cbU_pow f i

theorem mul_pow_eq_one_of {G : Type*} [Monoid G] {a b : G} (h : Commute a b)
    (ha : a ^ p = 1) (hb : b ^ p = 1) : (a * b) ^ p = 1 := by
  rw [h.mul_pow, ha, hb, one_mul]

theorem pow_mul_pow_eq_one {G : Type*} [Monoid G] {a b : G} (h : Commute a b) (m n : ℕ)
    (ha : a ^ p = 1) (hb : b ^ p = 1) : (a ^ m * b ^ n) ^ p = 1 := by
  rw [(h.pow_pow m n).mul_pow, ← pow_mul, mul_comm m, pow_mul, ha, one_pow, ← pow_mul,
    mul_comm n, pow_mul, hb, one_pow, one_mul]

theorem canon_pow [Fact p.Prime] (h3 : 3 ≤ p) (v : TV p) : canon p v ^ p = 1 := by
  cases v with
  | arr e => exact xg_pow_p e 1
  | cm e =>
    exact mul_pow_eq_one_of (xg_commute (arr_ne e.1.1) (arr_ne e.1.2)
      (not_or.mp e.2.2).1 (Ne.symm (not_or.mp e.2.2).2) 1 1) (xg_pow_p _ _) (xg_pow_p _ _)
  | rr t =>
    exact mul_pow_eq_one_of (same_src_commute (e := t.ao) (e' := t.ab) rfl 1 1)
      (xg_pow_p _ _) (xg_pow_p _ _)
  | ss t =>
    exact mul_pow_eq_one_of (same_tgt_commute (e := t.od) (e' := t.bd) rfl 1 (-1))
      (xg_pow_p _ _) (xg_pow_p _ _)
  | tt t =>
    have hc := tri_commute t
    rw [xg_inv (arr_ne t.bd)] at hc
    exact mul_pow_eq_one_of hc
      (mul_pow_eq_one_of (same_src_commute (e := t.ao) (e' := t.ab) rfl 1 1)
        (xg_pow_p _ _) (xg_pow_p _ _))
      (mul_pow_eq_one_of (same_tgt_commute (e := t.od) (e' := t.bd) rfl 1 (-1))
        (xg_pow_p _ _) (xg_pow_p _ _))
  | bk f i k => exact bkU_pow f i k
  | cb f i => exact cbU_pow f i
  | fm f => exact fmU_pow f
  | z => exact pow_mul_pow_eq_one (fmU_commute h3) _ _ (fmU_pow false) (fmU_pow true)

theorem row3 {V G : Type*} [Group G] (hp : 1 ≤ p) (t : V → G) {x y z : V} {a b : ZMod p}
    (hxy : Commute (t x) (t y)) (hz : t z = t x ^ a.val * t y ^ b.val)
    (hx : t x ^ p = 1) (hy : t y ^ p = 1) :
    (∀ u ∈ [(x, a), (y, b), (z, (-1 : ZMod p))], ∀ v ∈ [(x, a), (y, b), (z, (-1 : ZMod p))],
      Commute (t u.1) (t v.1)) ∧
    ([(x, a), (y, b), (z, (-1 : ZMod p))].map fun u => t u.1 ^ u.2.val).prod = 1 := by
  have hxz : Commute (t x) (t z) := by
    rw [hz]
    exact ((Commute.refl _).pow_right _).mul_right (hxy.pow_right _)
  have hyz : Commute (t y) (t z) := by
    rw [hz]
    exact (hxy.symm.pow_right _).mul_right ((Commute.refl _).pow_right _)
  have hzp : t z ^ p = 1 := by
    rw [hz, (hxy.pow_pow _ _).mul_pow, pow_right_comm, hx, one_pow, pow_right_comm, hy, one_pow,
      one_mul]
  refine ⟨?_, ?_⟩
  · intro u hu v hv
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      first
      | exact Commute.refl _
      | exact hxy
      | exact hxy.symm
      | exact hxz
      | exact hxz.symm
      | exact hyz
      | exact hyz.symm
  · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [val_neg_one_of hp, ← mul_assoc, ← hz, pow_pred_eq_inv hp hzp, mul_inv_cancel]

theorem row_list {V G : Type*} [Group G] (hp : 1 ≤ p) (t : V → G) (l : List (V × ZMod p)) (z : V)
    (hcomm : ∀ u ∈ l, ∀ v ∈ l, Commute (t u.1) (t v.1))
    (hpow : ∀ u ∈ l, (t u.1 ^ u.2.val) ^ p = 1)
    (hz : t z = (l.map fun u => t u.1 ^ u.2.val).prod) :
    (∀ u ∈ l ++ [(z, (-1 : ZMod p))], ∀ v ∈ l ++ [(z, (-1 : ZMod p))],
      Commute (t u.1) (t v.1)) ∧
    ((l ++ [(z, (-1 : ZMod p))]).map fun u => t u.1 ^ u.2.val).prod = 1 := by
  have hzc : ∀ u ∈ l, Commute (t u.1) (t z) := by
    intro u hu
    rw [hz]
    refine Commute.list_prod_right _ _ fun g hg => ?_
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hg
    exact (hcomm u hu v hv).pow_right _
  have hzp : t z ^ p = 1 := by
    rw [hz]
    refine list_prod_pow_eq_one p _ (pairwise_map_of _ _ fun u hu v hv =>
      (hcomm u hu v hv).pow_pow _ _) fun g hg => ?_
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hg
    exact hpow u hu
  refine ⟨?_, ?_⟩
  · intro u hu v hv
    rw [List.mem_append, List.mem_singleton] at hu hv
    rcases hu with hu | rfl <;> rcases hv with hv | rfl
    · exact hcomm u hu v hv
    · exact hzc u hu
    · exact (hzc v hv).symm
    · exact Commute.refl _
  · rw [List.map_append, List.prod_append, ← hz]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [val_neg_one_of hp, pow_pred_eq_inv hp hzp, mul_inv_cancel]

theorem canon_row [hp : Fact p.Prime] (h3 : 3 ≤ p) (r : TR p) :
    (∀ x ∈ r.row, ∀ y ∈ r.row, Commute (canon p x.1) (canon p y.1)) ∧
    (r.row.map fun x => canon p x.1 ^ x.2.val).prod = 1 := by
  have := neZero_of_prime (p := p)
  have h1p : 1 ≤ p := by omega
  have h2p : 2 ≤ p := by omega
  cases r with
  | cm e =>
    exact row3 h1p (canon p) (xg_commute (arr_ne e.1.1) (arr_ne e.1.2)
      (not_or.mp e.2.2).1 (Ne.symm (not_or.mp e.2.2).2) 1 1)
      (by simp only [canon, val_one_of h2p, pow_one]) (canon_pow h3 _) (canon_pow h3 _)
  | rr t =>
    exact row3 h1p (canon p) (same_src_commute (e := t.ao) (e' := t.ab) rfl 1 1)
      (by simp only [canon, val_one_of h2p, pow_one]) (canon_pow h3 _) (canon_pow h3 _)
  | ss t =>
    exact row3 h1p (canon p) (same_tgt_commute (e := t.od) (e' := t.bd) rfl 1 1)
      (by simp only [canon, val_one_of h2p, pow_one, xg_pow_val]) (canon_pow h3 _)
      (canon_pow h3 _)
  | tt t =>
    have hc := tri_commute t
    rw [xg_inv (arr_ne t.bd)] at hc
    exact row3 h1p (canon p) hc (by simp only [canon, val_one_of h2p, pow_one])
      (canon_pow h3 _) (canon_pow h3 _)
  | bk f i k =>
    refine row_list h1p (canon p) _ (.bk f i k) ?_ ?_ ?_
    · intro u hu v hv
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hu
      obtain ⟨e', he', rfl⟩ := List.mem_map.mp hv
      have h1 := (List.mem_filter.mp he).2
      have h2 := (List.mem_filter.mp he').2
      simp only [decide_eq_true_eq] at h1 h2
      exact arr_commute_layer (h1.1.trans h2.1.symm) 1 1
    · intro u hu
      obtain ⟨e, -, rfl⟩ := List.mem_map.mp hu
      rw [pow_right_comm, canon_pow h3, one_pow]
    · simp only [canon, List.map_map, Function.comp_def, xg_pow_val, bkU]
  | cb f i =>
    refine row_list h1p (canon p) _ (.cb f i) ?_ ?_ ?_
    · intro u hu v hv
      obtain ⟨k, -, rfl⟩ := List.mem_map.mp hu
      obtain ⟨k', -, rfl⟩ := List.mem_map.mp hv
      exact bkU_commute f i k k'
    · intro u hu
      obtain ⟨k, -, rfl⟩ := List.mem_map.mp hu
      rw [pow_right_comm, canon_pow h3, one_pow]
    · simp only [canon, List.map_map, Function.comp_def, val_one_of h2p, pow_one, cbU]
  | fm f =>
    refine row_list h1p (canon p) _ (.fm f) ?_ ?_ ?_
    · intro u hu v hv
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hu
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp hv
      exact cbU_commute f i j
    · intro u hu
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hu
      rw [pow_right_comm, canon_pow h3, one_pow]
    · simp only [canon, List.map_map, Function.comp_def, val_one_of h2p, pow_one, fmU]
  | z =>
    exact row3 h1p (canon p) (fmU_commute h3) rfl (canon_pow h3 _) (canon_pow h3 _)

def unitRowCol (p : ℕ) : Submonoid (GL (Co p) (ZMod p)) where
  carrier := {g | (∀ y, (g : Matrix (Co p) (Co p) (ZMod p)) Finset.univ y =
      if Finset.univ = y then 1 else 0) ∧
    ∀ x, (g : Matrix (Co p) (Co p) (ZMod p)) x ∅ = if x = ∅ then 1 else 0}
  one_mem' := ⟨fun y => by simp [Matrix.one_apply], fun x => by simp [Matrix.one_apply]⟩
  mul_mem' := by
    rintro g h ⟨hg1, hg2⟩ ⟨hh1, hh2⟩
    refine ⟨fun y => ?_, fun x => ?_⟩
    · rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single Finset.univ]
      · rw [hg1, ite_eq_left rfl, one_mul, hh1]
      · intro b _ hb
        rw [hg1, ite_eq_right (Ne.symm hb), zero_mul]
      · intro hn
        exact absurd (Finset.mem_univ _) hn
    · rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single ∅]
      · rw [hh2, ite_eq_left rfl, mul_one, hg2]
      · intro b _ hb
        rw [hh2, ite_eq_right hb, mul_zero]
      · intro hn
        exact absurd (Finset.mem_univ _) hn

theorem xg_mem_unitRowCol (e : Arr p) (c : ZMod p) : xg e.1.1 e.1.2 c ∈ unitRowCol p := by
  have h1 : e.1.1 ≠ Finset.univ := fun h => by
    have := card_le_p e.1.2
    have := e.2
    rw [h, Finset.card_univ, Fintype.card_fin] at *
    omega
  have h2 : e.1.2 ≠ ∅ := fun h => by
    have := e.2
    rw [h, Finset.card_empty] at this
    omega
  refine ⟨fun y => ?_, fun x => ?_⟩
  · have hn : ¬ (e.1.1 = Finset.univ ∧ e.1.2 = y) := fun h => h1 h.1
    rw [coe_xg (arr_ne e), xm, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply,
      ite_eq_right hn, add_zero]
  · have hn : ¬ (e.1.1 = x ∧ e.1.2 = ∅) := fun h => h2 h.2
    rw [coe_xg (arr_ne e), xm, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply,
      ite_eq_right hn, add_zero]

theorem canon_mem_unitRowCol (v : TV p) : canon p v ∈ unitRowCol p := by
  have hbk : ∀ f i k, bkU p f i k ∈ unitRowCol p := fun f i k => list_prod_mem fun x hx => by
    obtain ⟨e, -, rfl⟩ := List.mem_map.mp hx
    exact xg_mem_unitRowCol e _
  have hcb : ∀ f i, cbU p f i ∈ unitRowCol p := fun f i => list_prod_mem fun x hx => by
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp hx
    exact hbk f i k
  have hfm : ∀ f, fmU p f ∈ unitRowCol p := fun f => list_prod_mem fun x hx => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
    exact hcb f i
  cases v with
  | arr e => exact xg_mem_unitRowCol e 1
  | cm e => exact mul_mem (xg_mem_unitRowCol _ _) (xg_mem_unitRowCol _ _)
  | rr t => exact mul_mem (xg_mem_unitRowCol _ _) (xg_mem_unitRowCol _ _)
  | ss t => exact mul_mem (xg_mem_unitRowCol _ _) (xg_mem_unitRowCol _ _)
  | tt t =>
    exact mul_mem (mul_mem (xg_mem_unitRowCol _ _) (xg_mem_unitRowCol _ _))
      (mul_mem (xg_mem_unitRowCol _ _) (xg_mem_unitRowCol _ _))
  | bk f i k => exact hbk f i k
  | cb f i => exact hcb f i
  | fm f => exact hfm f
  | z => exact mul_mem (pow_mem (hfm false) _) (pow_mem (hfm true) _)

def pathArr (p : ℕ) (j : Fin p) : Arr p :=
  ⟨(o p j, o p (j + 1)), by rw [card_o (Nat.succ_le_of_lt j.isLt), card_o j.isLt.le]⟩

theorem o_zero : o p 0 = ∅ := by
  simp [o]

theorem o_self : o p p = Finset.univ := by
  ext i
  simp [o]

theorem o_injective_le {a b : ℕ} (ha : a ≤ p) (hb : b ≤ p) (h : o p a = o p b) : a = b := by
  have := congrArg Finset.card h
  rwa [card_o ha, card_o hb] at this

theorem o_ne {a b : ℕ} (ha : a ≤ p) (hb : b ≤ p) (h : a ≠ b) : o p a ≠ o p b :=
  fun e => h (o_injective_le ha hb e)

theorem xg_path_prefix (m : ℕ) (hm : m + 1 ≤ p) :
    rnest (List.ofFn fun t : Fin (m + 1) => xg (o p t) (o p (t + 1)) (1 : ZMod p)) =
      xg (o p 0) (o p (m + 1)) 1 := by
  have h := rnest_path (K := ZMod p) (fun s : Fin (m + 2) => o p s) (by
      intro a b hab
      exact Fin.ext (o_injective_le (by have := a.isLt; omega) (by have := b.isLt; omega) hab))
    (fun _ => 1)
  simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_zero, Fin.val_last, List.ofFn_const,
    List.prod_replicate, one_pow] at h
  exact h

theorem xg_path_full [hp : Fact p.Prime] :
    rnest ((List.finRange p).map fun j : Fin p => xg (o p j) (o p (j + 1)) (1 : ZMod p)) =
      xg ∅ Finset.univ 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by have := hp.out.pos; omega⟩
  rw [← List.ofFn_eq_map, xg_path_prefix m le_rfl, o_zero, o_self]

theorem xg_path_snoc [Fact p.Prime] (h3 : 3 ≤ p) (l : List (GL (Co p) (ZMod p)))
    (a : GL (Co p) (ZMod p))
    (h : (List.finRange p).map (fun j : Fin p => xg (o p j) (o p (j + 1)) (1 : ZMod p)) =
      l ++ [a]) :
    ⁅rnest l, a⁆ = xg ∅ Finset.univ 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 + 1 := ⟨p - 2, by omega⟩
  rw [List.finRange_succ_last, List.map_append, List.map_map, List.map_singleton] at h
  obtain ⟨h1, h2⟩ := List.append_inj' h rfl
  rw [List.singleton_inj] at h2
  have hl : rnest l = xg (o (m + 1 + 1) 0) (o (m + 1 + 1) (m + 1)) 1 := by
    rw [← h1, ← List.ofFn_eq_map]
    exact xg_path_prefix m (by omega)
  rw [hl, ← h2]
  simp only [Fin.val_last]
  rw [xg_comm (o_ne (by omega) (by omega) (by omega)) (o_ne (by omega) (by omega) (by omega))
    (o_ne (by omega) (by omega) (by omega)), mul_one, o_zero, o_self]

def bkW (p : ℕ) (f : Bool) (i k : Fin p) : FreeGroup (Arr p) :=
  (((arrList p).filter fun e => e.1.1.card = k.val ∧ cubeM p f i e.1.1 e.1.2 ≠ 0).map
    fun e => FreeGroup.of e ^ (cubeM p f i e.1.1 e.1.2).val).prod

def cbW (p : ℕ) (f : Bool) (i : Fin p) : FreeGroup (Arr p) :=
  ((List.finRange p).map fun k => bkW p f i k).prod

def fmW (p : ℕ) (f : Bool) : FreeGroup (Arr p) :=
  ((List.finRange p).map fun i => cbW p f i).prod

def zW (p : ℕ) : FreeGroup (Arr p) := fmW p false ^ (eta p).val * fmW p true ^ (-eta p).val

theorem lift_prod_pow {H : Type*} [Group H] (g : Arr p → H) (l : List (Arr p)) (n : Arr p → ℕ) :
    FreeGroup.lift g ((l.map fun e => FreeGroup.of e ^ n e).prod) =
      (l.map fun e => g e ^ n e).prod := by
  rw [map_list_prod, List.map_map]
  congr 1
  exact List.map_congr_left fun e _ => by rw [Function.comp_apply, map_pow, FreeGroup.lift_apply_of]

theorem lift_list_prod {H : Type*} [Group H] {ι : Type*} (g : Arr p → H) (l : List ι)
    (w : ι → FreeGroup (Arr p)) :
    FreeGroup.lift g ((l.map w).prod) = (l.map fun i => FreeGroup.lift g (w i)).prod := by
  rw [map_list_prod, List.map_map]
  rfl

theorem template_sound [hp : Fact p.Prime] (h3 : 3 ≤ p) {H : Type*} [Group H] (t : TV p → H)
    (hpow : ∀ v, t v ^ p = 1)
    (hcomm : ∀ r : TR p, ∀ x ∈ r.row, ∀ y ∈ r.row, Commute (t x.1) (t y.1))
    (hprod : ∀ r : TR p, (r.row.map fun x => t x.1 ^ x.2.val).prod = 1) :
    t .z = rnest ((List.finRange p).map fun j => t (.arr (pathArr p j))) ∧
    ∀ (l : List H) (a : H), (List.finRange p).map (fun j => t (.arr (pathArr p j))) = l ++ [a] →
      t .z = ⁅rnest l, a⁆ := by
  have := neZero_of_prime (p := p)
  have h1p : 1 ≤ p := by omega
  have h2p : 2 ≤ p := by omega
  have hrel : ∀ r ∈ gRels p, FreeGroup.lift (fun e => t (.arr e)) r = 1 := by
    refine rels_of (η := fun e => t (.arr e)) (fun e => hpow _) (fun e e' hT => ?_) (fun tr => ?_)
    · by_cases he : e = e'
      · subst he
        exact Commute.refl _
      · exact hcomm (.cm ⟨(e, e'), he, hT⟩) (.arr e, 1) (by simp [TR.row]) (.arr e', 1)
          (by simp [TR.row])
    · have ha := hprod (.rr tr)
      have hb := hprod (.ss tr)
      simp only [TR.row, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        val_one_of h2p, val_neg_one_of h1p, pow_one] at ha hb
      have hrr : t (.rr tr) = t (.arr tr.ao) * t (.arr tr.ab) := by
        rw [← mul_assoc] at ha
        exact (eq_of_mul_pow_pred h1p (hpow _) ha).symm
      have hss : t (.ss tr) = t (.arr tr.od) * (t (.arr tr.bd))⁻¹ := by
        rw [← mul_assoc, pow_pred_eq_inv h1p (hpow (.arr tr.bd))] at hb
        exact (eq_of_mul_pow_pred h1p (hpow _) hb).symm
      show Commute (t (.arr tr.ao) * t (.arr tr.ab)) (t (.arr tr.od) * (t (.arr tr.bd))⁻¹)
      rw [← hrr, ← hss]
      exact hcomm (.tt tr) (.rr tr, 1) (by simp [TR.row]) (.ss tr, 1) (by simp [TR.row])
  have hbk : ∀ f i k, FreeGroup.lift (fun e => t (.arr e)) (bkW p f i k) = t (.bk f i k) := by
    intro f i k
    have h := hprod (.bk f i k)
    simp only [TR.row, List.map_append, List.map_map, Function.comp_def, List.prod_append,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      val_neg_one_of h1p] at h
    rw [bkW, lift_prod_pow]
    exact eq_of_mul_pow_pred h1p (hpow _) h
  have hcb : ∀ f i, FreeGroup.lift (fun e => t (.arr e)) (cbW p f i) = t (.cb f i) := by
    intro f i
    have h := hprod (.cb f i)
    simp only [TR.row, List.map_append, List.map_map, Function.comp_def, List.prod_append,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      val_neg_one_of h1p, val_one_of h2p, pow_one] at h
    rw [cbW, lift_list_prod]
    simp only [hbk]
    exact eq_of_mul_pow_pred h1p (hpow _) h
  have hfm : ∀ f, FreeGroup.lift (fun e => t (.arr e)) (fmW p f) = t (.fm f) := by
    intro f
    have h := hprod (.fm f)
    simp only [TR.row, List.map_append, List.map_map, Function.comp_def, List.prod_append,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      val_neg_one_of h1p, val_one_of h2p, pow_one] at h
    rw [fmW, lift_list_prod]
    simp only [hcb]
    exact eq_of_mul_pow_pred h1p (hpow _) h
  have hz : FreeGroup.lift (fun e => t (.arr e)) (zW p) = t .z := by
    have h := hprod .z
    simp only [TR.row, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      val_neg_one_of h1p] at h
    rw [← mul_assoc] at h
    rw [zW, map_mul, map_pow, map_pow, hfm, hfm]
    exact eq_of_mul_pow_pred h1p (hpow _) h
  have cbk : ∀ f i k, FreeGroup.lift (fun e : Arr p => xg e.1.1 e.1.2 (1 : ZMod p))
      (bkW p f i k) = bkU p f i k := by
    intro f i k
    rw [bkW, lift_prod_pow, bkU]
    congr 1
    exact List.map_congr_left fun e _ => xg_pow_val e _
  have ccb : ∀ f i, FreeGroup.lift (fun e : Arr p => xg e.1.1 e.1.2 (1 : ZMod p))
      (cbW p f i) = cbU p f i := by
    intro f i
    rw [cbW, lift_list_prod, cbU]
    simp only [cbk]
  have cfm : ∀ f, FreeGroup.lift (fun e : Arr p => xg e.1.1 e.1.2 (1 : ZMod p))
      (fmW p f) = fmU p f := by
    intro f
    rw [fmW, lift_list_prod, fmU]
    simp only [ccb]
  have cz : FreeGroup.lift (fun e : Arr p => xg e.1.1 e.1.2 (1 : ZMod p)) (zW p) =
      xg ∅ Finset.univ 1 := by
    rw [zW, map_mul, map_pow, map_pow, cfm, cfm, ← canon_z h3]
    rfl
  set Lf := (List.finRange p).map fun j => FreeGroup.of (pathArr p j) with hLf
  have hLe : Lf.map (FreeGroup.lift (fun e => t (.arr e))) =
      (List.finRange p).map fun j => t (.arr (pathArr p j)) := by
    rw [hLf, List.map_map]
    exact List.map_congr_left fun j _ => FreeGroup.lift_apply_of
  have hLx : Lf.map (FreeGroup.lift (fun e : Arr p => xg e.1.1 e.1.2 (1 : ZMod p))) =
      (List.finRange p).map fun j : Fin p => xg (o p j) (o p (j + 1)) (1 : ZMod p) := by
    rw [hLf, List.map_map]
    exact List.map_congr_left fun j _ => FreeGroup.lift_apply_of
  refine ⟨?_, fun l a hla => ?_⟩
  · have htr := transfer h3 hrel (u := zW p) (u' := rnest Lf) (by
      rw [cz, map_rnest, hLx, xg_path_full])
    rw [hz] at htr
    rw [htr, map_rnest, hLe]
  · have hne : Lf ≠ [] := by
      rw [hLf]
      simp only [ne_eq, List.map_eq_nil_iff, List.finRange_eq_nil_iff]
      omega
    obtain ⟨Lf', af, hsplit⟩ : ∃ Lf' af, Lf = Lf' ++ [af] :=
      ⟨Lf.dropLast, Lf.getLast hne, (List.dropLast_concat_getLast hne).symm⟩
    have he := hLe
    rw [hsplit, List.map_append, List.map_singleton, hla] at he
    obtain ⟨he1, he2⟩ := List.append_inj' he rfl
    rw [List.singleton_inj] at he2
    have hx := hLx
    rw [hsplit, List.map_append, List.map_singleton] at hx
    have htr := transfer h3 hrel (u := zW p) (u' := ⁅rnest Lf', af⁆) (by
      rw [cz, map_commutatorElement, map_rnest, xg_path_snoc h3 _ _ hx.symm])
    rw [hz] at htr
    rw [htr, map_commutatorElement, map_rnest, he1, he2]

end B0040
