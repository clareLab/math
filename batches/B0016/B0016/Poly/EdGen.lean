module

public import B0016.Poly.SamGen
public import B0016.Circuit.Logic
public import B0016.Poly.Compose
public import B0016.Main.Value

@[expose] public section

namespace B0016.Poly.EdGen

open B0016.Statements B0016 B0016.Poly

section Ranges

theorem flatMap_range_succ {γ : Type} (n : ℕ) (f : ℕ → List γ) :
    (List.range (n + 1)).flatMap f = f 0 ++ (List.range n).flatMap (fun i => f (i + 1)) := by
  rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]

theorem map_range_succ {γ : Type} (n : ℕ) (f : ℕ → γ) :
    (List.range (n + 1)).map f = f 0 :: (List.range n).map (fun i => f (i + 1)) := by
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  rfl

theorem flatMap_single {γ : Type} (n : ℕ) (f : ℕ → γ) :
    (List.range n).flatMap (fun i => [f i]) = (List.range n).map f := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.flatMap_append, ih, List.map_append]; rfl

theorem getD_map_range {γ : Type} (m : ℕ) (f : ℕ → γ) (d : γ) (t : ℕ) (ht : t < m) :
    ((List.range m).map f).getD t d = f t := by
  simp [List.getD_eq_getElem?_getD, ht]

end Ranges

section Closed

def gcode : Instr → ℕ
  | .coin => 0
  | .const _ => 1
  | .nand _ _ => 2
  | .oracle _ _ _ => 3

theorem getD_serInstr (g : Instr) (R : List ℕ) : (serInstr g ++ R).getD 0 0 = gcode g := by
  cases g <;> rfl

theorem coinBitsFrom_range : ∀ (gs : List Instr) (w : ℕ) (F : ℕ → List ℕ),
    (∀ j (hj : j < gs.length), F j =
      if gcode gs[j] = 0 then [w + instrsWidth (gs.take j)] else []) →
    (List.range gs.length).flatMap F = coinBitsFrom w gs
  | [], _, _, _ => rfl
  | g :: gs, w, F, h => by
      rw [List.length_cons, flatMap_range_succ,
        coinBitsFrom_range gs (w + instrWidth g) (fun j => F (j + 1)) (fun j hj => by
          rw [h (j + 1) (by simp only [List.length_cons]; omega)]
          simp [instrsWidth_cons, Nat.add_assoc]),
        h 0 (by simp)]
      cases g <;> simp [gcode, coinBitsFrom, instrWidth, instrsWidth]

theorem andPairsG_ser : ∀ (ps : List (ℕ × ℕ)) (w : ℕ) (F : ℕ → List ℕ),
    (∀ t, t < ps.length →
      F t = [2, (ps.getD t (0, 0)).1, (ps.getD t (0, 0)).2, 2, w + 2 * t, w + 2 * t]) →
    (andPairsG w ps).1.flatMap serInstr = (List.range ps.length).flatMap F
  | [], _, _, _ => rfl
  | p :: ps, w, F, h => by
      rw [List.length_cons, flatMap_range_succ,
        ← andPairsG_ser ps (w + 2) (fun t => F (t + 1)) (fun t ht => by
          rw [h (t + 1) (by simp only [List.length_cons]; omega), List.getD_cons_succ,
            show w + 2 * (t + 1) = w + 2 + 2 * t by ring]),
        h 0 (by simp)]
      simp [andPairsG, andG, serInstr]

theorem andPairsG_out_getD : ∀ (ps : List (ℕ × ℕ)) (w t : ℕ), t < ps.length →
    (andPairsG w ps).2.getD t 0 = w + 2 * t + 1
  | [], _, _, h => absurd h (by simp)
  | p :: ps, w, 0, _ => by simp [andPairsG]
  | p :: ps, w, t + 1, h => by
      simp only [andPairsG, List.getD_cons_succ]
      rw [andPairsG_out_getD ps (w + 2) t (by simp only [List.length_cons] at h; omega)]
      ring

theorem xorFold_ser : ∀ (is : List ℕ) (w a : ℕ) (F : ℕ → List ℕ),
    (∀ t, t < is.length → F t =
      [2, if t = 0 then a else w + 4 * t - 1, is.getD t 0, 2,
        if t = 0 then a else w + 4 * t - 1, w + 4 * t, 2, is.getD t 0, w + 4 * t, 2,
        w + 4 * t + 1, w + 4 * t + 2]) →
    (xorFold w a is).1.flatMap serInstr = (List.range is.length).flatMap F
  | [], _, _, _, _ => rfl
  | i :: is, w, a, F, h => by
      rw [List.length_cons, flatMap_range_succ,
        ← xorFold_ser is (w + 4) (w + 3) (fun t => F (t + 1)) (fun t ht => by
          rw [h (t + 1) (by simp only [List.length_cons]; omega), List.getD_cons_succ,
            ite_eq_right (by omega : ¬ (t + 1 = 0)),
            show w + 4 * (t + 1) - 1 = (if t = 0 then w + 3 else w + 4 + 4 * t - 1) by
              split_ifs <;> omega,
            show w + 4 * (t + 1) = w + 4 + 4 * t by ring]),
        h 0 (by simp)]
      simp [xorFold, xorG, serInstr]

theorem xorFold_out : ∀ (is : List ℕ) (w a : ℕ),
    (xorFold w a is).2 = if is.length = 0 then a else w + 4 * is.length - 1
  | [], _, _ => by simp [xorFold]
  | i :: is, w, a => by
      rw [show (xorFold w a (i :: is)).2 = (xorFold (w + 4) (w + 3) is).2 from rfl,
        xorFold_out is (w + 4) (w + 3), List.length_cons,
        ite_eq_right (by omega : ¬ (is.length + 1 = 0))]
      split_ifs <;> omega

theorem hashRowG_ser (w b : ℕ) (ps : List (ℕ × ℕ)) (A X : ℕ → List ℕ)
    (hA : ∀ t, t < ps.length →
      A t = [2, (ps.getD t (0, 0)).1, (ps.getD t (0, 0)).2, 2, w + 2 * t, w + 2 * t])
    (hX : ∀ t, t < ps.length → X t =
      [2, if t = 0 then b else w + 2 * ps.length + 4 * t - 1, w + 2 * t + 1, 2,
        if t = 0 then b else w + 2 * ps.length + 4 * t - 1, w + 2 * ps.length + 4 * t, 2,
        w + 2 * t + 1, w + 2 * ps.length + 4 * t, 2, w + 2 * ps.length + 4 * t + 1,
        w + 2 * ps.length + 4 * t + 2]) :
    (hashRowG w ps b).1.flatMap serInstr =
      (List.range ps.length).flatMap A ++ (List.range ps.length).flatMap X := by
  have e := xorFold_ser (andPairsG w ps).2 (w + 2 * ps.length) b X (fun t ht => by
    rw [andPairsG_out_length] at ht
    rw [hX t ht, andPairsG_out_getD _ _ _ ht])
  rw [andPairsG_out_length] at e
  simp only [hashRowG, andPairsG_length, List.flatMap_append, andPairsG_ser ps w A hA, e]

theorem hashRowG_out (w b : ℕ) (ps : List (ℕ × ℕ)) :
    (hashRowG w ps b).2 =
      if ps.length = 0 then b else w + 2 * ps.length + 4 * ps.length - 1 := by
  simp only [hashRowG, andPairsG_length, xorFold_out, andPairsG_out_length]

theorem hashFold_ser : ∀ (rows : List (List (ℕ × ℕ) × ℕ)) (w m : ℕ) (F : ℕ → List ℕ),
    (∀ r ∈ rows, r.1.length = m) →
    (∀ o, o < rows.length → F o = (hashRowG (w + o * (6 * m)) (rows.getD o ([], 0)).1
      (rows.getD o ([], 0)).2).1.flatMap serInstr) →
    (hashFold w rows).1.flatMap serInstr = (List.range rows.length).flatMap F
  | [], _, _, _, _, _ => rfl
  | r :: rs, w, m, F, hm, h => by
      have hr : (hashRowG w r.1 r.2).1.length = 6 * m := by
        rw [hashRowG_length, hm r (by simp)]
      rw [List.length_cons, flatMap_range_succ,
        ← hashFold_ser rs (w + 6 * m) m (fun o => F (o + 1))
          (fun r' hr' => hm r' (by simp [hr'])) (fun o ho => by
            rw [h (o + 1) (by simp only [List.length_cons]; omega), List.getD_cons_succ,
              show w + (o + 1) * (6 * m) = w + 6 * m + o * (6 * m) by ring]),
        h 0 (by simp)]
      simp only [hashFold, List.flatMap_append, hr, List.getD_cons_zero, zero_mul, add_zero]

theorem hashFold_out : ∀ (rows : List (List (ℕ × ℕ) × ℕ)) (w m : ℕ) (F : ℕ → ℕ),
    (∀ r ∈ rows, r.1.length = m) →
    (∀ o, o < rows.length → F o = (hashRowG (w + o * (6 * m)) (rows.getD o ([], 0)).1
      (rows.getD o ([], 0)).2).2) →
    (hashFold w rows).2 = (List.range rows.length).map F
  | [], _, _, _, _, _ => rfl
  | r :: rs, w, m, F, hm, h => by
      have hr : (hashRowG w r.1 r.2).1.length = 6 * m := by
        rw [hashRowG_length, hm r (by simp)]
      rw [List.length_cons, map_range_succ,
        ← hashFold_out rs (w + 6 * m) m (fun o => F (o + 1))
          (fun r' hr' => hm r' (by simp [hr'])) (fun o ho => by
            rw [h (o + 1) (by simp only [List.length_cons]; omega), List.getD_cons_succ,
              show w + (o + 1) * (6 * m) = w + 6 * m + o * (6 * m) by ring]),
        h 0 (by simp)]
      simp only [hashFold, hr, List.getD_cons_zero, zero_mul, add_zero]

theorem toeplitzRows_len (key xs : List ℕ) (ℓ : ℕ) :
    ∀ r ∈ toeplitzRows key xs ℓ, r.1.length = xs.length := by
  intro r hr
  simp only [toeplitzRows, List.mem_map, List.mem_range] at hr
  obtain ⟨o, -, rfl⟩ := hr
  simp

theorem toep_ser (w₀ ℓ m : ℕ) (xs : List ℕ) (hm : xs.length = m) (u : ℕ → ℕ)
    (hu : ∀ o, u o = w₀ + (2 * ℓ + m) + o * (6 * m)) (A X : ℕ → ℕ → List ℕ)
    (hA : ∀ o, o < ℓ → ∀ r, r < m →
      A o r = [2, w₀ + o + r, xs.getD r 0, 2, u o + 2 * r, u o + 2 * r])
    (hX : ∀ o, o < ℓ → ∀ t, t < m → X o t =
      [2, if t = 0 then w₀ + ℓ + m + o else u o + 2 * m + 4 * t - 1, u o + 2 * t + 1, 2,
        if t = 0 then w₀ + ℓ + m + o else u o + 2 * m + 4 * t - 1, u o + 2 * m + 4 * t, 2,
        u o + 2 * t + 1, u o + 2 * m + 4 * t, 2, u o + 2 * m + 4 * t + 1,
        u o + 2 * m + 4 * t + 2]) :
    (toeplitzG (w₀ + keyLen ℓ m) ((List.range (keyLen ℓ m)).map (w₀ + ·)) xs ℓ).1.flatMap
        serInstr =
      (List.range ℓ).flatMap (fun o => (List.range m).flatMap (A o) ++
        (List.range m).flatMap (X o)) := by
  subst hm
  have hl : (toeplitzRows ((List.range (keyLen ℓ xs.length)).map (w₀ + ·)) xs ℓ).length = ℓ := by
    simp [toeplitzRows]
  rw [toeplitzG, hashFold_ser _ _ xs.length _ (toeplitzRows_len _ _ _) (fun o ho => ?_), hl]
  rw [hl] at ho
  rw [toeplitzRows, getD_map_range _ _ _ _ ho]
  dsimp only
  rw [hashRowG_ser _ _ _ (A o) (X o) (fun t ht => ?_) (fun t ht => ?_)]
  · simp
  · simp only [List.length_map, List.length_range] at ht
    rw [hA o ho t ht, getD_map_range _ _ _ _ ht]
    dsimp only
    rw [getD_map_range _ _ _ _ (by unfold keyLen; omega), hu]
    simp [keyLen]
    omega
  · simp only [List.length_map, List.length_range] at ht ⊢
    rw [hX o ho t ht, getD_map_range _ _ _ _ (by unfold keyLen; omega), hu]
    simp [keyLen]
    split_ifs <;> omega

theorem toep_out (w₀ ℓ m : ℕ) (xs : List ℕ) (hm : xs.length = m) (u : ℕ → ℕ)
    (hu : ∀ o, u o = w₀ + (2 * ℓ + m) + o * (6 * m)) :
    (toeplitzG (w₀ + keyLen ℓ m) ((List.range (keyLen ℓ m)).map (w₀ + ·)) xs ℓ).2 =
      (List.range ℓ).map (fun o => if m = 0 then w₀ + ℓ + m + o else u o + 6 * m - 1) := by
  subst hm
  have hl : (toeplitzRows ((List.range (keyLen ℓ xs.length)).map (w₀ + ·)) xs ℓ).length = ℓ := by
    simp [toeplitzRows]
  rw [toeplitzG, hashFold_out _ _ xs.length _ (toeplitzRows_len _ _ _) (fun o ho => ?_), hl]
  rw [hl] at ho
  rw [toeplitzRows, getD_map_range _ _ _ _ ho]
  dsimp only
  rw [hashRowG_out, getD_map_range _ _ _ _ (by unfold keyLen; omega), hu]
  simp only [List.length_map, List.length_range, keyLen]
  split_ifs <;> omega

end Closed

section Coins

def pushL : List Ex → Gen
  | [] => .nil
  | a :: as => .app (.push a) (pushL as)

theorem sem_pushL (L : ℕ → List ℕ) : ∀ (as : List Ex) (β : List ℕ),
    (pushL as).sem L β = as.map (fun a => a.sem L β)
  | [], _ => rfl
  | a :: as, β => by simp [pushL, Gen.sem, sem_pushL L as β]

theorem gd_pushL : ∀ (as : List Ex), (∀ a ∈ as, a.Gd) → (pushL as).Gd
  | [], _ => ggd_nil
  | a :: as, h => ggd_app (ggd_push (h a (by simp)))
      (gd_pushL as (fun b hb => h b (by simp [hb])))

def coinsG (q : ℕ) (k o : Ex) : Gen :=
  .lett k (.lett (lift 1 o) (.lett (.get q (.bv 0)) (.lett (minE (.bv 2) (.bv 0))
    (.lett (gptrQ q (addE (.bv 2) (.num 1)) (.bv 0))
      (.loop (subE (.bv 2) (.bv 1))
        (.ifz (.get q (gptrQ q (.bv 1) (.bv 0)))
          (.push (addE (.bv 5) (widthQ q (.bv 1) (.bv 0)))) .nil))))))

theorem gd_coinsG (q : ℕ) {k o : Ex} (hk : k.Gd) (ho : o.Gd) : (coinsG q k o).Gd :=
  ggd_lett hk (ggd_lett (gd_lift ho 1) (ggd_lett (gd_get q (gd_bv 0))
    (ggd_lett (gd_minE (gd_bv 2) (gd_bv 0))
      (ggd_lett (gd_gptrQ q (gd_addE (gd_bv 2) (gd_num 1)) (gd_bv 0))
        (ggd_loop (gd_subE (gd_bv 2) (gd_bv 1))
          (ggd_ifz (gd_get q (gd_gptrQ q (gd_bv 1) (gd_bv 0)))
            (ggd_push (gd_addE (gd_bv 5) (gd_widthQ q (gd_bv 1) (gd_bv 0)))) ggd_nil))))))

theorem sem_coinsG (q : ℕ) (k o : Ex) (L : ℕ → List ℕ) (β : List ℕ) (C : Sampler)
    (pre rest : List ℕ) (hl : L q = pre ++ (serSampler C ++ rest))
    (ho : o.sem L β = pre.length) :
    (coinsG q k o).sem L β = coinBits (k.sem L β) C := by
  simp only [coinsG, Gen.sem, sem_lift1, ho]
  generalize k.sem L β = kv
  have e1 : (Ex.get q (.bv 0)).sem L (pre.length :: kv :: β) = C.instrs.length := by
    simp only [Ex.sem, List.getD_cons_zero]
    exact sam_count hl
  rw [e1]
  have e2 : (minE (.bv 2) (.bv 0)).sem L (C.instrs.length :: pre.length :: kv :: β) =
      min kv C.instrs.length := by
    simp only [sem_minE, Ex.sem, List.getD_cons_succ, List.getD_cons_zero]
  rw [e2]
  set a := min kv C.instrs.length with ha
  set gs := C.instrs.drop a with hgs
  set P := pre ++ [C.instrs.length] ++ (C.instrs.take a).flatMap serInstr with hP
  have hg : L q = P ++ (gs.flatMap serInstr ++ ((C.out.length :: C.out) ++ rest)) :=
    (sam_instrs hl).trans (flatMap_take_drop _ _ C.instrs a)
  have e3 : (gptrQ q (addE (.bv 2) (.num 1)) (.bv 0)).sem L
      (a :: C.instrs.length :: pre.length :: kv :: β) = P.length := by
    rw [sem_gptrQ]
    simp only [Ex.sem, sem_addE, List.getD_cons_zero, List.getD_cons_succ]
    rw [sam_ptr hl _ (min_le_right _ _)]
    simp only [hP, List.length_append, List.length_singleton, ← ha]
  rw [e3]
  have e4 : (subE (.bv 2) (.bv 1)).sem L (P.length :: a :: C.instrs.length :: pre.length :: kv ::
      β) = gs.length := by
    simp only [sem_subE, Ex.sem, List.getD_cons_succ, List.getD_cons_zero, hgs,
      List.length_drop]
  rw [e4, coinBits, ← instrs_drop_min, ← ha, ← hgs]
  refine coinBitsFrom_range gs kv _ (fun j hj => ?_)
  have hp := iter_ser (L q) (gstepF (L q)) serInstr (fun P' g R h => gstep_loc (L q) P' R g h)
    P _ gs hg j hj.le
  have e := flatMap_split_mid serInstr P ((C.out.length :: C.out) ++ rest) gs j hj
  rw [← hg] at e
  have hc := getD_mid (L q) _ _ e 0
  rw [Nat.add_zero, getD_serInstr, List.length_append] at hc
  have hw := sem_widthQ q (.bv 1) (.bv 0) L
    (j :: P.length :: a :: C.instrs.length :: pre.length :: kv :: β) P gs _ hg rfl j rfl hj.le
  simp only [Ex.sem, sem_gptrQ, sem_addE, List.getD_cons_zero, List.getD_cons_succ, hw]
  rw [hp, hc]

end Coins

section Body

def edBody (Z : Sampler) (v : ℕ) (xs : List ℕ) (ℓ : ℕ) : Sampler × Sampler :=
  (⟨Z.instrs ++ List.replicate (keyLen ℓ xs.length) .coin ++
      (toeplitzG (instrsWidth Z.instrs + keyLen ℓ xs.length)
        ((List.range (keyLen ℓ xs.length)).map (instrsWidth Z.instrs + ·)) xs ℓ).1,
    Z.out.drop v ++ (List.range (keyLen ℓ xs.length)).map (instrsWidth Z.instrs + ·) ++
      (toeplitzG (instrsWidth Z.instrs + keyLen ℓ xs.length)
        ((List.range (keyLen ℓ xs.length)).map (instrsWidth Z.instrs + ·)) xs ℓ).2⟩,
   ⟨Z.instrs ++ List.replicate (keyLen ℓ xs.length + ℓ) .coin,
    Z.out.drop v ++ (List.range (keyLen ℓ xs.length)).map (instrsWidth Z.instrs + ·) ++
      (List.range ℓ).map (instrsWidth Z.instrs + keyLen ℓ xs.length + ·)⟩)

theorem edSD_eq (k c ℓ : ℕ) (C₀ C₁ : Sampler) :
    edSD k c ℓ C₀ C₁ = edBody (prodS k (copiesS k c C₁) (copiesS k c C₀))
      (copiesS k c C₁).out.length
      ((prodS k (copiesS k c C₁) (copiesS k c C₀)).out.take (copiesS k c C₁).out.length ++
        (coinBits k (copiesS k c C₀)).map
          (shiftIdx k (instrsWidth (copiesS k c C₁).instrs - k))) ℓ := rfl

end Body

section Exprs

def kX : Ex := .get 0 (.num 0)

def p2X : Ex := samEndE 0 (.num 1)

def mX : Ex :=
  addE (addE (addE (.get 0 (samOutE 0 (.num 1))) (.get 0 (samOutE 0 p2X))) (.len 1)) (.len 2)

def sixX (y : Ex) : Ex := mulE (mulE (mulE y y) (mulE y y)) (mulE y y)

def cX : Ex := mulE (.num 65536) (sixX (addE mX (.num 1)))

def wX : Ex := samEndE 3 (.num 0)

def zoX : Ex := samOutE 4 (.num 0)

def vX : Ex := .get 3 (samOutE 3 (.num 0))

def w0X : Ex := samWidthE 4 (.num 0)

def lX : Ex := .len 5

def mmX : Ex := .len 6

def keyX : Ex := addE (mulE (.num 2) lX) mmX

def w1X : Ex := addE w0X keyX

def nZX : Ex := .get 4 (.num 0)

def zlX : Ex := .get 4 zoX

def wsX : Ex := subE zlX vX

def rowX (o : Ex) : Ex := addE w1X (mulE o (mulE (.num 6) mmX))

def vtX : Ex := addE (addE (rowX (.bv 1)) (mulE (.num 2) mmX)) (mulE (.num 4) (.bv 0))

def accX : Ex := .ifz (.bv 0) (addE (addE (addE w0X lX) mmX) (.bv 1)) (subE vtX (.num 1))

def atX : Ex := addE (addE (rowX (.bv 1)) (mulE (.num 2) (.bv 0))) (.num 1)

theorem gd_kX : kX.Gd := gd_get 0 (gd_num 0)

theorem gd_p2X : p2X.Gd := gd_samEndE 0 (gd_num 1)

theorem gd_mX : mX.Gd :=
  gd_addE (gd_addE (gd_addE (gd_get 0 (gd_samOutE 0 (gd_num 1))) (gd_get 0 (gd_samOutE 0 gd_p2X)))
    (gd_len 1)) (gd_len 2)

theorem gd_sixX {y : Ex} (h : y.Gd) : (sixX y).Gd :=
  gd_mulE (gd_mulE (gd_mulE h h) (gd_mulE h h)) (gd_mulE h h)

theorem gd_cX : cX.Gd := gd_mulE (gd_num _) (gd_sixX (gd_addE gd_mX (gd_num 1)))

theorem gd_wX : wX.Gd := gd_samEndE 3 (gd_num 0)

theorem gd_zoX : zoX.Gd := gd_samOutE 4 (gd_num 0)

theorem gd_vX : vX.Gd := gd_get 3 (gd_samOutE 3 (gd_num 0))

theorem gd_w0X : w0X.Gd := gd_samWidthE 4 (gd_num 0)

theorem gd_keyX : keyX.Gd := gd_addE (gd_mulE (gd_num 2) (gd_len 5)) (gd_len 6)

theorem gd_w1X : w1X.Gd := gd_addE gd_w0X gd_keyX

theorem gd_wsX : wsX.Gd := gd_subE (gd_get 4 gd_zoX) gd_vX

theorem gd_rowX {o : Ex} (h : o.Gd) : (rowX o).Gd :=
  gd_addE gd_w1X (gd_mulE h (gd_mulE (gd_num 6) (gd_len 6)))

theorem gd_vtX : vtX.Gd :=
  gd_addE (gd_addE (gd_rowX (gd_bv 1)) (gd_mulE (gd_num 2) (gd_len 6)))
    (gd_mulE (gd_num 4) (gd_bv 0))

theorem gd_accX : accX.Gd :=
  gd_ifz (gd_bv 0) (gd_addE (gd_addE (gd_addE gd_w0X (gd_len 5)) (gd_len 6)) (gd_bv 1))
    (gd_subE gd_vtX (gd_num 1))

theorem gd_atX : atX.Gd :=
  gd_addE (gd_addE (gd_rowX (gd_bv 1)) (gd_mulE (gd_num 2) (gd_bv 0))) (gd_num 1)

end Exprs

section Hash

def apG : Gen :=
  pushL [.num 2, addE (addE w0X (.bv 1)) (.bv 0), .get 6 (.bv 0), .num 2,
    addE (rowX (.bv 1)) (mulE (.num 2) (.bv 0)), addE (rowX (.bv 1)) (mulE (.num 2) (.bv 0))]

def xgG : Gen :=
  pushL [.num 2, accX, atX, .num 2, accX, vtX, .num 2, atX, vtX, .num 2, addE vtX (.num 1),
    addE vtX (.num 2)]

def toepG : Gen := .loop lX (.app (.loop mmX apG) (.loop mmX xgG))

def outG : Gen :=
  .loop lX (.push (.ifz mmX (addE (addE (addE w0X lX) mmX) (.bv 0))
    (subE (addE (rowX (.bv 0)) (mulE (.num 6) mmX)) (.num 1))))

theorem gd_apG : apG.Gd := by
  refine gd_pushL _ (fun a ha => ?_)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  have hr := gd_addE (gd_rowX (gd_bv 1)) (gd_mulE (gd_num 2) (gd_bv 0))
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
  · exact gd_num 2
  · exact gd_addE (gd_addE gd_w0X (gd_bv 1)) (gd_bv 0)
  · exact gd_get 6 (gd_bv 0)
  · exact gd_num 2
  · exact hr
  · exact hr

theorem gd_xgG : xgG.Gd := by
  refine gd_pushL _ (fun a ha => ?_)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact gd_num _
    | exact gd_accX
    | exact gd_atX
    | exact gd_vtX
    | exact gd_addE gd_vtX (gd_num _)

theorem gd_toepG : toepG.Gd :=
  ggd_loop (gd_len 5) (ggd_app (ggd_loop (gd_len 6) gd_apG) (ggd_loop (gd_len 6) gd_xgG))

theorem gd_outG : outG.Gd :=
  ggd_loop (gd_len 5) (ggd_push (gd_ifz (gd_len 6)
    (gd_addE (gd_addE (gd_addE gd_w0X (gd_len 5)) (gd_len 6)) (gd_bv 0))
    (gd_subE (gd_addE (gd_rowX (gd_bv 0)) (gd_mulE (gd_num 6) (gd_len 6))) (gd_num 1))))

theorem sem_toepG (L : ℕ → List ℕ) (β : List ℕ) (w₀ ℓ : ℕ) (xs : List ℕ)
    (hw : ∀ β, w0X.sem L β = w₀) (h5 : (L 5).length = ℓ) (h6 : L 6 = xs) :
    toepG.sem L β = (toeplitzG (w₀ + keyLen ℓ xs.length)
      ((List.range (keyLen ℓ xs.length)).map (w₀ + ·)) xs ℓ).1.flatMap serInstr := by
  have hl : ∀ β, lX.sem L β = ℓ := fun _ => h5
  have hm : ∀ β, mmX.sem L β = xs.length := fun _ => by simp [mmX, Ex.sem, h6]
  have e : toepG.sem L β = (List.range ℓ).flatMap (fun o =>
      (List.range xs.length).flatMap (fun r => apG.sem L (r :: o :: β)) ++
        (List.range xs.length).flatMap (fun t => xgG.sem L (t :: o :: β))) := by
    simp only [toepG, Gen.sem, hl, hm]
  rw [e]
  refine (toep_ser w₀ ℓ xs.length xs rfl
    (fun o => w₀ + (2 * ℓ + xs.length) + o * (6 * xs.length)) (fun _ => rfl)
    (fun o r => apG.sem L (r :: o :: β)) (fun o t => xgG.sem L (t :: o :: β))
    (fun o _ r _ => ?_) (fun o _ t _ => ?_)).symm
  · simp only [apG, sem_pushL, List.map_cons, List.map_nil, rowX, w1X, keyX, sem_addE, sem_mulE,
      hw, hl, hm, Ex.sem, List.getD_cons_zero, List.getD_cons_succ, h6]
  · simp only [xgG, sem_pushL, List.map_cons, List.map_nil, accX, atX, vtX, rowX, w1X, keyX,
      sem_addE, sem_mulE, sem_subE, hw, hl, hm, Ex.sem, List.getD_cons_zero, List.getD_cons_succ]

theorem sem_outG (L : ℕ → List ℕ) (β : List ℕ) (w₀ ℓ : ℕ) (xs : List ℕ)
    (hw : ∀ β, w0X.sem L β = w₀) (h5 : (L 5).length = ℓ) (h6 : L 6 = xs) :
    outG.sem L β = (toeplitzG (w₀ + keyLen ℓ xs.length)
      ((List.range (keyLen ℓ xs.length)).map (w₀ + ·)) xs ℓ).2 := by
  have hl : ∀ β, lX.sem L β = ℓ := fun _ => h5
  have hm : ∀ β, mmX.sem L β = xs.length := fun _ => by simp [mmX, Ex.sem, h6]
  rw [toep_out w₀ ℓ xs.length xs rfl
    (fun o => w₀ + (2 * ℓ + xs.length) + o * (6 * xs.length)) (fun _ => rfl)]
  simp only [outG, Gen.sem, rowX, w1X, keyX, sem_addE, sem_mulE, sem_subE, hw, hl, hm, Ex.sem,
    List.getD_cons_zero, flatMap_single]

end Hash

section Final

def firstG : Gen :=
  .app (.push (addE nZX (addE keyX (mulE (mulE (.num 6) mmX) lX))))
    (.app (copyG 4 (.num 1) (subE zoX (.num 1)))
      (.app (.loop keyX (.push (.num 0)))
        (.app toepG
          (.app (.push (addE wsX (addE keyX lX)))
            (.app (copyG 4 (addE (addE zoX (.num 1)) vX) wsX)
              (.app (.loop keyX (.push (addE w0X (.bv 0)))) outG))))))

def secondG : Gen :=
  .app (.push (addE nZX (addE keyX lX)))
    (.app (copyG 4 (.num 1) (subE zoX (.num 1)))
      (.app (.loop (addE keyX lX) (.push (.num 0)))
        (.app (.push (addE wsX (addE keyX lX)))
          (.app (copyG 4 (addE (addE zoX (.num 1)) vX) wsX)
            (.app (.loop keyX (.push (addE w0X (.bv 0))))
              (.loop lX (.push (addE w1X (.bv 0)))))))))

theorem gd_firstG : firstG.Gd :=
  ggd_app (ggd_push (gd_addE (gd_get 4 (gd_num 0)) (gd_addE gd_keyX
      (gd_mulE (gd_mulE (gd_num 6) (gd_len 6)) (gd_len 5)))))
    (ggd_app (gd_copyG 4 (gd_num 1) (gd_subE gd_zoX (gd_num 1)))
      (ggd_app (ggd_loop gd_keyX (ggd_push (gd_num 0)))
        (ggd_app gd_toepG
          (ggd_app (ggd_push (gd_addE gd_wsX (gd_addE gd_keyX (gd_len 5))))
            (ggd_app (gd_copyG 4 (gd_addE (gd_addE gd_zoX (gd_num 1)) gd_vX) gd_wsX)
              (ggd_app (ggd_loop gd_keyX (ggd_push (gd_addE gd_w0X (gd_bv 0)))) gd_outG))))))

theorem gd_secondG : secondG.Gd :=
  ggd_app (ggd_push (gd_addE (gd_get 4 (gd_num 0)) (gd_addE gd_keyX (gd_len 5))))
    (ggd_app (gd_copyG 4 (gd_num 1) (gd_subE gd_zoX (gd_num 1)))
      (ggd_app (ggd_loop (gd_addE gd_keyX (gd_len 5)) (ggd_push (gd_num 0)))
        (ggd_app (ggd_push (gd_addE gd_wsX (gd_addE gd_keyX (gd_len 5))))
          (ggd_app (gd_copyG 4 (gd_addE (gd_addE gd_zoX (gd_num 1)) gd_vX) gd_wsX)
            (ggd_app (ggd_loop gd_keyX (ggd_push (gd_addE gd_w0X (gd_bv 0))))
              (ggd_loop (gd_len 5) (ggd_push (gd_addE gd_w1X (gd_bv 0)))))))))

theorem split_take (pre xs rest : List ℕ) (v : ℕ) :
    pre ++ (xs ++ rest) = (pre ++ xs.take v) ++ (xs.drop v ++ rest) := by
  rw [List.append_assoc, ← List.append_assoc (xs.take v), List.take_append_drop]

theorem zeros_map (k : ℕ) :
    (List.range k).map (fun _ => (0 : ℕ)) = (List.replicate k Instr.coin).flatMap serInstr := by
  rw [← range_zeros]
  exact (flatMap_single k (fun _ => 0)).symm

theorem sem_parts (L : ℕ → List ℕ) (β : List ℕ) (V Z : Sampler) (xs r3 r4 : List ℕ) (ℓ : ℕ)
    (h3 : L 3 = serSampler V ++ r3) (h4 : L 4 = serSampler Z ++ r4) (h5 : (L 5).length = ℓ)
    (h6 : L 6 = xs) (hv : V.out.length ≤ Z.out.length) :
    (∀ β, w0X.sem L β = instrsWidth Z.instrs) ∧ (∀ β, lX.sem L β = ℓ) ∧
      (∀ β, mmX.sem L β = xs.length) ∧ (∀ β, keyX.sem L β = keyLen ℓ xs.length) ∧
      (∀ β, w1X.sem L β = instrsWidth Z.instrs + keyLen ℓ xs.length) ∧
      (∀ β, nZX.sem L β = Z.instrs.length) ∧
      (∀ β, wsX.sem L β = Z.out.length - V.out.length) ∧
      (copyG 4 (.num 1) (subE zoX (.num 1))).sem L β = Z.instrs.flatMap serInstr ∧
      (copyG 4 (addE (addE zoX (.num 1)) vX) wsX).sem L β = Z.out.drop V.out.length := by
  have h4' : L 4 = [] ++ (serSampler Z ++ r4) := by rw [h4, List.nil_append]
  have h3' : L 3 = [] ++ (serSampler V ++ r3) := by rw [h3, List.nil_append]
  have hw : ∀ β,
      w0X.sem L β = instrsWidth Z.instrs := fun β => sem_samWidthE 4 _ L β [] r4 Z h4' rfl
  have hl : ∀ β, lX.sem L β = ℓ := fun _ => h5
  have hm : ∀ β, mmX.sem L β = xs.length := fun _ => by simp [mmX, Ex.sem, h6]
  have hK : ∀ β, keyX.sem L β = keyLen ℓ xs.length := fun β => by
    simp only [keyX, sem_addE, sem_mulE, hl, hm, Ex.sem, keyLen]
  have hzo : ∀ β, zoX.sem L β = 1 + (Z.instrs.flatMap serInstr).length := fun β => by
    rw [zoX, sem_samOutE 4 _ L β [] r4 Z h4' rfl, List.length_nil]
  have hv' : ∀ β, vX.sem L β = V.out.length := fun β => by
    simp only [vX, Ex.sem]
    rw [sem_samOutE 3 _ L β [] r3 V h3' rfl]
    exact sam_outLen h3'
  have hzl : ∀ β, zlX.sem L β = Z.out.length := fun β => by
    simp only [zlX, Ex.sem, hzo]
    have := sam_outLen h4'
    rwa [List.length_nil, Nat.zero_add] at this
  have hws : ∀ β, wsX.sem L β = Z.out.length - V.out.length := fun β => by
    simp only [wsX, sem_subE, hzl, hv']
  refine ⟨hw, hl, hm, hK, fun β => ?_, fun β => sam_count h4', hws, ?_, ?_⟩
  · simp only [w1X, sem_addE, hw, hK]
  · refine sem_copyG 4 _ _ L β [Z.instrs.length] _ ((Z.out.length :: Z.out) ++ r4)
      (by rw [h4]; simp [serSampler]) rfl ?_
    simp only [sem_subE, hzo, Ex.sem]
    omega
  · refine sem_copyG 4 _ _ L β _ (Z.out.drop V.out.length) r4
      ((sam_outs h4').trans (split_take _ _ _ V.out.length)) ?_ ?_
    · simp only [sem_addE, hzo, hv', Ex.sem, List.length_append, List.length_nil,
        List.length_cons, List.length_take]
      omega
    · simp only [hws, List.length_drop]

theorem sem_firstG (L : ℕ → List ℕ) (β : List ℕ) (V Z : Sampler) (xs r3 r4 : List ℕ) (ℓ : ℕ)
    (h3 : L 3 = serSampler V ++ r3) (h4 : L 4 = serSampler Z ++ r4) (h5 : (L 5).length = ℓ)
    (h6 : L 6 = xs) (hv : V.out.length ≤ Z.out.length) :
    firstG.sem L β = serSampler (edBody Z V.out.length xs ℓ).1 := by
  obtain ⟨hw, hl, hm, hK, -, hn, hws, zg, ws⟩ := sem_parts L β V Z xs r3 r4 ℓ h3 h4 h5 h6 hv
  simp only [firstG, Gen.sem, zg, ws, sem_toepG L β _ ℓ xs hw h5 h6,
    sem_outG L β _ ℓ xs hw h5 h6, sem_addE, sem_mulE, hw, hl, hm, hK, hn, hws, Ex.sem,
    List.getD_cons_zero, flatMap_single, zeros_map]
  simp only [edBody, serSampler, List.flatMap_append, List.length_append, List.length_replicate,
    toeplitzG_length, toeplitzG_out_length, List.length_map, List.length_range, List.length_drop,
    List.append_assoc, List.cons_append, List.nil_append]

theorem sem_secondG (L : ℕ → List ℕ) (β : List ℕ) (V Z : Sampler) (xs r3 r4 : List ℕ) (ℓ : ℕ)
    (h3 : L 3 = serSampler V ++ r3) (h4 : L 4 = serSampler Z ++ r4) (h5 : (L 5).length = ℓ)
    (h6 : L 6 = xs) (hv : V.out.length ≤ Z.out.length) :
    secondG.sem L β = serSampler (edBody Z V.out.length xs ℓ).2 := by
  obtain ⟨hw, hl, hm, hK, hw1, hn, hws, zg, ws⟩ := sem_parts L β V Z xs r3 r4 ℓ h3 h4 h5 h6 hv
  simp only [secondG, Gen.sem, zg, ws, sem_addE, hw, hl, hK, hw1, hn, hws, Ex.sem,
    List.getD_cons_zero, flatMap_single, zeros_map]
  simp only [edBody, serSampler, List.flatMap_append, List.length_append, List.length_replicate,
    List.length_map, List.length_range, List.length_drop, List.append_assoc, List.cons_append,
    List.nil_append]

end Final

section Stages

def stage1 : Gen := coinsG 0 kX (.num 1)

def stage2 : Gen := coinsG 0 kX p2X

def stage3 : Gen := .app (copiesSInstr 0 kX cX p2X) (copiesSInstr 0 kX cX (.num 1))

def stage4 : Gen := prodSInstr 3 kX (.num 0) wX

def stage5 : Gen := coinsG 3 kX wX

def stage6 : Gen :=
  .app (copyG 4 (addE zoX (.num 1)) vX)
    (shOutsG 5 kX (subE (samWidthE 3 (.num 0)) kX) (.num 0) lX)

def stage7 : Gen := .app firstG secondG

theorem gd_stage1 : stage1.Gd := gd_coinsG 0 gd_kX (gd_num 1)

theorem gd_stage2 : stage2.Gd := gd_coinsG 0 gd_kX gd_p2X

theorem gd_stage3 : stage3.Gd :=
  ggd_app (gd_copiesSInstr 0 gd_kX gd_cX gd_p2X) (gd_copiesSInstr 0 gd_kX gd_cX (gd_num 1))

theorem gd_stage4 : stage4.Gd := gd_prodSInstr 3 gd_kX (gd_num 0) gd_wX

theorem gd_stage5 : stage5.Gd := gd_coinsG 3 gd_kX gd_wX

theorem gd_stage6 : stage6.Gd :=
  ggd_app (gd_copyG 4 (gd_addE gd_zoX (gd_num 1)) gd_vX)
    (gd_shOutsG 5 gd_kX (gd_subE (gd_samWidthE 3 (gd_num 0)) gd_kX) (gd_num 0) (gd_len 5))

theorem gd_stage7 : stage7.Gd := ggd_app gd_firstG gd_secondG

section Input

variable (L : ℕ → List ℕ) (β : List ℕ) (k : ℕ) (C₀ C₁ : Sampler) (rest : List ℕ)

theorem input_a (h0 : L 0 = k :: serSampler C₀ ++ serSampler C₁ ++ rest) :
    L 0 = [k] ++ (serSampler C₀ ++ (serSampler C₁ ++ rest)) := by
  rw [h0]
  simp

theorem input_b (h0 : L 0 = k :: serSampler C₀ ++ serSampler C₁ ++ rest) :
    L 0 = (k :: serSampler C₀) ++ (serSampler C₁ ++ rest) := by
  rw [h0]
  simp

theorem sem_kX (h0 : L 0 = k :: serSampler C₀ ++ serSampler C₁ ++ rest) : kX.sem L β = k := by
  simp [kX, Ex.sem, h0]

theorem sem_p2X (h0 : L 0 = k :: serSampler C₀ ++ serSampler C₁ ++ rest) :
    p2X.sem L β = (k :: serSampler C₀).length := by
  rw [p2X, sem_samEndE_of 0 (.num 1) L β [k] _ C₀ (input_a L k C₀ C₁ rest h0) rfl]
  simp only [List.length_cons, List.length_nil]
  omega

theorem sem_cX (h0 : L 0 = k :: serSampler C₀ ++ serSampler C₁ ++ rest)
    (h1 : L 1 = coinBits k C₀) (h2 : L 2 = coinBits k C₁) :
    cX.sem L β = flatCopies (C₀.out.length + C₁.out.length + (coinBits k C₀).length +
      (coinBits k C₁).length) := by
  have o1 : (Ex.get 0 (samOutE 0 (.num 1))).sem L β = C₀.out.length := by
    simp only [Ex.sem]
    rw [sem_samOutE 0 _ L β [k] _ C₀ (input_a L k C₀ C₁ rest h0) rfl]
    exact sam_outLen (input_a L k C₀ C₁ rest h0)
  have o2 : (Ex.get 0 (samOutE 0 p2X)).sem L β = C₁.out.length := by
    simp only [Ex.sem]
    rw [sem_samOutE 0 _ L β _ rest C₁ (input_b L k C₀ C₁ rest h0)
      (sem_p2X L β k C₀ C₁ rest h0)]
    exact sam_outLen (input_b L k C₀ C₁ rest h0)
  simp only [cX, sixX, mX, sem_mulE, sem_addE]
  rw [o1, o2]
  simp only [Ex.sem, h1, h2]
  unfold flatCopies
  ring

theorem sem_stage1 (h0 : L 0 = k :: serSampler C₀ ++ serSampler C₁ ++ rest) :
    stage1.sem L β = coinBits k C₀ := by
  rw [stage1, sem_coinsG 0 kX (.num 1) L β C₀ [k] _ (input_a L k C₀ C₁ rest h0) rfl,
    sem_kX L β k C₀ C₁ rest h0]

theorem sem_stage2 (h0 : L 0 = k :: serSampler C₀ ++ serSampler C₁ ++ rest) :
    stage2.sem L β = coinBits k C₁ := by
  rw [stage2, sem_coinsG 0 kX p2X L β C₁ _ rest (input_b L k C₀ C₁ rest h0)
      (sem_p2X L β k C₀ C₁ rest h0), sem_kX L β k C₀ C₁ rest h0]

theorem sem_stage3 (h0 : L 0 = k :: serSampler C₀ ++ serSampler C₁ ++ rest)
    (h1 : L 1 = coinBits k C₀) (h2 : L 2 = coinBits k C₁) :
    stage3.sem L β = serSampler (copiesS k (flatCopies (C₀.out.length + C₁.out.length +
        (coinBits k C₀).length + (coinBits k C₁).length)) C₁) ++
      serSampler (copiesS k (flatCopies (C₀.out.length + C₁.out.length +
        (coinBits k C₀).length + (coinBits k C₁).length)) C₀) := by
  simp only [stage3, Gen.sem]
  rw [sem_copiesSInstr 0 kX cX p2X L β C₁ _ rest (input_b L k C₀ C₁ rest h0)
      (sem_p2X L β k C₀ C₁ rest h0),
    sem_copiesSInstr 0 kX cX (.num 1) L β C₀ [k] _ (input_a L k C₀ C₁ rest h0) rfl,
    sem_kX L β k C₀ C₁ rest h0, sem_cX L β k C₀ C₁ rest h0 h1 h2]

end Input

section Mid

variable (L : ℕ → List ℕ) (β : List ℕ) (k : ℕ) (V W : Sampler)

theorem sem_wX (h3 : L 3 = serSampler V ++ serSampler W) : wX.sem L β = (serSampler V).length := by
  rw [wX, sem_samEndE_of 3 (.num 0) L β [] _ V (by rw [h3, List.nil_append]) rfl,
    List.length_nil, Nat.zero_add]

theorem sem_stage4 (h0 : (L 0).getD 0 0 = k) (h3 : L 3 = serSampler V ++ serSampler W) :
    stage4.sem L β = serSampler (prodS k V W) := by
  rw [stage4, sem_prodSInstr 3 kX (.num 0) wX L β V W [] (serSampler W) (serSampler V) []
    (by rw [h3, List.nil_append]) rfl (by rw [h3, List.append_nil]) (sem_wX L β V W h3)]
  rw [show kX.sem L β = k from h0]

theorem sem_stage5 (h0 : (L 0).getD 0 0 = k) (h3 : L 3 = serSampler V ++ serSampler W) :
    stage5.sem L β = coinBits k W := by
  rw [stage5, sem_coinsG 3 kX wX L β W (serSampler V) [] (by rw [h3, List.append_nil])
    (sem_wX L β V W h3)]
  rw [show kX.sem L β = k from h0]

theorem sem_stage6 (h0 : (L 0).getD 0 0 = k) (h3 : L 3 = serSampler V ++ serSampler W)
    (h4 : L 4 = serSampler (prodS k V W)) (h5 : L 5 = coinBits k W) :
    stage6.sem L β = (prodS k V W).out.take V.out.length ++
      (coinBits k W).map (shiftIdx k (instrsWidth V.instrs - k)) := by
  have h3' : L 3 = [] ++ (serSampler V ++ serSampler W) := by rw [h3, List.nil_append]
  have h4' : L 4 = [] ++ (serSampler (prodS k V W) ++ []) := by
    rw [h4, List.nil_append, List.append_nil]
  have hk : kX.sem L β = k := h0
  have hv : vX.sem L β = V.out.length := by
    simp only [vX, Ex.sem]
    rw [sem_samOutE 3 _ L β [] _ V h3' rfl]
    exact sam_outLen h3'
  have hzr : zoX.sem L β = [].length + 1 + ((prodS k V W).instrs.flatMap serInstr).length :=
    sem_samOutE 4 _ L β [] [] _ h4' rfl
  have hl : L 4 = ([] ++ (prodS k V W).instrs.length :: (prodS k V W).instrs.flatMap serInstr ++
      [(prodS k V W).out.length]) ++ ((prodS k V W).out.take V.out.length ++
        ((prodS k V W).out.drop V.out.length ++ [])) := by
    rw [sam_outs h4', ← List.append_assoc (List.take _ _), List.take_append_drop]
  simp only [stage6, Gen.sem]
  rw [sem_copyG 4 _ _ L β _ _ _ hl ?_ ?_,
    sem_shOutsG 5 _ _ _ _ L β [] (coinBits k W) [] (by rw [h5, List.nil_append, List.append_nil])
      rfl (by simp only [lX, Ex.sem, h5]),
    sem_subE, sem_samWidthE 3 _ L β [] _ V h3' rfl, hk]
  · simp only [sem_addE, hzr, Ex.sem, List.length_append, List.length_nil, List.length_cons]
    omega
  · rw [hv, List.length_take, prodS_out_length]
    omega

end Mid

theorem sem_stage7 (L : ℕ → List ℕ) (β : List ℕ) (V Z : Sampler) (xs r3 r4 : List ℕ) (ℓ : ℕ)
    (h3 : L 3 = serSampler V ++ r3) (h4 : L 4 = serSampler Z ++ r4) (h5 : (L 5).length = ℓ)
    (h6 : L 6 = xs) (hv : V.out.length ≤ Z.out.length) :
    stage7.sem L β = serSampler (edBody Z V.out.length xs ℓ).1 ++
      serSampler (edBody Z V.out.length xs ℓ).2 := by
  rw [stage7, Gen.sem, sem_firstG L β V Z xs r3 r4 ℓ h3 h4 h5 h6 hv,
    sem_secondG L β V Z xs r3 r4 ℓ h3 h4 h5 h6 hv]

end Stages

end B0016.Poly.EdGen

namespace B0016.Poly

open B0016.Statements B0016

def edStages : List Gen :=
  [EdGen.stage1, EdGen.stage2, EdGen.stage3, EdGen.stage4, EdGen.stage5, EdGen.stage6,
    EdGen.stage7]

theorem gd_edStages : ∀ g ∈ edStages, g.Gd := by
  intro g hg
  simp only [edStages, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [EdGen.gd_stage1, EdGen.gd_stage2, EdGen.gd_stage3, EdGen.gd_stage4, EdGen.gd_stage5,
    EdGen.gd_stage6, EdGen.gd_stage7]

theorem sem_edStages (k : ℕ) (P : Sampler × Sampler) (rest : List ℕ) (c : ℕ) :
    (composeLists edStages (k :: serSampler P.1 ++ serSampler P.2 ++ rest) c).getLastD [] =
      serSampler (edOf k P).1 ++ serSampler (edOf k P).2 := by
  obtain ⟨M, hM⟩ : ∃ M, M = P.1.out.length + P.2.out.length + (coinBits k P.1).length +
      (coinBits k P.2).length := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = copiesS k (flatCopies M) P.2 := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = copiesS k (flatCopies M) P.1 := ⟨_, rfl⟩
  obtain ⟨Z, hZr⟩ : ∃ Z, Z = prodS k V W := ⟨_, rfl⟩
  obtain ⟨xs, hxs⟩ : ∃ xs, xs = Z.out.take V.out.length ++
      (coinBits k W).map (shiftIdx k (instrsWidth V.instrs - k)) := ⟨_, rfl⟩
  generalize hl : k :: serSampler P.1 ++ serSampler P.2 ++ rest = l
  have h0 : ∀ Ls : List (List ℕ), (envOf (l :: Ls) 0).getD 0 0 = k := fun _ => by
    rw [← hl]
    rfl
  have s1 : EdGen.stage1.sem (envOf [l]) [c] = coinBits k P.1 :=
    EdGen.sem_stage1 _ _ k P.1 P.2 rest hl.symm
  have s2 : EdGen.stage2.sem (envOf [l, coinBits k P.1]) [c] = coinBits k P.2 :=
    EdGen.sem_stage2 _ _ k P.1 P.2 rest hl.symm
  have s3 : EdGen.stage3.sem (envOf [l, coinBits k P.1, coinBits k P.2]) [c] =
      serSampler V ++ serSampler W := by
    rw [hV, hW, hM]
    exact EdGen.sem_stage3 _ _ k P.1 P.2 rest hl.symm rfl rfl
  have s4 : EdGen.stage4.sem (envOf [l, coinBits k P.1, coinBits k P.2,
      serSampler V ++ serSampler W]) [c] = serSampler Z := by
    rw [hZr]
    exact EdGen.sem_stage4 _ _ k V W (h0 _) rfl
  have s5 : EdGen.stage5.sem (envOf [l, coinBits k P.1, coinBits k P.2,
      serSampler V ++ serSampler W, serSampler Z]) [c] = coinBits k W :=
    EdGen.sem_stage5 _ _ k V W (h0 _) rfl
  have s6 : EdGen.stage6.sem (envOf [l, coinBits k P.1, coinBits k P.2,
      serSampler V ++ serSampler W, serSampler Z, coinBits k W]) [c] = xs := by
    rw [hxs, hZr]
    exact EdGen.sem_stage6 _ _ k V W (h0 _) rfl rfl rfl
  have hv : V.out.length ≤ Z.out.length := by
    rw [hZr, prodS_out_length]
    omega
  have s7 : EdGen.stage7.sem (envOf [l, coinBits k P.1, coinBits k P.2,
      serSampler V ++ serSampler W, serSampler Z, coinBits k W, xs]) [c] =
      serSampler (EdGen.edBody Z V.out.length xs (coinBits k W).length).1 ++
        serSampler (EdGen.edBody Z V.out.length xs (coinBits k W).length).2 :=
    EdGen.sem_stage7 _ _ V Z xs (serSampler W) [] _ rfl (List.append_nil _).symm rfl rfl hv
  simp only [composeLists, edStages, List.foldl_cons, List.foldl_nil, List.cons_append,
    List.nil_append]
  rw [s1, s2, s3, s4, s5, s6, s7,
    show ∀ a b d e f g h i : List ℕ, [a, b, d, e, f, g, h, i].getLastD [] = i from
      fun _ _ _ _ _ _ _ _ => rfl,
    hxs, hZr, hV, hW, hM]
  simp only [edOf, EdGen.edSD_eq, hashLen]

end B0016.Poly
