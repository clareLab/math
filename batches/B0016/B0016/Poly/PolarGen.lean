module

public import B0016.Poly.Pipe
public import B0016.Poly.SamGen
public import B0016.SD.PolarSize
public import B0016.Poly.Ask.AskGen

@[expose] public section

namespace B0016.Poly

open B0016.Statements B0016

def tabMap {α β : Type} (f : α → β) (t : List (List (List α))) : List (List (List β)) :=
  t.map (List.map (List.map f))

namespace PolarTab

section Shift

theorem shiftIdx_zero (k i : ℕ) : shiftIdx k 0 i = i := by
  unfold shiftIdx
  split_ifs <;> omega

theorem shiftIdx_shiftIdx (k a b i : ℕ) :
    shiftIdx k b (shiftIdx k a i) = shiftIdx k (a + b) i := by
  unfold shiftIdx
  split_ifs <;> omega

theorem shiftInstr_zero (k : ℕ) (g : Instr) : shiftInstr k 0 g = g := by
  cases g <;> simp [shiftInstr, shiftIdx_zero]

theorem shiftInstr_shiftInstr (k a b : ℕ) (g : Instr) :
    shiftInstr k b (shiftInstr k a g) = shiftInstr k (a + b) g := by
  cases g <;> simp [shiftInstr, shiftIdx_shiftIdx, Function.comp_def]

theorem map_shiftInstr_zero (k : ℕ) (gs : List Instr) : gs.map (shiftInstr k 0) = gs := by
  have e : shiftInstr k 0 = id := funext (shiftInstr_zero k)
  rw [e, List.map_id]

theorem map_shift_shift (k a b : ℕ) (gs : List Instr) :
    (gs.map (shiftInstr k a)).map (shiftInstr k b) = gs.map (shiftInstr k (a + b)) := by
  rw [List.map_map]
  congr 1
  funext g
  exact shiftInstr_shiftInstr k a b g

theorem getD_map_lt (l : List ℕ) (f : ℕ → ℕ) (r : ℕ) (h : r < l.length) :
    (l.map f).getD r 0 = f (l.getD r 0) := by
  simp [List.getD_eq_getElem?_getD, h]

theorem flatMap_range_congr {α : Type} {F G : ℕ → List α} :
    ∀ (n : ℕ), (∀ r < n, F r = G r) →
      (List.range n).flatMap F = (List.range n).flatMap G
  | 0, _ => rfl
  | n + 1, h => by
      rw [List.range_succ, List.flatMap_append, List.flatMap_append,
        flatMap_range_congr n (fun r hr => h r (by omega))]
      simp only [List.flatMap_cons, List.flatMap_nil, h n (by omega)]

end Shift

section MixDefs

def padW (gs : List Instr) (m : ℕ) : ℕ := instrsWidth (gs.drop m) + if m ≤ gs.length then 1 else 0

def padOutF (C : Sampler) (r : ℕ) : ℕ :=
  if r < C.out.length then C.out.getD r 0 else instrsWidth C.instrs

def mixL (P : Sampler × Sampler) : ℕ := max P.1.out.length P.2.out.length

def mixZ (k : ℕ) (P Q : Sampler × Sampler) : Sampler :=
  prodS k (prodS k (padS (mixL P) P.1) (padS (mixL P) P.2))
    (prodS k (padS (mixL Q) Q.1) (padS (mixL Q) Q.2))

def mixWab (k : ℕ) (P : Sampler × Sampler) : ℕ := instrsWidth P.1.instrs + 1 + padW P.2.instrs k

def mixM4 (k : ℕ) (Q : Sampler × Sampler) : ℕ := k + (k - (Q.1.instrs.length + 1))

def mixW (k : ℕ) (P Q : Sampler × Sampler) : ℕ :=
  mixWab k P + padW Q.1.instrs k + padW Q.2.instrs (mixM4 k Q)

def mixN (k : ℕ) (P Q : Sampler × Sampler) : ℕ :=
  P.1.instrs.length + 1 + (P.2.instrs.length + 1 - k) +
    (Q.1.instrs.length + 1 + (Q.2.instrs.length + 1 - k) - k)

def mixPad (C : Sampler) (m k δ : ℕ) : List ℕ :=
  (((C.instrs ++ [Instr.const false]).drop m).map (shiftInstr k δ)).flatMap serInstr

def muxSer (w c i j : ℕ) : List ℕ := [2, c, c, 2, c, j, 2, w, i, 2, w + 1, w + 2]

def mixD2 (k : ℕ) (P : Sampler × Sampler) : ℕ := instrsWidth P.1.instrs + 1 - k

def mixD3 (k : ℕ) (P : Sampler × Sampler) : ℕ := mixWab k P - k

def mixD4 (k : ℕ) (P Q : Sampler × Sampler) : ℕ :=
  (instrsWidth Q.1.instrs + 1 - k) + (mixWab k P - k)

def mixCb (k : ℕ) (flip : Bool) (P Q : Sampler × Sampler) : ℕ :=
  if flip then mixW k P Q + 1 else mixW k P Q

def mixSer (k : ℕ) (flip : Bool) (P Q : Sampler × Sampler) : List ℕ :=
  [mixN k P Q + 2 + 4 * mixL P + 4 * mixL Q] ++ mixPad P.1 0 k 0 ++
    mixPad P.2 k k (mixD2 k P) ++ mixPad Q.1 k k (mixD3 k P) ++
    mixPad Q.2 (mixM4 k Q) k (mixD4 k P Q) ++ [0, 2, mixW k P Q, mixW k P Q] ++
    (List.range (mixL P)).flatMap (fun r => muxSer (mixW k P Q + 2 + 4 * r) (mixW k P Q)
      (padOutF P.1 r) (shiftIdx k (mixD2 k P) (padOutF P.2 r))) ++
    (List.range (mixL Q)).flatMap (fun r => muxSer (mixW k P Q + 2 + 4 * mixL P + 4 * r)
      (mixCb k flip P Q) (shiftIdx k (mixD3 k P) (padOutF Q.1 r))
      (shiftIdx k (mixD4 k P Q) (padOutF Q.2 r))) ++
    [mixL P + mixL Q] ++
    (List.range (mixL P)).map (fun r => mixW k P Q + 2 + 4 * r + 3) ++
    (List.range (mixL Q)).map (fun r => mixW k P Q + 2 + 4 * mixL P + 4 * r + 3)

end MixDefs

section MixPure

theorem drop_pad (gs : List Instr) (m : ℕ) :
    (gs ++ [Instr.const false]).drop m =
      gs.drop m ++ (if m ≤ gs.length then [Instr.const false] else []) := by
  rw [List.drop_append]
  split_ifs with h
  · rw [Nat.sub_eq_zero_of_le h, List.drop_zero]
  · congr 1
    exact List.drop_eq_nil_of_le (by simp only [List.length_singleton]; omega)

theorem width_pad_drop (gs : List Instr) (m : ℕ) :
    instrsWidth ((gs ++ [Instr.const false]).drop m) = padW gs m := by
  rw [drop_pad, instrsWidth_append, padW]
  split_ifs <;> rfl

theorem width_pad (gs : List Instr) : instrsWidth (gs ++ [Instr.const false]) = instrsWidth gs +
    1 := by
  rw [instrsWidth_append]
  rfl

theorem padS_out_getD (L : ℕ) (C : Sampler) (r : ℕ) (hr : r < L) :
    (padS L C).out.getD r 0 = padOutF C r := by
  unfold padS padOutF
  split_ifs with h
  · exact List.getD_append _ _ _ _ h
  · rw [List.getD_append_right _ _ _ _ (by omega), List.getD_eq_getElem?_getD,
      List.getElem?_replicate, ite_eq_left (by omega)]
    rfl

theorem padS_out_len (L : ℕ) (C : Sampler) (h : C.out.length ≤ L) :
    (padS L C).out.length = L := by
  simp only [padS, List.length_append, List.length_replicate]
  omega

theorem mixL_fst (P : Sampler × Sampler) : P.1.out.length ≤ mixL P := le_max_left _ _

theorem mixL_snd (P : Sampler × Sampler) : P.2.out.length ≤ mixL P := le_max_right _ _

theorem mixS_eq_mixZ (k : ℕ) (flip : Bool) (P Q : Sampler × Sampler) :
    mixS k flip P Q = muxS (mixZ k P Q) (mixL P) (mixL Q) flip :=
  mixS_eq_muxS k flip P Q

theorem width_padS (L : ℕ) (C : Sampler) :
    instrsWidth (padS L C).instrs = instrsWidth C.instrs + 1 := width_pad C.instrs

theorem width_AB (k : ℕ) (P : Sampler × Sampler) :
    instrsWidth (prodS k (padS (mixL P) P.1) (padS (mixL P) P.2)).instrs = mixWab k P := by
  rw [instrsWidth_prodS, width_padS]
  exact congrArg _ (width_pad_drop P.2.instrs k)

theorem mixZ_length (k : ℕ) (P Q : Sampler × Sampler) :
    (mixZ k P Q).instrs.length = mixN k P Q := by
  simp only [mixZ, prodS, tailInstrs, padS, List.length_append, List.length_map, List.length_drop,
    List.length_singleton, mixN]

theorem prodS_instrs_drop' (k j : ℕ) (C D : Sampler) :
    (prodS k C D).instrs.drop j = C.instrs.drop j ++
      (D.instrs.drop (k + (j - C.instrs.length))).map
        (shiftInstr k (instrsWidth C.instrs - k)) := by
  simp only [prodS, tailInstrs]
  rw [List.drop_append, ← List.map_drop, List.drop_drop]

theorem width_prod_drop (k j : ℕ) (C D : Sampler) :
    instrsWidth ((prodS k C D).instrs.drop j) =
      instrsWidth (C.instrs.drop j) + instrsWidth (D.instrs.drop (k + (j - C.instrs.length))) := by
  rw [prodS_instrs_drop', instrsWidth_append, instrsWidth_map_shift]

theorem ser_prod_drop (k j δ : ℕ) (C D : Sampler) :
    (((prodS k C D).instrs.drop j).map (shiftInstr k δ)).flatMap serInstr =
      ((C.instrs.drop j).map (shiftInstr k δ)).flatMap serInstr ++
        ((D.instrs.drop (k + (j - C.instrs.length))).map
          (shiftInstr k (instrsWidth C.instrs - k + δ))).flatMap serInstr := by
  rw [prodS_instrs_drop', List.map_append, map_shift_shift, List.flatMap_append]

theorem mixZ_width (k : ℕ) (P Q : Sampler × Sampler) :
    instrsWidth (mixZ k P Q).instrs = mixW k P Q := by
  rw [mixZ, instrsWidth_prodS, width_AB, width_prod_drop]
  simp only [padS]
  rw [width_pad_drop, width_pad_drop]
  simp only [List.length_append, List.length_singleton, mixW, mixM4, Nat.add_assoc]

theorem mixZ_instrs (k : ℕ) (P Q : Sampler × Sampler) :
    (mixZ k P Q).instrs.flatMap serInstr =
      mixPad P.1 0 k 0 ++ mixPad P.2 k k (mixD2 k P) ++ mixPad Q.1 k k (mixD3 k P) ++
        mixPad Q.2 (mixM4 k Q) k (mixD4 k P Q) := by
  have e0 : (mixZ k P Q).instrs.flatMap serInstr =
      (((mixZ k P Q).instrs.drop 0).map (shiftInstr k 0)).flatMap serInstr := by
    rw [List.drop_zero, map_shiftInstr_zero]
  rw [e0, mixZ, ser_prod_drop, ser_prod_drop, ser_prod_drop, width_AB, width_padS, width_padS]
  simp only [padS, List.length_append, List.length_singleton, Nat.zero_sub, Nat.add_zero,
    List.append_assoc]
  rfl

theorem mixZ_out (k : ℕ) (P Q : Sampler × Sampler) :
    (mixZ k P Q).out =
      ((padS (mixL P) P.1).out ++ (padS (mixL P) P.2).out.map (shiftIdx k (mixD2 k P))) ++
        ((padS (mixL Q) Q.1).out ++
          (padS (mixL Q) Q.2).out.map (shiftIdx k (instrsWidth Q.1.instrs + 1 - k))).map
          (shiftIdx k (mixD3 k P)) := by
  have h := width_AB k P
  simp only [mixZ, prodS] at h ⊢
  rw [h, width_padS, width_padS]
  rfl

theorem mixZ_out1 (k : ℕ) (P Q : Sampler × Sampler) (r : ℕ) (hr : r < mixL P) :
    (mixZ k P Q).out.getD r 0 = padOutF P.1 r := by
  have h1 := padS_out_len (mixL P) P.1 (mixL_fst P)
  rw [mixZ_out, List.append_assoc, List.getD_append _ _ _ _ (by omega),
    padS_out_getD _ _ _ hr]

theorem mixZ_out2 (k : ℕ) (P Q : Sampler × Sampler) (r : ℕ) (hr : r < mixL P) :
    (mixZ k P Q).out.getD (mixL P + r) 0 = shiftIdx k (mixD2 k P) (padOutF P.2 r) := by
  have h1 := padS_out_len (mixL P) P.1 (mixL_fst P)
  have h2 := padS_out_len (mixL P) P.2 (mixL_snd P)
  have l1 : ((padS (mixL P) P.1).out ++
      (padS (mixL P) P.2).out.map (shiftIdx k (mixD2 k P))).length = 2 * mixL P := by
    simp only [List.length_append, List.length_map, h1, h2]
    omega
  rw [mixZ_out, List.getD_append _ _ _ _ (by omega),
    List.getD_append_right _ _ _ _ (by omega), getD_map_lt _ _ _ (by omega)]
  simp only [h1, Nat.add_sub_cancel_left]
  rw [padS_out_getD _ _ _ hr]

theorem mixZ_out3 (k : ℕ) (P Q : Sampler × Sampler) (r : ℕ) (hr : r < mixL Q) :
    (mixZ k P Q).out.getD (2 * mixL P + r) 0 = shiftIdx k (mixD3 k P) (padOutF Q.1 r) := by
  have h1 := padS_out_len (mixL P) P.1 (mixL_fst P)
  have h2 := padS_out_len (mixL P) P.2 (mixL_snd P)
  have h3 := padS_out_len (mixL Q) Q.1 (mixL_fst Q)
  have h4 := padS_out_len (mixL Q) Q.2 (mixL_snd Q)
  have l1 : ((padS (mixL P) P.1).out ++
      (padS (mixL P) P.2).out.map (shiftIdx k (mixD2 k P))).length = 2 * mixL P := by
    simp only [List.length_append, List.length_map, h1, h2]
    omega
  have l2 : ((padS (mixL Q) Q.1).out ++ (padS (mixL Q) Q.2).out.map
      (shiftIdx k (instrsWidth Q.1.instrs + 1 - k))).length = 2 * mixL Q := by
    simp only [List.length_append, List.length_map, h3, h4]
    omega
  rw [mixZ_out, List.getD_append_right _ _ _ _ (by omega), getD_map_lt _ _ _ (by omega), l1]
  rw [show 2 * mixL P + r - 2 * mixL P = r by omega, List.getD_append _ _ _ _ (by omega),
    padS_out_getD _ _ _ hr]

theorem mixZ_out4 (k : ℕ) (P Q : Sampler × Sampler) (r : ℕ) (hr : r < mixL Q) :
    (mixZ k P Q).out.getD (2 * mixL P + mixL Q + r) 0 =
      shiftIdx k (mixD4 k P Q) (padOutF Q.2 r) := by
  have h1 := padS_out_len (mixL P) P.1 (mixL_fst P)
  have h2 := padS_out_len (mixL P) P.2 (mixL_snd P)
  have h3 := padS_out_len (mixL Q) Q.1 (mixL_fst Q)
  have h4 := padS_out_len (mixL Q) Q.2 (mixL_snd Q)
  have l1 : ((padS (mixL P) P.1).out ++
      (padS (mixL P) P.2).out.map (shiftIdx k (mixD2 k P))).length = 2 * mixL P := by
    simp only [List.length_append, List.length_map, h1, h2]
    omega
  have l2 : ((padS (mixL Q) Q.1).out ++ (padS (mixL Q) Q.2).out.map
      (shiftIdx k (instrsWidth Q.1.instrs + 1 - k))).length = 2 * mixL Q := by
    simp only [List.length_append, List.length_map, h3, h4]
    omega
  rw [mixZ_out, List.getD_append_right _ _ _ _ (by omega), getD_map_lt _ _ _ (by omega), l1]
  rw [show 2 * mixL P + mixL Q + r - 2 * mixL P = mixL Q + r by omega,
    List.getD_append_right _ _ _ _ (by omega), getD_map_lt _ _ _ (by omega), h3,
    Nat.add_sub_cancel_left, padS_out_getD _ _ _ hr, shiftIdx_shiftIdx]
  rfl

theorem muxFold_append (c : ℕ) : ∀ (xs ys : List (ℕ × ℕ)) (w : ℕ),
    muxFold w c (xs ++ ys) =
      ((muxFold w c xs).1 ++ (muxFold (w + 4 * xs.length) c ys).1,
        (muxFold w c xs).2 ++ (muxFold (w + 4 * xs.length) c ys).2)
  | [], ys, w => by simp [muxFold]
  | x :: xs, ys, w => by
      rw [List.cons_append, muxFold_cons, muxFold_cons, muxFold_append c xs ys (w + 4)]
      have e : w + 4 * (x :: xs).length = w + 4 + 4 * xs.length := by
        simp only [List.length_cons]
        ring
      rw [e]
      simp only [List.append_assoc, List.cons_append]

theorem muxFold_range (c : ℕ) (h : ℕ → ℕ × ℕ) : ∀ (L w : ℕ),
    muxFold w c ((List.range L).map h) =
      ((List.range L).flatMap fun r => muxG (w + 4 * r) c (h r).1 (h r).2,
        (List.range L).map fun r => w + 4 * r + 3)
  | 0, w => by simp [muxFold]
  | L + 1, w => by
      rw [List.range_succ, List.map_append, muxFold_append, muxFold_range c h L w]
      simp [muxFold, List.flatMap_append]

theorem muxG_ser (w c i j : ℕ) : (muxG w c i j).flatMap serInstr = muxSer w c i j := rfl

theorem ser_mixS (k : ℕ) (flip : Bool) (P Q : Sampler × Sampler) :
    serSampler (mixS k flip P Q) = mixSer k flip P Q := by
  rw [mixS_eq_mixZ]
  have hn := mixZ_length k P Q
  have hw := mixZ_width k P Q
  have hg := mixZ_instrs k P Q
  have o1 := mixZ_out1 k P Q
  have o2 := mixZ_out2 k P Q
  have o3 := mixZ_out3 k P Q
  have o4 := mixZ_out4 k P Q
  generalize mixZ k P Q = Z at hn hw hg o1 o2 o3 o4
  simp only [muxS, muxTail, serSampler, List.length_append, List.length_cons, List.length_nil,
    muxFold_fst_length, muxFold_snd_length, List.length_map, List.length_range, hn, hw]
  rw [muxFold_range, muxFold_range]
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, hg, List.flatMap_assoc,
    muxG_ser]
  have m1 : (List.range (mixL P)).flatMap (fun x => muxSer (mixW k P Q + 2 + 4 * x) (mixW k P Q)
      (Z.out.getD x 0) (Z.out.getD (mixL P + x) 0)) =
      (List.range (mixL P)).flatMap (fun r => muxSer (mixW k P Q + 2 + 4 * r) (mixW k P Q)
        (padOutF P.1 r) (shiftIdx k (mixD2 k P) (padOutF P.2 r))) :=
    flatMap_range_congr _ (fun r hr => by rw [o1 r hr, o2 r hr])
  have m2 : (List.range (mixL Q)).flatMap (fun x => muxSer (mixW k P Q + 2 + 4 * mixL P + 4 * x)
      (if flip = true then mixW k P Q + 1 else mixW k P Q)
      (Z.out.getD (2 * mixL P + x) 0) (Z.out.getD (2 * mixL P + mixL Q + x) 0)) =
      (List.range (mixL Q)).flatMap (fun r => muxSer (mixW k P Q + 2 + 4 * mixL P + 4 * r)
        (mixCb k flip P Q) (shiftIdx k (mixD3 k P) (padOutF Q.1 r))
        (shiftIdx k (mixD4 k P Q) (padOutF Q.2 r))) :=
    flatMap_range_congr _ (fun r hr => by rw [o3 r hr, o4 r hr]; rfl)
  rw [m1, m2]
  simp only [mixSer, serInstr, List.cons_append, List.append_assoc, List.nil_append,
    List.append_nil]
  congr 1
  omega

end MixPure

section MixEx

theorem sem_maxE (a b : Ex) (L : ℕ → List ℕ) (β : List ℕ) :
    (maxE a b).sem L β = max (a.sem L β) (b.sem L β) := by
  simp only [maxE, Ex.sem, sem_leE]
  by_cases h : a.sem L β ≤ b.sem L β
  · simp [h]
  · simp [h, max_eq_left (show b.sem L β ≤ a.sem L β by omega)]

def olE (q : ℕ) (o : Ex) : Ex := .get q (samOutE q o)

def osE (q : ℕ) (o : Ex) : Ex := addE (samOutE q o) (.num 1)

def dptrE (q : ℕ) (o m : Ex) : Ex := gptrQ q (addE o (.num 1)) (minE m (.get q o))

def pwE (q : ℕ) (o m : Ex) : Ex :=
  addE (widthQ q (dptrE q o m) (subE (.get q o) m)) (leE m (.get q o))

def padInstrsG (q : ℕ) (k o m δ : Ex) : Gen :=
  .app (shInstrsG q k δ (dptrE q o m) (subE (.get q o) m))
    (.ifz (leE m (.get q o)) .nil (.app (.push (.num 1)) (.push (.num 0))))

def padOutE (q : ℕ) (ol gw os r : Ex) : Ex := .ifz (ltE r ol) gw (.get q (addE os r))

theorem gd_olE (q : ℕ) {o : Ex} (ho : o.Gd) : (olE q o).Gd := gd_get q (gd_samOutE q ho)

theorem gd_osE (q : ℕ) {o : Ex} (ho : o.Gd) : (osE q o).Gd := gd_addE (gd_samOutE q ho) (gd_num 1)

theorem gd_dptrE (q : ℕ) {o m : Ex} (ho : o.Gd) (hm : m.Gd) : (dptrE q o m).Gd :=
  gd_gptrQ q (gd_addE ho (gd_num 1)) (gd_minE hm (gd_get q ho))

theorem gd_pwE (q : ℕ) {o m : Ex} (ho : o.Gd) (hm : m.Gd) : (pwE q o m).Gd :=
  gd_addE (gd_widthQ q (gd_dptrE q ho hm) (gd_subE (gd_get q ho) hm)) (gd_leE hm (gd_get q ho))

theorem gd_padInstrsG (q : ℕ) {k o m δ : Ex} (hk : k.Gd) (ho : o.Gd) (hm : m.Gd) (hδ : δ.Gd) :
    (padInstrsG q k o m δ).Gd :=
  ggd_app (gd_shInstrsG q hk hδ (gd_dptrE q ho hm) (gd_subE (gd_get q ho) hm))
    (ggd_ifz (gd_leE hm (gd_get q ho)) ggd_nil
      (ggd_app (ggd_push (gd_num 1)) (ggd_push (gd_num 0))))

theorem gd_padOutE (q : ℕ) {ol gw os r : Ex} (hol : ol.Gd) (hgw : gw.Gd) (hos : os.Gd) (hr : r.Gd) :
    (padOutE q ol gw os r).Gd :=
  gd_ifz (gd_ltE hr hol) hgw (gd_get q (gd_addE hos hr))

section At

variable {q : ℕ} {L : ℕ → List ℕ} {β : List ℕ} {X : Sampler} {o : Ex}

theorem at_count (h : SamAt (L q) (o.sem L β) X) : (Ex.get q o).sem L β = X.instrs.length := by
  obtain ⟨pre, rest, hl, hp⟩ := samAt_split h
  simp only [Ex.sem, ← hp]
  exact sam_count hl

theorem at_olE (h : SamAt (L q) (o.sem L β) X) : (olE q o).sem L β = X.out.length := by
  obtain ⟨pre, rest, hl, hp⟩ := samAt_split h
  simp only [olE, Ex.sem, sem_samOutE q o L β pre rest X hl hp.symm]
  exact sam_outLen hl

theorem at_width (h : SamAt (L q) (o.sem L β) X) :
    (samWidthE q o).sem L β = instrsWidth X.instrs := by
  obtain ⟨pre, rest, hl, hp⟩ := samAt_split h
  exact sem_samWidthE q o L β pre rest X hl hp.symm

theorem at_lay (h : SamAt (L q) (o.sem L β) X) (a : ℕ) :
    ∃ P R, L q = P ++ ((X.instrs.drop a).flatMap serInstr ++ R) ∧
      P.length = o.sem L β + 1 + ((X.instrs.take a).flatMap serInstr).length := by
  obtain ⟨pre, rest, hl, hp⟩ := samAt_split h
  refine ⟨pre ++ [X.instrs.length] ++ (X.instrs.take a).flatMap serInstr,
    (X.out.length :: X.out) ++ rest, (sam_instrs hl).trans (flatMap_take_drop _ _ X.instrs a), ?_⟩
  simp only [List.length_append, List.length_singleton, hp]

theorem at_dptr (h : SamAt (L q) (o.sem L β) X) (m : Ex) :
    (dptrE q o m).sem L β = o.sem L β + 1 +
      ((X.instrs.take (min (m.sem L β) X.instrs.length)).flatMap serInstr).length := by
  obtain ⟨pre, rest, hl, hp⟩ := samAt_split h
  rw [dptrE, sem_gptrQ]
  simp only [sem_addE, sem_minE, Ex.sem]
  rw [← hp, sam_count hl]
  exact sam_ptr hl _ (min_le_right _ _)

theorem at_pwE (h : SamAt (L q) (o.sem L β) X) (m : Ex) :
    (pwE q o m).sem L β = padW X.instrs (m.sem L β) := by
  obtain ⟨P, R, hl, hP⟩ := at_lay h (min (m.sem L β) X.instrs.length)
  have hc := at_count h
  rw [pwE, sem_addE, sem_widthQ q _ _ L β P _ R hl (by rw [at_dptr h, hP])
      (X.instrs.drop (min (m.sem L β) X.instrs.length)).length
      (by simp only [sem_subE, hc, List.length_drop]; omega) le_rfl,
    List.take_of_length_le le_rfl, instrs_drop_min, sem_leE, hc, padW]

theorem at_padInstrsG (h : SamAt (L q) (o.sem L β) X) (k m δ : Ex) :
    (padInstrsG q k o m δ).sem L β = mixPad X (m.sem L β) (k.sem L β) (δ.sem L β) := by
  obtain ⟨P, R, hl, hP⟩ := at_lay h (min (m.sem L β) X.instrs.length)
  have hc := at_count h
  simp only [padInstrsG, Gen.sem]
  rw [sem_shInstrsG q k δ _ _ L β P _ R hl (by rw [at_dptr h, hP])
      (by simp only [sem_subE, hc, List.length_drop]; omega), instrs_drop_min, mixPad, drop_pad,
    List.map_append, List.flatMap_append, sem_leE, hc]
  by_cases hm : m.sem L β ≤ X.instrs.length
  · simp [hm, Ex.sem, shiftInstr, serInstr, bitNat]
  · simp [hm]

theorem at_osE (h : SamAt (L q) (o.sem L β) X) :
    (osE q o).sem L β = o.sem L β + 1 + (X.instrs.flatMap serInstr).length + 1 := by
  obtain ⟨pre, rest, hl, hp⟩ := samAt_split h
  rw [osE, sem_addE, sem_samOutE q o L β pre rest X hl hp.symm, hp]
  rfl

theorem at_padOutE {v : ℕ} (h : SamAt (L q) v X) (ol gw os r : Ex)
    (hol : ol.sem L β = X.out.length) (hgw : gw.sem L β = instrsWidth X.instrs)
    (hos : os.sem L β = v + 1 + (X.instrs.flatMap serInstr).length + 1) :
    (padOutE q ol gw os r).sem L β = padOutF X (r.sem L β) := by
  obtain ⟨pre, rest, hl, hp⟩ := samAt_split h
  subst hp
  simp only [padOutE, Ex.sem, sem_ltE, sem_addE, hos, hgw, hol, padOutF]
  by_cases hr : r.sem L β < X.out.length
  · simp only [hr, ↓reduceIte, one_ne_zero]
    have e := getD_mid (L q) (pre ++ X.instrs.length :: X.instrs.flatMap serInstr ++
      [X.out.length]) (X.out ++ rest) (sam_outs hl) (r.sem L β)
    simp only [List.length_append, List.length_cons, List.length_nil] at e
    rw [show pre.length + 1 + (X.instrs.flatMap serInstr).length + 1 + r.sem L β =
      pre.length + ((X.instrs.flatMap serInstr).length + 1) + (0 + 1) + r.sem L β by omega, e,
      List.getD_append _ _ _ _ hr]
  · simp only [hr, ↓reduceIte]

theorem at_end (h : SamAt (L q) (o.sem L β) X) :
    (samEndE q o).sem L β = o.sem L β + (serSampler X).length := by
  obtain ⟨pre, rest, hl, hp⟩ := samAt_split h
  rw [sem_samEndE_of q o L β pre rest X hl hp.symm, hp]

end At

end MixEx

section MixGen

def padOutAt (q : ℕ) (o : Ex) : Ex :=
  padOutE q (lift 1 (olE q o)) (lift 1 (samWidthE q o)) (lift 1 (osE q o)) (.bv 0)

def mL1 (q : ℕ) : Ex := maxE (olE q (.bv 3)) (olE q (.bv 2))

def mL2 (q : ℕ) : Ex := maxE (olE q (.bv 1)) (olE q (.bv 0))

def mWab (q : ℕ) : Ex := addE (addE (samWidthE q (.bv 3)) (.num 1)) (pwE q (.bv 2) (.bv 4))

def mM4 (q : ℕ) : Ex := addE (.bv 4) (subE (.bv 4) (addE (.get q (.bv 1)) (.num 1)))

def mW (q : ℕ) : Ex := addE (addE (mWab q) (pwE q (.bv 1) (.bv 4))) (pwE q (.bv 0) (mM4 q))

def mN (q : ℕ) : Ex :=
  addE (addE (addE (.get q (.bv 3)) (.num 1)) (subE (addE (.get q (.bv 2)) (.num 1)) (.bv 4)))
    (subE (addE (addE (.get q (.bv 1)) (.num 1)) (subE (addE (.get q (.bv 0)) (.num 1)) (.bv 4)))
      (.bv 4))

def mD2 (q : ℕ) : Ex := subE (addE (samWidthE q (.bv 3)) (.num 1)) (.bv 4)

def mD3 (q : ℕ) : Ex := subE (mWab q) (.bv 4)

def mD4 (q : ℕ) : Ex :=
  addE (subE (addE (samWidthE q (.bv 1)) (.num 1)) (.bv 4)) (subE (mWab q) (.bv 4))

def mCb (q : ℕ) (flip : Bool) : Ex := if flip then addE (mW q) (.num 1) else mW q

def muxGen (w c i j : Ex) : Gen :=
  genCat [.push (.num 2), .push c, .push c, .push (.num 2), .push c, .push j, .push (.num 2),
    .push w, .push i, .push (.num 2), .push (addE w (.num 1)), .push (addE w (.num 2))]

def mux1 (q : ℕ) : Gen :=
  muxGen (addE (addE (lift 1 (mW q)) (.num 2)) (mulE (.num 4) (.bv 0))) (lift 1 (mW q))
    (padOutAt q (.bv 3)) (shV (lift 1 (.bv 4)) (lift 1 (mD2 q)) (padOutAt q (.bv 2)))

def mux2 (q : ℕ) (flip : Bool) : Gen :=
  muxGen (addE (addE (addE (lift 1 (mW q)) (.num 2)) (mulE (.num 4) (lift 1 (mL1 q))))
      (mulE (.num 4) (.bv 0)))
    (lift 1 (mCb q flip))
    (shV (lift 1 (.bv 4)) (lift 1 (mD3 q)) (padOutAt q (.bv 1)))
    (shV (lift 1 (.bv 4)) (lift 1 (mD4 q)) (padOutAt q (.bv 0)))

def mixBody (q : ℕ) (flip : Bool) : Gen :=
  genCat [.push (addE (addE (addE (mN q) (.num 2)) (mulE (.num 4) (mL1 q)))
      (mulE (.num 4) (mL2 q))),
    padInstrsG q (.bv 4) (.bv 3) (.num 0) (.num 0),
    padInstrsG q (.bv 4) (.bv 2) (.bv 4) (mD2 q),
    padInstrsG q (.bv 4) (.bv 1) (.bv 4) (mD3 q),
    padInstrsG q (.bv 4) (.bv 0) (mM4 q) (mD4 q),
    .push (.num 0), .push (.num 2), .push (mW q), .push (mW q),
    .loop (mL1 q) (mux1 q), .loop (mL2 q) (mux2 q flip),
    .push (addE (mL1 q) (mL2 q)),
    .loop (mL1 q) (.push (addE (addE (addE (lift 1 (mW q)) (.num 2)) (mulE (.num 4) (.bv 0)))
      (.num 3))),
    .loop (mL2 q) (.push (addE (addE (addE (addE (lift 1 (mW q)) (.num 2))
      (mulE (.num 4) (lift 1 (mL1 q)))) (mulE (.num 4) (.bv 0))) (.num 3)))]

theorem gd_padOutAt (q : ℕ) {o : Ex} (ho : o.Gd) : (padOutAt q o).Gd :=
  gd_padOutE q (gd_lift (gd_olE q ho) 1) (gd_lift (gd_samWidthE q ho) 1)
    (gd_lift (gd_osE q ho) 1) (gd_bv 0)

theorem gd_mL1 (q : ℕ) : (mL1 q).Gd := gd_maxE (gd_olE q (gd_bv 3)) (gd_olE q (gd_bv 2))

theorem gd_mL2 (q : ℕ) : (mL2 q).Gd := gd_maxE (gd_olE q (gd_bv 1)) (gd_olE q (gd_bv 0))

theorem gd_mWab (q : ℕ) : (mWab q).Gd :=
  gd_addE (gd_addE (gd_samWidthE q (gd_bv 3)) (gd_num 1)) (gd_pwE q (gd_bv 2) (gd_bv 4))

theorem gd_mM4 (q : ℕ) : (mM4 q).Gd := by unfold mM4; gdt

theorem gd_mW (q : ℕ) : (mW q).Gd :=
  gd_addE (gd_addE (gd_mWab q) (gd_pwE q (gd_bv 1) (gd_bv 4))) (gd_pwE q (gd_bv 0) (gd_mM4 q))

theorem gd_mN (q : ℕ) : (mN q).Gd := by unfold mN; gdt

theorem gd_mD2 (q : ℕ) : (mD2 q).Gd :=
  gd_subE (gd_addE (gd_samWidthE q (gd_bv 3)) (gd_num 1)) (gd_bv 4)

theorem gd_mD3 (q : ℕ) : (mD3 q).Gd := gd_subE (gd_mWab q) (gd_bv 4)

theorem gd_mD4 (q : ℕ) : (mD4 q).Gd :=
  gd_addE (gd_subE (gd_addE (gd_samWidthE q (gd_bv 1)) (gd_num 1)) (gd_bv 4))
    (gd_subE (gd_mWab q) (gd_bv 4))

theorem gd_mCb (q : ℕ) (flip : Bool) : (mCb q flip).Gd := by
  cases flip
  · exact gd_mW q
  · exact gd_addE (gd_mW q) (gd_num 1)

theorem gd_muxGen {w c i j : Ex} (hw : w.Gd) (hc : c.Gd) (hi : i.Gd) (hj : j.Gd) :
    (muxGen w c i j).Gd := by
  refine gd_genCat _ (fun g hg => ?_)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ggd_push (by gdt)

theorem gd_mux1 (q : ℕ) : (mux1 q).Gd :=
  gd_muxGen (gd_addE (gd_addE (gd_lift (gd_mW q) 1) (gd_num 2)) (gd_mulE (gd_num 4) (gd_bv 0)))
    (gd_lift (gd_mW q) 1) (gd_padOutAt q (gd_bv 3))
    (gd_shV (gd_lift (gd_bv 4) 1) (gd_lift (gd_mD2 q) 1) (gd_padOutAt q (gd_bv 2)))

theorem gd_mux2 (q : ℕ) (flip : Bool) : (mux2 q flip).Gd :=
  gd_muxGen (gd_addE (gd_addE (gd_addE (gd_lift (gd_mW q) 1) (gd_num 2))
      (gd_mulE (gd_num 4) (gd_lift (gd_mL1 q) 1))) (gd_mulE (gd_num 4) (gd_bv 0)))
    (gd_lift (gd_mCb q flip) 1)
    (gd_shV (gd_lift (gd_bv 4) 1) (gd_lift (gd_mD3 q) 1) (gd_padOutAt q (gd_bv 1)))
    (gd_shV (gd_lift (gd_bv 4) 1) (gd_lift (gd_mD4 q) 1) (gd_padOutAt q (gd_bv 0)))

theorem gd_mixBody (q : ℕ) (flip : Bool) : (mixBody q flip).Gd := by
  have a1 := gd_mL1 q
  have a2 := gd_mL2 q
  have a3 := gd_mW q
  have a4 := gd_mN q
  have a5 := gd_mD2 q
  have a6 := gd_mD3 q
  have a7 := gd_mD4 q
  have a8 := gd_mM4 q
  refine gd_genCat _ (fun g hg => ?_)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ggd_push (by gdt)
  · exact gd_padInstrsG q (gd_bv 4) (gd_bv 3) (gd_num 0) (gd_num 0)
  · exact gd_padInstrsG q (gd_bv 4) (gd_bv 2) (gd_bv 4) a5
  · exact gd_padInstrsG q (gd_bv 4) (gd_bv 1) (gd_bv 4) a6
  · exact gd_padInstrsG q (gd_bv 4) (gd_bv 0) a8 a7
  · exact ggd_push (gd_num 0)
  · exact ggd_push (gd_num 2)
  · exact ggd_push a3
  · exact ggd_push a3
  · exact ggd_loop a1 (gd_mux1 q)
  · exact ggd_loop a2 (gd_mux2 q flip)
  · exact ggd_push (gd_addE a1 a2)
  · exact ggd_loop a1 (ggd_push (gd_addE (gd_addE (gd_addE (gd_lift a3 1) (gd_num 2))
      (gd_mulE (gd_num 4) (gd_bv 0))) (gd_num 3)))
  · exact ggd_loop a2 (ggd_push (gd_addE (gd_addE (gd_addE (gd_addE (gd_lift a3 1) (gd_num 2))
      (gd_mulE (gd_num 4) (gd_lift a1 1))) (gd_mulE (gd_num 4) (gd_bv 0))) (gd_num 3)))

section Env

variable {q : ℕ} {L : ℕ → List ℕ} {P Q : Sampler × Sampler}

theorem sem_muxGen (w c i j : Ex) (β : List ℕ) :
    (muxGen w c i j).sem L β = muxSer (w.sem L β) (c.sem L β) (i.sem L β) (j.sem L β) := by
  simp [muxGen, sem_genCat, Gen.sem, Ex.sem, muxSer]

theorem at_padOutAt {X : Sampler} (E : List ℕ) (o : Ex) (h : SamAt (L q) (o.sem L E) X) (r : ℕ) :
    (padOutAt q o).sem L (r :: E) = padOutF X r :=
  at_padOutE h _ _ _ _ (by rw [sem_lift1, at_olE h]) (by rw [sem_lift1, at_width h])
    (by rw [sem_lift1, at_osE h])

theorem env_mL1 (E : List ℕ) (h1 : SamAt (L q) ((Ex.bv 3).sem L E) P.1)
    (h2 : SamAt (L q) ((Ex.bv 2).sem L E) P.2) : (mL1 q).sem L E = mixL P := by
  rw [mL1, sem_maxE, at_olE h1, at_olE h2]
  rfl

theorem env_mL2 (E : List ℕ) (h3 : SamAt (L q) ((Ex.bv 1).sem L E) Q.1)
    (h4 : SamAt (L q) ((Ex.bv 0).sem L E) Q.2) : (mL2 q).sem L E = mixL Q := by
  rw [mL2, sem_maxE, at_olE h3, at_olE h4]
  rfl

theorem env_mWab (E : List ℕ) (h1 : SamAt (L q) ((Ex.bv 3).sem L E) P.1)
    (h2 : SamAt (L q) ((Ex.bv 2).sem L E) P.2) :
    (mWab q).sem L E = mixWab ((Ex.bv 4).sem L E) P := by
  rw [mWab, sem_addE, sem_addE, at_width h1, at_pwE h2]
  rfl

theorem env_mM4 (E : List ℕ) (h3 : SamAt (L q) ((Ex.bv 1).sem L E) Q.1) :
    (mM4 q).sem L E = mixM4 ((Ex.bv 4).sem L E) Q := by
  rw [mM4, sem_addE, sem_subE, sem_addE, at_count h3]
  rfl

theorem env_mW (E : List ℕ) (h1 : SamAt (L q) ((Ex.bv 3).sem L E) P.1)
    (h2 : SamAt (L q) ((Ex.bv 2).sem L E) P.2) (h3 : SamAt (L q) ((Ex.bv 1).sem L E) Q.1)
    (h4 : SamAt (L q) ((Ex.bv 0).sem L E) Q.2) :
    (mW q).sem L E = mixW ((Ex.bv 4).sem L E) P Q := by
  rw [mW, sem_addE, sem_addE, env_mWab E h1 h2, at_pwE h3, at_pwE h4, env_mM4 E h3]
  rfl

theorem env_mN (E : List ℕ) (h1 : SamAt (L q) ((Ex.bv 3).sem L E) P.1)
    (h2 : SamAt (L q) ((Ex.bv 2).sem L E) P.2) (h3 : SamAt (L q) ((Ex.bv 1).sem L E) Q.1)
    (h4 : SamAt (L q) ((Ex.bv 0).sem L E) Q.2) :
    (mN q).sem L E = mixN ((Ex.bv 4).sem L E) P Q := by
  simp only [mN, sem_addE, sem_subE, at_count h1, at_count h2, at_count h3, at_count h4]
  rfl

theorem env_mD2 (E : List ℕ) (h1 : SamAt (L q) ((Ex.bv 3).sem L E) P.1) :
    (mD2 q).sem L E = mixD2 ((Ex.bv 4).sem L E) P := by
  rw [mD2, sem_subE, sem_addE, at_width h1]
  rfl

theorem env_mD3 (E : List ℕ) (h1 : SamAt (L q) ((Ex.bv 3).sem L E) P.1)
    (h2 : SamAt (L q) ((Ex.bv 2).sem L E) P.2) :
    (mD3 q).sem L E = mixD3 ((Ex.bv 4).sem L E) P := by
  rw [mD3, sem_subE, env_mWab E h1 h2]
  rfl

theorem env_mD4 (E : List ℕ) (h1 : SamAt (L q) ((Ex.bv 3).sem L E) P.1)
    (h2 : SamAt (L q) ((Ex.bv 2).sem L E) P.2) (h3 : SamAt (L q) ((Ex.bv 1).sem L E) Q.1) :
    (mD4 q).sem L E = mixD4 ((Ex.bv 4).sem L E) P Q := by
  rw [mD4, sem_addE, sem_subE, sem_subE, sem_addE, at_width h3, env_mWab E h1 h2]
  rfl

theorem env_mCb (E : List ℕ) (h1 : SamAt (L q) ((Ex.bv 3).sem L E) P.1)
    (h2 : SamAt (L q) ((Ex.bv 2).sem L E) P.2) (h3 : SamAt (L q) ((Ex.bv 1).sem L E) Q.1)
    (h4 : SamAt (L q) ((Ex.bv 0).sem L E) Q.2) (flip : Bool) :
    (mCb q flip).sem L E = mixCb ((Ex.bv 4).sem L E) flip P Q := by
  cases flip
  · show (mW q).sem L E = _
    rw [env_mW E h1 h2 h3 h4]
    rfl
  · show (addE (mW q) (.num 1)).sem L E = _
    rw [sem_addE, env_mW E h1 h2 h3 h4]
    rfl

theorem env_mux1 (E : List ℕ) (h1 : SamAt (L q) ((Ex.bv 3).sem L E) P.1)
    (h2 : SamAt (L q) ((Ex.bv 2).sem L E) P.2) (h3 : SamAt (L q) ((Ex.bv 1).sem L E) Q.1)
    (h4 : SamAt (L q) ((Ex.bv 0).sem L E) Q.2) (r : ℕ) :
    (mux1 q).sem L (r :: E) = muxSer (mixW ((Ex.bv 4).sem L E) P Q + 2 + 4 * r)
      (mixW ((Ex.bv 4).sem L E) P Q) (padOutF P.1 r)
      (shiftIdx ((Ex.bv 4).sem L E) (mixD2 ((Ex.bv 4).sem L E) P) (padOutF P.2 r)) := by
  rw [mux1, sem_muxGen]
  simp only [sem_addE, sem_mulE, sem_lift1, sem_shV, env_mW E h1 h2 h3 h4, env_mD2 E h1,
    at_padOutAt E _ h1 r, at_padOutAt E _ h2 r]
  rfl

theorem env_mux2 (E : List ℕ) (h1 : SamAt (L q) ((Ex.bv 3).sem L E) P.1)
    (h2 : SamAt (L q) ((Ex.bv 2).sem L E) P.2) (h3 : SamAt (L q) ((Ex.bv 1).sem L E) Q.1)
    (h4 : SamAt (L q) ((Ex.bv 0).sem L E) Q.2) (flip : Bool) (r : ℕ) :
    (mux2 q flip).sem L (r :: E) =
      muxSer (mixW ((Ex.bv 4).sem L E) P Q + 2 + 4 * mixL P + 4 * r)
        (mixCb ((Ex.bv 4).sem L E) flip P Q)
        (shiftIdx ((Ex.bv 4).sem L E) (mixD3 ((Ex.bv 4).sem L E) P) (padOutF Q.1 r))
        (shiftIdx ((Ex.bv 4).sem L E) (mixD4 ((Ex.bv 4).sem L E) P Q) (padOutF Q.2 r)) := by
  rw [mux2, sem_muxGen]
  simp only [sem_addE, sem_mulE, sem_lift1, sem_shV, env_mW E h1 h2 h3 h4, env_mL1 E h1 h2,
    env_mCb E h1 h2 h3 h4, env_mD3 E h1 h2, env_mD4 E h1 h2 h3, at_padOutAt E _ h3 r,
    at_padOutAt E _ h4 r]
  rfl

theorem env_mixBody (E : List ℕ) (h1 : SamAt (L q) ((Ex.bv 3).sem L E) P.1)
    (h2 : SamAt (L q) ((Ex.bv 2).sem L E) P.2) (h3 : SamAt (L q) ((Ex.bv 1).sem L E) Q.1)
    (h4 : SamAt (L q) ((Ex.bv 0).sem L E) Q.2) (flip : Bool) :
    (mixBody q flip).sem L E = mixSer ((Ex.bv 4).sem L E) flip P Q := by
  rw [mixBody, sem_genCat]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Gen.sem, sem_addE, sem_mulE,
    sem_lift1, env_mN E h1 h2 h3 h4, env_mL1 E h1 h2, env_mL2 E h3 h4, env_mW E h1 h2 h3 h4,
    env_mux1 E h1 h2 h3 h4, env_mux2 E h1 h2 h3 h4, at_padInstrsG h1, at_padInstrsG h2,
    at_padInstrsG h3, at_padInstrsG h4, env_mD2 E h1, env_mD3 E h1 h2, env_mD4 E h1 h2 h3,
    env_mM4 E h3]
  simp only [Ex.sem, List.getD_cons_zero, mixSer, flatMap_single_map, List.append_assoc,
    List.cons_append, List.nil_append]

end Env

end MixGen

end PolarTab

open PolarTab

section MixApi

def mixSInstr (q : ℕ) (k o1 o2 o3 o4 : Ex) (flip : Bool) : Gen :=
  .lett k (.lett (lift 1 o1) (.lett (lift 2 o2) (.lett (lift 3 o3) (.lett (lift 4 o4)
    (mixBody q flip)))))

theorem gd_mixSInstr (q : ℕ) {k o1 o2 o3 o4 : Ex} (hk : k.Gd) (h1 : o1.Gd) (h2 : o2.Gd)
    (h3 : o3.Gd) (h4 : o4.Gd) (flip : Bool) : (mixSInstr q k o1 o2 o3 o4 flip).Gd :=
  ggd_lett hk (ggd_lett (gd_lift h1 1) (ggd_lett (gd_lift h2 2) (ggd_lett (gd_lift h3 3)
    (ggd_lett (gd_lift h4 4) (gd_mixBody q flip)))))

theorem sem_mixSInstr (q : ℕ) (k o1 o2 o3 o4 : Ex) (flip : Bool) (L : ℕ → List ℕ) (β : List ℕ)
    (P Q : Sampler × Sampler) (h1 : SamAt (L q) (o1.sem L β) P.1)
    (h2 : SamAt (L q) (o2.sem L β) P.2) (h3 : SamAt (L q) (o3.sem L β) Q.1)
    (h4 : SamAt (L q) (o4.sem L β) Q.2) :
    (mixSInstr q k o1 o2 o3 o4 flip).sem L β = serSampler (mixS (k.sem L β) flip P Q) := by
  simp only [mixSInstr, Gen.sem, sem_lift, List.drop_succ_cons, List.drop_zero]
  rw [env_mixBody (o4.sem L β :: o3.sem L β :: o2.sem L β :: o1.sem L β :: k.sem L β :: β)
    h1 h2 h3 h4, ser_mixS]
  rfl

theorem samAt_of' {l pre rest : List ℕ} {C : Sampler} {o : ℕ}
    (hl : l = pre ++ (serSampler C ++ rest)) (ho : o = pre.length) : SamAt l o C := by
  subst ho
  exact samAt_of hl

end MixApi

namespace PolarTab

section Seg

def Seg (l : List ℕ) (p : ℕ) (s : List ℕ) : Prop := ∃ P R, l = P ++ (s ++ R) ∧ P.length = p

variable {l : List ℕ} {p : ℕ}

theorem Seg.left {s s' : List ℕ} (h : Seg l p (s ++ s')) : Seg l p s := by
  obtain ⟨P, R, hl, hp⟩ := h
  exact ⟨P, s' ++ R, by rw [hl, List.append_assoc], hp⟩

theorem Seg.right {s s' : List ℕ} (h : Seg l p (s ++ s')) : Seg l (p + s.length) s' := by
  obtain ⟨P, R, hl, hp⟩ := h
  exact ⟨P ++ s, R, by rw [hl]; simp, by simp [hp]⟩

theorem Seg.get {s : List ℕ} (h : Seg l p s) (i : ℕ) (hi : i < s.length) :
    l.getD (p + i) 0 = s.getD i 0 := by
  obtain ⟨P, R, hl, hp⟩ := h
  rw [← hp, getD_mid l P _ hl i, List.getD_append _ _ _ _ hi]

theorem Seg.head {a : ℕ} {s : List ℕ} (h : Seg l p (a :: s)) : l.getD p 0 = a := by
  have := h.get 0 (by simp)
  simpa using this

theorem Seg.tail {a : ℕ} {s : List ℕ} (h : Seg l p (a :: s)) : Seg l (p + 1) s :=
  Seg.right (s := [a]) h

theorem Seg.le {s : List ℕ} (h : Seg l p s) : p + s.length ≤ l.length := by
  obtain ⟨P, R, hl, hp⟩ := h
  rw [hl, ← hp]
  simp only [List.length_append]
  omega

theorem Seg.samAt {C : Sampler} (h : Seg l p (serSampler C)) : SamAt l p C := by
  obtain ⟨P, R, hl, hp⟩ := h
  exact samAt_of' hl hp.symm

theorem seg_walk {α : Type} {st : ℕ → ℕ} {ser : α → List ℕ}
    (hloc : ∀ p x, Seg l p (ser x) → st p = p + (ser x).length) :
    ∀ (xs : List α) (p : ℕ), Seg l p (xs.flatMap ser) → ∀ j ≤ xs.length,
      st^[j] p = p + ((xs.take j).flatMap ser).length
  | [], p, _, j, hj => by
      simp only [List.length_nil, Nat.le_zero] at hj
      subst hj
      simp
  | _ :: _, _, _, 0, _ => by simp
  | x :: xs, p, h, j + 1, hj => by
      rw [List.flatMap_cons] at h
      rw [Function.iterate_succ_apply, hloc p x h.left,
        seg_walk hloc xs _ h.right j (by simp only [List.length_cons] at hj; omega)]
      simp only [List.take_succ_cons, List.flatMap_cons, List.length_append]
      omega

theorem seg_walk_at {α : Type} {st : ℕ → ℕ} {ser : α → List ℕ}
    (hloc : ∀ p x, Seg l p (ser x) → st p = p + (ser x).length) :
    ∀ (xs : List α) (p : ℕ), Seg l p (xs.flatMap ser) → ∀ (j : ℕ) (hj : j < xs.length),
      Seg l (st^[j] p) (ser xs[j])
  | [], _, _, _, hj => absurd hj (by simp)
  | x :: xs, p, h, 0, _ => by
      rw [List.flatMap_cons] at h
      simpa using h.left
  | x :: xs, p, h, j + 1, hj => by
      rw [List.flatMap_cons] at h
      rw [Function.iterate_succ_apply, hloc p x h.left]
      exact seg_walk_at hloc xs _ h.right j (by simp only [List.length_cons] at hj; omega)

end Seg

section Ptr

def endF (l : List ℕ) (o : ℕ) : ℕ :=
  o + ((gstepF l)^[l.getD o 0] (o + 1) - o + (1 + l.getD ((gstepF l)^[l.getD o 0] (o + 1)) 0))

def skip2F (l : List ℕ) (o : ℕ) : ℕ := endF l (endF l o)

def litsF (l : List ℕ) (o : ℕ) : ℕ := (skip2F l)^[l.getD o 0] (o + 1)

def clsF (l : List ℕ) (o : ℕ) : ℕ := (litsF l)^[l.getD o 0] (o + 1)

def recF (l : List ℕ) (o : ℕ) : ℕ := if l.getD o 0 = 0 then o + 2 else skip2F l (skip2F l (o + 1))

def serLits (lits : List (Sampler × Sampler)) : List ℕ := lits.length :: lits.flatMap pairSer

def serCls (cls : List (List (Sampler × Sampler))) : List ℕ := cls.length :: cls.flatMap serLits

theorem sem_end0 (x : Ex) (L : ℕ → List ℕ) (β : List ℕ) :
    (samEndE 0 x).sem L β = endF (L 0) (x.sem L β) := by
  simp only [samEndE, samLenE, samOutE, sem_addE, sem_subE, sem_gptrQ, Ex.sem, endF]

theorem endF_at {l : List ℕ} {p : ℕ} {C : Sampler} (h : Seg l p (serSampler C)) :
    endF l p = p + (serSampler C).length := by
  have e := at_end (q := 0) (L := inL l) (β := []) (o := .num p) (X := C) h.samAt
  rw [sem_end0] at e
  exact e

theorem skip2_at {l : List ℕ} {p : ℕ} {T : Sampler × Sampler} (h : Seg l p (pairSer T)) :
    skip2F l p = p + (pairSer T).length := by
  unfold pairSer at h ⊢
  rw [skip2F, endF_at h.left, endF_at h.right, List.length_append]
  omega

theorem lits_at {l : List ℕ} {p : ℕ} {lits : List (Sampler × Sampler)}
    (h : Seg l p (serLits lits)) : litsF l p = p + (serLits lits).length := by
  rw [litsF, h.head, seg_walk (ser := pairSer) (fun p x hx => skip2_at hx) lits (p + 1) h.tail
    lits.length le_rfl, List.take_length, serLits, List.length_cons]
  omega

theorem cls_at {l : List ℕ} {p : ℕ} {cls : List (List (Sampler × Sampler))}
    (h : Seg l p (serCls cls)) : clsF l p = p + (serCls cls).length := by
  rw [clsF, h.head, seg_walk (ser := serLits) (fun p x hx => lits_at hx) cls (p + 1) h.tail
    cls.length le_rfl, List.take_length, serCls, List.length_cons]
  omega

theorem iter_le_add {F : ℕ → ℕ} {G : ℕ} (h : ∀ a, F a ≤ a + G) : ∀ n a, F^[n] a ≤ a + n * G
  | 0, a => by simp
  | n + 1, a => by
      rw [Function.iterate_succ_apply']
      have h1 := h (F^[n] a)
      have h2 := iter_le_add h n a
      rw [Nat.succ_mul]
      omega

theorem iter_ge {F : ℕ → ℕ} (h : ∀ a, a ≤ F a) : ∀ n a, a ≤ F^[n] a
  | 0, a => le_rfl
  | n + 1, a => by
      rw [Function.iterate_succ_apply']
      exact le_trans (iter_ge h n a) (h _)

theorem iter_mono {F : ℕ → ℕ} (h : ∀ a, a ≤ F a) {m n : ℕ} (hmn : m ≤ n) (a : ℕ) :
    F^[m] a ≤ F^[n] a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [Nat.add_comm, Function.iterate_add_apply]
  exact iter_ge h d _

def gEv (V : ℕ) : ℕ := 2 + V + V * (4 + V * (2 * V + 2))

theorem endF_le_aux (o s a x V K : ℕ) (hs : s ≤ o + 1 + a) (ha : a ≤ K) (hx : x ≤ V) :
    o + (s - o + (1 + x)) ≤ o + (2 + V + K) := by
  omega

theorem endF_le {l : List ℕ} {V : ℕ} (hV : ∀ i, l.getD i 0 ≤ V) (o : ℕ) :
    endF l o ≤ o + gEv V := by
  have h1 := iter_le_add (fun a => (gstep_le l V hV a).trans_eq (Nat.add_assoc _ _ _))
    (l.getD o 0) (o + 1)
  exact endF_le_aux o _ _ _ V _ h1 (Nat.mul_le_mul_right _ (hV o)) (hV _)

theorem endF_ge (l : List ℕ) (o : ℕ) : o + 1 ≤ endF l o := by
  unfold endF
  omega

theorem skip2_le {l : List ℕ} {V : ℕ} (hV : ∀ i, l.getD i 0 ≤ V) (o : ℕ) :
    skip2F l o ≤ o + 2 * gEv V := by
  have h1 := endF_le hV o
  have h2 := endF_le hV (endF l o)
  rw [skip2F]
  omega

theorem litsF_le {l : List ℕ} {V : ℕ} (hV : ∀ i, l.getD i 0 ≤ V) (o : ℕ) :
    litsF l o ≤ o + (1 + V * (2 * gEv V)) := by
  have h1 := iter_le_add (skip2_le hV) (l.getD o 0) (o + 1)
  have h2 := Nat.mul_le_mul_right (2 * gEv V) (hV o)
  rw [litsF]
  omega

theorem clsF_le {l : List ℕ} {V : ℕ} (hV : ∀ i, l.getD i 0 ≤ V) (o : ℕ) :
    clsF l o ≤ o + (1 + V * (1 + V * (2 * gEv V))) := by
  have h1 := iter_le_add (litsF_le hV) (l.getD o 0) (o + 1)
  have h2 := Nat.mul_le_mul_right (1 + V * (2 * gEv V)) (hV o)
  rw [clsF]
  omega

theorem recF_le {l : List ℕ} {V : ℕ} (hV : ∀ i, l.getD i 0 ≤ V) (o : ℕ) :
    recF l o ≤ o + (2 + 4 * gEv V) := by
  have h1 := skip2_le hV (o + 1)
  have h2 := skip2_le hV (skip2F l (o + 1))
  unfold recF
  split_ifs <;> omega

theorem recF_ge (l : List ℕ) (o : ℕ) : o ≤ recF l o := by
  unfold recF
  split_ifs
  · omega
  · have h1 := endF_ge l (o + 1)
    have h2 := endF_ge l (endF l (o + 1))
    have h3 := endF_ge l (skip2F l (o + 1))
    have h4 := endF_ge l (endF l (skip2F l (o + 1)))
    unfold skip2F at *
    omega

end Ptr

section PtrEx

def skip2E (x : Ex) : Ex := samEndE 0 (samEndE 0 x)

def litsE (x : Ex) : Ex := .fold (.get 0 x) (addE x (.num 1)) (skip2E (.bv 1))

def clsE (x : Ex) : Ex := .fold (.get 0 x) (addE x (.num 1)) (litsE (.bv 1))

def recE (x : Ex) : Ex := .ifz (.get 0 x) (addE x (.num 2)) (skip2E (skip2E (addE x (.num 1))))

def recPosE (c : Ex) : Ex := .fold c (.num 3) (recE (.bv 1))

theorem sem_fold_it (f : Ex) (F : ℕ → ℕ) (L : ℕ → List ℕ)
    (hf : ∀ i a β', f.sem L (i :: a :: β') = F a) (n z : Ex) (β : List ℕ) :
    (Ex.fold n z f).sem L β = F^[n.sem L β] (z.sem L β) := by
  simp only [Ex.sem, hf]
  exact dfold_iterate F _ _

theorem sem_skip2E (x : Ex) (L : ℕ → List ℕ) (β : List ℕ) :
    (skip2E x).sem L β = skip2F (L 0) (x.sem L β) := by
  rw [skip2E, sem_end0, sem_end0]
  rfl

theorem sem_litsE (x : Ex) (L : ℕ → List ℕ) (β : List ℕ) :
    (litsE x).sem L β = litsF (L 0) (x.sem L β) := by
  rw [litsE, sem_fold_it _ (skip2F (L 0)) L (fun i a β' => by rw [sem_skip2E]; rfl)]
  rfl

theorem sem_clsE (x : Ex) (L : ℕ → List ℕ) (β : List ℕ) :
    (clsE x).sem L β = clsF (L 0) (x.sem L β) := by
  rw [clsE, sem_fold_it _ (litsF (L 0)) L (fun i a β' => by rw [sem_litsE]; rfl)]
  rfl

theorem sem_recE (x : Ex) (L : ℕ → List ℕ) (β : List ℕ) :
    (recE x).sem L β = recF (L 0) (x.sem L β) := by
  simp only [recE, Ex.sem, sem_addE, sem_skip2E, recF]

theorem sem_recPosE (c : Ex) (L : ℕ → List ℕ) (β : List ℕ) :
    (recPosE c).sem L β = (recF (L 0))^[c.sem L β] 3 := by
  rw [recPosE, sem_fold_it _ (recF (L 0)) L (fun i a β' => by rw [sem_recE]; rfl)]
  rfl

theorem lb_getD {L : ℕ → List ℕ} {V : ℕ} (hL : LB L V) : ∀ i, (L 0).getD i 0 ≤ V :=
  fun i => getD_boundQ hL 0 i

open Polynomial in
noncomputable def gEp : Polynomial ℕ := C 2 + X + X * (C 4 + X * (C 2 * X + C 2))

theorem gEp_eval (V : ℕ) : gEp.eval V = gEv V := by
  simp [gEp, gEv]

theorem gd_skip2E {x : Ex} (hx : x.Gd) : (skip2E x).Gd := gd_samEndE 0 (gd_samEndE 0 hx)

theorem gd_litsE {x : Ex} (hx : x.Gd) : (litsE x).Gd := by
  refine gd_fold_add (gd_get 0 hx) (gd_addE hx (gd_num 1)) (gd_skip2E (gd_bv 1))
    (Polynomial.C 2 * gEp) (fun V L β _ hL i _ a => ?_)
  rw [sem_skip2E]
  have := skip2_le (lb_getD hL) a
  simpa [gEp_eval, Ex.sem] using this

theorem gd_clsE {x : Ex} (hx : x.Gd) : (clsE x).Gd := by
  refine gd_fold_add (gd_get 0 hx) (gd_addE hx (gd_num 1)) (gd_litsE (gd_bv 1))
    (1 + Polynomial.X * (Polynomial.C 2 * gEp)) (fun V L β _ hL i _ a => ?_)
  rw [sem_litsE]
  have := litsF_le (lb_getD hL) a
  simpa [gEp_eval, Ex.sem] using this

theorem gd_recE {x : Ex} (hx : x.Gd) : (recE x).Gd :=
  gd_ifz (gd_get 0 hx) (gd_addE hx (gd_num 2))
    (gd_skip2E (gd_skip2E (gd_addE hx (gd_num 1))))

theorem gd_recPosE {c : Ex} (hc : c.Gd) : (recPosE c).Gd := by
  refine gd_fold_add hc (gd_num 3) (gd_recE (gd_bv 1))
    (Polynomial.C 2 + Polynomial.C 4 * gEp) (fun V L β _ hL i _ a => ?_)
  rw [sem_recE]
  have := recF_le (lb_getD hL) a
  simpa [gEp_eval, Ex.sem] using this

end PtrEx

section Tok

inductive Tk : Type
  | mk (v : ℕ)
  | ent (T A : Sampler × Sampler)

def Tk.ser : Tk → List ℕ
  | .mk v => [0, v]
  | .ent T A => 1 :: (pairSer T ++ pairSer A)

def Tk.inp : Tk → List ℕ
  | .mk v => [v]
  | .ent T _ => pairSer T

def Tk.adv (k : ℕ) : Tk → Tk
  | .mk v => .mk v
  | .ent T A => .ent T (andS k T A)

def Tk.fin (k r : ℕ) : Tk → List ℕ
  | .mk v => [v]
  | .ent _ A => pairSer (copiesS k r A.1, copiesS k r A.2)

def tabToks (P : Sampler × Sampler) (t : List (List (List (Sampler × Sampler)))) : List Tk :=
  .ent P P :: .mk t.length :: t.flatMap fun cls => .mk cls.length :: cls.flatMap fun lits =>
    .mk lits.length :: lits.map fun T => .ent T T

def stOf (occ k n0 : ℕ) (ts : List Tk) : List ℕ := [occ, k, n0] ++ ts.flatMap Tk.ser

theorem tabToks_flat (f : Tk → List ℕ) (P : Sampler × Sampler)
    (t : List (List (List (Sampler × Sampler)))) :
    (tabToks P t).flatMap f = f (.ent P P) ++ (f (.mk t.length) ++ t.flatMap fun cls =>
      f (.mk cls.length) ++ cls.flatMap fun lits =>
        f (.mk lits.length) ++ lits.flatMap fun T => f (.ent T T)) := by
  simp only [tabToks, List.flatMap_cons, List.flatMap_assoc, List.flatMap_map]

theorem adv_iter_mk (k v : ℕ) : ∀ i, (Tk.adv k)^[i] (.mk v) = .mk v
  | 0 => rfl
  | i + 1 => by rw [Function.iterate_succ_apply', adv_iter_mk k v i]; rfl

theorem adv_iter_ent (k : ℕ) (T : Sampler × Sampler) :
    ∀ i, (Tk.adv k)^[i] (.ent T T) = .ent T (andPow k i T)
  | 0 => rfl
  | i + 1 => by rw [Function.iterate_succ_apply', adv_iter_ent k T i]; rfl

theorem serTab_toks (k : ℕ) (P : Sampler × Sampler) (t : List (List (List (Sampler × Sampler)))) :
    serTab (k, P, t) = k :: (tabToks P t).flatMap Tk.inp := by
  rw [tabToks_flat]
  simp [serTab, Tk.inp]

theorem serTab_out (k j : ℕ) (P : Sampler × Sampler) (t : List (List (List (Sampler × Sampler)))) :
    serTab (k, polar k j P, tabMap (polar k j) t) =
      k :: (tabToks P t).flatMap (fun x => Tk.fin k (4 ^ j) ((Tk.adv k)^[j] x)) := by
  rw [tabToks_flat]
  simp [serTab, tabMap, adv_iter_mk, adv_iter_ent, Tk.fin, polar, List.flatMap_map]

theorem rec_at {l : List ℕ} {p : ℕ} {t : Tk} (h : Seg l p t.ser) :
    recF l p = p + t.ser.length := by
  cases t with
  | mk v =>
      simp only [Tk.ser] at h ⊢
      rw [recF, h.head]
      rfl
  | ent T A =>
      simp only [Tk.ser] at h ⊢
      have ht := h.tail
      rw [recF, h.head]
      simp only [one_ne_zero, ↓reduceIte]
      rw [skip2_at ht.left, skip2_at ht.right]
      simp only [List.length_cons, List.length_append]
      omega

theorem ser_ne (t : Tk) : 2 ≤ t.ser.length := by
  cases t with
  | mk v => simp [Tk.ser]
  | ent T A =>
      simp only [Tk.ser, List.length_cons, pairSer, List.length_append, serSampler_length]
      omega

theorem flatMap_range_tail {α : Type} (F : ℕ → List α) (N : ℕ) :
    ∀ d, (∀ c, N ≤ c → c < N + d → F c = []) →
      (List.range (N + d)).flatMap F = (List.range N).flatMap F
  | 0, _ => rfl
  | d + 1, h => by
      rw [← Nat.add_assoc, List.range_succ, List.flatMap_append,
        flatMap_range_tail F N d (fun c h1 h2 => h c h1 (by omega))]
      simp only [List.flatMap_cons, List.flatMap_nil, h (N + d) (by omega) (by omega),
        List.append_nil]

theorem flatMap_ser_len (ts : List Tk) : 2 * ts.length ≤ (ts.flatMap Tk.ser).length := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
      have := ser_ne t
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      omega

def guardG (g : Gen) : Gen := .lett (recPosE (.bv 0)) (.ifz (ltE (.bv 0) (.len 0)) .nil g)

theorem gd_guardG {g : Gen} (hg : g.Gd) : (guardG g).Gd :=
  ggd_lett (gd_recPosE (gd_bv 0)) (ggd_ifz (gd_ltE (gd_bv 0) (gd_len 0)) ggd_nil hg)

theorem sem_recLoop (g : Gen) (L : ℕ → List ℕ) (β : List ℕ) (pre : List ℕ) (ts : List Tk)
    (f : Tk → List ℕ) (hl : L 0 = pre ++ ts.flatMap Tk.ser) (hpre : pre.length = 3)
    (hg : ∀ p c t, Seg (L 0) p t.ser → g.sem L (p :: c :: β) = f t) :
    (Gen.loop (.len 0) (guardG g)).sem L β = ts.flatMap f := by
  have hseg : Seg (L 0) 3 (ts.flatMap Tk.ser) := ⟨pre, [], by simp [hl], hpre⟩
  have hloc : ∀ p x, Seg (L 0) p (Tk.ser x) → recF (L 0) p = p + (Tk.ser x).length :=
    fun p x hx => rec_at hx
  have hlen : (L 0).length = 3 + (ts.flatMap Tk.ser).length := by
    rw [hl, List.length_append, hpre]
  have hN := flatMap_ser_len ts
  have hend := seg_walk hloc ts 3 hseg ts.length le_rfl
  rw [List.take_length] at hend
  simp only [Gen.sem, Ex.sem]
  rw [show (L 0).length = ts.length + ((L 0).length - ts.length) by omega,
    flatMap_range_tail _ ts.length _ (fun c h1 h2 => ?_)]
  · refine flatMap_range_eq ts _ f (fun c hc => ?_)
    have hs := seg_walk_at hloc ts 3 hseg c hc
    have hlt : (recF (L 0))^[c] 3 < (L 0).length := by
      have := hs.le
      have := ser_ne ts[c]
      omega
    simp only [guardG, Gen.sem, sem_recPosE, sem_ltE, Ex.sem, List.getD_cons_zero, hlt,
      ↓reduceIte, one_ne_zero]
    exact hg _ _ _ hs
  · have hge : (L 0).length ≤ (recF (L 0))^[c] 3 := by
      have := iter_mono (recF_ge (L 0)) h1 3
      omega
    have hn : ¬ (recF (L 0))^[c] 3 < (L 0).length := by omega
    simp only [guardG, Gen.sem, sem_recPosE, sem_ltE, Ex.sem, List.getD_cons_zero, hn,
      ↓reduceIte]

end Tok

section Round

def rO1 : Ex := addE (.bv 0) (.num 1)

def rO2 : Ex := samEndE 0 rO1

def rO3 : Ex := samEndE 0 rO2

def rO4 : Ex := samEndE 0 rO3

def roundEnt : Gen :=
  genCat [.push (.num 1), copyG 0 rO1 (subE rO3 rO1),
    mixSInstr 0 (.get 0 (.num 1)) rO1 rO2 rO3 rO4 false,
    mixSInstr 0 (.get 0 (.num 1)) rO1 rO2 rO3 rO4 true]

def roundTok : Gen := .ifz (.get 0 (.bv 0)) (genCat [.push (.num 0), .push (.get 0 rO1)]) roundEnt

def roundG : Gen :=
  genCat [.push (.get 0 (.num 0)), .push (.get 0 (.num 1)), .push (.get 0 (.num 2)),
    .loop (.len 0) (guardG roundTok)]

theorem gd_rO1 : rO1.Gd := gd_addE (gd_bv 0) (gd_num 1)

theorem gd_rO2 : rO2.Gd := gd_samEndE 0 gd_rO1

theorem gd_rO3 : rO3.Gd := gd_samEndE 0 gd_rO2

theorem gd_rO4 : rO4.Gd := gd_samEndE 0 gd_rO3

theorem gd_roundG : roundG.Gd := by
  have hm : ∀ b, (mixSInstr 0 (.get 0 (.num 1)) rO1 rO2 rO3 rO4 b).Gd := fun b =>
    gd_mixSInstr 0 (gd_get 0 (gd_num 1)) gd_rO1 gd_rO2 gd_rO3 gd_rO4 b
  have he : roundEnt.Gd := by
    refine gd_genCat _ (fun g hg => ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact ggd_push (gd_num 1)
    · exact gd_copyG 0 gd_rO1 (gd_subE gd_rO3 gd_rO1)
    · exact hm false
    · exact hm true
  have ht : roundTok.Gd := ggd_ifz (gd_get 0 (gd_bv 0))
    (gd_genCat _ (fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · exact ggd_push (gd_num 0)
      · exact ggd_push (gd_get 0 gd_rO1))) he
  refine gd_genCat _ (fun g hg => ?_)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl
  · exact ggd_push (gd_get 0 (gd_num 0))
  · exact ggd_push (gd_get 0 (gd_num 1))
  · exact ggd_push (gd_get 0 (gd_num 2))
  · exact ggd_loop (gd_len 0) (gd_guardG ht)

theorem seg_eq {l : List ℕ} {p p' : ℕ} {s : List ℕ} (h : Seg l p s) (e : p = p') : Seg l p' s :=
  e ▸ h

theorem ent_at {L : ℕ → List ℕ} {p : ℕ} {E : List ℕ} {T A : Sampler × Sampler}
    (h : Seg (L 0) p (Tk.ent T A).ser) (hp : (Ex.bv 0).sem L E = p) :
    SamAt (L 0) (rO1.sem L E) T.1 ∧ SamAt (L 0) (rO2.sem L E) T.2 ∧
      SamAt (L 0) (rO3.sem L E) A.1 ∧ SamAt (L 0) (rO4.sem L E) A.2 ∧
      rO1.sem L E = p + 1 ∧ rO3.sem L E = p + 1 + (pairSer T).length := by
  simp only [Tk.ser] at h
  have ht := h.tail
  have hT := ht.left
  have hA := ht.right
  unfold pairSer at hT hA
  have e1 : rO1.sem L E = p + 1 := by simp only [rO1, sem_addE, hp]; rfl
  have s1 : SamAt (L 0) (rO1.sem L E) T.1 := by rw [e1]; exact hT.left.samAt
  have e2 : rO2.sem L E = p + 1 + (serSampler T.1).length := by rw [rO2, at_end s1, e1]
  have s2 : SamAt (L 0) (rO2.sem L E) T.2 := by rw [e2]; exact hT.right.samAt
  have e3 : rO3.sem L E = p + 1 + (pairSer T).length := by
    rw [rO3, at_end s2, e2, pairSer, List.length_append]
    omega
  have s3 : SamAt (L 0) (rO3.sem L E) A.1 := by
    rw [e3]
    exact (seg_eq hA.left (by unfold pairSer; rfl)).samAt
  have e4 : rO4.sem L E = p + 1 + (pairSer T).length + (serSampler A.1).length := by
    rw [rO4, at_end s3, e3]
  have s4 : SamAt (L 0) (rO4.sem L E) A.2 := by
    rw [e4]
    exact (seg_eq hA.right (by unfold pairSer; rfl)).samAt
  exact ⟨s1, s2, s3, s4, e1, e3⟩

theorem roundTok_at {L : ℕ → List ℕ} {k : ℕ} (hk : (L 0).getD 1 0 = k) (p c : ℕ) (β : List ℕ)
    (t : Tk) (h : Seg (L 0) p t.ser) : roundTok.sem L (p :: c :: β) = (t.adv k).ser := by
  cases t with
  | mk v =>
      have h0 := h.head
      have h1 := h.tail.head
      simp only [roundTok, Gen.sem, Ex.sem, List.getD_cons_zero, sem_genCat, List.flatMap_cons,
        List.flatMap_nil, rO1, sem_addE, h0, h1, ↓reduceIte, Tk.adv, Tk.ser, List.append_nil,
        List.singleton_append]
  | ent T A =>
      obtain ⟨s1, s2, s3, s4, e1, e3⟩ := ent_at (E := p :: c :: β) h rfl
      have h0 := h.head
      have hT := (h.tail).left
      obtain ⟨P, R, hl, hP⟩ := hT
      have hne : ¬ (L 0).getD p 0 = 0 := by rw [h0]; exact one_ne_zero
      simp only [roundTok, Gen.sem, Ex.sem, List.getD_cons_zero, hne, ↓reduceIte, roundEnt,
        sem_genCat, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [sem_copyG 0 _ _ L _ P (pairSer T) R hl (by rw [e1, hP])
          (by simp only [sem_subE, e1, e3]; omega),
        sem_mixSInstr 0 _ _ _ _ _ false L _ T A s1 s2 s3 s4,
        sem_mixSInstr 0 _ _ _ _ _ true L _ T A s1 s2 s3 s4]
      simp only [Ex.sem, hk, Tk.adv, Tk.ser, andS, pairSer, List.cons_append, List.nil_append,
        List.append_assoc]

theorem round_st (occ k n0 : ℕ) (ts : List Tk) (β : List ℕ) :
    roundG.sem (inL (stOf occ k n0 ts)) β = stOf occ k n0 (ts.map (Tk.adv k)) := by
  simp only [roundG, sem_genCat, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [sem_recLoop roundTok (inL (stOf occ k n0 ts)) β [occ, k, n0] ts (fun t => (t.adv k).ser)
    rfl rfl (fun p c t h => roundTok_at (by simp [stOf, inL0]) p c β t h)]
  simp [Gen.sem, Ex.sem, stOf, inL0, List.flatMap_map]

theorem round_head (l : List ℕ) (β : List ℕ) :
    (roundG.sem (inL l) β).getD 2 0 = l.getD 2 0 := by
  simp [roundG, sem_genCat, Gen.sem, Ex.sem, inL0]

end Round

section Cap

def sizeE (q : ℕ) : Ex := .fold (.len q) (.num 0) (addE (.bv 1) (addE (.get q (.bv 0)) (.num 1)))

theorem map_range_getD (l : List ℕ) : (List.range l.length).map (fun i => l.getD i 0) = l := by
  rw [← flatMap_single_map]
  exact segment0 l

theorem sum_map_succ (l : List ℕ) : (l.map (· + 1)).sum = l.sum + l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, ih, List.length_cons]
      omega

theorem sem_sizeE (q : ℕ) (L : ℕ → List ℕ) (β : List ℕ) :
    (sizeE q).sem L β = (encNats (L q)).length := by
  simp only [sizeE, Ex.sem, sem_addE, List.getD_cons_succ, List.getD_cons_zero]
  rw [dfold_sum, encNats_length]
  have e : (List.range (L q).length).map (fun i => (L q).getD i 0 + 1) =
      ((List.range (L q).length).map (fun i => (L q).getD i 0)).map (· + 1) := by
    rw [List.map_map]
    rfl
  rw [e, map_range_getD, sum_map_succ]
  omega

theorem gd_sizeE (q : ℕ) : (sizeE q).Gd := by
  refine gd_fold_add (gd_len q) (gd_num 0) (by gdt) (Polynomial.X + 1)
    (fun V L β _ hL i _ a => ?_)
  have := getD_boundQ hL q i
  simp only [sem_addE, Ex.sem, List.getD_cons_succ, List.getD_cons_zero, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one]
  omega

def capV (n : ℕ) : ℕ := 2 ^ 160 * (n + 1) ^ 16

def capE (x : Ex) : Ex := mulE (.num (2 ^ 160)) (natPowE (addE x (.num 1)) 16)

theorem sem_capE (x : Ex) (L : ℕ → List ℕ) (β : List ℕ) : (capE x).sem L β = capV (x.sem L β) := by
  simp only [capE, sem_mulE, sem_natPowE, sem_addE, Ex.sem, capV]

theorem gd_capE {x : Ex} (hx : x.Gd) : (capE x).Gd :=
  gd_mulE (gd_num _) (gd_natPowE (gd_addE hx (gd_num 1)) 16)

theorem capV_mono {a b : ℕ} (h : a ≤ b) : capV a ≤ capV b :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 16)

def cpAll (q : ℕ) : Gen := .loop (.len q) (.push (.get q (.bv 0)))

theorem sem_cpAll (q : ℕ) (L : ℕ → List ℕ) (β : List ℕ) : (cpAll q).sem L β = L q := by
  simp only [cpAll, Gen.sem, Ex.sem, List.getD_cons_zero]
  exact segment0 (L q)

theorem gd_cpAll (q : ℕ) : (cpAll q).Gd := ggd_loop (gd_len q) (ggd_push (gd_get q (gd_bv 0)))

def capG : Gen := .ifz (leE (sizeE 1) (capE (.get 0 (.num 2)))) (cpAll 0) (cpAll 1)

theorem sem_capG (L : ℕ → List ℕ) (β : List ℕ) :
    capG.sem L β = if (encNats (L 1)).length ≤ capV ((L 0).getD 2 0) then L 1 else L 0 := by
  have e : (leE (sizeE 1) (capE (.get 0 (.num 2)))).sem L β =
      if (encNats (L 1)).length ≤ capV ((L 0).getD 2 0) then 1 else 0 := by
    rw [sem_leE, sem_sizeE, sem_capE]
    rfl
  have e2 : capG.sem L β = if (leE (sizeE 1) (capE (.get 0 (.num 2)))).sem L β = 0
      then (cpAll 0).sem L β else (cpAll 1).sem L β := rfl
  rw [e2, e, sem_cpAll, sem_cpAll]
  by_cases hc : (encNats (L 1)).length ≤ capV ((L 0).getD 2 0)
  · rw [ite_eq_left hc, ite_eq_left hc, ite_eq_right (by decide : ¬ ((1 : ℕ) = 0))]
  · rw [ite_eq_right hc, ite_eq_right hc, ite_eq_left (rfl : (0 : ℕ) = 0)]

theorem gd_capG : capG.Gd :=
  ggd_ifz (gd_leE (gd_sizeE 1) (gd_capE (gd_get 0 (gd_num 2)))) (gd_cpAll 0) (gd_cpAll 1)

def roundGs : List Gen := [roundG, capG]

theorem gd_roundGs : ∀ g ∈ roundGs, g.Gd := by
  simp only [roundGs, List.mem_cons, List.not_mem_nil, or_false]
  rintro g (rfl | rfl)
  · exact gd_roundG
  · exact gd_capG

theorem pipe_round (l : List ℕ) :
    pipeOut roundGs (.num 1) l =
      if (encNats (roundG.sem (inL l) [0])).length ≤ capV (l.getD 2 0) then
        roundG.sem (inL l) [0] else l := by
  have e1 : pipeLists [roundG] l 0 = [l, roundG.sem (inL l) [0]] := by
    rw [show [roundG] = ([] : List Gen) ++ [roundG] from rfl, pipeLists_snoc, pipeLists_nil,
      envOf_single]
    rfl
  have e2 : (pipeLists roundGs l 0).getLastD [] =
      capG.sem (envOf [l, roundG.sem (inL l) [0]]) [0] := by
    rw [show roundGs = [roundG] ++ [capG] from rfl, pipeLists_last, e1]
  simp only [pipeOut, Ex.sem, List.range_one, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, e2, sem_capG]
  simp [envOf]

theorem iter_hdr (l : List ℕ) : ∀ i,
    ((pipeOut roundGs (.num 1))^[i] l).getD 2 0 = l.getD 2 0 ∧
      (encNats ((pipeOut roundGs (.num 1))^[i] l)).length ≤ capV (l.getD 2 0) + (encNats l).length
  | 0 => ⟨rfl, by simp⟩
  | i + 1 => by
      obtain ⟨h1, h2⟩ := iter_hdr l i
      rw [Function.iterate_succ_apply', pipe_round]
      split_ifs with hc
      · refine ⟨by rw [round_head, h1], ?_⟩
        rw [h1] at hc
        omega
      · exact ⟨h1, h2⟩

end Cap

section Clog

theorem count_lt_sum : ∀ X c : ℕ,
    ((List.range X).map (fun i => if i < c then 1 else 0)).sum = min X c
  | 0, c => by simp
  | X + 1, c => by
      rw [List.range_succ, List.map_append, List.sum_append, count_lt_sum X c]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      split_ifs <;> omega

theorem clog_sem (x : Ex) (L : ℕ → List ℕ) (β : List ℕ) :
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
  rw [e, dfold_sum, count_lt_sum]
  have : Nat.clog 2 (x.sem L β) ≤ x.sem L β := by
    rw [Nat.clog_le_iff_le_pow (by norm_num)]
    exact le_of_lt Nat.lt_two_pow_self
  omega

theorem two_pow_clog_le' (Y : ℕ) (hY : 2 ≤ Y) : 2 ^ Nat.clog 2 Y ≤ 2 * Y := by
  have h := Nat.pow_pred_clog_lt_self 2 (show 1 < Y by omega)
  rcases Nat.eq_zero_or_pos (Nat.clog 2 Y) with h0 | h0
  · rw [h0]
    omega
  · have : 2 ^ Nat.clog 2 Y = 2 * 2 ^ (Nat.clog 2 Y).pred := by
      rw [← pow_succ']
      congr 1
      rw [Nat.pred_eq_sub_one]
      omega
    omega

def xE : Ex := mulE (.num 100) (addE (.get 0 (.num 0)) (.num 1))

def jE : Ex := addE (clogE xE) (.num 4)

def mE : Ex := cpowE (clogE xE) (mulE (.num 2) xE)

def rE : Ex := mulE (.num 256) (mulE mE mE)

theorem gd_xE : xE.Gd := by unfold xE; gdt

theorem gd_jE : jE.Gd := gd_addE (gd_clogE gd_xE) (gd_num 4)

theorem gd_mE : mE.Gd := gd_cpowE (gd_clogE gd_xE) (gd_mulE (gd_num 2) gd_xE)

theorem gd_rE : rE.Gd := gd_mulE (gd_num 256) (gd_mulE gd_mE gd_mE)

theorem sem_jE (L : ℕ → List ℕ) (β : List ℕ) : jE.sem L β = polarExp ((L 0).getD 0 0) := by
  simp only [jE, xE, sem_addE, sem_mulE, clog_sem, Ex.sem, polarExp]

theorem sem_rE (L : ℕ → List ℕ) (β : List ℕ) : rE.sem L β = 4 ^ polarExp ((L 0).getD 0 0) := by
  simp only [rE, mE, xE, sem_mulE, sem_cpowE, clog_sem, sem_addE, Ex.sem, polarExp]
  have h := two_pow_clog_le' (100 * ((L 0).getD 0 0 + 1)) (by omega)
  rw [min_eq_left h]
  generalize Nat.clog 2 (100 * ((L 0).getD 0 0 + 1)) = c
  have e : (4 : ℕ) ^ c = 2 ^ c * 2 ^ c := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, mul_pow]
  rw [pow_add, e]
  ring

end Clog

section Fin

def finTok : Gen :=
  .ifz (.get 0 (.bv 0)) (.push (.get 0 rO1))
    (.app (copiesSInstr 0 (.get 0 (.num 1)) (lift 2 rE) rO3)
      (copiesSInstr 0 (.get 0 (.num 1)) (lift 2 rE) rO4))

def finG : Gen := .app (.push (.get 0 (.num 1))) (.loop (.len 0) (guardG finTok))

theorem gd_finG : finG.Gd :=
  ggd_app (ggd_push (gd_get 0 (gd_num 1))) (ggd_loop (gd_len 0) (gd_guardG
    (ggd_ifz (gd_get 0 (gd_bv 0)) (ggd_push (gd_get 0 gd_rO1))
      (ggd_app (gd_copiesSInstr 0 (gd_get 0 (gd_num 1)) (gd_lift gd_rE 2) gd_rO3)
        (gd_copiesSInstr 0 (gd_get 0 (gd_num 1)) (gd_lift gd_rE 2) gd_rO4)))))

theorem finTok_at {L : ℕ → List ℕ} {k occ : ℕ} (hk : (L 0).getD 1 0 = k)
    (ho : (L 0).getD 0 0 = occ) (p c : ℕ) (β : List ℕ) (t : Tk) (h : Seg (L 0) p t.ser) :
    finTok.sem L (p :: c :: β) = t.fin k (4 ^ polarExp occ) := by
  cases t with
  | mk v =>
      have h0 := h.head
      have h1 := h.tail.head
      simp only [finTok, Gen.sem, Ex.sem, List.getD_cons_zero, rO1, sem_addE, h0, h1,
        ↓reduceIte, Tk.fin]
  | ent T A =>
      obtain ⟨_, _, s3, s4, _, _⟩ := ent_at (E := p :: c :: β) h rfl
      obtain ⟨P3, R3, hl3, hp3⟩ := samAt_split s3
      obtain ⟨P4, R4, hl4, hp4⟩ := samAt_split s4
      have hne : ¬ (L 0).getD p 0 = 0 := by rw [h.head]; exact one_ne_zero
      simp only [finTok, Gen.sem, Ex.sem, List.getD_cons_zero, hne, ↓reduceIte]
      rw [sem_copiesSInstr 0 _ _ _ L _ A.1 P3 R3 hl3 hp3.symm,
        sem_copiesSInstr 0 _ _ _ L _ A.2 P4 R4 hl4 hp4.symm]
      simp only [sem_lift2, sem_rE, Ex.sem, hk, ho, Tk.fin, pairSer]

theorem fin_st (occ k n0 : ℕ) (ts : List Tk) :
    finG.sem (inL (stOf occ k n0 ts)) [] = k :: ts.flatMap (Tk.fin k (4 ^ polarExp occ)) := by
  have e := sem_recLoop finTok (inL (stOf occ k n0 ts)) [] [occ, k, n0] ts
    (Tk.fin k (4 ^ polarExp occ)) rfl rfl
    (fun p c t h => finTok_at (by simp [stOf, inL0]) (by simp [stOf, inL0]) p c [] t h)
  have e2 : finG.sem (inL (stOf occ k n0 ts)) [] = [(stOf occ k n0 ts).getD 1 0] ++
      (Gen.loop (.len 0) (guardG finTok)).sem (inL (stOf occ k n0 ts)) [] := rfl
  have e3 : (stOf occ k n0 ts).getD 1 0 = k := by simp [stOf]
  exact e2.trans ((congrArg (fun z => [(stOf occ k n0 ts).getD 1 0] ++ z) e).trans
    (by rw [e3]; rfl))

end Fin

section Setup

def tE : Ex := skip2E (.num 2)

def cpPair (o : Ex) : Gen := copyG 0 o (subE (skip2E o) o)

def pairCp : Gen := genCat [.push (.num 1), cpPair (.bv 0), cpPair (.bv 0)]

def pairBody : Gen := .lett (.fold (.bv 0) (addE (.bv 1) (.num 1)) (skip2E (.bv 1))) pairCp

def litsGen : Gen :=
  genCat [.push (.num 0), .push (.get 0 (.bv 0)), .loop (.get 0 (.bv 0)) pairBody]

def litsBody : Gen := .lett (.fold (.bv 0) (addE (.bv 1) (.num 1)) (litsE (.bv 1))) litsGen

def clsGen : Gen :=
  genCat [.push (.num 0), .push (.get 0 (.bv 0)), .loop (.get 0 (.bv 0)) litsBody]

def tabBody : Gen := .lett (.fold (.bv 0) (addE (lift 1 tE) (.num 1)) (clsE (.bv 1))) clsGen

def setupG : Gen :=
  genCat [.push (.get 0 (.num 0)), .push (.get 0 (.num 1)), .push (sizeE 0), .push (.num 1),
    cpPair (.num 2), cpPair (.num 2), .push (.num 0), .push (.get 0 tE),
    .loop (.get 0 tE) tabBody]

theorem gd_cpPair {o : Ex} (ho : o.Gd) : (cpPair o).Gd :=
  gd_copyG 0 ho (gd_subE (gd_skip2E ho) ho)

theorem gd_pairBody : pairBody.Gd := by
  have hf : (Ex.fold (.bv 0) (addE (.bv 1) (.num 1)) (skip2E (.bv 1))).Gd := by
    refine gd_fold_add (gd_bv 0) (gd_addE (gd_bv 1) (gd_num 1)) (gd_skip2E (gd_bv 1))
      (Polynomial.C 2 * gEp) (fun V L β _ hL i _ a => ?_)
    rw [sem_skip2E]
    have := skip2_le (lb_getD hL) a
    simpa [gEp_eval, Ex.sem] using this
  refine ggd_lett hf (gd_genCat _ (fun g hg => ?_))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl
  · exact ggd_push (gd_num 1)
  · exact gd_cpPair (gd_bv 0)
  · exact gd_cpPair (gd_bv 0)

theorem gd_litsBody : litsBody.Gd := by
  have hf : (Ex.fold (.bv 0) (addE (.bv 1) (.num 1)) (litsE (.bv 1))).Gd := by
    refine gd_fold_add (gd_bv 0) (gd_addE (gd_bv 1) (gd_num 1)) (gd_litsE (gd_bv 1))
      (1 + Polynomial.X * (Polynomial.C 2 * gEp)) (fun V L β _ hL i _ a => ?_)
    rw [sem_litsE]
    have := litsF_le (lb_getD hL) a
    simpa [gEp_eval, Ex.sem] using this
  refine ggd_lett hf (gd_genCat _ (fun g hg => ?_))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl
  · exact ggd_push (gd_num 0)
  · exact ggd_push (gd_get 0 (gd_bv 0))
  · exact ggd_loop (gd_get 0 (gd_bv 0)) gd_pairBody

theorem gd_tE : tE.Gd := gd_skip2E (gd_num 2)

theorem gd_tabBody : tabBody.Gd := by
  have hf : (Ex.fold (.bv 0) (addE (lift 1 tE) (.num 1)) (clsE (.bv 1))).Gd := by
    refine gd_fold_add (gd_bv 0) (gd_addE (gd_lift gd_tE 1) (gd_num 1)) (gd_clsE (gd_bv 1))
      (1 + Polynomial.X * (1 + Polynomial.X * (Polynomial.C 2 * gEp)))
      (fun V L β _ hL i _ a => ?_)
    rw [sem_clsE]
    have := clsF_le (lb_getD hL) a
    simpa [gEp_eval, Ex.sem] using this
  refine ggd_lett hf (gd_genCat _ (fun g hg => ?_))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl
  · exact ggd_push (gd_num 0)
  · exact ggd_push (gd_get 0 (gd_bv 0))
  · exact ggd_loop (gd_get 0 (gd_bv 0)) gd_litsBody

theorem gd_setupG : setupG.Gd := by
  refine gd_genCat _ (fun g hg => ?_)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ggd_push (gd_get 0 (gd_num 0))
  · exact ggd_push (gd_get 0 (gd_num 1))
  · exact ggd_push (gd_sizeE 0)
  · exact ggd_push (gd_num 1)
  · exact gd_cpPair (gd_num 2)
  · exact gd_cpPair (gd_num 2)
  · exact ggd_push (gd_num 0)
  · exact ggd_push (gd_get 0 gd_tE)
  · exact ggd_loop (gd_get 0 gd_tE) gd_tabBody

theorem cpPair_at {L : ℕ → List ℕ} {β : List ℕ} {o : Ex} {T : Sampler × Sampler}
    (h : Seg (L 0) (o.sem L β) (pairSer T)) : (cpPair o).sem L β = pairSer T := by
  have hs := skip2_at h
  obtain ⟨P, R, hl, hP⟩ := h
  exact sem_copyG 0 o _ L β P (pairSer T) R hl hP.symm
    (by rw [sem_subE, sem_skip2E, hs]; omega)

theorem pairCp_at {L : ℕ → List ℕ} {pc : ℕ} {E : List ℕ} {T : Sampler × Sampler}
    (h : Seg (L 0) pc (pairSer T)) : pairCp.sem L (pc :: E) = (Tk.ent T T).ser := by
  simp only [pairCp, sem_genCat, List.flatMap_cons, List.flatMap_nil, List.append_nil, Gen.sem,
    Ex.sem, cpPair_at (o := .bv 0) (β := pc :: E) h, Tk.ser, List.singleton_append]

theorem litsGen_at {L : ℕ → List ℕ} {pb : ℕ} {E : List ℕ} {lits : List (Sampler × Sampler)}
    (h : Seg (L 0) pb (serLits lits)) :
    litsGen.sem L (pb :: E) =
      (Tk.mk lits.length).ser ++ lits.flatMap (fun T => (Tk.ent T T).ser) := by
  have hh := h.head
  have ht := h.tail
  simp only [litsGen, sem_genCat, List.flatMap_cons, List.flatMap_nil, List.append_nil, Gen.sem,
    Ex.sem, List.getD_cons_zero, hh]
  rw [flatMap_range_eq lits _ (fun T => (Tk.ent T T).ser) (fun c hc => ?_)]
  · simp [Tk.ser]
  · simp only [pairBody, Gen.sem]
    rw [sem_fold_it _ (skip2F (L 0)) L (fun i a β' => by rw [sem_skip2E]; rfl)]
    simp only [Ex.sem, sem_addE, List.getD_cons_zero, List.getD_cons_succ]
    exact pairCp_at (seg_walk_at (ser := pairSer) (fun p x hx => skip2_at hx) lits (pb + 1) ht c hc)

theorem clsGen_at {L : ℕ → List ℕ} {pa : ℕ} {E : List ℕ}
    {cls : List (List (Sampler × Sampler))} (h : Seg (L 0) pa (serCls cls)) :
    clsGen.sem L (pa :: E) = (Tk.mk cls.length).ser ++ cls.flatMap (fun lits =>
      (Tk.mk lits.length).ser ++ lits.flatMap (fun T => (Tk.ent T T).ser)) := by
  have hh := h.head
  have ht := h.tail
  simp only [clsGen, sem_genCat, List.flatMap_cons, List.flatMap_nil, List.append_nil, Gen.sem,
    Ex.sem, List.getD_cons_zero, hh]
  rw [flatMap_range_eq cls _ (fun lits : List (Sampler × Sampler) => (Tk.mk lits.length).ser ++
    lits.flatMap (fun T => (Tk.ent T T).ser)) (fun c hc => ?_)]
  · simp [Tk.ser]
  · simp only [litsBody, Gen.sem]
    rw [sem_fold_it _ (litsF (L 0)) L (fun i a β' => by rw [sem_litsE]; rfl)]
    simp only [Ex.sem, sem_addE, List.getD_cons_zero, List.getD_cons_succ]
    exact litsGen_at (seg_walk_at (ser := serLits) (fun p x hx => lits_at hx) cls (pa + 1) ht c hc)

theorem setup_at (occ k : ℕ) (P : Sampler × Sampler) (t : List (List (List (Sampler × Sampler)))) :
    setupG.sem (inL (occ :: serTab (k, P, t))) [] =
      stOf occ k (encNats (occ :: serTab (k, P, t))).length (tabToks P t) := by
  have hinp : occ :: serTab (k, P, t) =
      [occ, k] ++ (pairSer P ++ (t.length :: t.flatMap serCls)) := rfl
  have hall : Seg (inL (occ :: serTab (k, P, t)) 0) 2
      (pairSer P ++ (t.length :: t.flatMap serCls)) := ⟨[occ, k], [], by rw [inL0, hinp]; simp, rfl⟩
  have hP := hall.left
  have hT := hall.right
  have htE : ∀ β, tE.sem (inL (occ :: serTab (k, P, t))) β = 2 + (pairSer P).length := by
    intro β
    rw [tE, sem_skip2E]
    exact skip2_at hP
  have hh := hT.head
  have hcl := hT.tail
  simp only [setupG, sem_genCat, List.flatMap_cons, List.flatMap_nil, List.append_nil, Gen.sem,
    Ex.sem, htE, hh, sem_sizeE, cpPair_at (o := .num 2) (β := []) hP]
  rw [flatMap_range_eq t _ (fun cls : List (List (Sampler × Sampler)) =>
    (Tk.mk cls.length).ser ++ cls.flatMap (fun lits : List (Sampler × Sampler) =>
      (Tk.mk lits.length).ser ++ lits.flatMap (fun T => (Tk.ent T T).ser))) (fun c hc => ?_)]
  · rw [stOf, tabToks_flat]
    simp [inL0, Tk.ser, serTab]
  · simp only [tabBody, Gen.sem]
    rw [sem_fold_it _ (clsF (inL (occ :: serTab (k, P, t)) 0)) _
      (fun i a β' => by rw [sem_clsE]; rfl)]
    simp only [Ex.sem, sem_addE, sem_lift1, htE, List.getD_cons_zero]
    exact clsGen_at (seg_walk_at (ser := serCls) (fun p x hx => cls_at hx) t _ hcl c hc)

end Setup

section Bound

theorem encNats_flatMap_le {α : Type} (f : α → List ℕ) {M : ℕ} :
    ∀ xs : List α, (∀ x ∈ xs, (encNats (f x)).length ≤ M) →
      (encNats (xs.flatMap f)).length ≤ xs.length * M
  | [], _ => by simp [encNats]
  | x :: xs, h => by
      have h1 := encNats_flatMap_le f xs (fun y hy => h y (by simp [hy]))
      have h2 := h x (by simp)
      rw [List.flatMap_cons, encNats_append_length, List.length_cons, Nat.succ_mul]
      omega

theorem encNats_mem_le {α : Type} (f : α → List ℕ) :
    ∀ (xs : List α) (x : α), x ∈ xs →
      (encNats (f x)).length ≤ (encNats (xs.flatMap f)).length
  | [], _, h => absurd h (by simp)
  | y :: xs, x, h => by
      rw [List.flatMap_cons, encNats_append_length]
      rcases List.mem_cons.1 h with rfl | h
      · omega
      · have := encNats_mem_le f xs x h
        omega

theorem length_le_flatMap {α : Type} (f : α → List ℕ) (hf : ∀ x, 1 ≤ (f x).length) :
    ∀ xs : List α, xs.length ≤ (xs.flatMap f).length
  | [] => le_rfl
  | x :: xs => by
      have h1 := hf x
      have h2 := length_le_flatMap f hf xs
      rw [List.flatMap_cons, List.length_append, List.length_cons]
      omega

theorem inp_ne (t : Tk) : 1 ≤ t.inp.length := by
  cases t with
  | mk v => simp [Tk.inp]
  | ent T A =>
      simp only [Tk.inp, pairSer, List.length_append, serSampler_length]
      omega

def Tk.Dg : Tk → Prop
  | .mk _ => True
  | .ent T A => A = T

theorem dg_tabToks (P : Sampler × Sampler) (t : List (List (List (Sampler × Sampler)))) :
    ∀ x ∈ tabToks P t, x.Dg := by
  intro x hx
  simp only [tabToks, List.mem_cons, List.mem_flatMap, List.mem_map] at hx
  rcases hx with rfl | rfl | ⟨cls, -, rfl | ⟨lits, -, rfl | ⟨T, -, rfl⟩⟩⟩ <;>
    first | exact trivial | exact rfl

theorem tok_le (k S i : ℕ) (x : Tk) (hd : x.Dg) (hs : (encNats x.inp).length ≤ S) :
    (encNats ((Tk.adv k)^[i] x).ser).length ≤ S + 2 + 2 * (64 ^ i * (S + 1) + 2) ^ 2 := by
  cases x with
  | mk v =>
      rw [adv_iter_mk]
      simp only [Tk.ser, Tk.inp, encNats_length, List.sum_cons, List.sum_nil, List.length_cons,
        List.length_nil] at hs ⊢
      omega
  | ent T A =>
      have e : A = T := hd
      rw [e, adv_iter_ent]
      simp only [Tk.ser, Tk.inp, pairSer, B0016.encNats_cons_length, encNats_append_length] at hs ⊢
      have w1 : Within T.1 S := (within_size T.1).mono (by unfold Sampler.size; omega)
      have w2 : Within T.2 S := (within_size T.2).mono (by unfold Sampler.size; omega)
      obtain ⟨a1, a2⟩ := within_andPow w1 w2 k i
      have b1 := size_le_of_within a1
      have b2 := size_le_of_within a2
      unfold Sampler.size at b1 b2
      omega

theorem st_le (occ k i S : ℕ) (P : Sampler × Sampler)
    (t : List (List (List (Sampler × Sampler))))
    (hS : (encNats (occ :: serTab (k, P, t))).length = S) :
    (encNats (stOf occ k S ((tabToks P t).map ((Tk.adv k)^[i])))).length ≤
      2 * S + 3 + S * (S + 2 + 2 * (64 ^ i * (S + 1) + 2) ^ 2) := by
  rw [serTab_toks, B0016.encNats_cons_length, B0016.encNats_cons_length] at hS
  have hlen : (tabToks P t).length ≤ S :=
    (length_le_flatMap Tk.inp inp_ne _).trans ((length_le_encNats _).trans (by omega))
  have hM : ∀ x ∈ (tabToks P t).map ((Tk.adv k)^[i]),
      (encNats x.ser).length ≤ S + 2 + 2 * (64 ^ i * (S + 1) + 2) ^ 2 := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact tok_le k S i y (dg_tabToks P t y hy)
      ((encNats_mem_le Tk.inp _ y hy).trans (by omega))
  have h := encNats_flatMap_le Tk.ser _ hM
  rw [List.length_map] at h
  have h2 := Nat.mul_le_mul_right (S + 2 + 2 * (64 ^ i * (S + 1) + 2) ^ 2) hlen
  rw [stOf, encNats_append_length]
  simp only [B0016.encNats_cons_length, encNats_nil_length]
  omega

theorem pow64_le (occ i : ℕ) (hi : i ≤ polarExp occ) : 64 ^ i ≤ 2 ^ 70 * (occ + 1) ^ 6 := by
  have h1 : 64 ^ i ≤ 64 ^ polarExp occ := Nat.pow_le_pow_right (by norm_num) hi
  have h2 := two_pow_clog_le' (100 * (occ + 1)) (by omega)
  have h3 : (2 ^ Nat.clog 2 (100 * (occ + 1))) ^ 6 ≤ (2 * (100 * (occ + 1))) ^ 6 :=
    Nat.pow_le_pow_left h2 6
  have h4 : (64 : ℕ) ^ polarExp occ = 2 ^ 24 * (2 ^ Nat.clog 2 (100 * (occ + 1))) ^ 6 := by
    unfold polarExp
    generalize Nat.clog 2 (100 * (occ + 1)) = c
    induction c with
    | zero => norm_num
    | succ c ih =>
        rw [show c + 1 + 4 = (c + 4) + 1 by omega, pow_succ, ih, pow_succ]
        ring
  have h5 : (2 * (100 * (occ + 1))) ^ 6 = 200 ^ 6 * (occ + 1) ^ 6 := by ring
  have h6 : 2 ^ 24 * 200 ^ 6 ≤ 2 ^ 70 := by norm_num
  calc 64 ^ i ≤ 2 ^ 24 * (2 ^ Nat.clog 2 (100 * (occ + 1))) ^ 6 := h4 ▸ h1
    _ ≤ 2 ^ 24 * (200 ^ 6 * (occ + 1) ^ 6) := Nat.mul_le_mul_left _ (h5 ▸ h3)
    _ = (2 ^ 24 * 200 ^ 6) * (occ + 1) ^ 6 := by ring
    _ ≤ 2 ^ 70 * (occ + 1) ^ 6 := Nat.mul_le_mul_right _ h6

theorem cap_ok (occ S i : ℕ) (hS : occ + 1 ≤ S) (hi : i ≤ polarExp occ) :
    2 * S + 3 + S * (S + 2 + 2 * (64 ^ i * (S + 1) + 2) ^ 2) ≤ capV S := by
  have hE := pow64_le occ i hi
  have h6 : (occ + 1) ^ 6 ≤ (S + 1) ^ 6 := Nat.pow_le_pow_left (by omega) 6
  have hA : 64 ^ i * (S + 1) + 2 ≤ 2 ^ 71 * (S + 1) ^ 7 := by
    have a1 : 64 ^ i * (S + 1) ≤ 2 ^ 70 * (S + 1) ^ 6 * (S + 1) :=
      Nat.mul_le_mul_right _ (hE.trans (Nat.mul_le_mul_left _ h6))
    have a2 : 1 ≤ (S + 1) ^ 7 := Nat.one_le_pow _ _ (by omega)
    have a3 : 2 ^ 70 * (S + 1) ^ 6 * (S + 1) = 2 ^ 70 * (S + 1) ^ 7 := by ring
    have a4 : 2 ^ 71 * (S + 1) ^ 7 = 2 ^ 70 * (S + 1) ^ 7 + 2 ^ 70 * (S + 1) ^ 7 := by ring
    have a5 : 2 ≤ 2 ^ 70 * (S + 1) ^ 7 :=
      le_trans (by norm_num) (Nat.mul_le_mul_left (2 ^ 70) a2)
    omega
  have hB : (64 ^ i * (S + 1) + 2) ^ 2 ≤ 2 ^ 142 * (S + 1) ^ 14 :=
    calc (64 ^ i * (S + 1) + 2) ^ 2 ≤ (2 ^ 71 * (S + 1) ^ 7) ^ 2 := Nat.pow_le_pow_left hA 2
      _ = 2 ^ 142 * (S + 1) ^ 14 := by ring
  have hX : S + 1 ≤ (S + 1) ^ 14 := Nat.le_self_pow (by norm_num) _
  have hC : S + 2 + 2 * (64 ^ i * (S + 1) + 2) ^ 2 ≤ (2 ^ 143 + 2) * (S + 1) ^ 14 := by
    have : (2 ^ 143 + 2) * (S + 1) ^ 14 = 2 * (2 ^ 142 * (S + 1) ^ 14) + 2 * (S + 1) ^ 14 := by
      ring
    omega
  have hD : S * (S + 2 + 2 * (64 ^ i * (S + 1) + 2) ^ 2) ≤ (2 ^ 143 + 2) * (S + 1) ^ 15 :=
    calc S * (S + 2 + 2 * (64 ^ i * (S + 1) + 2) ^ 2)
        ≤ (S + 1) * ((2 ^ 143 + 2) * (S + 1) ^ 14) := Nat.mul_le_mul (by omega) hC
      _ = (2 ^ 143 + 2) * (S + 1) ^ 15 := by ring
  have hX2 : S + 1 ≤ (S + 1) ^ 15 := Nat.le_self_pow (by norm_num) _
  have hX3 : (S + 1) ^ 15 ≤ (S + 1) ^ 16 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hF : (2 ^ 143 + 5) * (S + 1) ^ 15 ≤ 2 ^ 160 * (S + 1) ^ 16 :=
    Nat.mul_le_mul (by norm_num) hX3
  have hG : (2 ^ 143 + 5) * (S + 1) ^ 15 = (2 ^ 143 + 2) * (S + 1) ^ 15 + 3 * (S + 1) ^ 15 := by
    ring
  unfold capV
  omega

theorem getD_le_enc (l : List ℕ) (i : ℕ) : l.getD i 0 ≤ (encNats l).length := by
  rw [List.getD_eq_getElem?_getD]
  cases h : l[i]? with
  | none => simp
  | some a =>
      simp only [Option.getD_some]
      exact (lt_encNats_length l a (List.mem_of_getElem? h)).le

open Polynomial in
noncomputable def capP : Polynomial ℕ := C (2 ^ 160) * (X + 1) ^ 16 + X

theorem capP_eval (n : ℕ) : capP.eval n = capV n + n := by
  simp [capP, capV]

theorem iter_bound (l : List ℕ) (i : ℕ) :
    (encNats ((pipeOut roundGs (.num 1))^[i] l)).length ≤ capP.eval (encNats l).length := by
  rw [capP_eval]
  have h1 := (iter_hdr l i).2
  have h2 := capV_mono (getD_le_enc l 2)
  omega

theorem round_step (occ k S : ℕ) (ts : List Tk)
    (h : (encNats (stOf occ k S (ts.map (Tk.adv k)))).length ≤ capV S) :
    pipeOut roundGs (.num 1) (stOf occ k S ts) = stOf occ k S (ts.map (Tk.adv k)) := by
  have e : (stOf occ k S ts).getD 2 0 = S := by simp [stOf]
  rw [pipe_round, round_st, e, ite_eq_left h]

theorem iter_eq (occ k S : ℕ) (P : Sampler × Sampler)
    (t : List (List (List (Sampler × Sampler))))
    (hS : (encNats (occ :: serTab (k, P, t))).length = S) :
    ∀ i ≤ polarExp occ, (pipeOut roundGs (.num 1))^[i] (stOf occ k S (tabToks P t)) =
      stOf occ k S ((tabToks P t).map ((Tk.adv k)^[i]))
  | 0, _ => by simp
  | i + 1, hi => by
      have hS1 : occ + 1 ≤ S := by
        rw [← hS, B0016.encNats_cons_length]
        omega
      have e : ((tabToks P t).map ((Tk.adv k)^[i])).map (Tk.adv k) =
          (tabToks P t).map ((Tk.adv k)^[i + 1]) := by
        rw [List.map_map, ← Function.iterate_succ']
      rw [Function.iterate_succ_apply', iter_eq occ k S P t hS i (by omega), round_step, e]
      rw [e]
      exact (st_le occ k (i + 1) S P t hS).trans (cap_ok occ S (i + 1) hS1 hi)

end Bound

end PolarTab

open PolarTab

theorem polarTab_polyMap :
    PolyMap
      (fun x : ℕ × ℕ × (Sampler × Sampler) × List (List (List (Sampler × Sampler))) =>
        x.2.1 :: serTab (x.1, x.2.2.1, x.2.2.2))
      serTab
      (fun x => (x.1, polar x.1 (polarExp x.2.1) x.2.2.1,
        tabMap (polar x.1 (polarExp x.2.1)) x.2.2.2)) := by
  have h1 : PolyMap
      (fun x : ℕ × ℕ × (Sampler × Sampler) × List (List (List (Sampler × Sampler))) =>
        x.2.1 :: serTab (x.1, x.2.2.1, x.2.2.2))
      (fun l : List ℕ => l)
      (fun x => stOf x.2.1 x.1 (encNats (x.2.1 :: serTab (x.1, x.2.2.1, x.2.2.2))).length
        (tabToks x.2.2.1 x.2.2.2)) :=
    PolyMap.of_gd setupG gd_setupG (fun x => setup_at _ _ _ _)
  have h2 := iter_polyMap roundGs gd_roundGs (.num 1) jE (gd_num 1) gd_jE capP
    (fun l i _ => iter_bound l i)
  have h3 : PolyMap (fun l : List ℕ => l) (fun l : List ℕ => l)
      (fun l => finG.sem (inL l) []) :=
    PolyMap.of_gd finG gd_finG (fun l => rfl)
  refine ((h1.comp h2).comp h3).congr (fun x => ?_)
  obtain ⟨k, occ, P, t⟩ := x
  have hj : jE.sem (inL (stOf occ k (encNats (occ :: serTab (k, P, t))).length (tabToks P t)))
      [] = polarExp occ := by
    rw [sem_jE, inL0]
    simp [stOf]
  have hi : iterOut roundGs (.num 1) jE
      (stOf occ k (encNats (occ :: serTab (k, P, t))).length (tabToks P t)) =
      stOf occ k (encNats (occ :: serTab (k, P, t))).length
        ((tabToks P t).map ((Tk.adv k)^[polarExp occ])) := by
    rw [iterOut, hj]
    exact iter_eq occ k _ P t rfl _ le_rfl
  show finG.sem (inL (iterOut roundGs (.num 1) jE
      (stOf occ k (encNats (occ :: serTab (k, P, t))).length (tabToks P t)))) [] =
    serTab (k, polar k (polarExp occ) P, tabMap (polar k (polarExp occ)) t)
  rw [hi, fin_st, serTab_out, List.flatMap_map]

end B0016.Poly
