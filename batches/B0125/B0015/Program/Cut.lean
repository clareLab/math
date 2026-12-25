module

public import B0015.Program.Words

@[expose] public section

namespace B0015.Poly

open B0015.Statements B0015

def cutBaseE : Ex := wbaseE 0 (.num 0)

def cutCountE : Ex := wcountE 0 cutBaseE

def cutEndE : Ex := wendE 0 cutBaseE

def cutReadE (j i : Ex) : Ex := tableWordBitE 0 cutBaseE cutEndE j i

def cutOffsetG : Gen :=
  .lett cutBaseE (.loop (.get 0 (.bv 0)) (.push (roffE 0 (.bv 1) (.bv 0))))

def fullSer (x : CNF × List Word) : List ℕ :=
  serCNF x.1 ++ serWords x.2 ++ offsets (serCNF x.1).length x.2

section Sem

variable {L : ℕ → List ℕ} {G : CNF} {ys : List Word} {post : List ℕ} {β : List ℕ}

theorem cutBaseE_sem (hL : L 0 = serCNF G ++ serWords ys ++ post) :
    cutBaseE.sem L β = (serCNF G).length := by
  have h' : L 0 = [] ++ serCNF G ++ serWords ys ++ post := by rw [hL, List.nil_append]
  rw [cutBaseE, wbaseE_sem (b := .num 0) h' rfl, List.nil_append]

theorem cutCountE_sem (hL : L 0 = serCNF G ++ serWords ys ++ post) :
    cutCountE.sem L β = ys.length :=
  wcountE_sem hL (cutBaseE_sem hL)

theorem cutEndE_sem (hL : L 0 = serCNF G ++ serWords ys ++ post) :
    cutEndE.sem L β = (serCNF G).length + (serWords ys).length :=
  wendE_sem hL (cutBaseE_sem hL)

theorem cutReadE_sem
    (hL : L 0 = serCNF G ++ serWords ys ++ offsets (serCNF G).length ys ++ post) (j i : Ex) :
    (cutReadE j i).sem L β = bitNat (wordBit (ys.getD (j.sem L β) []) (i.sem L β)) := by
  have hL' : L 0 = serCNF G ++ serWords ys ++ (offsets (serCNF G).length ys ++ post) := by
    rw [hL, List.append_assoc (serCNF G ++ serWords ys)]
  exact tableWordBitE_sem hL (cutBaseE_sem hL') (cutEndE_sem hL') j i

end Sem

theorem cutOffsetG_sem (G : CNF) (ys : List Word) :
    cutOffsetG.sem (inL (serCNF G ++ serWords ys)) [] = offsets (serCNF G).length ys := by
  have hL : inL (serCNF G ++ serWords ys) 0 = serCNF G ++ serWords ys ++ [] := by simp [inL]
  simp only [cutOffsetG, Gen.sem, Ex.sem, List.getD_cons_zero, cutBaseE_sem hL]
  rw [hL, wlay_count]
  refine (flatMap_single_map _ _).trans ?_
  unfold offsets
  refine List.map_congr_left (fun j hj => ?_)
  rw [List.mem_range] at hj
  rw [roffE_sem (s := .bv 1) (β := [j, (serCNF G).length]) hL rfl (.bv 0) hj.le]
  rfl

theorem poly_cutBaseE : cutBaseE.PolyBounded := poly_wbaseE 0 (poly_num 0)

theorem poly_cutCountE : cutCountE.PolyBounded := poly_wcountE 0 poly_cutBaseE

theorem poly_cutEndE : cutEndE.PolyBounded := poly_wendE 0 poly_cutBaseE

theorem poly_cutReadE {j i : Ex} (hj : j.PolyBounded) (hi : i.PolyBounded) :
    (cutReadE j i).PolyBounded :=
  poly_tableWordBitE 0 poly_cutBaseE poly_cutEndE hj hi

theorem poly_cutOffsetG : cutOffsetG.PolyBounded :=
  poly_lett poly_cutBaseE
    (poly_loop (poly_get 0 (poly_bv 0)) (poly_push (poly_roffE 0 (poly_bv 1) (poly_bv 0))))

theorem polyMap_cutOffsets :
    PolyMap (fun x : CNF × List Word => serCNF x.1 ++ serWords x.2) id
      (fun x => offsets (serCNF x.1).length x.2) :=
  PolyMap.of_poly cutOffsetG poly_cutOffsetG (fun x => cutOffsetG_sem x.1 x.2)

theorem polyMap_cut :
    PolyMap (fun x : CNF × List Word => serCNF x.1 ++ serWords x.2) fullSer id :=
  PolyMap.congr (PolyMap.pair PolyMap.id' polyMap_cutOffsets) (fun _ => rfl)

end B0015.Poly
