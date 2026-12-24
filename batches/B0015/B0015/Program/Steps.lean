module

public import B0015.Program.Step
public import B0015.Program.Limit

@[expose] public section

namespace B0015.Poly

open B0015.Statements B0015

def startG (nE gE : Ex) : Gen :=
  .app (pushAll [nE, gE, .num 0, .num 0, .num 0, .num 1, .num 0, .num 0, .num 0])
    (.loop nE (.push (.num 0)))

def stepsE (nE : Ex) : Ex := mulE nE (addE (mulE (.num 2) (widthE (sideE nE))) (.num 1))

def capVal (n goal : ℕ) : ℕ :=
  goal + 16 * (n * Search.width (Search.depth n)) + 16 * n +
    16 * Search.width (Search.depth n) + 16

def capE (nE gE : Ex) : Ex :=
  addE (addE (addE (addE gE (mulE (.num 16) (mulE nE (widthE (sideE nE)))))
    (mulE (.num 16) nE)) (mulE (.num 16) (widthE (sideE nE)))) (.num 16)

theorem sem_startG (nE gE : Ex) (L : ℕ → List ℕ) (β : List ℕ) :
    (startG nE gE).sem L β =
      encCfg (nE.sem L β) (gE.sem L β) (Search.Config.start (nE.sem L β)) := by
  rw [startG, sem_app, sem_pushAll, encCfg]
  congr 1
  show (List.range (nE.sem L β)).flatMap (fun _ => [0]) =
    [] ++ (bits (nE.sem L β) [List.replicate (nE.sem L β) false] ++ [])
  rw [flatMap_single_map, List.nil_append, List.append_nil, bits, List.length_singleton,
    grid_succ, grid_zero, List.nil_append]
  apply List.map_congr_left
  intro i hi
  have hi' : i < nE.sem L β := List.mem_range.mp hi
  simp [wordBit, List.getD_eq_getElem?_getD, hi', bitNat]

theorem sem_stepsE (nE : Ex) (L : ℕ → List ℕ) (β : List ℕ) :
    (stepsE nE).sem L β = Search.steps (nE.sem L β) (Search.depth (nE.sem L β)) := by
  rw [stepsE, sem_mulE, sem_addE, sem_mulE, sem_widthE L β (sem_sideE nE L β), Search.steps]
  rfl

theorem sem_capE (nE gE : Ex) (L : ℕ → List ℕ) (β : List ℕ) :
    (capE nE gE).sem L β = capVal (nE.sem L β) (gE.sem L β) := by
  rw [capE, sem_addE, sem_addE, sem_addE, sem_addE, sem_mulE, sem_mulE, sem_mulE, sem_mulE,
    sem_widthE L β (sem_sideE nE L β), capVal]
  rfl

theorem poly_startG {nE gE : Ex} (hn : nE.PolyBounded) (hg : gE.PolyBounded) :
    (startG nE gE).PolyBounded :=
  poly_app
    (poly_pushAll _ ⟨hn, hg, poly_num 0, poly_num 0, poly_num 0, poly_num 1, poly_num 0, poly_num 0,
      poly_num 0, trivial⟩)
    (poly_loop hn (poly_push (poly_num 0)))

theorem poly_stepsE {nE : Ex} (hn : nE.PolyBounded) : (stepsE nE).PolyBounded :=
  poly_mulE hn (poly_addE (poly_mulE (poly_num 2) (poly_widthE (poly_sideE hn))) (poly_num 1))

theorem poly_capE {nE gE : Ex} (hn : nE.PolyBounded) (hg : gE.PolyBounded) :
    (capE nE gE).PolyBounded :=
  poly_addE (poly_addE (poly_addE (poly_addE hg (poly_mulE (poly_num 16) (poly_mulE hn
    (poly_widthE (poly_sideE hn))))) (poly_mulE (poly_num 16) hn))
    (poly_mulE (poly_num 16) (poly_widthE (poly_sideE hn)))) (poly_num 16)

theorem flag_bounds {n : ℕ} {W : ℕ} {o : Option (List Word × ℕ)}
    (h : ∀ e ∈ o, e.1.length = W ∧ (∀ w ∈ e.1, w.length = n) ∧ e.2 ≤ n) :
    fFlag o ≤ 1 ∧ fRound o ≤ n ∧ (fRows o).length ≤ W := by
  cases o with
  | none => simp [fFlag, fRound, fRows]
  | some e =>
    obtain ⟨h1, -, h3⟩ := h e rfl
    simp [fFlag, fRound, fRows, h1, h3]

theorem encCfg_size {n goal : ℕ} {s : Search.Config} (hs : s.Fits n (Search.depth n)) :
    (encNats (encCfg n goal s)).length ≤ capVal n goal := by
  obtain ⟨h1, h2, h3, h4, -, -, h7⟩ := hs
  obtain ⟨f1, f2, f3⟩ := flag_bounds h7
  have b1 := bits_enc n s.todo
  have b2 := bits_enc n s.kept
  have b3 := bits_enc n (fRows s.found)
  have ht : (encNats (topOf n goal s)).length = n + goal + s.round + s.count +
      s.todo.length + s.kept.length + fFlag s.found + fRound s.found +
      (fRows s.found).length + 9 := by
    rw [encNats_length]
    simp only [topOf, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil]
    omega
  have p1 : s.todo.length * n ≤ 2 * (n * Search.width (Search.depth n)) := by
    calc s.todo.length * n ≤ 2 * Search.width (Search.depth n) * n :=
          Nat.mul_le_mul_right n h3
      _ = 2 * (n * Search.width (Search.depth n)) := by ring
  have p2 : s.kept.length * n ≤ n * Search.width (Search.depth n) := by
    calc s.kept.length * n ≤ Search.width (Search.depth n) * n :=
          Nat.mul_le_mul_right n (le_of_lt h2)
      _ = n * Search.width (Search.depth n) := by ring
  have p3 : (fRows s.found).length * n ≤ n * Search.width (Search.depth n) := by
    calc (fRows s.found).length * n ≤ Search.width (Search.depth n) * n :=
          Nat.mul_le_mul_right n f3
      _ = n * Search.width (Search.depth n) := by ring
  have p4 : s.round * (2 * Search.width (Search.depth n)) ≤
      2 * (n * Search.width (Search.depth n)) := by
    calc s.round * (2 * Search.width (Search.depth n)) ≤
          n * (2 * Search.width (Search.depth n)) := Nat.mul_le_mul_right _ h1
      _ = 2 * (n * Search.width (Search.depth n)) := by ring
  rw [encCfg, encNats_append, encNats_append, encNats_append, List.length_append,
    List.length_append, List.length_append, ht, capVal]
  omega

section Run

variable (R : Ex → Ex → Ex) (l : List ℕ) (ys : List Word)
  (hR : ∀ L : ℕ → List ℕ, L 0 = l →
    ∀ j i β, (R j i).sem L β = bitNat (wordBit (ys.getD (j.sem L β) []) (i.sem L β)))

include hR in
theorem iterG_stepG (n goal c : ℕ) : ∀ k,
    iterG (stepG R) l c (encCfg n goal (Search.Config.start n)) k =
      encCfg n goal ((Search.moveAt n (Search.depth n) ys goal)^[k] (Search.Config.start n))
  | 0 => rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    show (stepG R).sem (twoLists l (iterG (stepG R) l c _ k)) [k, c] = _
    rw [iterG_stepG n goal c k]
    exact sem_stepG R ys (hR _ (by simp [twoLists])) (twoLists_one l _)
      (Search.reachAt_fits goal ys k) [k, c]

include hR in
theorem iterG_cycle (n goal c : ℕ) :
    iterG (stepG R) l c (encCfg n goal (Search.Config.start n))
        (Search.steps n (Search.depth n)) =
      encCfg n goal (Search.cycleAt n (Search.depth n) ys goal) :=
  iterG_stepG R l ys hR n goal c _

include hR in
theorem iterG_size (n goal c k : ℕ) :
    (encNats (iterG (stepG R) l c (encCfg n goal (Search.Config.start n)) k)).length ≤
      capVal n goal := by
  rw [iterG_stepG R l ys hR n goal c k]
  exact encCfg_size (Search.reachAt_fits goal ys k)

end Run

theorem PolyMap.of_moves {X Y : Type} {sx : X → List ℕ} {sy : Y → List ℕ} {f : X → Y}
    (R : Ex → Ex → Ex) (gR : ∀ j i, j.PolyBounded → i.PolyBounded → (R j i).PolyBounded)
    (nE gE : Ex) (o : Gen)
    (hn : nE.PolyBounded) (hg : gE.PolyBounded) (ho : o.PolyBounded) (ys : X → List Word)
    (hR : ∀ x, ∀ L : ℕ → List ℕ, L 0 = sx x →
      ∀ j i β, (R j i).sem L β = bitNat (wordBit ((ys x).getD (j.sem L β) []) (i.sem L β)))
    (hf : ∀ x, o.sem (twoLists (sx x) (encCfg (nE.sem (inL (sx x)) []) (gE.sem (inL (sx x)) [])
        (Search.cycleAt (nE.sem (inL (sx x)) []) (Search.depth (nE.sem (inL (sx x)) []))
          (ys x) (gE.sem (inL (sx x)) []))))
        [capVal (nE.sem (inL (sx x)) []) (gE.sem (inL (sx x)) [])] = sy (f x)) :
    PolyMap sx sy f := by
  refine PolyMap.of_iter_lim (stepsE nE) (capE nE gE) (startG nE gE) (stepG R) o
    (poly_stepsE hn) (poly_capE hn hg) (poly_startG hn hg) (poly_stepG gR) ho ?_ ?_
  · intro x k _
    rw [sem_startG, sem_capE]
    exact iterG_size R (sx x) (ys x) (hR x) _ _ _ k
  · intro x
    rw [← hf x, runG, sem_startG, sem_capE, sem_stepsE,
      iterG_cycle R (sx x) (ys x) (hR x)]

end B0015.Poly
