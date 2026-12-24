module

public import B0015.Program.AuxBits
public import B0015.Indexing.Query

@[expose] public section

namespace B0015.Poly

open B0015.Statements B0015 Polynomial

def catG : List Gen → Gen
  | [] => .nil
  | g :: gs => .app g (catG gs)

def cl3E (x a y b z c : Ex) : Gen :=
  catG [.push (.num 3), .push x, .push a, .push y, .push b, .push z, .push c]

def cl3G (x : Ex) (a : Bool) (y : Ex) (b : Bool) (z : Ex) (c : Bool) : Gen :=
  cl3E x (.num (bitNat a)) y (.num (bitNat b)) z (.num (bitNat c))

def stepGateG (u v w : Ex) : Bool → Gen
  | true => catG [cl3G u true v true w false, cl3G u true v false w true,
      cl3G u false v true w true, cl3G u false v false w false]
  | false => catG [cl3G u false w true v true, cl3G u false w true v false,
      cl3G u true w false v true, cl3G u true w false v false]

def bothG (p a b z : Ex) : Gen :=
  catG [cl3G a false b false z true, cl3G a true b true z false,
    cl3G a false p false z true, cl3G a true p true z false,
    cl3G b false p false z true, cl3G b true p true z false]

def advanceG (p a b z : Ex) : Gen :=
  catG [cl3G a false b false z true, cl3G a true b true z false,
    cl3G a false p true z true, cl3G a true p false z false,
    cl3G b false p true z true, cl3G b true p false z false,
    cl3G p true a false b false, cl3G p false a true b true]

def finishG (p a pad : Ex) : Gen :=
  catG [cl3G a true p true pad true, cl3G a true p true pad false,
    cl3G a false p false pad true, cl3G a false p false pad false]

section Sem

variable (L : ℕ → List ℕ) (β : List ℕ)

theorem sem_catG (gs : List Gen) : (catG gs).sem L β = gs.flatMap fun g => g.sem L β := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
      simp only [catG, Gen.sem, ih, List.flatMap_cons]

theorem sem_cl3E {x a y b z c : Ex} {A B C : Bool} (ha : a.sem L β = bitNat A)
    (hb : b.sem L β = bitNat B) (hc : c.sem L β = bitNat C) :
    (cl3E x a y b z c).sem L β =
      serClause [(x.sem L β, A), (y.sem L β, B), (z.sem L β, C)] := by
  simp only [cl3E, sem_catG, List.flatMap_cons, List.flatMap_nil, Gen.sem, Ex.sem, ha, hb, hc]
  rfl

theorem sem_cl3G (x : Ex) (a : Bool) (y : Ex) (b : Bool) (z : Ex) (c : Bool) :
    (cl3G x a y b z c).sem L β =
      serClause [(x.sem L β, a), (y.sem L β, b), (z.sem L β, c)] :=
  sem_cl3E L β rfl rfl rfl

theorem sem_stepGateG (u v w : Ex) (use : Bool) :
    (stepGateG u v w use).sem L β =
      serClauses (Search.stepGate (u.sem L β) (v.sem L β) (w.sem L β) use) := by
  cases use <;>
  simp only [stepGateG, sem_catG, List.flatMap_cons, List.flatMap_nil, sem_cl3G,
    Search.stepGate, serClauses, List.append_nil] <;> rfl

theorem sem_bothG (p a b z : Ex) :
    (bothG p a b z).sem L β =
      serClauses (Search.both (p.sem L β) (a.sem L β) (b.sem L β) (z.sem L β)) := by
  simp only [bothG, sem_catG, List.flatMap_cons, List.flatMap_nil, sem_cl3G, Search.both,
    serClauses, List.append_nil]

theorem sem_advanceG (p a b z : Ex) :
    (advanceG p a b z).sem L β =
      serClauses (Search.advance (p.sem L β) (a.sem L β) (b.sem L β) (z.sem L β)) := by
  simp only [advanceG, sem_catG, List.flatMap_cons, List.flatMap_nil, sem_cl3G,
    Search.advance, serClauses, List.append_nil]

theorem sem_finishG (p a pad : Ex) :
    (finishG p a pad).sem L β =
      serClauses (Search.finish (p.sem L β) (a.sem L β) (pad.sem L β)) := by
  simp only [finishG, sem_catG, List.flatMap_cons, List.flatMap_nil, sem_cl3G, Search.finish,
    serClauses, List.append_nil]

end Sem

theorem poly_catG {gs : List Gen} (h : ∀ g ∈ gs, g.PolyBounded) : (catG gs).PolyBounded := by
  induction gs with
  | nil => exact poly_nil
  | cons g gs ih =>
      exact poly_app (h g List.mem_cons_self) (ih fun g' hg => h g' (List.mem_cons_of_mem g hg))

theorem poly_cl3E {x a y b z c : Ex} (hx : x.PolyBounded) (ha : a.PolyBounded) (hy : y.PolyBounded)
    (hb : b.PolyBounded)
    (hz : z.PolyBounded) (hc : c.PolyBounded) : (cl3E x a y b z c).PolyBounded := by
  unfold cl3E
  refine poly_catG ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro g (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  all_goals first
    | exact poly_push (poly_num _)
    | exact poly_push hx
    | exact poly_push ha
    | exact poly_push hy
    | exact poly_push hb
    | exact poly_push hz
    | exact poly_push hc

theorem poly_cl3G {x y z : Ex} (hx : x.PolyBounded) (hy : y.PolyBounded) (hz : z.PolyBounded)
    (a b c : Bool) :
    (cl3G x a y b z c).PolyBounded :=
  poly_cl3E hx (poly_num _) hy (poly_num _) hz (poly_num _)

theorem poly_stepGateG {u v w : Ex} (hu : u.PolyBounded) (hv : v.PolyBounded) (hw : w.PolyBounded)
    (use : Bool) :
    (stepGateG u v w use).PolyBounded := by
  cases use <;>
  · refine poly_catG ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro g (rfl | rfl | rfl | rfl)
    all_goals first
      | exact poly_cl3G hu hv hw _ _ _
      | exact poly_cl3G hu hw hv _ _ _

theorem poly_bothG {p a b z : Ex} (hp : p.PolyBounded) (ha : a.PolyBounded) (hb : b.PolyBounded)
    (hz : z.PolyBounded) :
    (bothG p a b z).PolyBounded := by
  refine poly_catG ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro g (rfl | rfl | rfl | rfl | rfl | rfl)
  all_goals first
    | exact poly_cl3G ha hb hz _ _ _
    | exact poly_cl3G ha hp hz _ _ _
    | exact poly_cl3G hb hp hz _ _ _

theorem poly_advanceG {p a b z : Ex} (hp : p.PolyBounded) (ha : a.PolyBounded) (hb : b.PolyBounded)
    (hz : z.PolyBounded) :
    (advanceG p a b z).PolyBounded := by
  refine poly_catG ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro g (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  all_goals first
    | exact poly_cl3G ha hb hz _ _ _
    | exact poly_cl3G ha hp hz _ _ _
    | exact poly_cl3G hb hp hz _ _ _
    | exact poly_cl3G hp ha hb _ _ _

theorem poly_finishG {p a pad : Ex} (hp : p.PolyBounded) (ha : a.PolyBounded)
    (hpad : pad.PolyBounded) :
    (finishG p a pad).PolyBounded := by
  refine poly_catG ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro g (rfl | rfl | rfl | rfl)
  all_goals exact poly_cl3G ha hp hpad _ _ _

end B0015.Poly
