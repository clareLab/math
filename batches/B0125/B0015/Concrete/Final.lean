module

public import B0015.Concrete.Steps
public import B0015.Algorithm.Search

@[expose] public section

namespace B0015.Search

open B0015.Statements

def nextAt (G : CNF) (ys : List Word) : Option CNF :=
  ((cycleAt (varCount G) (depth (varCount G)) ys ys.length).found).map
    fun e => queryAt (varCount G) (depth (varCount G)) G (rowsAt e.1) e.2

def outAt (G : CNF) (ys : List Word) : Option Word :=
  (cycleAt (varCount G) (depth (varCount G)) ys ys.length).kept.find?
    fun w => holds (wordBit w) G

theorem plain_formula (G : CNF) : plain (formula G) = G :=
  round_trip (bounded_varCount G)

theorem query_eq (G : CNF) (ys : List Word) : query G ys = nextAt G ys := by
  unfold query nextAt
  rw [cycleAt_eq, found_toConfig, Option.map_map]
  congr 1
  funext e
  rw [Function.comp_apply, queryCNF_tableRows, plain_formula]

theorem output_eq (G : CNF) (ys : List Word) : output G ys = outAt G ys := by
  have pred : (fun w : Word => holds (wordBit w) G) ∘ List.ofFn = accepts (formula G) := by
    funext x
    exact formula_wordBit G x
  unfold output outAt
  rw [cycleAt_eq, kept_toConfig, List.find?_map, pred]

theorem machine_nextAt (G : CNF) (ys : List Word) : machine.next G ys = nextAt G ys :=
  query_eq G ys

theorem machine_outAt (G : CNF) (ys : List Word) : machine.out G ys = outAt G ys :=
  output_eq G ys

end B0015.Search
