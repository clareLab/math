module

public import B0015.Gadgets.Parity
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Rat.Defs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

namespace B0015.Search

open B0015.Statements Finset

variable {ι : Type} {N : ℕ} (e : ι ≃ Fin N)

def number (F : Formula ι) : CNF :=
  F.map (List.map fun l => ((e l.1).val, l.2))

def restrict (a : Assignment) : ι → Bool := fun i => a (e i).val

def liftBits (x : ι → Bool) : Assignment :=
  fun i => if h : i < N then x (e.symm ⟨i, h⟩) else false

@[simp] theorem restrict_lift (x : ι → Bool) : restrict e (liftBits e x) = x := by
  funext i
  simp [restrict, liftBits]

theorem eval_number (F : Formula ι) (a : Assignment) :
    eval (number e F) a = accepts F (restrict e a) := by
  simp [number, eval, accepts, List.all_map, List.any_map, Function.comp_def]
  rfl

theorem number_sat_iff (F : Formula ι) :
    Satisfiable (number e F) ↔ ∃ x, accepts F x = true := by
  constructor
  · rintro ⟨a, ok⟩
    exact ⟨restrict e a, (eval_number e F a).symm.trans ok⟩
  · rintro ⟨x, ok⟩
    exact ⟨liftBits e x, by rwa [eval_number, restrict_lift]⟩

theorem number_exact {F : Formula ι} (h : Exact F) : Exact (number e F) := by
  intro c hc
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
  obtain ⟨len, nd⟩ := h d hd
  refine ⟨(List.length_map _).trans len, ?_⟩
  have inj : Function.Injective (fun i => (e i).val) :=
    fun _ _ eq => e.injective (Fin.ext eq)
  simpa only [List.map_map, Function.comp_def] using nd.map inj

theorem number_scope (F : Formula ι) (full : ∀ i, Occurs F i) :
    ((number e F).flatten.map Prod.fst).toFinset = Finset.range N := by
  have eq : (number e F).flatten.map Prod.fst =
      (F.flatten.map Prod.fst).map (fun i => (e i).val) := by
    rw [number, ← List.map_flatten, List.map_map, List.map_map]
    rfl
  ext j
  rw [eq, List.mem_toFinset, List.mem_map, Finset.mem_range]
  constructor
  · rintro ⟨i, _, rfl⟩
    exact (e i).isLt
  · exact fun hj => ⟨e.symm ⟨j,hj⟩, full _, by simp⟩

theorem number_hamming [Fintype ι] (a b : Assignment) :
    (Finset.univ.filter fun i => restrict e a i ≠ restrict e b i).card =
      ((Finset.range N).filter fun j => a j ≠ b j).card := by
  refine Finset.card_bij (fun i _ => (e i).val) ?_ ?_ ?_
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (e i).isLt, (Finset.mem_filter.mp hi).2⟩
  · exact fun _ _ _ _ eq => e.injective (Fin.ext eq)
  · intro j hj
    obtain ⟨mem, ne⟩ := Finset.mem_filter.mp hj
    refine ⟨e.symm ⟨j, Finset.mem_range.mp mem⟩, ?_, by simp⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [restrict] using ne⟩

def agreement (a b : Bool) : ℚ := if a = b then 1 else -1

def HalfRadiusAt (guess : CNF → Assignment) : Prop :=
  ∀ (N : ℕ) (f : CNF), Exact f → (f.flatten.map Prod.fst).toFinset = range N →
    Satisfiable f →
      ∃ y, eval f y = true ∧ ((range N).filter fun j => guess f j ≠ y j).card ≤ N / 2

def binary (b : ℕ) : Vec b ≃ Fin (2 ^ b) :=
  ((Equiv.refl (Fin b)).arrowCongr finTwoEquiv.symm).trans finFunctionFinEquiv

def join {A B : Type} {a b : ℕ} (f : A ≃ Fin a) (g : B ≃ Fin b) :
    A ⊕ B ≃ Fin (a+b) := (Equiv.sumCongr f g).trans finSumFinEquiv

end B0015.Search
