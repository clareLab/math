module

public import B0006.Upper
public import B0006.Time
import Mathlib.Tactic.Ring

@[expose] public section

namespace B0006
open Finset Statements

variable {k s n d l : Nat}

theorem PathGrid.variables (p : PathGrid) (hk : 0 < k) :
    p.vertices.card ≤ (blocks (problem p.graph k)).card := by
  let f (i : Nat) := Nat.pair i 0
  have inj : Function.Injective f := fun _ _ he => (Nat.pair_eq_pair.mp he).1
  rw [← card_image_of_injective p.vertices inj]
  apply card_le_card
  intro b hb
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hb
  let A := axiomAt p.graph v
  have ha : A ∈ formula p.graph := mem_insert_of_mem (mem_image_of_mem _ hv)
  have clean : ProperClause A := by
    refine (proper_iff A).mpr ⟨fun i => decide (i ≠ v), ?_⟩
    intro x hx
    rcases mem_insert.mp hx with rfl | pre
    · simp
    · obtain ⟨u, hu, rfl⟩ := mem_image.mp pre
      have ne : u ≠ v := fun e => p.graph.loopless v hv (e ▸ hu)
      simp [ne]
  have free := xor_free (k := k) (B := bits k) (J := blocks (formula p.graph))
    (fun _ _ => by simp [bits, row_card])
  obtain ⟨a, no⟩ := (proper_iff_falsifiable hk (Nat.succ_pos k) (apart k _)
    (fun _ _ => (row_card ..).le) free (fun _ hl => mem_blocks ha hl)).mp clean
  have fail := mt ((xor_substitution k (formula p.graph)) A ha a).mpr no
  push Not at fail
  obtain ⟨C, hC, _⟩ := fail
  have mem : C ∈ problem p.graph k := mem_biUnion.mpr ⟨A, ha, hC⟩
  obtain ⟨T, _, rfl⟩ := mem_image.mp hC
  have used : f v ∈ bitSet (bits k) A :=
    mem_biUnion.mpr ⟨(v, true), mem_insert_self .., mem_image_of_mem _
      (mem_range.mpr (Nat.succ_pos k))⟩
  exact mem_blocks mem (mem_image_of_mem _ used)

def pebbleBound (k s : Nat) := 2 * supportBound k (k+1) s + 1

noncomputable def hardFormula (k s n : Nat) :=
  problem (pathGridOf (pebbleBound k s) n).graph k

def linearFactor (k s : Nat) :=
  let r := 2*pebbleBound k s + 1
  (r + r*r + 1) * axiomSize k

def quadraticFactor (k s : Nat) :=
  let r := 2*pebbleBound k s + 1
  (2*r*r+1) * stepLength k

theorem sizes (hk : 0 < k) (s n : Nat) :
    let Q := hardFormula k s n
    n+1 ≤ Q.card * (3*(k+1)) ∧ Q.card ≤ linearFactor k s * (n+1) ∧
      ∀ C ∈ Q, ProperClause C ∧ C.card ≤ 3*(k+1) := by
  intro Q
  let p := pathGridOf (pebbleBound k s) n
  obtain ⟨sz, width⟩ := p.input_size k
  refine ⟨?_, ?_, width⟩
  · have lower : n+1 ≤ p.vertices.card := by
      rw [PathGrid.size]
      exact (Nat.le_mul_of_pos_left p.b p.r_pos).trans (Nat.le_add_right _ _)
    have h := card_biUnion_le_card_mul Q (fun C => C.image Prod.fst) (3*(k+1))
      (fun C hc => card_image_le.trans (width C hc).2)
    exact lower.trans ((p.variables hk).trans h)
  · apply sz.trans
    unfold linearFactor
    dsimp only
    rw [Nat.mul_right_comm _ (axiomSize k), Nat.add_mul _ 1 (n+1), one_mul]
    exact Nat.mul_le_mul_right _ (Nat.add_le_add (linear_size (pebbleBound k s) n) (by omega))

theorem length_lower (hk : 0 < k) (h : Refutes (hardFormula k s n) k s Semantic d l) :
    n*n < 4*d ∧ d ≤ l := by
  let p := pathGridOf (pebbleBound k s) n
  obtain ⟨t, run, hlen, _⟩ := xor_pebbling_of_refutes (g := p.graph) (B := bits k) hk
    (apart k _) (fun _ _ => row_card ..) h
  exact ⟨(quadratic_lower _ _ _ run).trans_le ((Nat.le_succ t).trans hlen), downloads_le_length h⟩

theorem length_upper_clausal {u : Nat} (hk : 0 < k) (hspace : space k ≤ u) (s n : Nat) :
    ∃ d l, Refutes (hardFormula k s n) k u (Clausal (lineWidth k)) d l ∧
      l ≤ quadraticFactor k s * (n+1)^2 := by
  let p := pathGridOf (pebbleBound k s) n
  obtain ⟨d, l, h, hlen⟩ := p.upper_clausal hk hspace
  refine ⟨d, l, h, hlen.trans ?_⟩
  have crosses : p.h ≤ p.r*(n+1) := by
    simp only [p, pathGridOf, Nat.mul_succ, Nat.succ_mul]
    rw [Nat.mul_comm n]
    omega
  have depth : p.b+1 ≤ 2*(n+1) := by simp only [p, pathGridOf]; omega
  have one : 1 ≤ (n+1)^2 := Nat.one_le_pow _ _ (by omega)
  calc
    _ ≤ (p.r*(n+1)) * (p.r * (2*(n+1) * stepLength k)) + (n+1)^2 * stepLength k :=
      Nat.add_le_add (Nat.mul_le_mul crosses (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ depth)))
        (Nat.le_mul_of_pos_left _ one)
    _ = _ := by
      change _ = (2*p.r*p.r+1) * stepLength k * (n+1)^2
      ring

end B0006
