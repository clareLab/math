module

public import B0009.SpaceProduct
import Mathlib.Tactic.Ring

@[expose] public section

open B0009.Statements

namespace B0009.Pebbling.Repeated.Bounds
open Finset Resolution Replay Batch

def threshold (k : Nat) := capacity k (slots 1)
def factor (k : Nat) := 14 * threshold k * charge k

variable {r n s k d l : Nat} {hr : 0 < r} {hn : 0 < n}

theorem threshold_pos (k : Nat) : 0 < threshold k := Nat.succ_pos _

theorem slots_fit {w : Nat} (hw : 0 < w) : capacity k (slots w) ≤ w * threshold k := by
  have a := Nat.le_mul_of_pos_left (2 * support k + 1) hw
  have b := Nat.mul_le_mul_right (axiomCost k) (show 2*w+2+4 ≤ w * (2*1+2+4) by omega)
  rw [threshold, capacity, capacity, Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc w]
  unfold slots
  rw [Nat.mul_add w, Nat.mul_one] at a
  omega

theorem upper (tall : s ≤ n) (room : threshold k ≤ s) :
    ∃ d l, Refutes (problem (shape r n hr hn).graph k) 1 s Syntax d l ∧
      s*l ≤ factor k * (r*n*n) := by
  let w := s / threshold k
  let q := n / w + 1
  let p := shape r n hr hn
  have hw : 0 < w := (Nat.le_div_iff_mul_le (threshold_pos k)).mpr (by simpa using room)
  have ws : w * threshold k ≤ s := Nat.div_mul_le_self ..
  have le : w ≤ n := (Nat.le_mul_of_pos_right _ (threshold_pos k)).trans (ws.trans tall)
  have cover : p.h ≤ q*w := by
    have a := Nat.mod_add_div n w
    have b := Nat.mod_lt n hw
    change n ≤ _
    rw [show q*w = w*(n/w) + w by rw [Nat.mul_comm, Nat.mul_add, Nat.mul_one]]
    omega
  have qsize : q*w ≤ 2*n := by
    have a := Nat.div_mul_le_self n w
    unfold q
    rw [Nat.succ_mul]
    omega
  have ceiling : s ≤ 2*w*threshold k := by
    have a := Nat.mod_add_div s (threshold k)
    have b := Nat.mod_lt s (threshold_pos k)
    have c := Nat.le_mul_of_pos_right (threshold k) hw
    rw [Nat.mul_assoc, Nat.mul_comm w]
    unfold w at *
    omega
  have batch : batchCost p w ≤ 3*(r*n) := by
    have a := Nat.mul_le_mul_left r le
    have b := Nat.le_mul_of_pos_left n hr
    change r*(n+w)+w ≤ _
    rw [Nat.mul_add]
    omega
  have main : w * (q * batchCost p w + 1) ≤ 7 * (r*n*n) := by
    have extra : w ≤ r*n*n := le.trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos hr hn))
    have step := Nat.mul_le_mul qsize batch
    calc
      _ = q*w * batchCost p w + w := by ring
      _ ≤ 2*n * (3*(r*n)) + r*n*n := Nat.add_le_add step extra
      _ = _ := by ring
  obtain ⟨d, l, path, bound⟩ := refute p k w q cover
  refine ⟨d, l, raise_bounds ((slots_fit hw).trans ws) le_rfl path, ?_⟩
  calc
    _ ≤ 2*w*threshold k * ((q * batchCost p w + 1) * charge k) := Nat.mul_le_mul ceiling bound
    _ = (2 * threshold k * charge k) * (w * (q * batchCost p w + 1)) := by ring
    _ ≤ (2 * threshold k * charge k) * (7 * (r*n*n)) := Nat.mul_le_mul_left _ main
    _ = _ := by unfold factor; ring

theorem fast (k : Nat) (hr : 0 < r) (hn : 0 < n) :
    ∃ d l, Refutes (problem (shape r n hr hn).graph k) 1 (r * threshold k) Syntax d l ∧
      l ≤ (2*r*n+1) * charge k := by
  obtain ⟨d, l, h, bound⟩ := cached (shape r n hr hn) k
  have le : capacity k (r+1) ≤ capacity k (slots r) := by
    unfold capacity
    have := Nat.mul_le_mul_right (axiomCost k) (show r+1+4 ≤ slots r+4 by unfold slots; omega)
    omega
  rw [size] at bound
  exact ⟨d, l, raise_bounds (le.trans (slots_fit hr)) le_rfl h, bound⟩

theorem dimensions (hk : 0 < k) (hr : 0 < r) (hn : 0 < n) :
    let Q := problem (shape r n hr hn).graph k
    2*r*n ≤ Q.card * lineWidth k ∧ Q.card ≤ (2*r*n+1) * axiomCost k ∧
    ∀ A ∈ Q, ProperClause A ∧ A.card ≤ lineWidth k := by
  intro Q
  let p := shape r n hr hn
  obtain ⟨count, width⟩ := p.input_size k
  rw [← size hr hn]
  have span := card_biUnion_le_card_mul Q (fun C => C.image Prod.fst) (lineWidth k)
    (fun C hc => card_image_le.trans (width C hc).2)
  exact ⟨(p.variables hk).trans span, count, width⟩

end B0009.Pebbling.Repeated.Bounds
