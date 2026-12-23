module

public import B0059.Basic.Matrix

@[expose] public section

namespace B0059

open Matrix Statements

noncomputable section

def zeroSwapMap (d k : ℕ) (q : TensorIndex d k × TensorIndex d k) :
    TensorIndex d k × TensorIndex d k :=
  (fun c => (zeroSwap d (q.1 c, q.2 c)).1, fun c => (zeroSwap d (q.1 c, q.2 c)).2)

def origin (d k : ℕ) : TensorIndex d k := fun _ => 0

def msgs (d k : ℕ) : Finset (TensorIndex d k) := Fintype.piFinset fun _ => Finset.univ.erase 0

theorem zeroSwapPower_eq (d k : ℕ) :
    zeroSwapPower d k = fun p q => if p = zeroSwapMap d k q then 1 else 0 := by
  funext p q
  simp only [zeroSwapPower]
  rw [Fintype.prod_boole]
  by_cases h : p = zeroSwapMap d k q
  · rw [ite_eq_left h, ite_eq_left]
    intro c
    rw [h]
    rfl
  · rw [ite_eq_right h, ite_eq_right]
    intro hc
    apply h
    exact Prod.ext (funext fun c => congrArg Prod.fst (hc c))
      (funext fun c => congrArg Prod.snd (hc c))

theorem zeroSwapMap_origin {d k : ℕ} (y : TensorIndex d k) :
    zeroSwapMap d k (origin d k, y) = (y, origin d k) := by
  refine Prod.ext (funext fun c => ?_) (funext fun c => ?_) <;>
    simp [zeroSwapMap, zeroSwap, origin]

theorem card_msgs (d k : ℕ) : (msgs d k).card = d ^ k := by
  simp [msgs, Fintype.card_piFinset, Finset.card_erase_of_mem]

end

end B0059
