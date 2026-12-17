module

public import B0013.WideEmit

@[expose] public section

namespace B0013.Wide
open Statements Finset

open Numbered

variable {h m n : Nat} {A : Type}

def degree (h : Nat) := (h+1)*h+1

def price (h m : Nat) :=
  (1 + h*(h+1)) * (1+(1+m)) +
    ((1 + h*(1+((h+1)*(1+(1+m+m)) + m^(h+1)))) +
      (m + m^degree h * 3))

theorem keys (h m : Nat) : size (Key h m) = m ^ degree h := by
  change m * (m^(h+1))^h = _
  rw [← pow_mul, degree, pow_succ']

theorem terminals (h m : Nat) :
    size (Choice h m) + size (Proof h m) =
      (1+h*(h+1)) * (m+(m+1)) + ((m+1) + h*(1 + (h+1)*(1+(m+(m+1))))) := rfl

theorem Cost.rows {J : Type} [Numbered J] {d : Nat} {f : J → Rows A}
    (p : ∀ i, Cost d (f i) 1) : Cost d (each J f) (size J) := by
  simpa only [mul_one] using Cost.loop p

theorem chain_cost (pos : 0 < h) (c : Address.Track m → A) :
    Cost (h+2) (chainRows c) (1+m) := by
  unfold chainRows
  apply Cost.and (Cost.row (by simp))
  apply Cost.rows
  exact fun _ => Cost.row (by simp; omega)

theorem table_cost (pos : 0 < h) (t : Fin h) :
    Cost (h+2) (tableRows (m := m) (n := n) t)
      (1 + ((h+1)*(1+(1+m+m)) + m^(h+1))) := by
  unfold tableRows
  refine Cost.and (Cost.row ?_) (Cost.and (Cost.loop (n := 1+(1+m+m)) ?_)
    (Cost.rows ?_))
  · simp [anyOf, show size (Fin (h+1)) = h+1 from rfl]
  · intro j
    unfold witnessRows
    refine Cost.and (Cost.row (by simp)) (Cost.and (chain_cost pos _) ?_)
    apply Cost.rows
    exact fun _ => Cost.row (by simp; omega)
  intro z
  exact Cost.row (by simp [anyOf, show size (Fin (h+1)) = h+1 from rfl])

theorem emit_cost (pos : 0 < h) (F : Payload h m n) :
    Cost (h+2) (emit F) (price h m) := by
  unfold emit price
  refine Cost.and ?_ (Cost.and ?_ (Cost.and ?_ ?_))
  · unfold startRows
    apply Cost.loop
    exact fun _ => Cost.and (Cost.row (by simp)) (chain_cost pos _)
  · unfold guardRows
    apply Cost.and (Cost.row (by simp [anyOf, show size (Fin h) = h from rfl]))
    exact Cost.loop (table_cost pos)
  · unfold groupRows
    apply Cost.rows
    exact fun _ => Cost.row (by simp; omega)
  rw [← keys]
  unfold dataRows
  apply Cost.loop (n := 3)
  intro z
  apply Cost.rows
  intro j
  exact Cost.row (by simp [anyOf, show size (Fin h) = h from rfl])

end B0013.Wide
