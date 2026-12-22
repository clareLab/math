module

public import B0013.WideEmit

@[expose] public section

namespace B0013.Wide
open Statements Finset

open Numbered

variable {h m n : Nat} {A : Type}

def degree (h : Nat) := (h+1)*h+1

def rowCount (h m : Nat) :=
  (1 + h*(h+1)) * (1+(1+m)) +
    ((1 + h*(1+((h+1)*(1+(1+m+m)) + m^(h+1)))) +
      (m + m^degree h * 3))

theorem keys (h m : Nat) : size (TermIndex h m) = m ^ degree h := by
  change m * (m^(h+1))^h = _
  rw [← pow_mul, degree, pow_succ']

theorem terminals (h m : Nat) :
    size (XVar h m) + size (VVar h m) =
      (1+h*(h+1)) * (m+(m+1)) + ((m+1) + h*(1 + (h+1)*(1+(m+(m+1))))) := rfl

theorem SizeBound.rows {J : Type} [Numbered J] {d : Nat} {f : J → Rows A}
    (p : ∀ i, SizeBound d (f i) 1) : SizeBound d (each J f) (size J) := by
  simpa only [mul_one] using SizeBound.loop p

theorem chain_size (pos : 0 < h) (c : Address.SelectorVar m → A) :
    SizeBound (h+2) (chainRows c) (1+m) := by
  unfold chainRows
  apply SizeBound.and (SizeBound.row (by simp))
  apply SizeBound.rows
  exact fun _ => SizeBound.row (by simp; omega)

theorem table_size (pos : 0 < h) (t : Fin h) :
    SizeBound (h+2) (tableRows (m := m) (n := n) t)
      (1 + ((h+1)*(1+(1+m+m)) + m^(h+1))) := by
  unfold tableRows
  refine SizeBound.and (SizeBound.row ?_) (SizeBound.and (SizeBound.loop (n := 1+(1+m+m)) ?_)
    (SizeBound.rows ?_))
  · simp [anyOf, show size (Fin (h+1)) = h+1 from rfl]
  · intro j
    unfold witnessRows
    refine SizeBound.and (SizeBound.row (by simp)) (SizeBound.and (chain_size pos _) ?_)
    apply SizeBound.rows
    exact fun _ => SizeBound.row (by simp; omega)
  intro z
  exact SizeBound.row (by simp [anyOf, show size (Fin (h+1)) = h+1 from rfl])

theorem emit_size (pos : 0 < h) (F : ThreeDNF h m n) :
    SizeBound (h+2) (emit F) (rowCount h m) := by
  unfold emit rowCount
  refine SizeBound.and ?_ (SizeBound.and ?_ (SizeBound.and ?_ ?_))
  · unfold startRows
    apply SizeBound.loop
    exact fun _ => SizeBound.and (SizeBound.row (by simp)) (chain_size pos _)
  · unfold guardRows
    apply SizeBound.and (SizeBound.row (by simp [anyOf, show size (Fin h) = h from rfl]))
    exact SizeBound.loop (table_size pos)
  · unfold groupRows
    apply SizeBound.rows
    exact fun _ => SizeBound.row (by simp; omega)
  rw [← keys]
  unfold dataRows
  apply SizeBound.loop (n := 3)
  intro z
  apply SizeBound.rows
  intro j
  exact SizeBound.row (by simp [anyOf, show size (Fin h) = h from rfl])

end B0013.Wide
