module

public import B0190.Pictures.CellOrders
public import B0190.Pictures.Relators

@[expose] public section

namespace B0190.Statements.Diagram

variable {α H : Type*} [Group H] {P : Presentation α} {G : α → Type*} {a b : List α}
  {Δ : Diagram P G a b} {S : Finset (Fin Δ.cells)} {l r : List (Fin Δ.cells)}
  {L : H → ℝ} {ε : ℝ} (f : Finset (Fin Δ.cells) → Fin Δ.cells → H)

def orderProduct {n : ℕ} (u : Finset (Fin n) → Fin n → H) :
    Finset (Fin n) → List (Fin n) → H
  | _, [] => 1
  | S, i :: l => u S i * orderProduct u (insert i S) l

theorem Exchanges.estimate {n : ℕ} (h : Δ.Exchanges S l r n) (hs : Δ.IsCut S)
    (hl : IsInvariantLength L)
    (hf : ∀ T, Δ.IsCut T → ∀ i j, Δ.Ready T i → Δ.Ready T j → i ≠ j →
      L (f T i * f (insert i T) j * (f T j * f (insert j T) i)⁻¹) ≤ ε) :
    L (orderProduct f S l * (orderProduct f S r)⁻¹) ≤ (n : ℝ) * ε := by
  induction h with
  | refl => simp [hl.one]
  | @cons T i l r n hi _ ih =>
    rw [orderProduct, orderProduct, mul_inv_rev, ← mul_assoc, mul_assoc (f T i), hl.conj]
    exact ih (hs.insert hi)
  | @swap T i j m hi hj hn _ =>
    simp only [orderProduct, Finset.insert_comm i j T, ← mul_assoc, Nat.cast_one, one_mul]
    rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel_right]
    exact hf T hs i j hi hj hn
  | @trans T l m r n k _ _ ih ij =>
    rw [Nat.cast_add, add_mul]
    have hb := (hl.mul (orderProduct f T l * (orderProduct f T m)⁻¹)
      (orderProduct f T m * (orderProduct f T r)⁻¹)).trans (add_le_add (ih hs) (ij hs))
    rwa [mul_assoc, inv_mul_cancel_left] at hb

theorem CellOrder.estimate (hl : Δ.CellOrder S l) (hr : Δ.CellOrder S r) (hs : Δ.IsCut S)
    (hL : IsInvariantLength L) (he : 0 ≤ ε)
    (hf : ∀ T, Δ.IsCut T → ∀ i j, Δ.Ready T i → Δ.Ready T j → i ≠ j →
      L (f T i * f (insert i T) j * (f T j * f (insert j T) i)⁻¹) ≤ ε) :
    L (orderProduct f S l * (orderProduct f S r)⁻¹) ≤
      ((r.length * (r.length - 1) / 2 : ℕ) : ℝ) * ε := by
  obtain ⟨n, hn, hb⟩ := hl.exchanges hr
  have hc : n ≤ r.length * (r.length - 1) / 2 := by omega
  exact (hn.estimate f hs hL hf).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) he)

end B0190.Statements.Diagram
