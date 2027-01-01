module

public import B0206.Base.Definitions
public import Mathlib.Tactic.Module

@[expose] public section

namespace B0206.Base

theorem sum_fun_fin_one {M X : Type*} [AddCommMonoid M] [Fintype X] (T : (Fin 1 → X) → M) :
    ∑ e, T e = ∑ x, T fun _ => x :=
  ((Equiv.funUnique (Fin 1) X).symm.sum_comp T).symm

theorem sum_fun_fin_two {M X : Type*} [AddCommMonoid M] [Fintype X] (T : (Fin 2 → X) → M) :
    ∑ e, T e = ∑ x : X × X, T ![x.1, x.2] :=
  ((piFinTwoEquiv fun _ => X).symm.sum_comp T).symm

theorem bchProduct_two {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] (a b : 𝔤) :
    bchProduct 2 a b = a + b + (1 / 2 : ℝ) • ⁅a, b⁆ := by
  have hba : ⁅b, a⁆ = -⁅a, b⁆ := (lie_skew b a).symm
  unfold bchProduct
  rw [Finset.sum_range_succ, Finset.sum_range_one, sum_fun_fin_one, sum_fun_fin_two]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [dynkinWord, rightNormedBracket, List.ofFn_succ]
  rw [hba]
  module

theorem rightNormedBracket_eq_zero {𝔤 : Type*} [LieRing 𝔤] {a b : 𝔤} (hab : ⁅a, b⁆ = 0) :
    ∀ l : List 𝔤, (∀ x ∈ l, x = a ∨ x = b) → 2 ≤ l.length → rightNormedBracket l = 0
  | [], _, h => absurd h (by simp)
  | [_], _, h => absurd h (by simp)
  | [x, y], hl, _ => by
    have hba : ⁅b, a⁆ = 0 := by rw [← lie_skew, hab, neg_zero]
    show ⁅x, y⁆ = 0
    rcases hl x (by simp) with rfl | rfl <;> rcases hl y (by simp) with rfl | rfl <;>
      simp [hab, hba]
  | x :: y :: z :: l, hl, _ => by
    show ⁅x, rightNormedBracket (y :: z :: l)⁆ = 0
    rw [rightNormedBracket_eq_zero hab (y :: z :: l)
      (fun w hw => hl w (List.mem_cons_of_mem _ hw)) (by simp), lie_zero]

theorem mem_dynkinWord {𝔤 : Type*} {n s : ℕ} (a b : 𝔤) (e : Fin n → Fin (s + 1) × Fin (s + 1))
    {x : 𝔤} (hx : x ∈ dynkinWord a b e) : x = a ∨ x = b := by
  obtain ⟨l, hl, hxl⟩ := List.mem_flatten.1 hx
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hl
  rcases List.mem_append.1 hxl with h | h
  · exact Or.inl (List.eq_of_mem_replicate h)
  · exact Or.inr (List.eq_of_mem_replicate h)

theorem length_dynkinWord {𝔤 : Type*} {n s : ℕ} (a b : 𝔤)
    (e : Fin n → Fin (s + 1) × Fin (s + 1)) :
    (dynkinWord a b e).length = ∑ i, (((e i).1 : ℕ) + (e i).2) := by
  simp [dynkinWord, List.sum_ofFn, List.map_ofFn]

theorem bchProduct_of_lie_eq_zero {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] (s : ℕ) {a b : 𝔤}
    (hab : ⁅a, b⁆ = 0) : bchProduct (s + 1) a b = a + b := by
  unfold bchProduct
  rw [Finset.sum_eq_single 0 ?vanish (fun h => absurd (Finset.mem_range.2 (Nat.succ_pos s)) h)]
  case vanish =>
    intro n _ hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    refine Finset.sum_eq_zero fun e _ => ?_
    split_ifs with hc
    · rw [rightNormedBracket_eq_zero hab _ (fun x hx => mem_dynkinWord a b e hx), smul_zero]
      rw [length_dynkinWord]
      calc 2 ≤ ∑ _i : Fin (m.succ + 1), 1 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
            omega
        _ ≤ ∑ i, (((e i).1 : ℕ) + (e i).2) := Finset.sum_le_sum fun i _ => hc.1 i
    · rfl
  rw [sum_fun_fin_one, Finset.sum_eq_add ((1 : Fin (s + 1 + 1)), (0 : Fin (s + 1 + 1))) (0, 1)
    (by simp) ?others (fun h => absurd (Finset.mem_univ _) h)
    (fun h => absurd (Finset.mem_univ _) h)]
  case others =>
    rintro ⟨i, j⟩ - ⟨h1, h2⟩
    beta_reduce
    split_ifs with hc
    · rw [rightNormedBracket_eq_zero hab _ (fun x hx => mem_dynkinWord a b _ hx), smul_zero]
      rw [length_dynkinWord]
      have hpos := hc.1 0
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        at hpos ⊢
      by_contra hlt
      have hsum : (i : ℕ) + j = 1 := by omega
      rcases Nat.add_eq_one_iff.1 hsum with ⟨hi, hj⟩ | ⟨hi, hj⟩
      · exact h2 (Prod.ext (Fin.ext (by simpa using hi)) (Fin.ext (by simpa using hj)))
      · exact h1 (Prod.ext (Fin.ext (by simpa using hi)) (Fin.ext (by simpa using hj)))
    · rfl
  simp [dynkinWord, rightNormedBracket, List.ofFn_succ]

theorem bchProduct_zero_right {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] (s : ℕ) (a : 𝔤) :
    bchProduct (s + 1) a 0 = a := by
  rw [bchProduct_of_lie_eq_zero s (lie_zero a), add_zero]

theorem bchProduct_zero_left {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] (s : ℕ) (b : 𝔤) :
    bchProduct (s + 1) 0 b = b := by
  rw [bchProduct_of_lie_eq_zero s (zero_lie b), zero_add]

theorem bchProduct_smul_smul {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] (s : ℕ) (t u : ℝ)
    (v : 𝔤) : bchProduct (s + 1) (t • v) (u • v) = (t + u) • v := by
  rw [bchProduct_of_lie_eq_zero s (by rw [smul_lie, lie_smul, lie_self, smul_zero, smul_zero]),
    add_smul]

end B0206.Base
