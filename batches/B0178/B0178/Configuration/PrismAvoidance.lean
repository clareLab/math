module

public import B0178.Configuration.Horizontal
public import B0178.Configuration.PrismCardinality

@[expose] public section

namespace B0178

open PrismPoint

variable {N l : ℕ} {K : Type} [Field K]

def AvoidsSparseZeros (l : ℕ) (t : PrismParam N → K) : Prop :=
  ∀ x y z : PrismPoint N l, HasSparseZeros l
    (prismValue (K := K) x - (prismValue z - prismValue y)) →
      prismValue x t ≠ prismValue z t - prismValue y t

structure IsPrismAssignment (l : ℕ) (t : PrismParam N → K) : Prop where
  prime : l.Prime
  dvd : ringChar K ∣ N
  roots : ∀ i, t i ^ l = 1 ∧ t i ≠ 1
  avoids : AvoidsSparseZeros l t

theorem exists_isPrismAssignment {ζ : K} (hl : l.Prime) (hζ : IsPrimitiveRoot ζ l)
    (hd : ringChar K ∣ N) (hs : Fintype.card (PrismPoint N l) ^ 3 *
      ((l - 1).sqrt + 1) < l - 1) : ∃ t : PrismParam N → K, IsPrismAssignment l t := by
  classical
  let f (z : PrismPoint N l × PrismPoint N l × PrismPoint N l) :=
    prismValue (K := K) z.1 - (prismValue z.2.2 - prismValue z.2.1)
  let s := Finset.univ.filter fun z => HasSparseZeros l (f z)
  have hc : s.card ≤ Fintype.card (PrismPoint N l) ^ 3 := by
    refine (Finset.card_le_univ s).trans_eq ?_
    rw [Fintype.card_prod, Fintype.card_prod]
    ring
  obtain ⟨t, ht, he⟩ := exists_roots_avoiding hl hζ (fun j x => f j x = 0) s
    (fun _ hj => (Finset.mem_filter.mp hj).2)
    (lt_of_le_of_lt (Nat.mul_le_mul_right _ hc) hs)
  refine ⟨t, hl, hd, ht, fun x y z h => ?_⟩
  exact sub_ne_zero.mp (he (x, y, z) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))

variable {t : PrismParam N → K} {x y z : PrismPoint N l}

theorem IsPrismAssignment.ne_of_sub (ht : IsPrismAssignment l t) (x y : PrismPoint N l)
    (h : HasSparseZeros l (prismValue (K := K) x - prismValue y)) :
    prismValue x t ≠ prismValue y t := by
  have ha : prismValue (K := K) (N := N) (l := l) A = 0 := rfl
  have hh := ht.avoids x A y
  rw [ha, sub_zero, Pi.zero_apply, sub_zero] at hh
  exact hh h

theorem IsPrismAssignment.ne_of_slope (ht : IsPrismAssignment l t) (x y : PrismPoint N l)
    {q : PrismParam N} {a b : K} (hx : HasSlope (prismValue x) q a)
    (hy : HasSlope (prismValue y) q b) (h : a ≠ b) : prismValue x t ≠ prismValue y t :=
  ht.ne_of_sub x y ((hx.sub hy).sparse (sub_ne_zero.mpr h))

theorem IsPrismAssignment.edge_ne_edge (ht : IsPrismAssignment l t)
    {i j : Fin (prismSize N)} {c d : Fin 2} (h : c ≠ d ∨ (i ≠ j ∧ i.val % 2 = j.val % 2)) :
    prismValue (l := l) (edge c i) t ≠ prismValue (l := l) (edge d j) t := by
  obtain ⟨q, a, ha, hn⟩ := exists_slope_edge_sub (K := K) (l := l) c d h
  exact ht.ne_of_sub _ _ (ha.sparse hn)

theorem IsPrismAssignment.edge_ne_zero (ht : IsPrismAssignment l t)
    (c : Fin 2) (i : Fin (prismSize N)) : prismValue (l := l) (edge c i) t ≠ 0 := by
  obtain ⟨q, a, ha, hn⟩ := exists_slope_edge (K := K) (l := l) c i
  exact ht.ne_of_slope (edge c i) A ha (hasSlope_A q) hn

theorem IsPrismAssignment.power_ne_sub (ht : IsPrismAssignment l t)
    (q : PrismParam N) (k : Fin ((chainKinds l).length - 1)) (y z : PrismPoint N l)
    {a b : K} (hy : HasSlope (prismValue y) q a) (hz : HasSlope (prismValue z) q b) :
    prismValue (power q k) t ≠ prismValue z t - prismValue y t := by
  obtain ⟨h₁, h₂⟩ := powerExponent_bounds ht.prime.one_lt.le k
  exact ht.avoids _ _ _ ((hz.sub hy).power_sub h₁ h₂)

end B0178
