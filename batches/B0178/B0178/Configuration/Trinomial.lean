module

public import B0178.Configuration.RootsOfUnity
public import B0178.Configuration.UnionBound
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

@[expose] public section

noncomputable section

namespace B0178

open Polynomial

variable {K : Type} [Field K] {l a : ℕ}

theorem card_le_sqrt_of_trinomial (hl : l.Prime) (ha : 1 < a) (hal : a < l)
    (c d : K) (S U : Finset K)
    (hS : ∀ t ∈ S, t ^ l = 1 ∧ t ^ a + c * t + d = 0)
    (hU : ∀ u : K, u ^ l = 1 → u ≠ 1 → u ∈ U) :
    S.card ≤ U.card.sqrt + 1 := by
  by_cases hd : d = 0
  · have hs (t) (ht : t ∈ S) : t ^ (a - 1) = -c := by
      have ht₀ := ne_zero_of_pow_eq_one hl.ne_zero (hS t ht).1
      apply mul_right_cancel₀ ht₀
      rw [← pow_succ, Nat.sub_add_cancel ha.le, neg_mul]
      exact eq_neg_of_add_eq_zero_left (by simpa [hd] using (hS t ht).2)
    have h₁ : S.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro t ht u hu
      exact eq_of_pow_eq_pow_of_pow_eq_one (e := a - 1) hl (by omega) (by omega)
        (hS t ht).1 (hS u hu).1 ((hs t ht).trans (hs u hu).symm)
    omega
  · have h := card_mul_card_sub_one_le_of_trinomial hl (by omega : 0 < a) hal hd S U hS hU
    have hs : S.card - 1 ≤ U.card.sqrt :=
      Nat.le_sqrt.mpr ((Nat.mul_le_mul_right _ (Nat.sub_le S.card 1)).trans h)
    omega

open scoped Classical in
def nontrivialRoots (K : Type) [Field K] (l : ℕ) : Finset K :=
  (nthRootsFinset l (1 : K)).erase 1

theorem mem_nontrivialRoots {t : K} (hl : 0 < l) :
    t ∈ nontrivialRoots K l ↔ t ^ l = 1 ∧ t ≠ 1 := by
  classical
  rw [nontrivialRoots, Finset.mem_erase, mem_nthRootsFinset hl, and_comm]

theorem card_nontrivialRoots {ζ : K} (hl : 0 < l) (hζ : IsPrimitiveRoot ζ l) :
    (nontrivialRoots K l).card = l - 1 := by
  classical
  rw [nontrivialRoots, Finset.card_erase_of_mem (one_mem_nthRootsFinset hl),
    hζ.card_nthRootsFinset]

theorem exists_roots_avoiding {ι J : Type} [Fintype ι] [DecidableEq ι] (hl : l.Prime)
    {ζ : K} (hζ : IsPrimitiveRoot ζ l) (bad : J → (ι → K) → Prop) (s : Finset J)
    (h : ∀ j ∈ s, ∃ i : ι, ∀ x : ι → K,
      (∀ u v : K, bad j (Function.update x i u) → bad j (Function.update x i v) → u = v) ∨
      ∃ (a : ℕ) (c d : K), 1 < a ∧ a < l ∧
        ∀ u : K, bad j (Function.update x i u) → u ^ a + c * u + d = 0)
    (hs : s.card * ((l - 1).sqrt + 1) < l - 1) :
    ∃ x : ι → K, (∀ i, x i ^ l = 1 ∧ x i ≠ 1) ∧ ∀ j ∈ s, ¬ bad j x := by
  classical
  let U := nontrivialRoots K l
  let b := fun (j : J) (x : ι → U) => bad j (fun i => (x i).val)
  have hc : U.card = l - 1 := card_nontrivialRoots hl.pos hζ
  have hh (j) (hj : j ∈ s) : ∃ i : ι, ∀ x : ι → U,
      {t : U | b j (Function.update x i t)}.ncard ≤ (l - 1).sqrt + 1 := by
    obtain ⟨i, hi⟩ := h j hj
    refine ⟨i, fun x => ?_⟩
    let y : ι → K := fun r => (x r).val
    let T := {t : U | b j (Function.update x i t)}
    let S := (T.image Subtype.val).toFinset
    have he : T.ncard = S.card := by
      rw [← (show Set.InjOn Subtype.val T from Subtype.val_injective.injOn).ncard_image]
      exact Set.ncard_eq_toFinset_card' _
    have hS (t : K) (ht : t ∈ S) : t ^ l = 1 ∧ bad j (Function.update y i t) := by
      obtain ⟨u, hu, rfl⟩ := Set.mem_toFinset.mp ht
      refine ⟨((mem_nontrivialRoots hl.pos).mp u.property).1, ?_⟩
      have hv : Function.update y i u.val = fun r => (Function.update x i u r).val := by
        funext r
        by_cases hr : r = i <;> simp [hr, y]
      rw [hv]
      exact hu
    change T.ncard ≤ _
    rw [he]
    rcases hi y with hi | ⟨a, c, d, ha, hal, heq⟩
    · have h₁ : S.card ≤ 1 := Finset.card_le_one.mpr fun u hu v hv =>
        hi u v (hS _ hu).2 (hS _ hv).2
      omega
    · rw [← hc]
      exact card_le_sqrt_of_trinomial hl ha hal c d S U
        (fun t ht => ⟨(hS _ ht).1, heq _ (hS _ ht).2⟩)
        (fun _ hu hn => (mem_nontrivialRoots hl.pos).mpr ⟨hu, hn⟩)
  obtain ⟨x, hx⟩ := exists_forall_not_of_sum_lt b (fun _ => (l - 1).sqrt + 1) s hh
    (by simpa [Fintype.card_coe, hc] using hs)
  exact ⟨fun i => (x i).val, fun i => (mem_nontrivialRoots hl.pos).mp (x i).property, hx⟩

end B0178
