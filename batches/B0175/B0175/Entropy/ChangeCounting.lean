module

public import B0175.Entropy.Counting
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Logic.Function.Iterate

@[expose] public section

namespace B0175

open Real

theorem eq_of_eqOn_changes {V D : Type*} (s : V → V) (T : Set V)
    (hT : ∀ v, ∃ t ∈ T, ∃ k : ℕ, s^[k] t = v) {f f' : V → D}
    (hB : ∀ v, f (s v) ≠ f v ↔ f' (s v) ≠ f' v) (hT' : ∀ t ∈ T, f t = f' t)
    (hS : ∀ v, f (s v) ≠ f v → f (s v) = f' (s v)) : f = f' := by
  funext v
  obtain ⟨t, ht, k, rfl⟩ := hT v
  induction k with
  | zero => exact hT' t ht
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    by_cases h : f (s (s^[k] t)) ≠ f (s^[k] t)
    · exact hS _ h
    · have h' : ¬ f' (s (s^[k] t)) ≠ f' (s^[k] t) := fun h' => h ((hB _).2 h')
      push Not at h h'
      rw [h, h', ih]

theorem card_le_of_few_changes {V D : Type*} [Fintype V] [DecidableEq V] [Fintype D]
    [DecidableEq D] [Nonempty D] (s : V → V) (T : Finset V)
    (hT : ∀ v, ∃ t ∈ T, ∃ k : ℕ, s^[k] t = v) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2)
    (F : Finset (V → D))
    (hF : ∀ f ∈ F, ((Finset.univ.filter fun v => f (s v) ≠ f v).card : ℝ) ≤
      δ * Fintype.card V) :
    (F.card : ℝ) ≤ exp (Fintype.card V * binEntropy δ) *
      (Fintype.card D : ℝ) ^ (T.card + ⌊δ * Fintype.card V⌋₊) := by
  classical
  set n := Fintype.card V
  let B : (V → D) → Finset V := fun f => Finset.univ.filter fun v => f (s v) ≠ f v
  let small : Finset (Finset V) := Finset.univ.filter fun S => (S.card : ℝ) ≤ δ * n
  have hD : 1 ≤ Fintype.card D := Fintype.card_pos
  have h1 : F.card ≤ Fintype.card D ^ (T.card + ⌊δ * n⌋₊) * (F.image B).card := by
    refine Finset.card_le_mul_card_image F _ fun b hb => ?_
    obtain ⟨f₀, hf₀, rfl⟩ := Finset.mem_image.mp hb
    have hb' : (B f₀).card ≤ ⌊δ * n⌋₊ := Nat.le_floor (hF f₀ hf₀)
    let U : Finset V := T ∪ (B f₀).image s
    calc (F.filter fun f => B f = B f₀).card
        ≤ (Finset.univ : Finset (U → D)).card := by
          refine Finset.card_le_card_of_injOn (fun (f : V → D) (u : U) => f u)
            (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) ?_
          intro f hf f' hf' hff'
          have hf1 : B f = B f₀ := (Finset.mem_filter.mp hf).2
          have hf1' : B f' = B f₀ := (Finset.mem_filter.mp hf').2
          have hBB : ∀ v, f (s v) ≠ f v ↔ f' (s v) ≠ f' v := by
            intro v
            have h := congrArg (fun S => v ∈ S) (hf1.trans hf1'.symm)
            simpa [B] using h
          refine eq_of_eqOn_changes s (T : Set V) (fun v => ?_) hBB (fun t ht => ?_) ?_
          · obtain ⟨t, ht, k, hk⟩ := hT v
            exact ⟨t, Finset.mem_coe.mpr ht, k, hk⟩
          · exact congrFun hff' ⟨t, Finset.mem_union_left _ (Finset.mem_coe.mp ht)⟩
          · intro v hv
            have hvB : v ∈ B f₀ := by
              rw [← hf1]
              simpa [B] using hv
            exact congrFun hff' ⟨s v, Finset.mem_union_right _ (Finset.mem_image_of_mem s hvB)⟩
      _ = Fintype.card D ^ U.card := by
          rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe]
      _ ≤ Fintype.card D ^ (T.card + ⌊δ * n⌋₊) := by
          refine Nat.pow_le_pow_right hD ?_
          calc U.card ≤ T.card + ((B f₀).image s).card := Finset.card_union_le _ _
            _ ≤ T.card + (B f₀).card := Nat.add_le_add_left Finset.card_image_le _
            _ ≤ T.card + ⌊δ * n⌋₊ := Nat.add_le_add_left hb' _
  have h2 : F.image B ⊆ small := by
    intro b hb
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hb
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF f hf⟩
  have h3 : (small.card : ℝ) ≤ exp (n * binEntropy δ) := card_small_finsets_le hδ0 hδ
  have h4 : ((F.image B).card : ℝ) ≤ exp (n * binEntropy δ) :=
    (Nat.cast_le.mpr (Finset.card_le_card h2)).trans h3
  calc (F.card : ℝ) ≤ (Fintype.card D ^ (T.card + ⌊δ * n⌋₊) : ℕ) * (F.image B).card := by
        exact_mod_cast h1
    _ ≤ (Fintype.card D ^ (T.card + ⌊δ * n⌋₊) : ℕ) * exp (n * binEntropy δ) :=
        mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _)
    _ = _ := by push_cast; ring

theorem sum_natCast_add_eq {b : ℕ} [NeZero b] (N : ZMod b → ℕ) (r : ZMod b) :
    ∑ k ∈ Finset.range b, N (r + k) = ∑ x : ZMod b, N x := by
  rw [← Equiv.sum_comp (Equiv.addLeft r) N]
  refine Finset.sum_nbij (fun k => (k : ZMod b)) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro k hk k' hk' h
    have := congrArg ZMod.val h
    rwa [ZMod.val_natCast, ZMod.val_natCast,
      Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_coe.mp hk)),
      Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_coe.mp hk'))] at this
  · intro x _
    exact ⟨x.val, Finset.mem_coe.mpr (Finset.mem_range.mpr (ZMod.val_lt x)),
      ZMod.natCast_zmod_val x⟩
  · intro k _
    rfl

theorem card_filter_eq_le_of_shift {V : Type*} [Fintype V] [DecidableEq V] {b : ℕ} [NeZero b]
    (s : V → V) (hs : Function.Injective s) (G B : Finset V) (ζ : V → ZMod b)
    (hB : ∀ v ∉ B, v ∈ G ∧ s v ∈ G ∧ ζ (s v) = ζ v + 1) (r : ZMod b) :
    b * (G.filter fun v => ζ v = r).card ≤ Fintype.card V + b * (b + 1) * B.card := by
  classical
  let N : ZMod b → ℕ := fun r => ((Finset.univ \ B).filter fun v => ζ v = r).card
  have hG : ∀ r, (G.filter fun v => ζ v = r).card ≤ N r + B.card := by
    intro r
    refine (Finset.card_le_card fun v hv => ?_).trans (Finset.card_union_le _ _)
    by_cases hvB : v ∈ B
    · exact Finset.mem_union_right _ hvB
    · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨?_, (Finset.mem_filter.mp hv).2⟩)
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvB⟩
  have hN : ∀ r, N r ≤ N (r + 1) + B.card := by
    intro r
    refine le_trans ?_ (hG (r + 1))
    refine Finset.card_le_card_of_injOn s (fun v hv => ?_) hs.injOn
    have hv' := Finset.mem_filter.mp (Finset.mem_coe.mp hv)
    have hvB : v ∉ B := (Finset.mem_sdiff.mp hv'.1).2
    obtain ⟨-, h2, h3⟩ := hB v hvB
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨h2, by rw [h3, hv'.2]⟩)
  have hk : ∀ k : ℕ, N r ≤ N (r + k) + k * B.card := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have := hN (r + k)
      rw [Nat.cast_succ, ← add_assoc]
      calc N r ≤ N (r + k) + k * B.card := ih
        _ ≤ (N (r + k + 1) + B.card) + k * B.card := Nat.add_le_add_right this _
        _ = N (r + k + 1) + (k + 1) * B.card := by ring
  have hsumN : ∑ x : ZMod b, N x ≤ Fintype.card V := by
    have h := Finset.card_eq_sum_card_fiberwise (f := ζ) (s := Finset.univ \ B)
      (t := Finset.univ) fun _ _ => Finset.mem_univ _
    calc ∑ x : ZMod b, N x = (Finset.univ \ B).card := h.symm
      _ ≤ Fintype.card V := Finset.card_le_univ _
  have hsum : b * N r ≤ Fintype.card V + b * b * B.card := by
    calc b * N r = ∑ _k ∈ Finset.range b, N r := by simp
      _ ≤ ∑ k ∈ Finset.range b, (N (r + k) + b * B.card) := by
          refine Finset.sum_le_sum fun k hk' => (hk k).trans ?_
          exact Nat.add_le_add_left (Nat.mul_le_mul_right _
            (Finset.mem_range.mp hk').le) _
      _ = ∑ x : ZMod b, N x + b * (b * B.card) := by
          rw [Finset.sum_add_distrib, sum_natCast_add_eq N r, Finset.sum_const,
            Finset.card_range, smul_eq_mul]
      _ ≤ Fintype.card V + b * b * B.card := by
          rw [← mul_assoc]
          exact Nat.add_le_add_right hsumN _
  calc b * (G.filter fun v => ζ v = r).card ≤ b * (N r + B.card) :=
        Nat.mul_le_mul_left _ (hG r)
    _ ≤ Fintype.card V + b * (b + 1) * B.card := by nlinarith

end B0175
