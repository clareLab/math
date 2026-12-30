module

public import B0191.Thompson.Generators

@[expose] public section

namespace B0191

open Statements

noncomputable section

theorem eq_prefixAppend_tailSeq {p : List Bool} {x : ℕ → Bool} (h : InCylinder p x) :
    x = prefixAppend p (tailSeq p.length x) := by
  obtain ⟨y, rfl⟩ := h
  rw [tailSeq_prefixAppend]

theorem prefixAppend_zero (b : Bool) (c : List Bool) (y : ℕ → Bool) :
    prefixAppend (b :: c) y 0 = b :=
  prefixAppend_lt (p := b :: c) (i := 0) y (by simp)

theorem inCylinder_single_iff (b : Bool) (x : ℕ → Bool) : InCylinder [b] x ↔ x 0 = b := by
  constructor
  · rintro ⟨y, rfl⟩
    exact prefixAppend_zero b [] y
  · intro h
    refine ⟨tailSeq 1 x, ?_⟩
    have hs : initialSegment 1 x = [b] := by
      simp [initialSegment, h]
    rw [← hs, prefixAppend_initialSegment]

theorem apply_zero_eq_false {g : Equiv.Perm (ℕ → Bool)} (hfix : ∀ x, x 0 = true → g x = x)
    (y : ℕ → Bool) : g (prefixAppend [false] y) 0 = false := by
  by_contra hne
  have h1 : g (prefixAppend [false] y) 0 = true := by simpa using hne
  have h2 := hfix _ h1
  have h3 : g (prefixAppend [false] y) = prefixAppend [false] y := g.injective h2
  rw [h3, prefixAppend_zero] at h1
  exact absurd h1 (by decide)

theorem fix_inv {g : Equiv.Perm (ℕ → Bool)} (hfix : ∀ x, x 0 = true → g x = x) :
    ∀ x, x 0 = true → g⁻¹ x = x := by
  intro x hx
  conv_lhs => rw [← hfix x hx]
  exact perm_inv_apply_self g x

theorem prefixEmbedding_false_mem_half {σ : Equiv.Perm (ℕ → Bool)} (h : σ ∈ thompsonV) :
    prefixEmbedding [false] σ ∈ thompsonHalf := by
  refine Subgroup.mem_inf.2 ⟨prefixEmbedding_mem _ h, ?_⟩
  rw [mem_fixingSubgroup_iff]
  intro x hx
  refine prefixEmbedding_of_not σ ?_
  rw [inCylinder_single_iff]
  have hx' : x 0 = true := hx
  simp [hx']

theorem fixes_of_mem_half {τ : Equiv.Perm (ℕ → Bool)} (h : τ ∈ thompsonHalf) :
    ∀ x, x 0 = true → τ x = x := by
  intro x hx
  exact (mem_fixingSubgroup_iff _).1 (Subgroup.mem_inf.1 h).2 x hx

def restrictFalse (τ : Equiv.Perm (ℕ → Bool)) (hfix : ∀ x, x 0 = true → τ x = x) :
    Equiv.Perm (ℕ → Bool) where
  toFun y := tailSeq 1 (τ (prefixAppend [false] y))
  invFun y := tailSeq 1 (τ⁻¹ (prefixAppend [false] y))
  left_inv y := by
    have hc : InCylinder [false] (τ (prefixAppend [false] y)) :=
      (inCylinder_single_iff false _).2 (apply_zero_eq_false hfix y)
    show tailSeq 1 (τ⁻¹ (prefixAppend [false] (tailSeq [false].length _))) = y
    rw [← eq_prefixAppend_tailSeq hc, perm_inv_apply_self]
    exact tailSeq_prefixAppend [false] y
  right_inv y := by
    have hc : InCylinder [false] (τ⁻¹ (prefixAppend [false] y)) :=
      (inCylinder_single_iff false _).2 (apply_zero_eq_false (fix_inv hfix) y)
    show tailSeq 1 (τ (prefixAppend [false] (tailSeq [false].length _))) = y
    rw [← eq_prefixAppend_tailSeq hc, perm_apply_inv_self]
    exact tailSeq_prefixAppend [false] y

theorem prefixEmbedding_restrictFalse (τ : Equiv.Perm (ℕ → Bool))
    (hfix : ∀ x, x 0 = true → τ x = x) :
    prefixEmbedding [false] (restrictFalse τ hfix) = τ := by
  refine Equiv.ext fun x => ?_
  by_cases hx : InCylinder [false] x
  · obtain ⟨y, rfl⟩ := hx
    rw [prefixEmbedding_prefixAppend]
    have hc : InCylinder [false] (τ (prefixAppend [false] y)) :=
      (inCylinder_single_iff false _).2 (apply_zero_eq_false hfix y)
    exact (eq_prefixAppend_tailSeq hc).symm
  · rw [prefixEmbedding_of_not _ hx]
    have h0 : x 0 = true := by
      rw [inCylinder_single_iff] at hx
      simpa using hx
    exact (hfix x h0).symm

theorem restrictFalse_mem {τ : Equiv.Perm (ℕ → Bool)} (h : τ ∈ thompsonHalf) :
    restrictFalse τ (fixes_of_mem_half h) ∈ thompsonV := by
  set hfix := fixes_of_mem_half h
  obtain ⟨L, hL⟩ := (isPrefixReplacement_iff τ).1
    (isPrefixReplacement_of_mem (Subgroup.mem_inf.1 h).1)
  refine Subgroup.subset_closure ((isPrefixReplacement_iff _).2 ⟨L, fun d hd => ?_⟩)
  obtain ⟨c', hc'⟩ := hL.mono (Nat.le_succ L) (false :: d) (by simp [hd])
  have hval : ∀ y, prefixAppend c' y 0 = false := by
    intro y
    rw [← hc' y, show false :: d = [false] ++ d from rfl, ← prefixAppend_append]
    exact apply_zero_eq_false hfix (prefixAppend d y)
  cases c' with
  | nil =>
    have := hval fun _ => true
    rw [prefixAppend_nil] at this
    exact absurd this (by decide)
  | cons b d' =>
    have hb : b = false := by
      have := hval fun _ => false
      rwa [prefixAppend_zero] at this
    subst hb
    refine ⟨d', fun y => ?_⟩
    show tailSeq 1 (τ (prefixAppend [false] (prefixAppend d y))) = prefixAppend d' y
    rw [prefixAppend_append, show [false] ++ d = false :: d from rfl, hc' y,
      show false :: d' = [false] ++ d' from rfl, ← prefixAppend_append]
    exact tailSeq_prefixAppend [false] _

theorem thompsonHalf_eq_map : thompsonHalf = thompsonV.map (prefixEmbedding [false]) := by
  apply le_antisymm
  · intro τ h
    exact ⟨_, restrictFalse_mem h, prefixEmbedding_restrictFalse τ (fixes_of_mem_half h)⟩
  · rintro _ ⟨σ, hσ, rfl⟩
    exact prefixEmbedding_false_mem_half hσ

theorem thompsonHalf_fg : Group.FG thompsonHalf := by
  rw [thompsonHalf_eq_map]
  have := thompsonV_fg
  infer_instance

end

end B0191
