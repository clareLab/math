module

public import B0187.Envelope.Parity
public import Mathlib.Data.Int.Interval
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section

namespace B0187

noncomputable section

open Module Submodule Finsupp
open scoped Pointwise

variable {k A : Type*} [Field k] [Ring A] [Algebra k A]

def coefficient (x d : ℤ) : Operator A →ₗ[k] A where
  toFun F := F (single x 1) (x + d)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem coefficient_apply (x d : ℤ) (F : Operator A) :
    coefficient (k := k) x d F = F (single x 1) (x + d) := rfl

theorem coefficient_single (x d e : ℤ) (a : A) :
    single (x + e) a (x + d) = if e = d then a else 0 := by
  simp [single_apply]

variable {β : ℕ → A} {m q : ℕ} (hβ : ∀ i ≥ m, β i = 0)
  (hq : m + 2 ≤ q) {W : Submodule k A} (hW : 1 ≤ W) (hb : ∀ i, β i ∈ W)
  (n : ℕ) (hr : 2 * (n * (2 : ℤ) ^ m) < 2 ^ q)

include hβ hq hW hb hr in
theorem coefficient_properties (F : Operator A) (hF : F ∈ span k (columnGenerators β) ^ n)
    (x y d : ℤ) (h : parityClass q (n * 2 ^ m) x = parityClass q (n * 2 ^ m) y) :
    coefficient (k := k) x d F ∈ W ^ n ∧
    coefficient (k := k) x d F = coefficient (k := k) y d F ∧
    (↑n * (2 : ℤ) ^ m < |d| → coefficient (k := k) x d F = 0) := by
  rw [span_pow] at hF
  induction hF using Submodule.span_induction with
  | mem F hF =>
    obtain ⟨hd, he⟩ := sameParity_of_eq hr h
    obtain ⟨e, a, he', ha, hx, hy⟩ := word_columns hβ hq hW hb n hF x y hd he
    simp only [coefficient_apply, hx, hy, coefficient_single]
    split
    · subst d
      simp [ha, not_lt.mpr he']
    · simp
  | zero => simp
  | add a b _ _ ha hb =>
    simp only [map_add]
    exact ⟨add_mem ha.1 hb.1, congrArg₂ (· + ·) ha.2.1 hb.2.1, fun h' => by
      rw [ha.2.2 h', hb.2.2 h', add_zero]⟩
  | smul c a _ ha =>
    simp only [map_smul]
    exact ⟨Submodule.smul_mem _ _ ha.1, congrArg (c • ·) ha.2.1,
      fun h' => by rw [ha.2.2 h', smul_zero]⟩

include hβ hq hW hb hr in
theorem finrank_columnGenerators_le (hfg : W.FG) :
    finrank k ↥(span k (columnGenerators β) ^ n) ≤
      2 ^ q * 2 * (2 * (n * 2 ^ m) + 1) * finrank k ↥(W ^ n) := by
  classical
  let r : ℤ := n * 2 ^ m
  let p := parityClass q r
  let I := (Fin (2 ^ q) × Bool) × Set.Icc (-r) r
  let V := span k (columnGenerators β) ^ n
  let x := Function.invFun p
  let f : V →ₗ[k] (I → ↥(W ^ n)) :=
    LinearMap.pi fun i => ((coefficient (k := k) (x i.1) i.2.val).comp V.subtype).codRestrict
      (W ^ n) fun F => (coefficient_properties hβ hq hW hb n hr F F.2 _ _ _ rfl).1
  have hf : Function.Injective f := by
    refine (injective_iff_map_eq_zero _).mpr ?_
    intro F hF
    apply Subtype.ext
    apply Operator.eq_zero_of_single
    intro y
    ext z
    let d := z - y
    have hp : p y = p (x (p y)) := Function.apply_invFun_apply.symm
    have hc := (coefficient_properties hβ hq hW hb n hr F F.2 y _ d hp).2
    have he : coefficient (k := k) y d F.val = 0 := by
      by_cases hd : |d| ≤ r
      · rw [hc.1]
        exact congrArg Subtype.val (congrFun hF (p y, ⟨d, abs_le.mp hd⟩))
      · exact hc.2 (lt_of_not_ge hd)
    simpa [coefficient_apply, d] using he
  let : Module.Finite k ↥(W ^ n) := Module.Finite.iff_fg.mpr (hfg.pow _)
  have hc : Fintype.card (Set.Icc (-r) r) = 2 * (n * 2 ^ m) + 1 := by
    rw [← Set.toFinset_card, Set.toFinset_Icc, Int.card_Icc]
    unfold r
    have hcast : ((n * 2 ^ m : ℕ) : ℤ) = n * (2 : ℤ) ^ m := by push_cast; rfl
    have hp : (0 : ℤ) ≤ n * (2 : ℤ) ^ m := by positivity
    omega
  have h := LinearMap.finrank_le_finrank_of_injective hf
  rw [Module.finrank_pi_fintype] at h
  simpa [I, V, hc] using h

end

end B0187
