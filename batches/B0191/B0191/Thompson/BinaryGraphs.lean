module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.List.Induction
public import Mathlib.Algebra.Group.End

@[expose] public section

namespace B0191

noncomputable section

abbrev BinaryGraph (n : ℕ) := Fin (n + 1) × Bool → Fin (n + 1)

variable {n : ℕ}

def walk (z : BinaryGraph n) (w : List Bool) : Fin (n + 1) :=
  w.foldl (fun v b => z (v, b)) 0

theorem walk_nil (z : BinaryGraph n) : walk z [] = 0 := rfl

theorem walk_append_singleton (z : BinaryGraph n) (w : List Bool) (b : Bool) :
    walk z (w ++ [b]) = z (walk z w, b) := by
  simp [walk, List.foldl_append]

def IsInjectiveToDepth (z : BinaryGraph n) (r : ℕ) : Prop :=
  ∀ x y : List Bool, x.length ≤ r → y.length ≤ r → walk z x = walk z y → x = y

theorem IsInjectiveToDepth.mono {z : BinaryGraph n} {r r' : ℕ} (h : IsInjectiveToDepth z r)
    (hr : r' ≤ r) : IsInjectiveToDepth z r' :=
  fun x y hx hy hxy => h x y (hx.trans hr) (hy.trans hr) hxy

def IsBoundedPrefixReplacement (τ : Equiv.Perm (List Bool)) (K : ℕ) : Prop :=
  τ [] = [] ∧ ∀ w : List Bool, (τ w).length ≤ w.length + K ∧
    ∀ u : List Bool, K ≤ w.length → τ (w ++ u) = τ w ++ u

theorem IsBoundedPrefixReplacement.mono {τ : Equiv.Perm (List Bool)} {K K' : ℕ}
    (h : IsBoundedPrefixReplacement τ K) (hK : K ≤ K') : IsBoundedPrefixReplacement τ K' :=
  ⟨h.1, fun w => ⟨by have := (h.2 w).1; omega, fun u hu => (h.2 w).2 u (by omega)⟩⟩

theorem IsBoundedPrefixReplacement.length_le {τ : Equiv.Perm (List Bool)} {K : ℕ}
    (h : IsBoundedPrefixReplacement τ K) (w : List Bool) : (τ w).length ≤ w.length + K :=
  (h.2 w).1

open Classical in
def relabel (τ : Equiv.Perm (List Bool)) (K : ℕ) (z : BinaryGraph n)
    (p : Fin (n + 1) × Bool) : Fin (n + 1) :=
  if h : ∃ y : List Bool, y.length < K ∧ walk z (τ y) = p.1 then
    walk z (τ (h.choose ++ [p.2])) else z p

theorem relabel_of_not {τ : Equiv.Perm (List Bool)} {K : ℕ} {z : BinaryGraph n}
    {p : Fin (n + 1) × Bool} (h : ¬ ∃ y : List Bool, y.length < K ∧ walk z (τ y) = p.1) :
    relabel τ K z p = z p := by
  rw [relabel, dite_eq_right h]

theorem relabel_one (K : ℕ) (z : BinaryGraph n) : relabel 1 K z = z := by
  funext p
  by_cases h : ∃ y : List Bool, y.length < K ∧ walk z ((1 : Equiv.Perm (List Bool)) y) = p.1
  · rw [relabel, dite_eq_left h]
    have hc := h.choose_spec.2
    simp only [Equiv.Perm.one_apply] at hc ⊢
    rw [walk_append_singleton, hc]
  · exact relabel_of_not h

section

variable {τ : Equiv.Perm (List Bool)} {K : ℕ} {z : BinaryGraph n} {r : ℕ}

theorem relabel_walk_of_lt (hτ : IsBoundedPrefixReplacement τ K) (hz : IsInjectiveToDepth z r)
    (hr : 2 * K ≤ r) {y : List Bool} (hy : y.length < K) (b : Bool) :
    relabel τ K z (walk z (τ y), b) = walk z (τ (y ++ [b])) := by
  have hex : ∃ y' : List Bool, y'.length < K ∧ walk z (τ y') = (walk z (τ y), b).1 :=
    ⟨y, hy, rfl⟩
  rw [relabel, dite_eq_left hex]
  have hc := hex.choose_spec
  have hc1 := hc.1
  have hl1 := hτ.length_le hex.choose
  have hl2 := hτ.length_le y
  have heq : hex.choose = y := τ.injective (hz _ _ (by omega) (by omega) hc.2)
  rw [heq]

theorem relabel_walk_of_le (hτ : IsBoundedPrefixReplacement τ K) (hz : IsInjectiveToDepth z r)
    (hr : 2 * K ≤ r) {y : List Bool} (hy : K ≤ y.length) (hyr : y.length + K ≤ r) (b : Bool) :
    relabel τ K z (walk z (τ y), b) = walk z (τ (y ++ [b])) := by
  have hne : ¬ ∃ y' : List Bool, y'.length < K ∧ walk z (τ y') = (walk z (τ y), b).1 := by
    rintro ⟨y', hy', h⟩
    have hl1 := hτ.length_le y'
    have hl2 := hτ.length_le y
    have := τ.injective (hz _ _ (by omega) (by omega) h)
    rw [this] at hy'
    omega
  rw [relabel_of_not hne, (hτ.2 y).2 [b] hy, walk_append_singleton]

theorem walk_relabel (hτ : IsBoundedPrefixReplacement τ K) (hz : IsInjectiveToDepth z r)
    (hr : 2 * K ≤ r) (y : List Bool) (hy : y.length + K ≤ r) :
    walk (relabel τ K z) y = walk z (τ y) := by
  induction y using List.reverseRecOn with
  | nil => rw [walk_nil, hτ.1, walk_nil]
  | append_singleton y b ih =>
    rw [List.length_append, List.length_singleton] at hy
    rw [walk_append_singleton, ih (by omega)]
    by_cases hyK : y.length < K
    · exact relabel_walk_of_lt hτ hz hr hyK b
    · exact relabel_walk_of_le hτ hz hr (by omega) (by omega) b

theorem isInjectiveToDepth_relabel (hτ : IsBoundedPrefixReplacement τ K)
    (hz : IsInjectiveToDepth z r) (hr : 2 * K ≤ r) :
    IsInjectiveToDepth (relabel τ K z) (r - K) := by
  intro x y hx hy hxy
  rw [walk_relabel hτ hz hr x (by omega), walk_relabel hτ hz hr y (by omega)] at hxy
  have h1 := hτ.length_le x
  have h2 := hτ.length_le y
  exact τ.injective (hz _ _ (by omega) (by omega) hxy)

theorem relabel_ne (hτ : IsBoundedPrefixReplacement τ K) (hz : IsInjectiveToDepth z r)
    (hr : 2 * K ≤ r) {x : List Bool} (hx : τ x ≠ x) (hxr : x.length + K ≤ r) :
    relabel τ K z ≠ z := by
  intro h
  have h1 := walk_relabel hτ hz hr x hxr
  rw [h] at h1
  have h2 := hτ.length_le x
  exact hx (hz _ _ (by omega) (by omega) h1.symm)

end

theorem eq_of_agree {z₁ z₂ w : BinaryGraph n} (S : Set (Fin (n + 1)))
    (h₁ : ∀ p : Fin (n + 1) × Bool, p.1 ∉ S → z₁ p = w p)
    (h₂ : ∀ p : Fin (n + 1) × Bool, p.1 ∉ S → z₂ p = w p)
    (hS : ∀ m ∈ S, ∃ x : List Bool, walk z₁ x = m ∧ walk z₂ x = m ∧
      ∀ b, walk z₁ (x ++ [b]) = walk z₂ (x ++ [b])) : z₁ = z₂ := by
  funext p
  obtain ⟨m, b⟩ := p
  by_cases hm : m ∈ S
  · obtain ⟨x, hx1, hx2, hb⟩ := hS m hm
    have := hb b
    rwa [walk_append_singleton, walk_append_singleton, hx1, hx2] at this
  · rw [h₁ _ hm, h₂ _ hm]

theorem relabel_eq_of_not_mem {τ : Equiv.Perm (List Bool)} {K : ℕ} {z : BinaryGraph n}
    {S : Set (Fin (n + 1))} (hS : ∀ y : List Bool, y.length < K → walk z (τ y) ∈ S)
    (p : Fin (n + 1) × Bool) (hp : p.1 ∉ S) : relabel τ K z p = z p := by
  refine relabel_of_not ?_
  rintro ⟨y, hy, h⟩
  exact hp (h ▸ hS y hy)

theorem walk_eq_of_relabel_eq {τ : Equiv.Perm (List Bool)} {K K₀ r : ℕ}
    {z z' : BinaryGraph n} (hτ : IsBoundedPrefixReplacement τ K₀)
    (hτ' : IsBoundedPrefixReplacement τ⁻¹ K) (hK : K₀ ≤ K) (hz : IsInjectiveToDepth z r)
    (hz' : IsInjectiveToDepth z' r) (hr : 2 * K ≤ r)
    (h : relabel τ K₀ z = relabel τ K₀ z') (x : List Bool) (hx : x.length + 2 * K ≤ r) :
    walk z x = walk z' x := by
  have hl := hτ'.length_le x
  have hx' : τ (τ⁻¹ x) = x := τ.apply_symm_apply x
  rw [← hx', ← walk_relabel hτ hz (by omega) (τ⁻¹ x) (by omega),
    ← walk_relabel hτ hz' (by omega) (τ⁻¹ x) (by omega), h]

theorem relabel_injective_of_depth {τ : Equiv.Perm (List Bool)} {K K₀ r : ℕ}
    {z z' : BinaryGraph n} (hτ : IsBoundedPrefixReplacement τ K₀)
    (hτ' : IsBoundedPrefixReplacement τ⁻¹ K) (hK : K₀ ≤ K) (hz : IsInjectiveToDepth z r)
    (hz' : IsInjectiveToDepth z' r) (hr : 4 * K ≤ r)
    (h : relabel τ K₀ z = relabel τ K₀ z') : z = z' := by
  have hw := walk_eq_of_relabel_eq hτ hτ' hK hz hz' (by omega) h
  have key : ∀ (u u' : BinaryGraph n), IsInjectiveToDepth u r → IsInjectiveToDepth u' r →
      (∀ x : List Bool, x.length + 2 * K ≤ r → walk u x = walk u' x) →
      ∀ m ∈ {m | ∃ y : List Bool, y.length < K₀ ∧ walk u (τ y) = m}, ∃ x : List Bool,
        walk u x = m ∧ walk u' x = m ∧ ∀ b, walk u (x ++ [b]) = walk u' (x ++ [b]) := by
    rintro u u' - - huu' m ⟨y, hy, rfl⟩
    have hl := hτ.length_le y
    refine ⟨τ y, rfl, (huu' (τ y) (by omega)).symm, fun b => huu' (τ y ++ [b]) ?_⟩
    rw [List.length_append, List.length_singleton]
    omega
  refine eq_of_agree (w := relabel τ K₀ z)
    ({m | ∃ y : List Bool, y.length < K₀ ∧ walk z (τ y) = m} ∪
      {m | ∃ y : List Bool, y.length < K₀ ∧ walk z' (τ y) = m}) ?_ ?_ ?_
  · intro p hp
    have hp1 : p.1 ∉ {m | ∃ y : List Bool, y.length < K₀ ∧ walk z (τ y) = m} :=
      fun hm => hp (Or.inl hm)
    exact (relabel_eq_of_not_mem (S := {m | ∃ y : List Bool, y.length < K₀ ∧ walk z (τ y) = m})
      (fun y hy => ⟨y, hy, rfl⟩) p hp1).symm
  · intro p hp
    have hp2 : p.1 ∉ {m | ∃ y : List Bool, y.length < K₀ ∧ walk z' (τ y) = m} :=
      fun hm => hp (Or.inr hm)
    rw [h]
    exact (relabel_eq_of_not_mem (S := {m | ∃ y : List Bool, y.length < K₀ ∧ walk z' (τ y) = m})
      (fun y hy => ⟨y, hy, rfl⟩) p hp2).symm
  · rintro m (hm | hm)
    · exact key z z' hz hz' hw m hm
    · obtain ⟨x, h1, h2, h3⟩ := key z' z hz' hz (fun x hx => (hw x hx).symm) m hm
      exact ⟨x, h2, h1, fun b => (h3 b).symm⟩

theorem relabel_relabel {τ₁ τ₂ τ₃ : Equiv.Perm (List Bool)} {K₁ K₂ K₃ K r : ℕ}
    {z : BinaryGraph n} (h₁ : IsBoundedPrefixReplacement τ₁ K₁)
    (h₂ : IsBoundedPrefixReplacement τ₂ K₂) (h₃ : IsBoundedPrefixReplacement τ₃ K₃)
    (h₃' : IsBoundedPrefixReplacement τ₃⁻¹ K) (hK₁ : K₁ ≤ K) (hK₂ : K₂ ≤ K) (hK₃ : K₃ ≤ K)
    (hτ : ∀ y, τ₂ (τ₁ y) = τ₃ y) (hz : IsInjectiveToDepth z r) (hr : 6 * K ≤ r) :
    relabel τ₁ K₁ (relabel τ₂ K₂ z) = relabel τ₃ K₃ z := by
  have hz' := isInjectiveToDepth_relabel h₂ hz (by omega)
  have hw₁ : ∀ y : List Bool, y.length + 2 * K ≤ r →
      walk (relabel τ₁ K₁ (relabel τ₂ K₂ z)) y = walk z (τ₃ y) := by
    intro y hy
    have hl := h₁.length_le y
    rw [walk_relabel h₁ hz' (by omega) y (by omega),
      walk_relabel h₂ hz (by omega) (τ₁ y) (by omega), hτ]
  have hw₂ : ∀ y : List Bool, y.length + K ≤ r → walk (relabel τ₃ K₃ z) y = walk z (τ₃ y) :=
    fun y hy => walk_relabel h₃ hz (by omega) y (by omega)
  refine eq_of_agree (w := z) {m | ∃ x : List Bool, x.length < 3 * K ∧ walk z x = m} ?_ ?_ ?_
  · intro p hp
    have hp' : p.1 ∉ {m | ∃ y : List Bool, y.length < K₂ ∧ walk z (τ₂ y) = m} := by
      rintro ⟨y, hy, h⟩
      have hl := h₂.length_le y
      exact hp ⟨τ₂ y, by omega, h⟩
    rw [← relabel_eq_of_not_mem (S := {m | ∃ y : List Bool, y.length < K₂ ∧ walk z (τ₂ y) = m})
      (fun y hy => ⟨y, hy, rfl⟩) p hp']
    refine relabel_eq_of_not_mem (S := {m | ∃ x : List Bool, x.length < 3 * K ∧ walk z x = m})
      (fun y hy => ?_) p hp
    have hl1 := h₁.length_le y
    have hl2 := h₂.length_le (τ₁ y)
    refine ⟨τ₂ (τ₁ y), by omega, ?_⟩
    rw [walk_relabel h₂ hz (by omega) (τ₁ y) (by omega)]
  · intro p hp
    refine relabel_eq_of_not_mem (S := {m | ∃ x : List Bool, x.length < 3 * K ∧ walk z x = m})
      (fun y hy => ?_) p hp
    have hl := h₃.length_le y
    exact ⟨τ₃ y, by omega, rfl⟩
  · rintro m ⟨x, hx, rfl⟩
    have hl := h₃'.length_le x
    have hx' : τ₃ (τ₃⁻¹ x) = x := τ₃.apply_symm_apply x
    refine ⟨τ₃⁻¹ x, ?_, ?_, fun b => ?_⟩
    · rw [hw₁ (τ₃⁻¹ x) (by omega), hx']
    · rw [hw₂ (τ₃⁻¹ x) (by omega), hx']
    · rw [hw₁ (τ₃⁻¹ x ++ [b]) (by rw [List.length_append, List.length_singleton]; omega),
        hw₂ (τ₃⁻¹ x ++ [b]) (by rw [List.length_append, List.length_singleton]; omega)]

end

end B0191
