module

public import B0178.Configuration.PrismInterval

@[expose] public section

namespace B0178

open Function PrismPoint

variable {ι K : Type} [DecidableEq ι] [Field K] {N l : ℕ}

def HasSlope (f : (ι → K) → K) (i : ι) (c : K) : Prop :=
  ∀ t u v, f (update t i u) - f (update t i v) = c * (u - v)

def HasSparseZeros (l : ℕ) (f : (ι → K) → K) : Prop :=
  ∃ i : ι, ∀ t : ι → K,
    (∀ u v : K, f (update t i u) = 0 → f (update t i v) = 0 → u = v) ∨
    ∃ (a : ℕ) (c d : K), 1 < a ∧ a < l ∧
      ∀ u : K, f (update t i u) = 0 → u ^ a + c * u + d = 0

variable {f g : (ι → K) → K} {i : ι} {a b : K}

theorem HasSlope.sub (hf : HasSlope f i a) (hg : HasSlope g i b) :
    HasSlope (fun t => f t - g t) i (a - b) := by
  intro t u v
  rw [sub_sub_sub_comm, hf t u v, hg t u v, sub_mul]

theorem HasSlope.add (hf : HasSlope f i a) (hg : HasSlope g i b) :
    HasSlope (fun t => f t + g t) i (a + b) := by
  intro t u v
  rw [add_sub_add_comm, hf t u v, hg t u v, add_mul]

theorem HasSlope.sparse (hf : HasSlope f i a) (ha : a ≠ 0) : HasSparseZeros l f := by
  refine ⟨i, fun t => Or.inl fun u v hu hv => ?_⟩
  have he := hf t u v
  rw [hu, hv, sub_self] at he
  exact sub_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_left ha)

theorem HasSlope.power_sub (hf : HasSlope f i a) {r : ℕ} (hr : 1 < r) (hl : r < l) :
    HasSparseZeros l (fun t => t i ^ r - f t) := by
  refine ⟨i, fun t => Or.inr ⟨r, -a, -f (update t i 0), hr, hl, fun u hu => ?_⟩⟩
  simp only [update_self] at hu
  have he := hf t u 0
  rw [sub_zero] at he
  rw [sub_eq_zero.mp hu, neg_mul]
  linear_combination he

theorem prismAssignment_edge (t : PrismParam N → K) (c : Fin 2) (j : Fin (prismSize N)) :
    prismAssignment (l := l) t (edge c j) = prismFlow (l := l) t 1 (edge c j) := rfl

theorem prismAssignment_rung (t : PrismParam N → K) (i : {i // ¬ IsMissing N i}) :
    prismAssignment (l := l) t (rung i) = prismSign i.val (prismIncrement t 1 0 i.val) := rfl

theorem hasSlope_edge_base (c d : Fin 2) (j : Fin (prismSize N)) :
    HasSlope (fun t : PrismParam N → K => prismAssignment (l := l) t (edge c j))
      (.inr d) (if c = d then -1 else 0) := by
  intro t u v
  beta_reduce
  rw [prismAssignment_edge, prismAssignment_edge, prismFlow_edge_sub_update_base]
  split <;> simp

theorem hasSlope_edge_rung (c : Fin 2) (j : Fin (prismSize N)) (k : RungParam N) :
    HasSlope (fun t : PrismParam N → K => prismAssignment (l := l) t (edge c j))
      (.inl k) (if prismPosition j < prismPosition k.val then prismSign k.val 1 else 0) := by
  intro t u v
  beta_reduce
  rw [prismAssignment_edge, prismAssignment_edge, prismFlow_edge_sub_update]
  unfold prismSign
  split_ifs <;> simp

theorem hasSlope_edge (c : Fin 2) (j : Fin (prismSize N)) (q : PrismParam N) :
    ∃ a : K, HasSlope (fun t => prismAssignment (l := l) t (edge c j)) q a := by
  cases q with
  | inl k => exact ⟨_, hasSlope_edge_rung c j k⟩
  | inr d => exact ⟨_, hasSlope_edge_base c d j⟩

theorem hasSlope_rung_base (i : {i : Fin (prismSize N) // ¬ IsMissing N i}) (c : Fin 2) :
    HasSlope (fun t : PrismParam N → K => prismAssignment (l := l) t (rung i)) (.inr c) 0 := by
  intro t u v
  simp [prismAssignment, prismFlow, prismIncrement, signedParameter]

theorem hasSlope_rung_rung (i : {i : Fin (prismSize N) // ¬ IsMissing N i}) (k : RungParam N) :
    HasSlope (fun t : PrismParam N → K => prismAssignment (l := l) t (rung i)) (.inl k)
      (if i.val = prismOne N then prismSign k.val 1 else if i.val = k.val then 1 else 0) := by
  intro t u v
  beta_reduce
  by_cases hi : i.val = prismOne N
  · have hk : i.val ≠ k.val := by
      intro h
      exact k.property.2 (congrArg Fin.val (h.symm.trans hi))
    rw [prismAssignment_rung, prismAssignment_rung,
      show ∀ r : K, prismSign i.val r = -r by simp [hi, prismSign, prismOne],
      show ∀ r : K, prismSign i.val r = -r by simp [hi, prismSign, prismOne],
      neg_sub_neg, prismIncrement_sub_update, ite_eq_right hk, ite_eq_left hi,
      ite_eq_left hi, zero_sub]
    unfold prismSign
    split <;> simp [neg_sub]
  · have hn : i.val.val ≠ 1 := fun h => hi (Fin.ext h)
    let q : PrismParam N := .inl ⟨i.val, i.property, hn⟩
    change prismAssignment (l := l) _ (ofParam q) - prismAssignment (l := l) _ (ofParam q) = _
    rw [prismAssignment_ofParam, prismAssignment_ofParam, ite_eq_right hi]
    by_cases h : i.val = k.val
    · have hq : q = .inl k := congrArg Sum.inl (Subtype.ext h)
      simp [hq, h]
    · have hq : q ≠ .inl k := fun he => h (congrArg Subtype.val (Sum.inl.inj he))
      simp [hq, h]

end B0178
