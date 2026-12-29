module

public import B0188.ProP.RepresentationProduct

@[expose] public section

open B0176 B0183

namespace B0188

open LinearMap Module

universe u v w

variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]
  [FiniteDimensional k V] (Z : Module.End k V)

theorem finrank_map_add_le_of_ker (U W : Submodule k V) (hu : U ≤ W) (hz : U ≤ ker Z) :
    finrank k (W.map Z) + finrank k U ≤ finrank k W := by
  let L := Z ∘ₗ W.subtype
  let F : U →ₗ[k] ker L :=
    { toFun := fun x => ⟨⟨x.val, hu x.property⟩, hz x.property⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hi : Function.Injective F := fun _ _ e =>
    Subtype.ext (congrArg (fun y : ker L => y.val.val) e)
  have he : range L = W.map Z := by unfold L; rw [range_comp, Submodule.range_subtype]
  rw [← he, ← L.finrank_range_add_finrank_ker]
  exact Nat.add_le_add_left (LinearMap.finrank_le_finrank_of_injective (f := F) hi) _

theorem finrank_map_pow_add_le (U W : Submodule k V) (a n : ℕ)
    (hu : ∀ i < n, U ≤ W.map (Z ^ (a + i))) (hz : U ≤ ker Z) :
    finrank k (W.map (Z ^ (a + n))) + n * finrank k U ≤ finrank k (W.map (Z ^ a)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := finrank_map_add_le_of_ker Z U _ (hu n (Nat.lt_succ_self _)) hz
    have he : (W.map (Z ^ (a + n))).map Z = W.map (Z ^ (a + n + 1)) := by
      rw [pow_succ']
      ext x
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        exact ⟨y, hy, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    rw [he] at h
    have hh := ih fun i hi => hu i (Nat.lt_succ_of_lt hi)
    rw [Nat.succ_mul, ← Nat.add_assoc a n 1]
    omega

theorem finrank_two_layers_le (X Y W : Submodule k V) {b n : ℕ}
    (hn : Z ^ (b + n + 1) = 0) (hx : X ≤ W) (hy : Y.map (Z ^ b) ≤ W)
    (hs : ∀ i x, x ∈ W → (Z ^ i) x ∈ W) :
    (n + 1) * finrank k (Y.map (Z ^ (b + n))) + b * finrank k (X.map (Z ^ (b + n))) ≤
      finrank k W := by
  have hk (T : Submodule k V) : T.map (Z ^ (b + n)) ≤ ker Z := by
    rintro _ ⟨x, _, rfl⟩
    rw [mem_ker, ← mul_apply_eq_comp, ← pow_succ', hn]
    rfl
  have hi (i : ℕ) (h : i < n + 1) : Y.map (Z ^ (b + n)) ≤ W.map (Z ^ (0 + i)) := by
    rintro _ ⟨y, hY, rfl⟩
    refine ⟨_, hs (n - i) _ (hy ⟨y, hY, rfl⟩), ?_⟩
    rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← pow_add, ← pow_add]
    rw [show 0 + i + (n - i) + b = b + n by omega]
  have hj (i : ℕ) (h : i < b) : X.map (Z ^ (b + n)) ≤ W.map (Z ^ (n + 1 + i)) := by
    rintro _ ⟨x, hX, rfl⟩
    refine ⟨_, hs (b - 1 - i) _ (hx hX), ?_⟩
    rw [← mul_apply_eq_comp, ← pow_add, show n + 1 + i + (b - 1 - i) = b + n by omega]
  have h₁ := finrank_map_pow_add_le Z _ W 0 (n + 1) hi (hk Y)
  have h₂ := finrank_map_pow_add_le Z _ W (n + 1) b hj (hk X)
  have h₃ := Submodule.finrank_map_le (Z ^ 0) W
  rw [Nat.zero_add] at h₁
  omega

end B0188
