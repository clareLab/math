module

public import B0188.ProP.NilpotentRank

@[expose] public section

open B0176 B0183

namespace B0188

open LinearMap Module

universe u v w

variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]
  [FiniteDimensional k V] {Y : Type w} [AddCommGroup Y] [Module k Y]
  [FiniteDimensional k Y] (Z : Module.End k V)

theorem finrank_ker_pow_le (n : ℕ) :
    finrank k (ker (Z ^ n)) ≤ n * finrank k (ker Z) := by
  induction n with
  | zero => simp [Module.End.one_eq_id]
  | succ n ih =>
    let U := ker (Z ^ (n + 1))
    let L := Z ∘ₗ U.subtype
    have hr : range L ≤ ker (Z ^ n) := by
      rintro _ ⟨x, rfl⟩
      have hx := mem_ker.mp x.property
      rw [pow_succ, mul_apply_eq_comp] at hx
      exact mem_ker.mpr hx
    let F : ker L →ₗ[k] ker Z :=
      { toFun := fun x => ⟨x.val.val, x.property⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hd := LinearMap.finrank_le_finrank_of_injective (f := F)
      (fun x y e => Subtype.ext (Subtype.ext (congrArg (fun z : ker Z => z.val) e)))
    change finrank k U ≤ _
    rw [← L.finrank_range_add_finrank_ker, Nat.succ_mul]
    exact Nat.add_le_add ((Submodule.finrank_mono hr).trans ih) hd

theorem ker_pow_eq_of_nilpotent (F : V →ₗ[k] Y) (n : ℕ) (hn : Z ^ (n + 1) = 0)
    (hd : finrank k V = (n + 1) * finrank k Y) (hk : ker F ≤ range Z) :
    ker (Z ^ n) = ker F := by
  have hr : range Z ≤ ker (Z ^ n) := by
    rintro _ ⟨v, rfl⟩
    rw [mem_ker, ← mul_apply_eq_comp, ← pow_succ, hn]
    rfl
  have h₁ := F.finrank_range_add_finrank_ker
  have h₂ := Z.finrank_range_add_finrank_ker
  have h₃ := (range F).finrank_le
  have h₄ := Submodule.finrank_mono hk
  have h₅ : finrank k (ker Z) ≤ finrank k Y := by omega
  have h₆ := (finrank_ker_pow_le Z n).trans (Nat.mul_le_mul_left n h₅)
  rw [Nat.succ_mul] at hd
  exact (Submodule.eq_of_le_of_finrank_le (hk.trans hr) (by omega)).symm

omit [FiniteDimensional k Y] in
theorem finrank_map_le_map_of_ker (F : V →ₗ[k] Y) (X : Submodule k V) (hk : ker Z ≤ ker F) :
    finrank k (X.map F) ≤ finrank k (X.map Z) := by
  obtain ⟨g, hg⟩ := exists_comp_eq_of_ker_le _ _ hk
  have h : X.map F ≤ (X.map Z).map g := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, LinearMap.congr_fun hg x⟩
  exact (Submodule.finrank_mono h).trans (Submodule.finrank_map_le _ _)

theorem finrank_two_quotients_le (F : V →ₗ[k] Y) (X T W : Submodule k V) {b n : ℕ}
    (hn : Z ^ (b + n + 1) = 0) (hd : finrank k V = (b + n + 1) * finrank k Y)
    (hk : ker F ≤ range Z) (hx : X ≤ W) (ht : T.map (Z ^ b) ≤ W)
    (hs : ∀ i x, x ∈ W → (Z ^ i) x ∈ W) :
    (n + 1) * finrank k (T.map F) + b * finrank k (X.map F) ≤ finrank k W := by
  have he := ker_pow_eq_of_nilpotent Z F (b + n) hn hd hk
  have h (U : Submodule k V) := finrank_map_le_map_of_ker _ F U he.le
  exact (Nat.add_le_add (Nat.mul_le_mul_left _ (h T)) (Nat.mul_le_mul_left _ (h X))).trans
    (finrank_two_layers_le Z X T W hn hx ht hs)

end B0188
