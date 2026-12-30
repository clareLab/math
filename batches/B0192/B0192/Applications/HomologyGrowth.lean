module

public import B0192.Applications.ResidualChain
public import B0192.Propositions
public import B0158.NullityTransfer

public section

namespace B0192

open Filter Topology Lueck B0096

namespace ResidualChain

variable {F G : Type} [Group F] [Group G] {p : ℕ} [Fact p.Prime] {a b : ℕ}

theorem intersection_comap {N : Subgroup F} (ι : N →* G)
    {A B : Subgroup G} {C D : Subgroup F}
    (h : A.comap ι = C.subgroupOf N) (k : B.comap ι = D.subgroupOf N) :
    (A ⊓ B).comap ι = (C ⊓ D).subgroupOf N := by
  rw [Subgroup.comap_inf, h, k]
  rfl

theorem limits_of_differences {f g : ℕ → ℝ} {l : ℝ}
    (h : Tendsto (fun j => f j - g j) atTop (𝓝 0)) (hg : Tendsto g atTop (𝓝 l)) :
    Tendsto f atTop (𝓝 l) := by
  simpa only [sub_add_cancel, zero_add] using h.add hg

theorem homology_limits (M : Matrix (Fin a) (Fin b) (MonoidAlgebra (ZMod p) F))
    (N : Subgroup F) [N.FiniteIndex] (χ : ℤ)
    (c : Lueck.ResidualChain F) (u : Lueck.ResidualChain G) {l : ℝ} (hl : HasLimit M c l)
    (hu : u.IsPChain p) (hn : 0 ≤ χ)
    (h : Tendsto (fun j => (groupBetti (ZMod p) (u.term j) 4 : ℝ) / (u.term j).index -
          N.index * normalizedNullity M (c.term j)) atTop (𝓝 0) ∧
        Tendsto (fun j => (groupBetti (ZMod p) (u.term j) 3 : ℝ) / (u.term j).index -
          N.index * (normalizedNullity M (c.term j) + χ)) atTop (𝓝 0)) :
    HasHomologyGrowth p u.term (N.index * l) (N.index * χ.toNat) := by
  have he : ((χ.toNat : ℕ) : ℝ) = χ := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hn]
  unfold HasLimit at hl
  refine ⟨residual u, hu, limits_of_differences h.1 (tendsto_const_nhds.mul hl), ?_⟩
  convert limits_of_differences h.2
    (tendsto_const_nhds.mul (hl.add tendsto_const_nhds)) using 2
  rw [Nat.cast_mul, he]
  ring

theorem nonnegative_offset (M : Matrix (Fin a) (Fin b) (MonoidAlgebra (ZMod p) F))
    (N : Subgroup F) [N.FiniteIndex] (χ : ℤ)
    (c : Lueck.ResidualChain F) (u : Lueck.ResidualChain G) (hz : HasLimit M c 0)
    (h : Tendsto (fun j => (groupBetti (ZMod p) (u.term j) 3 : ℝ) / (u.term j).index -
      N.index * (normalizedNullity M (c.term j) + χ)) atTop (𝓝 0)) : 0 ≤ χ := by
  unfold HasLimit at hz
  have ht := limits_of_differences h (tendsto_const_nhds.mul (hz.add tendsto_const_nhds))
  have h0 : (0 : ℝ) ≤ N.index * (0 + χ) :=
    ge_of_tendsto' ht fun j => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  rw [zero_add] at h0
  have ht' := nonneg_of_mul_nonneg_right h0 (index_cast_pos N)
  exact_mod_cast ht'

end ResidualChain

end B0192
