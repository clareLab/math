module

public import B0073.Code.Scalars

@[expose] public section

namespace B0126

open B0073 B0073.Network

namespace Network

variable {N : B0073.Network} {F : Type*} [Field F] {k : ℕ}

def blockEmbedding (F : Type*) [Field F] (S : Type) (B k : ℕ) (b : Fin B) :
    (S × Fin k → F) →ₗ[F] (S × Fin (B * k) → F) where
  toFun x j :=
    if (finProdFinEquiv.symm j.2).1 = b then x (j.1, (finProdFinEquiv.symm j.2).2) else 0
  map_add' x y := by
    funext j
    simp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' c x := by
    funext j
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

theorem blockEmbedding_single (S : Type) [DecidableEq S] (B : ℕ) (b : Fin B) (i : S)
    (a : Fin k) : blockEmbedding F S B k b (Pi.single (i, a) 1) =
      Pi.single (i, finProdFinEquiv (b, a)) 1 := by
  funext j
  obtain ⟨i', q⟩ := j
  obtain ⟨⟨b', a'⟩, rfl⟩ := finProdFinEquiv.surjective q
  simp only [blockEmbedding, LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply]
  by_cases hb : b' = b
  · subst hb
    simp [Pi.single_apply]
  · rw [ite_eq_right hb, Pi.single_eq_of_ne]
    intro h
    apply hb
    have := congrArg (fun j : S × Fin (B * k) => (finProdFinEquiv.symm j.2).1) h
    simpa using this

theorem achievesRate_mul_left {n : ℕ} (B : ℕ) (h : N.AchievesRate F k n) :
    N.AchievesRate F (B * k) (n * B) := by
  refine N.achievesRate_of_expand (fun b x => blockEmbedding F N.S B k b x)
    (fun b x y => map_add _ x y) (fun b => map_zero (blockEmbedding F N.S B k b))
    (fun b c x => ?_) (fun b i a => ?_) (fun i q => ?_) h
  · rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)
  · rw [blockEmbedding_single]
    exact Submodule.subset_span ⟨_, rfl⟩
  · obtain ⟨⟨b, a⟩, rfl⟩ := finProdFinEquiv.surjective q
    rw [← blockEmbedding_single]
    exact Submodule.subset_span ⟨(a, b), rfl⟩

end Network

end B0126
