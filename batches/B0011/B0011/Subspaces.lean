module

public import B0011.Expanders
public import B0011.Filtration

@[expose] public section

namespace B0011

open Module
open OAI.Computability.VPVNP
open OAI.Computability.VPVNP.Grassmann
open OAI.Computability.VPVNP.WireTensor

noncomputable def dotOrthogonal {n : ℕ} (U : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    Submodule (ZMod 2) (Fin n → ZMod 2) :=
  U.dualAnnihilator.map ((Pi.basisFun (ZMod 2) (Fin n)).toDualEquiv.symm :
    Module.Dual (ZMod 2) (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2))

theorem finrank_dotOrthogonal_add {n : ℕ} (U : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    finrank (ZMod 2) (dotOrthogonal U) + finrank (ZMod 2) U = n := by
  unfold dotOrthogonal
  rw [LinearEquiv.finrank_map_eq, add_comm, Subspace.finrank_add_finrank_dualAnnihilator_eq,
    Module.finrank_fin_fun]

theorem dotOrthogonal_inf {n : ℕ} (U V : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    dotOrthogonal (U ⊓ V) = dotOrthogonal U ⊔ dotOrthogonal V := by
  unfold dotOrthogonal
  rw [Subspace.dualAnnihilator_inf_eq, Submodule.map_sup]

theorem finrank_prod_submodule {K M N : Type*} [Field K] [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] [FiniteDimensional K M] [FiniteDimensional K N]
    (P : Submodule K M) (Q : Submodule K N) :
    finrank K (P.prod Q) = finrank K P + finrank K Q := by
  rw [(Submodule.prodEquiv P Q).finrank_eq, Module.finrank_prod]

abbrev BlockSpace (n p : ℕ) :=
  (Fin n → ZMod 2) × ((Fin n → ZMod 2) × ((Fin p → ZMod 2) × (Fin p → ZMod 2)))

noncomputable def blockSubspace (n p : ℕ) (U : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    Submodule (ZMod 2) (BlockSpace n p) :=
  U.prod ((dotOrthogonal U).prod ((⊤ : Submodule (ZMod 2) (Fin p → ZMod 2)).prod ⊥))

theorem finrank_blockSubspace (n p : ℕ) (U : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    finrank (ZMod 2) (blockSubspace n p U) = n + p := by
  have h := finrank_dotOrthogonal_add U
  unfold blockSubspace
  rw [finrank_prod_submodule, finrank_prod_submodule, finrank_prod_submodule, finrank_top,
    finrank_bot, Module.finrank_fin_fun]
  omega

theorem finrank_blockSubspace_sup (n p : ℕ) (U V : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    finrank (ZMod 2) ↥(blockSubspace n p U ⊔ blockSubspace n p V) =
      n + p + subspaceDistance U V := by
  have h := finrank_dotOrthogonal_add (U ⊓ V)
  have hs := Submodule.finrank_sup_add_finrank_inf_eq U V
  have hU := Submodule.finrank_mono (inf_le_left : U ⊓ V ≤ U)
  have hV := Submodule.finrank_mono (inf_le_right : U ⊓ V ≤ V)
  unfold blockSubspace
  rw [Submodule.prod_sup_prod, Submodule.prod_sup_prod, sup_idem, ← dotOrthogonal_inf,
    finrank_prod_submodule, finrank_prod_submodule, finrank_prod_submodule, finrank_top,
    finrank_bot, Module.finrank_fin_fun]
  unfold subspaceDistance
  omega

theorem subspaceDistance_le {n : ℕ} (U V : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    subspaceDistance U V ≤ n := by
  have hs := Submodule.finrank_sup_add_finrank_inf_eq U V
  have hle : finrank (ZMod 2) ↥(U ⊔ V) ≤ n :=
    (Submodule.finrank_le _).trans (Module.finrank_fin_fun (ZMod 2)).le
  unfold subspaceDistance
  omega

theorem exists_plane_embedding (n m : ℕ) (h : n < m) :
    ∃ e : Submodule (ZMod 2) (Fin n → ZMod 2) → Plane m,
      ∀ U V, HasType (subspaceDistance U V) (e U) (e V) := by
  have hdim : finrank (ZMod 2) (BlockSpace n (m - n)) = finrank (ZMod 2) (Space m) := by
    simp only [BlockSpace, Space, Module.finrank_prod, Module.finrank_fin_fun]
    omega
  let ψ := LinearEquiv.ofFinrankEq (BlockSpace n (m - n)) (Space m) hdim
  refine ⟨fun U => ⟨(blockSubspace n (m - n) U).map (ψ : BlockSpace n (m - n) →ₗ[ZMod 2] Space m),
    ?_⟩, fun U V => ?_⟩
  · rw [LinearEquiv.finrank_map_eq, finrank_blockSubspace]
    omega
  · unfold HasType
    rw [← Submodule.map_sup, LinearEquiv.finrank_map_eq, finrank_blockSubspace_sup]
    omega

theorem subspaces_realizable_of_two_le (k : Type*) [Field k]
    (h : ¬ HasSpectralPointExpanders k) {n : ℕ} (hn : 2 ≤ n) :
    RealizableUpToScale k
      (fun U V : Submodule (ZMod 2) (Fin n → ZMod 2) => √(subspaceDistance U V : ℝ)) := by
  classical
  by_contra hnot
  have : Finite (Submodule (ZMod 2) (Fin n → ZMod 2)) :=
    Finite.of_injective _ SetLike.coe_injective
  let := Fintype.ofFinite (Submodule (ZMod 2) (Fin n → ZMod 2))
  obtain ⟨e, he⟩ := exists_plane_embedding n (2 ^ n) Nat.lt_two_pow_self
  let w := Pi.basisFun (ZMod 2) (Fin n)
  let c : Submodule (ZMod 2) (Fin n → ZMod 2) :=
    Submodule.span (ZMod 2) (Set.range (w ∘ Fin.castLE hn))
  let b : Submodule (ZMod 2) (Fin n → ZMod 2) :=
    Submodule.span (ZMod 2) {w (Fin.castLE hn 0)}
  have hc : finrank (ZMod 2) c = 2 := by
    rw [finrank_span_eq_card (w.linearIndependent.comp _ (Fin.castLE_injective hn)),
      Fintype.card_fin]
  have hb : finrank (ZMod 2) b = 1 := finrank_span_singleton (w.ne_zero _)
  have hbc : b ≤ c := Submodule.span_mono (Set.singleton_subset_iff.mpr ⟨0, rfl⟩)
  have q1 : subspaceDistance ⊥ b = 1 := by
    unfold subspaceDistance
    rw [bot_inf_eq, finrank_bot, hb]
  have q2 : subspaceDistance b c = 1 := by
    unfold subspaceDistance
    rw [inf_eq_left.mpr hbc, hb, hc]
  have q3 : subspaceDistance ⊥ c = 2 := by
    unfold subspaceDistance
    rw [bot_inf_eq, finrank_bot, hc]
  exact h (hasSpectralPointExpanders_of_exclusion k (by omega : 0 < n) subspaceDistance e
    (fun U V => (subspaceDistance_le U V).trans_lt Nat.lt_two_pow_self) he ⊥ b c
    (by simp only [q1, q2, q3]; norm_num) hnot)

noncomputable def zeroExtension (n N : ℕ) : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin N → ZMod 2) :=
  LinearMap.pi fun i => if h : (i : ℕ) < n then LinearMap.proj ⟨i, h⟩ else 0

theorem zeroExtension_injective {n N : ℕ} (h : n ≤ N) : Function.Injective (zeroExtension n N) := by
  intro v w hvw
  funext j
  have := congrFun hvw (Fin.castLE h j)
  simpa [zeroExtension] using this

theorem subspaceDistance_map {n N : ℕ} (f : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin N → ZMod 2))
    (hf : Function.Injective f) (U V : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    subspaceDistance (U.map f) (V.map f) = subspaceDistance U V := by
  unfold subspaceDistance
  rw [← Submodule.map_inf f hf, ← (Submodule.equivMapOfInjective f hf U).finrank_eq,
    ← (Submodule.equivMapOfInjective f hf V).finrank_eq,
    ← (Submodule.equivMapOfInjective f hf (U ⊓ V)).finrank_eq]

theorem subspaces_realizable (k : Type*) [Field k] (h : ¬ HasSpectralPointExpanders k)
    (n : ℕ) :
    RealizableUpToScale k
      (fun U V : Submodule (ZMod 2) (Fin n → ZMod 2) => √(subspaceDistance U V : ℝ)) := by
  have hN := subspaces_realizable_of_two_le k h (le_max_right n 2)
  have hr := hN.relabel
    (fun U : Submodule (ZMod 2) (Fin n → ZMod 2) => U.map (zeroExtension n (max n 2)))
  simpa only [subspaceDistance_map _ (zeroExtension_injective (le_max_left n 2))] using hr

end B0011
