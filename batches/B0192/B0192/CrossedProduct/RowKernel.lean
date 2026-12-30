module

public import B0192.CrossedProduct.CosetComponent
public import B0192.CrossedProduct.VirtualFreeness

@[expose] public section

namespace B0192

open MonoidAlgebra

variable {R : Type*} [Ring R] {n : ℕ}

def rowMap (a : Fin n → R) : (Fin n → R) →ₗ[R] R where
  toFun x := ∑ i, x i * a i
  map_add' x y := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.mul_sum, mul_assoc]

theorem isLeftCoherent_iff_fg_row :
    IsLeftCoherent R ↔ ∀ (n : ℕ) (a : Fin n → R), (rowMap a).ker.FG := by
  refine ⟨fun h _ _ => fg_ker_of_isLeftCoherent h _, fun h I hI => ?_⟩
  have : Module.Finite R I := Module.Finite.of_fg hI
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R I
  apply Module.finitePresentation_of_free_of_surjective f hf
  let a (i : Fin n) : R := (f (Pi.single i 1)).val
  have he (x : Fin n → R) : (f x).val = rowMap a x := by
    have hs (i : Fin n) : (fun j => if i = j then (1 : R) else 0) = Pi.single i 1 := by
      funext j
      simp [Pi.single_apply, eq_comm]
    conv_lhs => rw [pi_eq_sum_univ x]
    simp only [hs]
    simp [a, rowMap]
  have hk : f.ker = (rowMap a).ker := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.mem_ker, ← he]
    exact ⟨fun h => by rw [h]; rfl, fun h => Subtype.ext h⟩
  rw [hk]
  exact h _ _

variable {G k : Type*} [Group G] [Ring k] (H : Subgroup G)

theorem rowMap_ker_eq_span (a : Fin n → MonoidAlgebra k H) :
    let φ := mapDomainRingHom k H.subtype
    (rowMap (φ ∘ a)).ker =
      Submodule.span (MonoidAlgebra k G) ((fun x => φ ∘ x) '' (rowMap a).ker) := by
  intro φ
  apply le_antisymm
  · intro x hx
    let y (g : G) := cosetComponent H g ∘ x
    have hy (g : G) : y g ∈ (rowMap a).ker := by
      have hh := congrArg (cosetComponent H g) (LinearMap.mem_ker.mp hx)
      change cosetComponent H g (∑ i, x i * mapDomainRingHom k H.subtype (a i)) = _ at hh
      rw [map_sum, map_zero] at hh
      simp only [cosetComponent_mul] at hh
      exact hh
    obtain ⟨s, hs⟩ := exists_coset_decomposition H x
    have he : x = ∑ i ∈ s, (single i.out (1 : k)) • (φ ∘ y i.out) := by
      funext j
      rw [Finset.sum_apply]
      exact (hs j).symm
    rw [he]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨y i.out, hy _, rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨x, hx, rfl⟩
    change ∑ i, φ (x i) * φ (a i) = 0
    simp only [← map_mul, ← map_sum]
    exact (congrArg φ (LinearMap.mem_ker.mp hx)).trans (map_zero φ)

theorem fg_rowMap_ker_of_subgroup (a : Fin n → MonoidAlgebra k H)
    (h : (rowMap a).ker.FG) :
    (rowMap (mapDomainRingHom k H.subtype ∘ a)).ker.FG := by
  classical
  let φ := mapDomainRingHom k H.subtype
  let F (x : Fin n → MonoidAlgebra k H) := φ ∘ x
  obtain ⟨s, hs, he⟩ := Submodule.fg_def.mp h
  let W := Submodule.span (MonoidAlgebra k G) (F '' s)
  have hw : (rowMap (φ ∘ a)).ker = W := by
    rw [rowMap_ker_eq_span H a, ← he]
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono
      (Set.image_mono Submodule.subset_span))
    rintro _ ⟨x, hx, rfl⟩
    change F x ∈ W
    induction hx using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span ⟨_, hx, rfl⟩
    | zero =>
      rw [show F 0 = 0 from funext fun _ => map_zero φ]
      exact W.zero_mem
    | add x y _ _ hx hy =>
      rw [show F (x + y) = F x + F y from funext fun i => map_add φ _ _]
      exact W.add_mem hx hy
    | smul a x _ hx =>
      rw [show F (a • x) = φ a • F x from funext fun i => map_mul φ _ _]
      exact W.smul_mem _ hx
  rw [hw]
  exact Submodule.fg_span (hs.image F)

end B0192
