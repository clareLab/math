module

public import B0176.LinearAlgebra.LinearSystem
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section

open B0176

noncomputable section

namespace B0183

open LinearMap Module

universe u v w z

variable {k : Type u} [Field k] {D : Type v} [AddCommGroup D] [Module k D]
  [FiniteDimensional k D] {E : Type w} [AddCommGroup E] [Module k E]
  {V : Type z} [AddCommGroup V] [Module k V] [FiniteDimensional k V]

omit [FiniteDimensional k V] in
theorem exists_separating_vector (T : E →ₗ[k] D →ₗ[k] V)
    (h : ∀ d ≠ (0 : D), finrank k D * finrank k D < finrank k (range (T.flip d))) :
    ∃ x, Function.Injective (T x) := by
  classical
  have hex : ∃ n : ℕ, ∃ x, finrank k (ker (T x)) = n := ⟨_, 0, rfl⟩
  obtain ⟨x, hx⟩ := Nat.find_spec hex
  refine ⟨x, (injective_iff_map_eq_zero _).mpr fun d hd => ?_⟩
  by_contra hn
  let W := range (T x)
  obtain ⟨π, hπ⟩ := LinearMap.exists_extend (LinearMap.id : W →ₗ[k] W)
  have he : ∀ a, π (T x a) = (T x).rangeRestrict a := by
    intro a
    have hg := LinearMap.congr_fun hπ ((T x).rangeRestrict a)
    exact hg
  let Ψ : E →ₗ[k] D →ₗ[k] W :=
    { toFun := fun y => π ∘ₗ T y
      map_add' := fun a b => by rw [map_add, LinearMap.comp_add]
      map_smul' := fun a b => by rw [map_smul, LinearMap.comp_smul]; rfl }
  have hk : ¬ ker Ψ ≤ ker (T.flip d) := by
    intro hle
    obtain ⟨g, hg⟩ := exists_comp_eq_of_ker_le _ _ hle
    have hle' : finrank k (range (T.flip d)) ≤ finrank k (D →ₗ[k] W) := by
      rw [← hg]
      exact (Submodule.finrank_mono (range_comp_le_range _ _)).trans g.finrank_range_le
    rw [Module.finrank_linearMap] at hle'
    exact (h d hn).not_ge (hle'.trans (Nat.mul_le_mul_left _ (T x).finrank_range_le))
  obtain ⟨y, hy, hdy⟩ := Set.not_subset.mp hk
  have hy' : ∀ a, π (T y a) = 0 := fun a => LinearMap.congr_fun (mem_ker.mp hy) a
  have hlt : ker (T (x + y)) < ker (T x) := by
    refine lt_iff_le_not_ge.mpr ⟨fun a ha => ?_, fun hle => hdy ?_⟩
    · have h' := congrArg π (mem_ker.mp ha)
      rw [map_add, LinearMap.add_apply, map_add, he, hy', add_zero, map_zero] at h'
      exact mem_ker.mpr (congrArg Subtype.val h')
    · have h' := mem_ker.mp (hle (mem_ker.mpr hd))
      rw [map_add, LinearMap.add_apply, hd, zero_add] at h'
      exact mem_ker.mpr h'
  have hdim := Submodule.finrank_lt_finrank_of_lt hlt
  rw [hx] at hdim
  exact Nat.find_min hex hdim ⟨x + y, rfl⟩

end B0183

namespace B0183

open LinearMap Module

universe u v w z

variable {k : Type u} [Field k] {D : Type v} [AddCommGroup D] [Module k D]
  [FiniteDimensional k D] {E : Type w} [AddCommGroup E] [Module k E]
  {V : Type z} [AddCommGroup V] [Module k V] [FiniteDimensional k V]

theorem finrank_range_le_quotient (f : E →ₗ[k] V) (W : Submodule k V) :
    finrank k (range f) ≤ finrank k (range (W.mkQ ∘ₗ f)) + finrank k W := by
  let g := W.mkQ ∘ₗ (range f).subtype
  have he : range g = range (W.mkQ ∘ₗ f) := by
    rw [range_comp, range_comp, Submodule.range_subtype]
  have hi : finrank k (ker g) ≤ finrank k W := by
    let L : ker g →ₗ[k] W :=
      { toFun := fun x => ⟨x.val.val, (Submodule.Quotient.mk_eq_zero W).mp (mem_ker.mp x.2)⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact LinearMap.finrank_le_finrank_of_injective (f := L) fun x y h =>
      Subtype.ext (Subtype.ext (congrArg (fun z : W => z.val) h))
  rw [← he, ← g.finrank_range_add_finrank_ker]
  exact Nat.add_le_add_left hi _

theorem exists_separating_family (T : E →ₗ[k] D →ₗ[k] V) (n : ℕ)
    (h : ∀ d ≠ (0 : D), finrank k D * finrank k D + n * finrank k D <
      finrank k (range (T.flip d))) :
    ∃ x : Fin n → E, ∀ d : Fin n → D, (∑ i, T (x i) (d i)) = 0 → d = 0 := by
  induction n with
  | zero => exact ⟨fun i => Fin.elim0 i, fun _ _ => Subsingleton.elim _ _⟩
  | succ n ih =>
    obtain ⟨x, hx⟩ := ih (fun d hd => lt_of_le_of_lt
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ n)) _) (h d hd))
    let S : (Fin n → D) →ₗ[k] V := ∑ i, T (x i) ∘ₗ LinearMap.proj i
    have hs : ∀ d, S d = ∑ i, T (x i) (d i) := fun d => by simp [S]
    let W := range S
    have hw : finrank k W ≤ n * finrank k D := by
      simpa [Module.finrank_pi_fintype] using S.finrank_range_le
    let U : E →ₗ[k] D →ₗ[k] (V ⧸ W) :=
      { toFun := fun y => W.mkQ ∘ₗ T y
        map_add' := fun a b => by rw [map_add, LinearMap.comp_add]
        map_smul' := fun a b => by rw [map_smul, LinearMap.comp_smul]; rfl }
    have hu : ∀ d ≠ (0 : D), finrank k D * finrank k D < finrank k (range (U.flip d)) := by
      intro d hd
      have h1 := (h d hd).trans_le (finrank_range_le_quotient (T.flip d) W)
      rw [Nat.succ_mul] at h1
      change _ < finrank k (range (W.mkQ ∘ₗ T.flip d))
      omega
    obtain ⟨y, hy⟩ := exists_separating_vector U hu
    refine ⟨Fin.cons y x, fun d hd => ?_⟩
    rw [Fin.sum_univ_succ] at hd
    simp only [Fin.cons_zero, Fin.cons_succ] at hd
    have h0 : d 0 = 0 := by
      apply hy
      rw [map_zero]
      apply (Submodule.Quotient.mk_eq_zero W).mpr
      rw [eq_neg_of_add_eq_zero_left hd]
      apply W.neg_mem
      exact ⟨Fin.tail d, hs _⟩
    rw [h0, map_zero, zero_add] at hd
    have he := hx (Fin.tail d) hd
    exact funext fun i => Fin.cases h0 (fun j => congrFun he j) i

end B0183
