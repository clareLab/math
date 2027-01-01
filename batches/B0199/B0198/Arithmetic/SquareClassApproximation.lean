module

public import B0198.Arithmetic.LocalClasses
public import B0198.Arithmetic.WeakApproximation
public import B0198.Arithmetic.Valuations

public section

namespace B0198.Arithmetic

open NumberField Set Filter
open scoped Topology

variable {K : Type*} [Field K] [NumberField K]

def realizes (k : Type*) [Field k] [Algebra K k] (a : SquareClass k) (x : K) : Prop :=
  ∃ h : x ≠ 0, localClass k (QuotientGroup.mk (Units.mk0 x h)) = a

theorem exists_open_squareClass (v : AbsoluteValue K ℝ)
    (k : Type*) [NontriviallyNormedField k] [CompleteSpace k] [Algebra K k]
    (hd : DenseRange (algebraMap K k)) (hv : ∀ x : K, ‖algebraMap K k x‖ = v x)
    (a : SquareClass k) :
    ∃ U : Set (WithAbs v), IsOpen U ∧ U.Nonempty ∧
      ∀ x : K, (WithAbs.equiv _).symm x ∈ U → realizes k a x := by
  obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective a
  let f := (algebraMap K k).comp (WithAbs.equiv v).toRingHom
  have hc : Continuous f := by
    apply Isometry.continuous
    exact AddMonoidHomClass.isometry_of_norm f fun x => hv _
  let B := {y : k | y ≠ 0 ∧ ∃ t : k, t ^ 2 = z.val⁻¹ * y}
  have hb : B ∈ 𝓝 z.val := by
    have ht : Tendsto (fun y : k => z.val⁻¹ * y) (𝓝 z.val) (𝓝 1) := by
      simpa using (tendsto_id (x := 𝓝 z.val)).const_mul z.val⁻¹
    exact inter_mem (isOpen_ne.mem_nhds z.ne_zero)
      (ht.eventually (powers_mem_nhds_one 2 (two_ne_zero_of_algebra (K := K) k)))
  obtain ⟨b, hb'⟩ := hd.mem_nhds (interior_mem_nhds.mpr hb)
  refine ⟨f ⁻¹' interior B, isOpen_interior.preimage hc, ⟨(WithAbs.equiv _).symm b, ?_⟩, ?_⟩
  · simpa [f] using hb'
  intro x hx
  have hm : algebraMap K k x ∈ B := interior_subset (show algebraMap K k x ∈ interior B by
    simpa [f] using hx)
  obtain ⟨hx0, t, ht⟩ := hm
  have hx' : x ≠ 0 := (map_ne_zero (algebraMap K k)).mp hx0
  have ht0 : t ≠ 0 := by
    intro he
    rw [he, zero_pow (by decide : 2 ≠ 0)] at ht
    exact mul_ne_zero (inv_ne_zero z.ne_zero) hx0 ht.symm
  refine ⟨hx', ?_⟩
  rw [localClass_mk, eq_comm, squareClass_eq]
  refine ⟨Units.mk0 t ht0, Units.ext ?_⟩
  rw [Units.val_mul]
  change algebraMap K k x = z.val * _
  rw [Units.val_pow_eq_pow_val, Units.val_mk0, ht, mul_inv_cancel_left₀ z.ne_zero]

open scoped Valued in
theorem finite_squareClass_open (p : PrimeIdeal K) (a : SquareClass (p.adicCompletion K)) :
    ∃ U : Set (WithAbs (FinitePlace.mk p).val), IsOpen U ∧ U.Nonempty ∧
      ∀ x : K, (WithAbs.equiv _).symm x ∈ U → realizes (p.adicCompletion K) a x :=
  exists_open_squareClass _ _ (p.denseRange_algebraMap K) (fun _ => rfl) a

theorem infinite_squareClass_open (v : InfinitePlace K) (a : SquareClass v.Completion) :
    ∃ U : Set (WithAbs v.val), IsOpen U ∧ U.Nonempty ∧
      ∀ x : K, (WithAbs.equiv _).symm x ∈ U → realizes v.Completion a x := by
  have h : 1 < ‖(2 : v.Completion)‖ := by
    have e := (InfinitePlace.Completion.isometry_extensionEmbedding v).dist_eq 2 0
    rw [map_zero, map_ofNat, dist_zero_right, dist_zero_right] at e
    rw [← e]
    norm_num
  let : NontriviallyNormedField v.Completion :=
    { (inferInstance : NormedField v.Completion) with non_trivial := ⟨2, h⟩ }
  have hd : DenseRange (algebraMap K v.Completion) := by
    refine (AbsoluteValue.Completion.denseRange_coe v.val).mono ?_
    rintro _ ⟨x, rfl⟩
    refine ⟨WithAbs.equiv _ x, ?_⟩
    rw [AbsoluteValue.Completion.algebraMap_def, WithAbs.algebraMap_right_apply,
      Algebra.algebraMap_self_apply]
    rfl
  refine exists_open_squareClass v.val v.Completion hd ?_ a
  intro x
  rw [AbsoluteValue.Completion.algebraMap_def, AbsoluteValue.Completion.norm_coe,
    WithAbs.algebraMap_right_apply, Algebra.algebraMap_self_apply]

theorem surjectiveLocalization : Statements.SurjectiveLocalization := by
  intro K _ _ S ξ
  let P : S ⊕ InfinitePlace K → K → Prop
    | .inl p => realizes (p.val.adicCompletion K) (ξ.1 p)
    | .inr v => realizes v.Completion (ξ.2 v)
  have ho : ∀ i, ∃ U : Set (WithAbs (placeValue S i)), IsOpen U ∧ U.Nonempty ∧
      ∀ x : K, (WithAbs.equiv _).symm x ∈ U → P i x := by
    rintro (p | v)
    · exact finite_squareClass_open p.val (ξ.1 p)
    · exact infinite_squareClass_open v (ξ.2 v)
  obtain ⟨x, hx⟩ := weakApproximation S P ho
  obtain ⟨v⟩ := (inferInstance : Nonempty (InfinitePlace K))
  obtain ⟨h, _⟩ := hx (.inr v)
  refine ⟨QuotientGroup.mk (Units.mk0 x h), Prod.ext ?_ ?_⟩
  · funext p
    obtain ⟨_, he⟩ := hx (.inl p)
    exact he
  · funext w
    obtain ⟨_, he⟩ := hx (.inr w)
    exact he

end B0198.Arithmetic
