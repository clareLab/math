module

public import B0122.Lattice.Geometry

@[expose] public section

namespace B0122

open B0077
open Matrix
open scoped Matrix.Norms.L2Operator

variable {k : ℕ}

theorem box_subset_le {L L' : ℕ} (hs : ∀ x, x ∈ box L → x ∈ box L') : L ≤ L' := by
  by_contra hlt
  push Not at hlt
  have hx : ((100 * (L' : ℤ)), (0 : ℤ)) ∈ box L := by
    rw [mem_box_iff]
    dsimp only
    omega
  have := mem_box_iff.mp (hs _ hx)
  dsimp only at this
  omega

theorem box_injective : Function.Injective box := by
  intro L L' h
  exact le_antisymm (box_subset_le fun x hx => h ▸ hx) (box_subset_le fun x hx => h ▸ hx)

open Classical in
noncomputable def boxFamily (v : ∀ L : ℕ, Configuration k (box L) → ℂ) :
    ∀ Λ : Finset Site, Configuration k Λ → ℂ :=
  fun Λ => if h : ∃ L, box L = Λ then
    cast (congrArg (fun Λ' => Configuration k Λ' → ℂ) h.choose_spec) (v h.choose) else 0

theorem boxFamily_box (v : ∀ L : ℕ, Configuration k (box L) → ℂ) (L : ℕ) :
    boxFamily v (box L) = v L := by
  have key : ∀ L' (e : box L' = box L),
      cast (congrArg (fun Λ' => Configuration k Λ' → ℂ) e) (v L') = v L := by
    intro L' e
    obtain rfl := box_injective e
    rfl
  have h : ∃ L', box L' = box L := ⟨L, rfl⟩
  unfold boxFamily
  rw [dite_eq_left h]
  exact key _ h.choose_spec

open Classical in
noncomputable def boxMatrix
    (A : ∀ L : ℕ, Matrix (Configuration k (box L)) (Configuration k (box L)) ℂ) :
    ∀ Λ : Finset Site, Matrix (Configuration k Λ) (Configuration k Λ) ℂ :=
  fun Λ => if h : ∃ L, box L = Λ then
    cast (congrArg (fun Λ' => Matrix (Configuration k Λ') (Configuration k Λ') ℂ)
      h.choose_spec) (A h.choose) else 0

theorem boxMatrix_box
    (A : ∀ L : ℕ, Matrix (Configuration k (box L)) (Configuration k (box L)) ℂ) (L : ℕ) :
    boxMatrix A (box L) = A L := by
  have key : ∀ L' (e : box L' = box L),
      cast (congrArg (fun Λ' => Matrix (Configuration k Λ') (Configuration k Λ') ℂ) e)
        (A L') = A L := by
    intro L' e
    obtain rfl := box_injective e
    rfl
  have h : ∃ L', box L' = box L := ⟨L, rfl⟩
  unfold boxMatrix
  rw [dite_eq_left h]
  exact key _ h.choose_spec

theorem boxMatrix_of_not_box
    (A : ∀ L : ℕ, Matrix (Configuration k (box L)) (Configuration k (box L)) ℂ)
    {Λ : Finset Site} (h : ¬ ∃ L, box L = Λ) : boxMatrix A Λ = 0 := by
  unfold boxMatrix
  rw [dite_eq_right h]

theorem boxMatrix_cases
    (A : ∀ L : ℕ, Matrix (Configuration k (box L)) (Configuration k (box L)) ℂ)
    (Λ : Finset Site) :
    (∃ L, box L = Λ) ∨ boxMatrix A Λ = 0 := by
  by_cases h : ∃ L, box L = Λ
  · exact Or.inl h
  · exact Or.inr (boxMatrix_of_not_box A h)

noncomputable def boxInteraction
    (A : ∀ L : ℕ, Matrix (Configuration k (box L)) (Configuration k (box L)) ℂ) :
    Interaction k :=
  fun Λ _ Z => if Z = Λ then boxMatrix A Λ else 0

theorem ampliation_zero (Λ Z : Finset Site) :
    ampliation (k := k) (Λ := Λ) Z 0 = 0 := by
  ext c c'
  simp [ampliation]

theorem supportedOn_self {Λ : Finset Site} (M : Matrix (Configuration k Λ) (Configuration k Λ) ℂ) :
    SupportedOn M Λ := by
  set e := Equiv.piEquivPiSubtypeProd (· ∈ qubitsOn k Λ Λ) (fun _ => Fin 2) with he
  have hall : ∀ q : Qubit k Λ, q ∈ qubitsOn k Λ Λ := fun q => by
    simp [qubitsOn]
  have hsub : ∀ z z' : {q // q ∉ qubitsOn k Λ Λ} → Fin 2, z = z' := fun z z' => by
    funext q
    exact absurd (hall q.1) q.2
  refine ⟨fun x y => M (e.symm (x, fun q => absurd (hall q.1) q.2))
    (e.symm (y, fun q => absurd (hall q.1) q.2)), ?_⟩
  ext c c'
  simp only [ampliation]
  rw [ite_eq_left (hsub _ _)]
  have h1 : e.symm ((e c).1, fun q => absurd (hall q.1) q.2) = c := by
    rw [show (fun q : {q // q ∉ qubitsOn k Λ Λ} => absurd (hall q.1) q.2) = (e c).2 from
      hsub _ _]
    exact e.symm_apply_apply c
  have h2 : e.symm ((e c').1, fun q => absurd (hall q.1) q.2) = c' := by
    rw [show (fun q : {q // q ∉ qubitsOn k Λ Λ} => absurd (hall q.1) q.2) = (e c').2 from
      hsub _ _]
    exact e.symm_apply_apply c'
  rw [h1, h2]

theorem restrictedGenerator_boxInteraction
    (A : ∀ L : ℕ, Matrix (Configuration k (box L)) (Configuration k (box L)) ℂ)
    (Λ D : Finset Site) (s : ℝ) :
    restrictedGenerator (boxInteraction A) Λ D s = if Λ ⊆ D then boxMatrix A Λ else 0 := by
  unfold restrictedGenerator boxInteraction
  split_ifs with h
  · rw [Finset.sum_ite_eq' D.powerset Λ (fun _ => boxMatrix A Λ),
      ite_eq_left (Finset.mem_powerset.2 h)]
  · rw [Finset.sum_ite_eq' D.powerset Λ (fun _ => boxMatrix A Λ),
      ite_eq_right (fun h' => h (Finset.mem_powerset.1 h'))]

theorem one_add_latticeDist_le {L : ℕ} {x y : Site} (hx : x ∈ box L) (hy : y ∈ box L) :
    1 + (latticeDist x y : ℝ) ≤ 1 + 200 * L := by
  rw [mem_box_iff] at hx hy
  have h : latticeDist x y ≤ 200 * L := by
    unfold latticeDist
    omega
  have : (latticeDist x y : ℝ) ≤ 200 * L := by exact_mod_cast h
  linarith

theorem isQuasiLocal_boxInteraction
    (A : ∀ L : ℕ, Matrix (Configuration k (box L)) (Configuration k (box L)) ℂ)
    (hA : ∀ L, (A L).IsHermitian)
    (hdecay : ∀ n : ℕ, ∃ M : ℝ, ∀ L : ℕ, (1 + 200 * (L : ℝ)) ^ n * ‖A L‖ ≤ M) :
    IsQuasiLocal (boxInteraction A) := by
  refine ⟨fun Λ s Z => ?_, fun Λ Z => continuous_const, fun p hp => ?_⟩
  · unfold boxInteraction
    split_ifs with hZ
    · subst hZ
      refine ⟨?_, supportedOn_self _⟩
      rcases boxMatrix_cases A Z with ⟨L, rfl⟩ | h0
      · rw [boxMatrix_box]
        exact hA L
      · rw [h0]
        exact isHermitian_zero
    · exact ⟨isHermitian_zero, ⟨0, (ampliation_zero Λ Z).symm⟩⟩
  · obtain ⟨M, hM⟩ := hdecay ⌈p⌉₊
    refine ⟨max M 0, fun Λ σ _ x hx y hy => ?_⟩
    have hsum : ∑ Z ∈ Λ.powerset with x ∈ Z ∧ y ∈ Z, ‖boxInteraction A Λ (σ Z) Z‖ =
        ‖boxMatrix A Λ‖ := by
      rw [Finset.sum_eq_single Λ]
      · simp [boxInteraction]
      · intro Z _ hZ
        simp [boxInteraction, hZ]
      · intro h
        exact absurd (Finset.mem_filter.2 ⟨Finset.mem_powerset_self Λ, hx, hy⟩) h
    rw [hsum]
    rcases boxMatrix_cases A Λ with ⟨L, rfl⟩ | h0
    · rw [boxMatrix_box]
      have h1 : 1 ≤ 1 + (latticeDist x y : ℝ) := by
        have : (0 : ℝ) ≤ latticeDist x y := Nat.cast_nonneg _
        linarith
      have h2 : (1 + (latticeDist x y : ℝ)) ^ p ≤ (1 + 200 * (L : ℝ)) ^ ⌈p⌉₊ := by
        calc (1 + (latticeDist x y : ℝ)) ^ p ≤ (1 + (latticeDist x y : ℝ)) ^ (⌈p⌉₊ : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le h1 (Nat.le_ceil p)
          _ = (1 + (latticeDist x y : ℝ)) ^ ⌈p⌉₊ := Real.rpow_natCast _ _
          _ ≤ (1 + 200 * (L : ℝ)) ^ ⌈p⌉₊ :=
              pow_le_pow_left₀ (by linarith) (one_add_latticeDist_le hx hy) _
      calc (1 + (latticeDist x y : ℝ)) ^ p * ‖A L‖ ≤ (1 + 200 * (L : ℝ)) ^ ⌈p⌉₊ * ‖A L‖ :=
            mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
        _ ≤ M := hM L
        _ ≤ max M 0 := le_max_left _ _
    · rw [h0, norm_zero, mul_zero]
      exact le_max_right _ _

end B0122
