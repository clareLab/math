module

public import B0052.Lifting
public import B0052.Splitting
public import B0052.Statements.Main

@[expose] public section

namespace B0052

open Matrix Finset Statements

noncomputable section

theorem linearizable {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {I E : Type} [Fintype I]
    [AddCommGroup E] (hE : ∀ t : E, p • t = 0) (hI : Fintype.card I ≤ 7)
    (H : I → AddSubgroup ((Fin 3 → ZMod (p ^ 2)) × E)) : Linearizable p H := by
  have := Fact.mk hp
  classical
  let S : I → Submodule (ZMod p) (Fin 3 → ZMod p) := fun i =>
    AddSubgroup.toZModSubmodule p (residueImage (H i))
  let normal : Submodule (ZMod p) (Fin 3 → ZMod p) → Fin 3 → ZMod p := fun T =>
    if h : ∃ n : Fin 3 → ZMod p, n ≠ 0 ∧ ∀ v, v ∈ T ↔ n ⬝ᵥ v = 0 then h.choose else 0
  have normal_spec : ∀ T, normal T ≠ 0 → ∀ v, v ∈ T ↔ normal T ⬝ᵥ v = 0 := by
    intro T hT
    by_cases h : ∃ n : Fin 3 → ZMod p, n ≠ 0 ∧ ∀ v, v ∈ T ↔ n ⬝ᵥ v = 0
    · simp only [normal, dite_eq_left h]
      exact h.choose_spec.2
    · simp only [normal, dite_eq_right h, ne_eq, not_true_eq_false] at hT
  have normal_ne : ∀ T, (∃ n : Fin 3 → ZMod p, n ≠ 0 ∧ ∀ v, v ∈ T ↔ n ⬝ᵥ v = 0) →
      normal T ≠ 0 := by
    intro T h
    simp only [normal, dite_eq_left h]
    exact h.choose_spec.1
  let X : Finset (Fin 3 → ZMod p) := (univ.image fun i => normal (S i)).filter (· ≠ 0)
  have hXcard : X.card ≤ 7 :=
    (card_filter_le _ _).trans (card_image_le.trans (by rw [card_univ]; exact hI))
  have hX0 : ∀ N ∈ X, N ≠ 0 := fun N hN => (mem_filter.mp hN).2
  have hXind : ∀ N ∈ X, ∀ M ∈ X, N ≠ M → N ⨯₃ M ≠ 0 := by
    intro N hN M hM hNM hcross
    obtain ⟨hN', hN0⟩ := mem_filter.mp hN
    obtain ⟨i, -, rfl⟩ := mem_image.mp hN'
    obtain ⟨hM', hM0⟩ := mem_filter.mp hM
    obtain ⟨j, -, rfl⟩ := mem_image.mp hM'
    obtain ⟨t, ht⟩ := eq_smul_of_cross_eq_zero hN0 hcross
    have ht0 : t ≠ 0 := by
      rintro rfl
      rw [zero_smul] at ht
      exact hM0 ht
    apply hNM
    have hS : S i = S j := by
      ext v
      rw [normal_spec _ hN0, normal_spec _ hM0, ht, smul_dotProduct, smul_eq_mul, mul_eq_zero,
        or_iff_right ht0]
    rw [hS]
  obtain ⟨n, hnred, hnpt⟩ := exists_lift hp2 X hXcard hX0 hXind
  choose y hyred hy using hnpt
  have hσ : ∀ u, reduceVec (reductionSection y u) = u := reduceVec_reductionSection hyred
  have hcocycle : ∀ i, ∀ u ∈ residueImage (H i), ∀ v ∈ residueImage (H i),
      (reductionSection y u + reductionSection y v - reductionSection y (u + v), (0 : E)) ∈
        H i := by
    intro i
    rcases submodule_trichotomy (S i) with htop | hplane | ⟨r, hr0, hline⟩
    · exact cocycle_mem_of_top hE hσ fun v => show v ∈ S i from htop ▸ Submodule.mem_top
    · have hN0 := normal_ne _ hplane
      have hNX : normal (S i) ∈ X := mem_filter.mpr ⟨mem_image.mpr ⟨i, mem_univ i, rfl⟩, hN0⟩
      refine cocycle_mem_of_plane hE hσ (n (normal (S i))) (hnred _ hNX) (normal_spec _ hN0)
        fun v hv => ?_
      have hrep : normal (S i) ⬝ᵥ representative v = 0 := by
        rw [representative, dotProduct_smul, hv, smul_zero]
      rw [reductionSection, dotProduct_smul, hy (representative v) _ hNX hrep, smul_zero]
    · exact cocycle_mem_of_line hE hyred hr0 hline
  have hexp : ∀ x : ((Fin 3 → ZMod p) × (Fin 3 → ZMod p)) × E, p • x = 0 := by
    have h1 : ∀ v : Fin 3 → ZMod p, p • v = 0 := by
      intro v
      funext k
      simp only [Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul, Pi.zero_apply]
    intro x
    exact Prod.ext (Prod.ext (h1 _) (h1 _)) (hE x.2)
  let inst : Module (ZMod p) (((Fin 3 → ZMod p) × (Fin 3 → ZMod p)) × E) :=
    AddCommGroup.zmodModule hexp
  refine ⟨inst, (Equiv.ofBijective _ (splitMap_bijective hσ)).symm,
    fun i => AddSubgroup.toZModSubmodule p
      (pullbackSubgroup hσ reductionSection_zero (H i) (hcocycle i)), fun i x => ?_⟩
  exact iff_of_eq (congrArg (· ∈ H i)
    ((Equiv.ofBijective _ (splitMap_bijective hσ)).apply_symm_apply x))

theorem isRepresentable_of_linearizable {p : ℕ} [NeZero p] {I E : Type} [AddCommGroup E]
    [Finite E] {H : I → AddSubgroup ((Fin 3 → ZMod (p ^ 2)) × E)} (lin : Linearizable p H) :
    IsRepresentable p (logIndex p H) := by
  obtain ⟨inst, f, U, h⟩ := lin
  refine ⟨_, inferInstance, inferInstance, inst, U, ?_⟩
  funext s
  have card : Nat.card ↥(s.inf H) = Nat.card ↥(s.inf fun i => (U i).toAddSubgroup) :=
    Nat.card_congr (f.subtypeEquiv fun x => by
      simp only [Finset.inf_eq_iInf, AddSubgroup.mem_iInf, Submodule.mem_toAddSubgroup, h])
  rw [logIndex, logIndex, card, Nat.card_congr f]

theorem logIndex_two {p : ℕ} (hp : p.Prime) {I G : Type} [AddCommGroup G]
    (H : I → AddSubgroup G) : logIndex 2 H = Real.logb 2 p • logIndex p H := by
  have hlogp : Real.log p ≠ 0 :=
    (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
  funext s
  simp only [logIndex, Pi.smul_apply, smul_eq_mul, Real.logb, Nat.cast_ofNat]
  field_simp

theorem sevenSubgroupLinearization : SevenSubgroupLinearization := by
  intro p I E _ _ hp hodd hE hI H
  have hp2 : p ≠ 2 := by rintro rfl; exact absurd hodd (by decide)
  have lin := linearizable hp hp2 hE hI H
  have : NeZero p := ⟨hp.ne_zero⟩
  exact ⟨lin, fun _ => ⟨isRepresentable_of_linearizable lin, logIndex_two hp H⟩⟩

end

end B0052
