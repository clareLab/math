module

public import B0175.Entropy.Coinduction
public import B0175.Entropy.Counting
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

namespace B0175

open Real

theorem card_le_of_additive_residual {M V Q : Type*} [AddCommGroup M] [DecidableEq M]
    [Fintype V] [DecidableEq V] [AddCommGroup Q] [Fintype Q] [DecidableEq Q]
    (f : M →+ (V → Q)) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) (S K : Finset M)
    (hS : ∀ φ ∈ S, ((Finset.univ.filter fun v => f φ v ≠ 0).card : ℝ) ≤ δ * Fintype.card V)
    (hK : ∀ φ, f φ = 0 → φ ∈ K) :
    (S.card : ℝ) ≤ exp (Fintype.card V * binEntropy δ) *
      (Fintype.card Q : ℝ) ^ ⌊δ * Fintype.card V⌋₊ * K.card := by
  let supp : (V → Q) → Finset V := fun r => Finset.univ.filter fun v => r v ≠ 0
  let R : Finset (V → Q) :=
    Finset.univ.filter fun r => ((supp r).card : ℝ) ≤ δ * Fintype.card V
  let small : Finset (Finset V) :=
    Finset.univ.filter fun T => (T.card : ℝ) ≤ δ * Fintype.card V
  have hA : S.card ≤ K.card * (S.image f).card := by
    refine Finset.card_le_mul_card_image S K.card fun a ha => ?_
    obtain ⟨x₀, _, rfl⟩ := Finset.mem_image.mp ha
    refine Finset.card_le_card_of_injOn (fun x => x - x₀) ?_ ?_
    · intro x hx
      refine hK _ ?_
      show f (x - x₀) = 0
      rw [map_sub, (Finset.mem_filter.mp hx).2, sub_self]
    · intro x _ y _ hxy
      exact sub_left_inj.mp hxy
  have hB : S.image f ⊆ R := by
    intro r hr
    obtain ⟨φ, hφ, rfl⟩ := Finset.mem_image.mp hr
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS φ hφ⟩
  have hC : R.card ≤ Fintype.card Q ^ ⌊δ * Fintype.card V⌋₊ * small.card := by
    refine (Finset.card_le_mul_card_image (f := supp) R _ fun T hT => ?_).trans
      (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))
    · obtain ⟨r₀, hr₀, rfl⟩ := Finset.mem_image.mp hT
      have hcard : (supp r₀).card ≤ ⌊δ * Fintype.card V⌋₊ :=
        Nat.le_floor (Finset.mem_filter.mp hr₀).2
      calc (R.filter fun r => supp r = supp r₀).card
          ≤ (Finset.univ : Finset (supp r₀ → Q)).card := by
            refine Finset.card_le_card_of_injOn (fun (r : V → Q) (t : supp r₀) => r t)
              (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) ?_
            intro r hr r' hr' hrr'
            have hs : supp r = supp r₀ := (Finset.mem_filter.mp hr).2
            have hs' : supp r' = supp r₀ := (Finset.mem_filter.mp hr').2
            funext v
            by_cases hv : v ∈ supp r₀
            · exact congr_fun hrr' ⟨v, hv⟩
            · have h1 : r v = 0 := by
                by_contra h
                have hm : v ∈ supp r := Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩
                rw [hs] at hm
                exact hv hm
              have h2 : r' v = 0 := by
                by_contra h
                have hm : v ∈ supp r' := Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩
                rw [hs'] at hm
                exact hv hm
              rw [h1, h2]
        _ = Fintype.card Q ^ (supp r₀).card := by
            rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe]
        _ ≤ Fintype.card Q ^ ⌊δ * Fintype.card V⌋₊ :=
            Nat.pow_le_pow_right (Fintype.card_pos_iff.mpr ⟨0⟩) hcard
    · intro T hT
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hT
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩
  have hsmall : (small.card : ℝ) ≤ exp (Fintype.card V * binEntropy δ) :=
    card_small_finsets_le hδ0 hδ
  have hA' : (S.card : ℝ) ≤ K.card * R.card := by
    exact_mod_cast hA.trans (Nat.mul_le_mul_left _ (Finset.card_le_card hB))
  have hC' : (R.card : ℝ) ≤ (Fintype.card Q : ℝ) ^ ⌊δ * Fintype.card V⌋₊ * small.card := by
    exact_mod_cast hC
  calc (S.card : ℝ) ≤ K.card * R.card := hA'
    _ ≤ K.card * ((Fintype.card Q : ℝ) ^ ⌊δ * Fintype.card V⌋₊ *
          exp (Fintype.card V * binEntropy δ)) := by
        refine mul_le_mul_of_nonneg_left (hC'.trans ?_) (Nat.cast_nonneg _)
        exact mul_le_mul_of_nonneg_left hsmall (by positivity)
    _ = _ := by ring

variable {G : Type*} [Group G]

def finiteTypeSubshift {A : Type*} [AddCommGroup A] (L : Subgroup G) (W₀ : Finset L)
    (P : AddSubgroup (W₀ → A)) : Set (L → A) :=
  {y | ∀ l : L, (fun w : W₀ => y (l * w)) ∈ P}

def windowMicrostates {A : Type*} [AddCommGroup A] (N L : Subgroup G) (W₀ : Finset L)
    (P : AddSubgroup (W₀ → A)) : Set (G ⧸ N → A) :=
  {φ | ∀ v, (fun w : W₀ => φ (((w : L) : G)⁻¹ • v)) ∈ P}

theorem finiteTypeSubshift_shift {A : Type*} [AddCommGroup A] {L : Subgroup G}
    {W₀ : Finset L} {P : AddSubgroup (W₀ → A)} (l₀ : L) {y : L → A}
    (hy : y ∈ finiteTypeSubshift L W₀ P) : (fun l => y (l₀ * l)) ∈ finiteTypeSubshift L W₀ P := by
  intro l
  simpa [mul_assoc] using hy (l₀ * l)

theorem mem_coinduced_finiteTypeSubshift {A : Type*} [AddCommGroup A] {L : Subgroup G}
    {W₀ : Finset L} {P : AddSubgroup (W₀ → A)} {x : G → A} :
    x ∈ coinduced L (finiteTypeSubshift L W₀ P) ↔
      ∀ g : G, (fun w : W₀ => x (g * ((w : L) : G))) ∈ P := by
  simp only [coinduced, finiteTypeSubshift, Set.mem_ofPred_eq]
  constructor
  · intro h g
    simpa using h g 1
  · intro h g l
    simpa [mul_assoc] using h (g * l)

theorem windowMicrostates_eq_exactMicrostates {A : Type*} [AddCommGroup A] (N L : Subgroup G)
    (W₀ : Finset L) (P : AddSubgroup (W₀ → A)) :
    windowMicrostates N L W₀ P = exactMicrostates N (coinduced L (finiteTypeSubshift L W₀ P)) := by
  ext φ
  rw [mem_exactMicrostates_coinduced_iff]
  simp only [windowMicrostates, finiteTypeSubshift, Set.mem_ofPred_eq]
  constructor
  · intro h v l
    simpa [mul_smul] using h (((l : L) : G)⁻¹ • v)
  · intro h v
    simpa using h v 1

theorem card_windowMicrostates {A : Type*} [AddCommGroup A] (N L : Subgroup G) [N.Normal]
    [Finite (G ⧸ N)] (W₀ : Finset L) (P : AddSubgroup (W₀ → A)) :
    Nat.card (windowMicrostates N L W₀ P) =
      Nat.card (periodicPoints L N (finiteTypeSubshift L W₀ P)) ^
        Nat.card (MulAction.orbitRel.Quotient L (G ⧸ N)) := by
  rw [windowMicrostates_eq_exactMicrostates]
  exact card_exactMicrostates_coinduced fun l₀ _ hy => finiteTypeSubshift_shift l₀ hy

section Family

variable {ι A : Type*} [AddCommGroup A] {B : ι → Type*} [∀ i, AddCommGroup (B i)]
  (proj : ∀ i, A →+ B i) (L : ι → Subgroup G) (W₀ : ∀ i, Finset (L i))
  (P : ∀ i, AddSubgroup (W₀ i → B i)) (N : Subgroup G)

noncomputable def windowResidual :
    (G ⧸ N → A) →+ (G ⧸ N → ∀ i, (W₀ i → B i) ⧸ P i) :=
  AddMonoidHom.mk' (fun φ v i =>
      (QuotientAddGroup.mk (fun w : W₀ i => proj i (φ (((w : L i) : G)⁻¹ • v))) :
        (W₀ i → B i) ⧸ P i))
    (fun φ ψ => by
      funext v i
      simp only [Pi.add_apply, map_add]
      exact QuotientAddGroup.mk_add (P i) (fun w : W₀ i => proj i (φ (((w : L i) : G)⁻¹ • v)))
        (fun w : W₀ i => proj i (ψ (((w : L i) : G)⁻¹ • v))))

theorem windowResidual_eq_zero_iff (φ : G ⧸ N → A) :
    windowResidual proj L W₀ P N φ = 0 ↔
      ∀ i, (fun v => proj i (φ v)) ∈ windowMicrostates N (L i) (W₀ i) (P i) := by
  simp only [funext_iff, Pi.zero_apply, windowResidual, AddMonoidHom.mk'_apply,
    QuotientAddGroup.eq_zero_iff, windowMicrostates, Set.mem_ofPred_eq]
  exact ⟨fun h i v => h v i, fun h v i => h i v⟩

theorem windowResidual_apply_eq_zero_iff (φ : G ⧸ N → A) (v : G ⧸ N) (i : ι) :
    windowResidual proj L W₀ P N φ v i = 0 ↔
      (fun w : W₀ i => proj i (φ (((w : L i) : G)⁻¹ • v))) ∈ P i := by
  simp only [windowResidual, AddMonoidHom.mk'_apply, QuotientAddGroup.eq_zero_iff]

theorem card_topologicalMicrostates_le [Fintype ι] [Fintype A] [∀ i, Fintype (B i)]
    (hproj : ∀ a, (∀ i, proj i a = 0) → a = 0) {X : Set (G → A)}
    (hX : ∀ x ∈ X, ∀ i,
      (fun g => proj i (x g)) ∈ coinduced (L i) (finiteTypeSubshift (L i) (W₀ i) (P i)))
    [N.FiniteIndex] {W : Finset G} (hW : ∀ i, ∀ w ∈ W₀ i, ((w : L i) : G) ∈ W)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) :
    (Nat.card (topologicalMicrostates X N W δ) : ℝ) ≤
      exp (N.index * binEntropy δ) *
        (Nat.card (∀ i, (W₀ i → B i) ⧸ P i) : ℝ) ^ ⌊δ * N.index⌋₊ *
          ∏ i, (Nat.card (windowMicrostates N (L i) (W₀ i) (P i)) : ℝ) := by
  classical
  let := Fintype.ofFinite (G ⧸ N)
  have hQ : ∀ i, Finite ((W₀ i → B i) ⧸ P i) := fun i =>
    Finite.of_surjective _ (QuotientAddGroup.mk'_surjective (P i))
  let : ∀ i, Fintype ((W₀ i → B i) ⧸ P i) := fun i => Fintype.ofFinite _
  have hcardV : Fintype.card (G ⧸ N) = N.index := by
    rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]
  let ker : Set (G ⧸ N → A) :=
    {φ | ∀ i, (fun v => proj i (φ v)) ∈ windowMicrostates N (L i) (W₀ i) (P i)}
  have hT : (topologicalMicrostates X N W δ).Finite := Set.toFinite _
  have hker : ker.Finite := Set.toFinite _
  rw [Nat.card_eq_card_finite_toFinset hT]
  refine (card_le_of_additive_residual (windowResidual proj L W₀ P N) hδ0 hδ hT.toFinset
    hker.toFinset ?_ ?_).trans ?_
  · intro φ hφ
    rw [Set.Finite.mem_toFinset] at hφ
    simp only [topologicalMicrostates, Set.mem_ofPred_eq] at hφ
    rw [hcardV]
    refine le_trans ?_ hφ
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine Nat.cast_le.mpr (Finset.card_le_card fun v hv => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    intro x hx
    by_contra hbad
    push Not at hbad
    refine hv (funext fun i => ?_)
    rw [Pi.zero_apply, windowResidual_apply_eq_zero_iff]
    have hxi := (mem_coinduced_finiteTypeSubshift.mp (hX x hx i)) 1
    have hfun : (fun w : W₀ i => proj i (φ (((w : L i) : G)⁻¹ • v))) =
        fun w : W₀ i => proj i (x (1 * ((w : L i) : G))) := by
      funext w
      rw [one_mul, hbad _ (hW i w w.2)]
    rw [hfun]
    exact hxi
  · intro φ hφ
    rw [Set.Finite.mem_toFinset]
    exact (windowResidual_eq_zero_iff proj L W₀ P N φ).mp hφ
  · rw [hcardV, ← Nat.card_eq_fintype_card]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← Nat.card_eq_card_finite_toFinset hker, ← Nat.cast_prod]
    refine Nat.cast_le.mpr ?_
    rw [← Nat.card_pi]
    refine Nat.card_le_card_of_injective
      (fun φ i => ⟨fun v => proj i (φ.1 v), φ.2 i⟩) fun φ ψ h => ?_
    apply Subtype.ext
    funext v
    refine sub_eq_zero.mp (hproj _ fun i => ?_)
    have := congr_arg (fun f => (f i).1 v) h
    simp only at this
    rw [map_sub, this, sub_self]

end Family

end B0175
