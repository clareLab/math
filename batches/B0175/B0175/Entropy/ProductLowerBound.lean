module

public import B0175.Entropy.Blocks

@[expose] public section

namespace B0175

open Filter Topology MeasureTheory

variable {G A : Type*} [Group G] [AddCommGroup A] {d : ℕ}

open Classical in
noncomputable def offsetSet (L : Subgroup G) (W : Finset G) : Finset L :=
  Finset.univ.image fun w : W => cosetOffset L w

theorem cosetOffset_mem_offsetSet (L : Subgroup G) (W : Finset G) (w : W) :
    cosetOffset L w ∈ offsetSet L W := by
  classical
  unfold offsetSet
  exact Finset.mem_image.mpr ⟨w, Finset.mem_univ _, rfl⟩

section Joint

variable (hd : 0 < d) {L : ℕ → Subgroup G} {Y : ∀ k, AddSubgroup (L k → Fin d → A)}
  (hY : ∀ k, ∀ l₀ : L k, ∀ y ∈ Y k, (fun l => y (l₀ * l)) ∈ Y k)
  {C : ∀ k, AddSubgroup (L k → Fin d → A)} {N : Subgroup G} [N.Normal]
  (hCinv : ∀ k, ∀ l₀ : L k, ∀ y ∈ C k, (fun l => y (l₀ * l)) ∈ C k)
  (hCper : ∀ k, ∀ y ∈ C k, ∀ m : L k, (m : G) ∈ N → ∀ l, y (m * l) = y l)
  (W : Finset G) {K r : ℕ} (hK : K ≤ r) {J : Type*} (v : J → G ⧸ N)
  (hsep : ∀ k : Fin K, ∀ (j j' : J) (w w' : W) (l : L k),
    (l : G) • (((w : G) : G ⧸ L k).out⁻¹ • v j) = ((w' : G) : G ⧸ L k).out⁻¹ • v j' →
      j = j' ∧ ((w : G) : G ⧸ L k) = ((w' : G) : G ⧸ L k))
  (hpat : ∀ k : Fin K,
    (fun y : L k → Fin d → A => fun f : offsetSet (L k) W => y f) '' (C k : Set _) =
      (fun y : L k → Fin d → A => fun f : offsetSet (L k) W => y f) '' (Y k : Set _))

include hd hY hCinv hCper hK hsep hpat in
theorem image_jointPattern_blocks :
    (fun φ : G ⧸ N → ℕ → A => fun (p : J × W) (t : Fin (K * d)) =>
        φ ((p.2 : G)⁻¹ • v p.1) (t : ℕ)) '' (blockMicrostates d L C N r : Set _) =
      {π | ∀ j, (fun (w : W) (t : Fin (K * d)) => π (j, w) t) ∈
        (patternMap W (K * d) : (G → ℕ → A) → _) '' (productSubshift d L Y : Set _)} := by
  rw [image_eval_blockMicrostates hd L C N hK (fun p : J × W => (p.2 : G)⁻¹ • v p.1),
    image_patternMap_productSubshift hd hY W K]
  ext π
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro h j k
    have h1 := h k
    rw [image_namePatterns_eq (hCinv k) (hCper k) W v (hsep k)] at h1
    have hj := h1 j
    rwa [cosetPatterns_eq W _ (cosetOffset_mem_offsetSet (L k) W) (hpat k)] at hj
  · intro h k
    rw [image_namePatterns_eq (hCinv k) (hCper k) W v (hsep k)]
    intro j
    rw [cosetPatterns_eq W _ (cosetOffset_mem_offsetSet (L k) W) (hpat k)]
    exact h j k

include hd hY hCinv hCper hK hsep hpat in
theorem image_jointPattern :
    (fun φ : G ⧸ N → ℕ → A => fun (p : J × W) (t : Fin K) =>
        φ ((p.2 : G)⁻¹ • v p.1) (t : ℕ)) '' (blockMicrostates d L C N r : Set _) =
      {π | ∀ j, (fun (w : W) (t : Fin K) => π (j, w) t) ∈
        (patternMap W K : (G → ℕ → A) → _) '' (productSubshift d L Y : Set _)} := by
  have hKd : K ≤ K * d := Nat.le_mul_of_pos_right K hd
  have h := image_jointPattern_blocks hd hY hCinv hCper W hK v hsep hpat
  have e1 : (fun φ : G ⧸ N → ℕ → A => fun (p : J × W) (t : Fin K) =>
      φ ((p.2 : G)⁻¹ • v p.1) (t : ℕ)) =
      (fun π : J × W → Fin (K * d) → A => fun p (t : Fin K) => π p (Fin.castLE hKd t)) ∘
        (fun φ : G ⧸ N → ℕ → A => fun (p : J × W) (t : Fin (K * d)) =>
          φ ((p.2 : G)⁻¹ • v p.1) (t : ℕ)) := rfl
  have e2 : (patternMap W K : (G → ℕ → A) → _) =
      (fun π : W → Fin (K * d) → A => fun w (t : Fin K) => π w (Fin.castLE hKd t)) ∘
        (patternMap W (K * d) : (G → ℕ → A) → _) := rfl
  rw [e1, Set.image_comp, h, e2, Set.image_comp]
  ext π'
  constructor
  · rintro ⟨π, hπ, rfl⟩ j
    exact ⟨_, hπ j, rfl⟩
  · intro hπ'
    choose s hs hsπ using hπ'
    refine ⟨fun p => s p.1 p.2, fun j => hs j, funext fun p => funext fun t => ?_⟩
    exact congr_fun (congr_fun (hsπ p.1) p.2) t

end Joint

theorem finite_blockMicrostates [Finite A] (hd : 0 < d) (L : ℕ → Subgroup G)
    (C : ∀ k, AddSubgroup (L k → Fin d → A)) (N : Subgroup G) [N.FiniteIndex] (r : ℕ) :
    (blockMicrostates d L C N r : Set (G ⧸ N → ℕ → A)).Finite := by
  have : Finite (G ⧸ N) := Subgroup.finite_quotient_of_finiteIndex
  refine (Set.finite_range fun ψ : G ⧸ N → Fin (r * d) → A =>
    fun v (i : ℕ) => if h : i < r * d then ψ v ⟨i, h⟩ else 0).subset ?_
  intro φ hφ
  refine ⟨fun v i => φ v i, funext fun v => funext fun i => ?_⟩
  dsimp only
  split_ifs with h
  · rfl
  · have hk : r ≤ i / d := (Nat.le_div_iff_mul_le hd).mpr (not_lt.mp h)
    have h1 := congr_fun ((hφ (i / d)).2 hk v) ⟨i % d, Nat.mod_lt _ hd⟩
    simp only [blockCoordinates_apply, Pi.zero_apply, Nat.div_add_mod'] at h1
    exact h1.symm

theorem prod_card_le_card_truncation [Finite A] (hd : 0 < d) (L : ℕ → Subgroup G)
    (C : ∀ k, AddSubgroup (L k → Fin d → A)) (N : Subgroup G) [N.FiniteIndex] {r K : ℕ}
    (hK : K ≤ r) :
    ∏ k : Fin K, Nat.card (exactMicrostates N (coinduced (L k) (C k : Set (L k → Fin d → A)))) ≤
      Nat.card (truncation (G ⧸ N) (K * d) ''
        (blockMicrostates d L C N r : Set (G ⧸ N → ℕ → A))) := by
  classical
  have : Finite (G ⧸ N) := Subgroup.finite_quotient_of_finiteIndex
  rw [← Nat.card_pi]
  let assemble : (∀ k : Fin K, exactMicrostates N (coinduced (L k)
      (C k : Set (L k → Fin d → A)))) → G ⧸ N → ℕ → A :=
    fun ψ v => ofBlocks hd fun k => if h : k < K then (ψ ⟨k, h⟩).1 v else 0
  have hblock : ∀ ψ k v, blockCoordinates d k (assemble ψ v) =
      if h : k < K then (ψ ⟨k, h⟩).1 v else 0 := fun ψ k v => blockCoordinates_ofBlocks hd _ k
  have hmem : ∀ ψ, assemble ψ ∈ blockMicrostates d L C N r := by
    intro ψ k
    refine ⟨fun v => ?_, fun hk v => ?_⟩
    · by_cases h : k < K
      · have e : (fun l : L k => blockCoordinates d k (assemble ψ ((l : G)⁻¹ • v))) =
            fun l : L k => (ψ ⟨k, h⟩).1 ((l : G)⁻¹ • v) := by
          funext l
          rw [hblock, dite_eq_left h]
        rw [e]
        exact (mem_exactMicrostates_coinduced_iff (L k) N _ _).mp (ψ ⟨k, h⟩).2 v
      · have e : (fun l : L k => blockCoordinates d k (assemble ψ ((l : G)⁻¹ • v))) = 0 := by
          funext l
          rw [hblock, dite_eq_right h]
          rfl
        rw [e]
        exact (C k).zero_mem
    · rw [hblock, dite_eq_right (fun h => absurd (lt_of_lt_of_le h hK) (not_lt.mpr hk))]
  refine Nat.card_le_card_of_injective
    (fun ψ => ⟨truncation (G ⧸ N) (K * d) (assemble ψ), assemble ψ, hmem ψ, rfl⟩) ?_
  intro ψ ψ' hψ
  have h1 := congrArg Subtype.val hψ
  funext k
  apply Subtype.ext
  funext v t
  have h2 := congr_fun (congr_fun h1 v) ⟨k * d + t, block_lt k t⟩
  have h3 : ∀ ψ : (∀ k : Fin K, exactMicrostates N (coinduced (L k)
      (C k : Set (L k → Fin d → A)))), assemble ψ v (k * d + t) = (ψ k).1 v t := by
    intro ψ
    have := congr_fun (hblock ψ k v) t
    rw [blockCoordinates_apply, dite_eq_left k.2] at this
    exact this
  rw [← h3 ψ, ← h3 ψ']
  exact h2

end B0175
