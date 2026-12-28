module

public import B0175.Entropy.Patterns
public import B0175.Entropy.ProductSubshift
public import B0175.Entropy.MeasureLowerBound

@[expose] public section

namespace B0175

variable {A : Type*} [AddCommGroup A] {d : ℕ}

def ofBlocks (hd : 0 < d) (f : ℕ → Fin d → A) : ℕ → A :=
  fun i => f (i / d) ⟨i % d, Nat.mod_lt i hd⟩

theorem div_block (hd : 0 < d) (k : ℕ) (t : Fin d) : (k * d + t) / d = k := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt t.2, zero_add]

theorem mod_block (k : ℕ) (t : Fin d) : (k * d + t) % d = t := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt t.2]

theorem blockCoordinates_ofBlocks (hd : 0 < d) (f : ℕ → Fin d → A) (k : ℕ) :
    blockCoordinates d k (ofBlocks hd f) = f k := by
  funext t
  have h : ∀ (a b : ℕ) (hb : b < d), a = k → b = t → f a ⟨b, hb⟩ = f k t := by
    rintro a b hb rfl rfl
    rfl
  exact h _ _ _ (div_block hd k t) (mod_block k t)

theorem ofBlocks_apply_lt (hd : 0 < d) (f : ℕ → Fin d → A) (k : ℕ) (t : Fin d) :
    ofBlocks hd f (k * d + t) = f k t :=
  congr_fun (blockCoordinates_ofBlocks hd f k) t

theorem image_eval_blocks {V I : Type*} (hd : 0 < d) (S : ℕ → Set (V → Fin d → A))
    (h0 : ∀ k, (0 : V → Fin d → A) ∈ S k) (K : ℕ) (e : I → V) :
    (fun φ : V → ℕ → A => fun i (t : Fin (K * d)) => φ (e i) (t : ℕ)) ''
        {φ | ∀ k, (fun v => blockCoordinates d k (φ v)) ∈ S k} =
      {π | ∀ k : Fin K, (fun i (t : Fin d) => π i ⟨k * d + t, block_lt k t⟩) ∈
        (fun ψ : V → Fin d → A => fun i => ψ (e i)) '' S k} := by
  ext π
  constructor
  · rintro ⟨φ, hφ, rfl⟩ k
    exact ⟨_, hφ k, rfl⟩
  · intro hπ
    choose ψ hψ hψπ using hπ
    refine ⟨fun v => ofBlocks hd fun k => if h : k < K then ψ ⟨k, h⟩ v else 0,
      fun k => ?_, ?_⟩
    · have e1 : (fun v => blockCoordinates d k
          (ofBlocks hd fun k => if h : k < K then ψ ⟨k, h⟩ v else 0)) =
          if h : k < K then ψ ⟨k, h⟩ else 0 := by
        funext v
        rw [blockCoordinates_ofBlocks]
        split_ifs <;> rfl
      rw [e1]
      split_ifs with h
      · exact hψ ⟨k, h⟩
      · exact h0 k
    · funext i t
      have ht : (t : ℕ) / d < K := (Nat.div_lt_iff_lt_mul hd).mpr t.2
      have h := congr_fun (congr_fun (hψπ ⟨(t : ℕ) / d, ht⟩) i) ⟨(t : ℕ) % d, Nat.mod_lt _ hd⟩
      simp only [ofBlocks, dite_eq_left ht]
      exact h.trans (congrArg (π i) (Fin.ext (Nat.div_add_mod' t d)))

variable {G : Type*} [Group G]

theorem coinduced_zero_mem (L : Subgroup G) (Y : AddSubgroup (L → Fin d → A)) :
    (0 : G → Fin d → A) ∈ coinduced L (Y : Set (L → Fin d → A)) :=
  fun _ => Y.zero_mem

theorem image_patternMap_productSubshift (hd : 0 < d) {L : ℕ → Subgroup G}
    {Y : ∀ k, AddSubgroup (L k → Fin d → A)}
    (hY : ∀ k, ∀ l₀ : L k, ∀ y ∈ Y k, (fun l => y (l₀ * l)) ∈ Y k) (W : Finset G) (K : ℕ) :
    (patternMap W (K * d) : (G → ℕ → A) → _) '' (productSubshift d L Y : Set (G → ℕ → A)) =
      {π | ∀ k : Fin K, (fun w (t : Fin d) => π w ⟨k * d + t, block_lt k t⟩) ∈
        cosetPatterns (L k) W (Y k : Set (L k → Fin d → A))} := by
  have h := image_eval_blocks hd (fun k => coinduced (L k) (Y k : Set (L k → Fin d → A)))
    (fun k => coinduced_zero_mem (L k) (Y k)) K (fun w : W => (w : G))
  have hX : (productSubshift d L Y : Set (G → ℕ → A)) =
      {φ | ∀ k, (fun v => blockCoordinates d k (φ v)) ∈
        coinduced (L k) (Y k : Set (L k → Fin d → A))} := rfl
  have hP : (patternMap W (K * d) : (G → ℕ → A) → _) =
      fun φ : G → ℕ → A => fun (w : W) (t : Fin (K * d)) => φ w (t : ℕ) := rfl
  rw [hX, hP, h]
  ext π
  simp only [Set.mem_ofPred_eq]
  refine forall_congr' fun k => ?_
  rw [image_coinduced_eq_cosetPatterns W (fun l₀ y hy => hY k l₀ y hy)]

def blockMicrostates (d : ℕ) (L : ℕ → Subgroup G) (C : ∀ k, AddSubgroup (L k → Fin d → A))
    (N : Subgroup G) (r : ℕ) : AddSubgroup (G ⧸ N → ℕ → A) where
  carrier := {φ | ∀ k, (∀ v, (fun l : L k => blockCoordinates d k (φ ((l : G)⁻¹ • v))) ∈ C k) ∧
    (r ≤ k → ∀ v, blockCoordinates d k (φ v) = 0)}
  add_mem' {φ ψ} hφ hψ k := by
    refine ⟨fun v => ?_, fun hk v => ?_⟩
    · have e : (fun l : L k => blockCoordinates d k ((φ + ψ) ((l : G)⁻¹ • v))) =
          (fun l : L k => blockCoordinates d k (φ ((l : G)⁻¹ • v))) +
            (fun l : L k => blockCoordinates d k (ψ ((l : G)⁻¹ • v))) := by
        funext l
        simp only [Pi.add_apply, map_add]
      rw [e]
      exact (C k).add_mem ((hφ k).1 v) ((hψ k).1 v)
    · simp only [Pi.add_apply, map_add, (hφ k).2 hk v, (hψ k).2 hk v, add_zero]
  zero_mem' k := by
    refine ⟨fun v => ?_, fun _ v => ?_⟩
    · have e : (fun l : L k => blockCoordinates d k ((0 : G ⧸ N → ℕ → A) ((l : G)⁻¹ • v))) =
          0 := by
        funext l
        simp only [Pi.zero_apply, map_zero]
      rw [e]
      exact (C k).zero_mem
    · simp only [Pi.zero_apply, map_zero]
  neg_mem' {φ} hφ k := by
    refine ⟨fun v => ?_, fun hk v => ?_⟩
    · have e : (fun l : L k => blockCoordinates d k ((-φ) ((l : G)⁻¹ • v))) =
          -(fun l : L k => blockCoordinates d k (φ ((l : G)⁻¹ • v))) := by
        funext l
        simp only [Pi.neg_apply, map_neg]
      rw [e]
      exact (C k).neg_mem ((hφ k).1 v)
    · simp only [Pi.neg_apply, map_neg, (hφ k).2 hk v, neg_zero]

theorem image_eval_blockMicrostates {I : Type*} (hd : 0 < d) (L : ℕ → Subgroup G)
    (C : ∀ k, AddSubgroup (L k → Fin d → A)) (N : Subgroup G) {r K : ℕ} (hK : K ≤ r)
    (e : I → G ⧸ N) :
    (fun φ : G ⧸ N → ℕ → A => fun i (t : Fin (K * d)) => φ (e i) (t : ℕ)) ''
        (blockMicrostates d L C N r : Set (G ⧸ N → ℕ → A)) =
      {π | ∀ k : Fin K, (fun i (t : Fin d) => π i ⟨k * d + t, block_lt k t⟩) ∈
        (fun ψ : G ⧸ N → Fin d → A => fun i => ψ (e i)) ''
          exactMicrostates N (coinduced (L k) (C k : Set (L k → Fin d → A)))} := by
  let S : ℕ → Set (G ⧸ N → Fin d → A) := fun k =>
    {ψ | (∀ v, (fun l : L k => ψ ((l : G)⁻¹ • v)) ∈ C k) ∧ (r ≤ k → ∀ v, ψ v = 0)}
  have h := image_eval_blocks hd S (fun k => ⟨fun v => (C k).zero_mem, fun _ _ => rfl⟩) K e
  have hE : (blockMicrostates d L C N r : Set (G ⧸ N → ℕ → A)) =
      {φ | ∀ k, (fun v => blockCoordinates d k (φ v)) ∈ S k} := rfl
  rw [hE, h]
  ext π
  simp only [Set.mem_ofPred_eq]
  refine forall_congr' fun k => ?_
  have hS : S k = exactMicrostates N (coinduced (L k) (C k : Set (L k → Fin d → A))) := by
    ext ψ
    rw [mem_exactMicrostates_coinduced_iff]
    exact ⟨fun h => h.1, fun h => ⟨h, fun hk => absurd (lt_of_lt_of_le k.2 hK) (not_lt.mpr hk)⟩⟩
  rw [hS]

end B0175
