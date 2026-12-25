module

public import B0113.BatchedMap
public import B0113.FarWords
public import B0113.Table
public import B0113.Transport
public import B0113.TwoBatch

@[expose] public section

namespace B0113

open Finset

def VoteScheme (w n a m k : ℕ) : Prop :=
  ∃ (G B : Finset (Fin n)) (α : Word (Fin n) → Fin w ↪ Fin n), G.card = k ∧ Disjoint G B ∧
    (∀ x j, α x j ∈ B) ∧ (∀ x x' : Word (Fin n), (∀ i ∉ B, x i = x' i) → α x = α x') ∧
      VoteErrorBound univ B m α ∧ BatchedMap a m (fun x => (α x, fun i : G => x i))

theorem feasible_of_voteScheme {R h r n a k : ℕ} (hR : a + 2 ≤ R)
    (hrd : VoteScheme (2 * r + 1) n a h k) : Feasible R h r n := by
  obtain ⟨G, B, α, -, -, -, -, hfull, hmap⟩ := hrd
  refine ⟨majorityVote α r, ?_, robust_majorityVote hfull⟩
  have hb : Batched (a + 1) (h + (2 * r + 1)) (majorityVote α r) :=
    batched_of_batchedMap (fun p j => p.1 j) (fun _ v => majority univ r v) hmap
  rw [← Nat.add_assoc] at hb
  exact batched_mono (by omega) hb

theorem voteScheme_base {w k n : ℕ} (hn : k + 2 ^ k * w ≤ n) : VoteScheme w n 0 k k := by
  obtain ⟨G, -, hG⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := k)
    (by rw [card_univ, Fintype.card_fin]; omega)
  have hcard : Fintype.card ((G → Bool) × Fin w) ≤ Fintype.card (univ \ G : Finset (Fin n)) := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
      Fintype.card_fin, card_univ_sdiff, hG]
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  have he : ∀ p, (e p : Fin n) ∉ G := fun p => (mem_sdiff.mp (e p).2).2
  have hinj : ∀ p p', (e p : Fin n) = e p' → p = p' := fun p p' h => e.injective (Subtype.ext h)
  let β : (G → Bool) → Fin w ↪ Fin n := fun u =>
    ⟨fun j => e (u, j), fun j j' h => (Prod.ext_iff.mp (hinj _ _ h)).2⟩
  have hβB : ∀ u j, β u j ∈ univ \ G := fun u j => mem_sdiff.mpr ⟨mem_univ _, he _⟩
  have hβ : ∀ u u', u ≠ u' → ∀ j j', β u j ≠ β u' j' := fun u u' hne j j' h =>
    hne (Prod.ext_iff.mp (hinj _ _ h)).1
  have hseed := voteErrorBound_seed disjoint_sdiff β hβB hβ
  rw [hG] at hseed
  refine ⟨G, univ \ G, fun x => β fun i => x i, hG, disjoint_sdiff, fun x j => hβB _ j,
    fun x x' hxx => ?_, hseed, G, hG.le, fun x y hxy => ?_⟩
  · have : (fun i : G => x i) = fun i : G => x' i :=
      funext fun i => hxx i fun hi => (mem_sdiff.mp hi).2 i.2
    simp only [this]
  · have : (fun i : G => x i) = fun i : G => y i := funext fun i => hxy i i.2
    simp only [this]

theorem voteScheme_extend {w n a m k l c t M b Q n' : ℕ} (hrd : VoteScheme w n a m k) (hn : 0 < n)
    (hl : Q < 2 ^ (l / 6)) (hlc : l * c ≤ k) (hfar : 8 * t ≤ (l / 4 + 1) * ((c + 1) / 2))
    (hQ : b + m + w ≤ Q) (ht : 1 ≤ t) (hm : 32 * t ≤ m) (hM : 0 < M)
    (hcount : (2 ^ b) ^ 2 * (Q + 2) * ((Q + 1) * (n * 2 ^ l) * (Q + 1)) ^ t ≤ M ^ t)
    (hn' : b + n * 2 ^ l * M ≤ n') : VoteScheme w n' (a + 1) (b + m) b := by
  obtain ⟨G, B, α, hGc, hGB, hαB, hαdep, hαfull, hαmap⟩ := hrd
  have hucard : Fintype.card (Fin l × Fin c) ≤ Fintype.card G := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_coe, hGc]
    exact hlc
  obtain ⟨u0⟩ := Function.Embedding.nonempty_of_card_le hucard
  let u : Fin l × Fin c → Fin n := fun p => (u0 p : Fin n)
  have hu : Function.Injective u := fun p p' h => u0.injective (Subtype.ext h)
  have huG : ∀ p, u p ∈ G := fun p => (u0 p).2
  have huB : ∀ p, u p ∉ B := fun p => disjoint_left.mp hGB (huG p)
  obtain ⟨H, -, hHc⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n'))) (n := b)
    (by rw [card_univ, Fintype.card_fin]; omega)
  have hψcard : Fintype.card ((Fin n × Word (Fin l)) × Fin M) ≤
      Fintype.card (univ \ H : Finset (Fin n')) := by
    rw [Fintype.card_coe, card_univ_sdiff, hHc]
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool]
    omega
  obtain ⟨ψ0⟩ := Function.Embedding.nonempty_of_card_le hψcard
  let ψ : (Fin n × Word (Fin l)) × Fin M ↪ Fin n' :=
    ⟨fun p => (ψ0 p : Fin n'), fun p p' h => ψ0.injective (Subtype.ext h)⟩
  have hψH : ∀ p, ψ p ∉ H := fun p => (mem_sdiff.mp (ψ0 p).2).2
  have hKc : Fintype.card (H → Bool) = 2 ^ b := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, hHc]
  have hRc : Fintype.card (Fin n × Word (Fin l)) = n * 2 ^ l := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]
  obtain ⟨F, hF⟩ := exists_sparse_table (K := H → Bool) (Rw := Fin n × Word (Fin l))
    (L := Q + 1) (t := t) hM (by rw [hKc, hRc, show Q + 1 + 1 = Q + 2 by ring]; exact hcount)
  let e : (H → Bool) → Fin n × Word (Fin l) → Fin n' := fun a ρ => ψ (ρ, F (a, ρ))
  have he : ∀ a, Function.Injective (e a) := fun a ρ ρ' h =>
    (Prod.ext_iff.mp (ψ.injective h)).1
  let ρ0 : Fin n × Word (Fin l) := (⟨0, hn⟩, fun _ => false)
  let proj : Fin n' → Fin n × Word (Fin l) := fun y =>
    if h : ∃ p, ψ p = y then h.choose.1 else ρ0
  have hproj : ∀ a ρ, proj (e a ρ) = ρ := by
    intro a ρ
    have h : ∃ p, ψ p = e a ρ := ⟨_, rfl⟩
    simp only [proj, dite_eq_left h]
    exact congrArg Prod.fst (ψ.injective h.choose_spec)
  let place : (H → Bool) → Fin n → Fin n' := fun a i => e a (i, fun _ => false)
  have hplace_inj : ∀ a, Function.Injective (place a) := fun a i i' h =>
    (Prod.ext_iff.mp (he a h)).1
  have hplaceH : ∀ a i, place a i ∉ H := fun a i => hψH _
  let αc : (H → Bool) → Word (Fin n') → Fin w ↪ Fin n' := fun a x =>
    ⟨fun j => e a (α (fun i => x (place a i)) j, groupMajority u (fun i => x (place a i))),
      fun j j' h => (α _).injective (Prod.ext_iff.mp (he a h)).1⟩
  let D : Finset (Fin n') := univ.filter fun y => y ∉ H ∧ (proj y).1 ∈ B
  let V : (H → Bool) → Finset (Fin n') := fun a => univ.image (e a)
  have hHD : Disjoint H D := by
    rw [disjoint_left]
    intro y hy hyD
    exact (mem_filter.mp hyD).2.1 hy
  have hwithin : ∀ a, VotesWithin (αc a) (V a) D := by
    intro a x j
    refine ⟨mem_image_of_mem _ (mem_univ _), mem_filter.mpr ⟨mem_univ _, hψH _, ?_⟩⟩
    show (proj (e a _)).1 ∈ B
    rw [hproj]
    exact hαB _ j
  have hplaceD : ∀ a i, i ∉ B → place a i ∉ D := by
    intro a i hi hD
    have := (mem_filter.mp hD).2.2
    simp only [place, hproj] at this
    exact hi this
  have hfull : ∀ a, VoteErrorBound (V a) D m (αc a) := by
    intro a
    refine voteErrorBound_transport (fun y => (proj y).1) (place a) hαB hαdep (hwithin a)
      (fun i hi => ⟨mem_image_of_mem _ (mem_univ _), hplaceD a i hi, ?_⟩)
      (fun x j => ?_) hαfull
    · show (proj (e a _)).1 = i
      rw [hproj]
    · show (proj (e a _)).1 = _
      rw [hproj]
  have hfarF : FarFamily αc V D (8 * t) Q := by
    refine farFamily_of_labels e he proj hproj u hu B huB D (fun y hy => (mem_filter.mp hy).2.2)
      αc (fun a x j => ?_) hl (by rw [Fintype.card_fin]; exact Nat.mul_div_le l 6)
      (by rw [Fintype.card_fin]; exact hfar)
    show (proj (e a _)).2 = _
    rw [hproj]
  have hV : ∀ a, (rowGraph F a).map ψ = V a := by
    intro a
    simp only [rowGraph, map_eq_image, image_image]
    rfl
  have hsp : SparseFamily V t (Q + 1) := by
    have := sparseFamily_map ψ hF
    simp only [hV] at this
    exact this
  have hVU : ∀ a, V a ⊆ univ \ H := by
    intro a y hy
    obtain ⟨ρ, -, rfl⟩ := mem_image.mp hy
    exact mem_sdiff.mpr ⟨mem_univ _, hψH _⟩
  have hcharged : ChargedErrorBound (univ \ H) D m Q αc :=
    chargedErrorBound_merge hVU hwithin ht hm hsp hfarF hfull
  have hnew := voteErrorBound_prepend disjoint_sdiff hHD αc hcharged (by rw [hHc]; omega)
  rw [union_sdiff_of_subset (subset_univ H), hHc] at hnew
  refine ⟨H, D, fun x => αc (fun i : H => x i) x, hHc, hHD, fun x j => (hwithin _ x j).2,
    fun x x' hxx => ?_, hnew, H, by omega, fun v => ?_⟩
  · have ha : (fun i : H => x i) = fun i : H => x' i :=
      funext fun i => hxx i fun hi => disjoint_left.mp hHD i.2 hi
    have hy : ∀ a, ∀ i ∉ B, x (place a i) = x' (place a i) := fun a i hi =>
      hxx _ (hplaceD a i hi)
    show αc (fun i : H => x i) x = αc (fun i : H => x' i) x'
    rw [ha]
    refine DFunLike.ext _ _ fun j => ?_
    show e _ (α (fun i => x (place _ i)) j, groupMajority u (fun i => x (place _ i))) =
      e _ (α (fun i => x' (place _ i)) j, groupMajority u (fun i => x' (place _ i)))
    rw [hαdep _ _ (hy (fun i : H => x' i)),
      groupMajority_congr (y := fun i => x (place (fun i : H => x' i) i))
        (y' := fun i => x' (place (fun i : H => x' i) i))
        (fun p => hy (fun i : H => x' i) _ (huB p))]
  · rw [hHc, show b + m - b = m by omega]
    let labG : (G → Bool) → Word (Fin l) := fun s q =>
      decide (c ≤ 2 * (univ.filter fun μ : Fin c => s ⟨u (q, μ), huG _⟩ = true).card)
    let Γ : (Fin w ↪ Fin n) × (G → Bool) → (Fin w ↪ Fin n') × (H → Bool) := fun p =>
      (⟨fun j => e v (p.1 j, labG p.2), fun j j' h => p.1.injective
        (Prod.ext_iff.mp (he v h)).1⟩, v)
    have key : (fun x => (αc (fun i : H => override H v x i) (override H v x),
        fun i : H => override H v x i)) =
        fun x => Γ ((fun y : Word (Fin n) => (α y, fun i : G => y i))
          (fun i => x (place v i))) := by
      funext x
      have h1 : (fun i : H => override H v x i) = v := restrict_override H v x
      have h2 : (fun i => override H v x (place v i)) = fun i => x (place v i) :=
        funext fun i => override_of_notMem _ _ (hplaceH v i)
      refine Prod.ext ?_ h1
      show αc (fun i : H => override H v x i) (override H v x) = _
      rw [h1]
      refine DFunLike.ext _ _ fun j => ?_
      exact congrArg (fun y : Word (Fin n) => e v (α y j, groupMajority u y)) h2
    have hgoal : BatchedMap a m (fun x => Γ ((fun y : Word (Fin n) => (α y, fun i : G => y i))
        (fun i => x (place v i)))) :=
      BatchedMap.comp Γ (BatchedMap.precomp (hplace_inj v) hαmap)
    rw [← key] at hgoal
    exact hgoal

end B0113
