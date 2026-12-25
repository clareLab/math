module

public import B0113.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

namespace B0113

open Finset

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] {w : ℕ}

def voteErr (α : Word Ω → Fin w ↪ Ω) (x : Word Ω) (b : Bool) : ℕ :=
  (univ.filter fun j => x (α x j) ≠ b).card

def majorityVote (α : Word Ω → Fin w ↪ Ω) (r : ℕ) (x : Word Ω) : Bool :=
  majority (univ : Finset (Fin w)) r fun j => x (α x j)

def VoteErrorBound (U B : Finset Ω) (m : ℕ) (α : Word Ω → Fin w ↪ Ω) : Prop :=
  ∀ (S : Finset Ω) (b : Bool), ∃ z : Word Ω, (∀ i ∈ B, z i = b) ∧
    ∀ (x : Word Ω) (T : Finset Ω), (∀ i ∈ U, i ∉ S → i ∉ T → x i = z i) →
      voteErr α x b ≤ (U ∩ S).card - m + (U ∩ T).card

def ChargedErrorBound {K : Type} [Fintype K] (U B : Finset Ω) (m Q : ℕ)
    (α : K → Word Ω → Fin w ↪ Ω) : Prop :=
  ∀ S : Finset Ω, S.card ≤ Q → ∀ b : Bool, ∃ y : Word Ω, (∀ i ∈ B, y i = b) ∧
    ∃ p : K → ℕ, ∑ a, p a ≤ (U ∩ S).card - m ∧
      ∀ a (x : Word Ω) (T : Finset Ω), (∀ i ∈ U, i ∉ S → i ∉ T → x i = y i) →
        voteErr (α a) x b ≤ p a + (U ∩ T).card

omit [Fintype Ω] [DecidableEq Ω] in
theorem voteErr_le (α : Word Ω → Fin w ↪ Ω) (x : Word Ω) (b : Bool) : voteErr α x b ≤ w := by
  unfold voteErr
  exact (card_filter_le _ _).trans (by simp)

theorem robust_majorityVote {U B : Finset Ω} {m r : ℕ} {α : Word Ω → Fin (2 * r + 1) ↪ Ω}
    (hα : VoteErrorBound U B m α) : Robust (majorityVote α r) m r := by
  intro S hS b
  obtain ⟨z, -, hz⟩ := hα S b
  refine ⟨z, fun x hx => ?_⟩
  have h := hz x (univ.filter fun i => i ∉ S ∧ x i ≠ z i) (fun i _ hiS hiT => by
    by_contra hne
    exact hiT (by simp [hiS, hne]))
  have h1 : (U ∩ S).card ≤ m := (card_le_card inter_subset_right).trans hS
  have h2 : (U ∩ univ.filter fun i => i ∉ S ∧ x i ≠ z i).card ≤ r :=
    (card_le_card inter_subset_right).trans hx
  exact majority_eq (by simp) (by
    show (univ.filter fun j => x (α x j) ≠ b).card ≤ r
    unfold voteErr at h
    omega)

omit [Fintype Ω] in
theorem exists_charge_word (G S : Finset Ω) (p : (G → Bool) → ℕ)
    (hp : ∑ k, p k ≤ (G \ S).card) (y : Word Ω) :
    ∃ z : Word Ω, (∀ i ∉ G, z i = y i) ∧ ∀ (x : Word Ω) (T : Finset Ω),
      (∀ i ∈ G, i ∉ S → i ∉ T → x i = z i) → p (fun i => x i) ≤ (G ∩ T).card := by
  have hunits : Fintype.card (Σ k : G → Bool, Fin (p k)) ≤ Fintype.card (G \ S : Finset Ω) := by
    rw [Fintype.card_sigma, Fintype.card_coe]
    simpa using hp
  obtain ⟨φ⟩ := Function.Embedding.nonempty_of_card_le hunits
  have hφG : ∀ u, (φ u : Ω) ∈ G := fun u => (mem_sdiff.mp (φ u).2).1
  have hφS : ∀ u, (φ u : Ω) ∉ S := fun u => (mem_sdiff.mp (φ u).2).2
  let key : Ω → G → Bool := fun j =>
    if hj : ∃ u, (φ u : Ω) = j then hj.choose.1 else fun _ => false
  have hkey : ∀ u, key (φ u) = u.1 := by
    intro u
    dsimp only [key]
    split_ifs with hj
    · exact congrArg Sigma.fst (φ.injective (Subtype.ext hj.choose_spec))
    · exact absurd ⟨u, rfl⟩ hj
  let z : Word Ω := fun j => if hj : j ∈ G then !(key j ⟨j, hj⟩) else y j
  refine ⟨z, fun i hi => by simp [z, hi], fun x T hx => ?_⟩
  let k : G → Bool := fun i => x i
  let img := (univ : Finset (Fin (p k))).image fun l => (φ ⟨k, l⟩ : Ω)
  have himg : img.card = p k := by
    rw [card_image_of_injective _ (fun a b hab => by
      have := φ.injective (Subtype.ext hab)
      simpa using this), card_univ, Fintype.card_fin]
  have hne : ∀ c : Bool, c ≠ !c := by decide
  have hsub : img ⊆ G ∩ T := by
    intro i hi
    obtain ⟨l, -, rfl⟩ := mem_image.mp hi
    refine mem_inter.mpr ⟨hφG _, ?_⟩
    by_contra hT
    have h1 := hx _ (hφG _) (hφS _) hT
    have h2 : z (φ ⟨k, l⟩) = !(x (φ ⟨k, l⟩)) := by
      simp only [z]
      rw [dite_eq_left (hφG ⟨k, l⟩), hkey]
    rw [h2] at h1
    exact hne _ h1
  rw [← himg]
  exact card_le_card hsub

theorem sum_tsub_le {K : Type} [Fintype K] [DecidableEq K] (p : K → ℕ) (c : ℕ) :
    ∑ a, (p a - c) ≤ (∑ a, p a) - c := by
  by_cases h : ∃ a, c ≤ p a
  · obtain ⟨a, ha⟩ := h
    have e1 : (p a - c) + ∑ x ∈ univ.erase a, (p x - c) = ∑ x, (p x - c) :=
      add_sum_erase univ (fun a => p a - c) (mem_univ a)
    have e2 : p a + ∑ x ∈ univ.erase a, p x = ∑ x, p x := add_sum_erase univ p (mem_univ a)
    have e3 : ∑ x ∈ univ.erase a, (p x - c) ≤ ∑ x ∈ univ.erase a, p x :=
      sum_le_sum fun _ _ => Nat.sub_le _ _
    omega
  · push Not at h
    have : ∑ a, (p a - c) = 0 := sum_eq_zero fun a _ => by have := h a; omega
    omega

omit [Fintype Ω] in
theorem voteErrorBound_prepend {G U B : Finset Ω} {m Q : ℕ}
    (hGU : Disjoint G U) (hGB : Disjoint G B) (α : (G → Bool) → Word Ω → Fin w ↪ Ω)
    (hα : ChargedErrorBound U B m Q α) (hQ : G.card + m + w ≤ Q) :
    VoteErrorBound (G ∪ U) B (G.card + m) (fun x => α (fun i => x i) x) := by
  intro S b
  by_cases hR : Q < ((G ∪ U) ∩ S).card
  · refine ⟨fun _ => b, fun _ _ => rfl, fun x T _ => ?_⟩
    have := voteErr_le (fun x => α (fun i => x i) x) x b
    omega
  push Not at hR
  obtain ⟨y, hyB, p, hp, hy⟩ := hα ((G ∪ U) ∩ S) hR b
  set R := (G ∪ U) ∩ S with hRdef
  set c := R.card - (G.card + m) with hc
  have hGR : (G ∩ R).card + (U ∩ R).card = R.card := by
    rw [← card_union_of_disjoint (disjoint_of_subset_left inter_subset_left
      (disjoint_of_subset_right inter_subset_left hGU))]
    congr 1
    ext i
    simp only [hRdef, mem_union, mem_inter]
    tauto
  have hUR : U ∩ R = U ∩ S := by
    ext i
    simp only [hRdef, mem_union, mem_inter]
    tauto
  have hGsd : (G \ R).card = G.card - (G ∩ R).card := by
    rw [← card_sdiff_add_card_inter G R]
    omega
  have hcost : ∑ k, (p k - c) ≤ (G \ R).card := by
    refine (sum_tsub_le p c).trans ?_
    rw [hUR] at hp
    have := card_le_card (inter_subset_left : G ∩ R ⊆ G)
    rw [hUR] at hGR
    omega
  obtain ⟨z, hzG, hz⟩ := exists_charge_word G R (fun k => p k - c) hcost y
  refine ⟨z, fun i hi => ?_, fun x T hx => ?_⟩
  · rw [hzG i (disjoint_right.mp hGB hi)]
    exact hyB i hi
  have hxU : ∀ i ∈ U, i ∉ R → i ∉ T → x i = y i := by
    intro i hi hiR hiT
    have hiG : i ∉ G := disjoint_right.mp hGU hi
    have hiS : i ∉ S := fun h' => hiR (by simp [hRdef, hi, h'])
    rw [hx i (mem_union_right _ hi) hiS hiT, hzG i hiG]
  have hxG : ∀ i ∈ G, i ∉ R → i ∉ T → x i = z i := by
    intro i hi hiR hiT
    have hiS : i ∉ S := fun h' => hiR (by simp [hRdef, hi, h'])
    exact hx i (mem_union_left _ hi) hiS hiT
  have h1 := hy (fun i => x i) x T hxU
  have h2 : p (fun i => x i) - c ≤ (G ∩ T).card := hz x T hxG
  have h3 : (G ∩ T).card + (U ∩ T).card = ((G ∪ U) ∩ T).card := by
    rw [← card_union_of_disjoint (disjoint_of_subset_left inter_subset_left
      (disjoint_of_subset_right inter_subset_left hGU))]
    congr 1
    ext i
    simp only [mem_union, mem_inter]
    tauto
  have h4 : ((G ∪ U) ∩ S).card = R.card := rfl
  show voteErr (α (fun i => x i)) x b ≤ ((G ∪ U) ∩ S).card - (G.card + m) + ((G ∪ U) ∩ T).card
  omega

theorem voteErrorBound_seed {G B : Finset Ω} (hGB : Disjoint G B)
    (β : (G → Bool) → Fin w ↪ Ω) (hβB : ∀ k j, β k j ∈ B)
    (hβ : ∀ k k', k ≠ k' → ∀ j j', β k j ≠ β k' j') :
    VoteErrorBound univ B G.card (fun x => β (fun i => x i)) := by
  have hU : G ∪ (univ \ G) = univ := union_sdiff_of_subset (subset_univ G)
  have hch : ChargedErrorBound (univ \ G) B 0 (G.card + w) (fun k (_ : Word Ω) => β k) := by
    intro S _ b
    refine ⟨fun _ => b, fun _ _ => rfl, fun k => (S ∩ univ.map (β k)).card, ?_, ?_⟩
    · have hdisj : ((univ : Finset (G → Bool)) : Set (G → Bool)).PairwiseDisjoint
          fun k => S ∩ univ.map (β k) := by
        intro k _ k' _ hkk'
        simp only [Function.onFun]
        rw [disjoint_left]
        intro i hi hi'
        obtain ⟨j, -, hj⟩ := mem_map.mp (mem_inter.mp hi).2
        obtain ⟨j', -, hj'⟩ := mem_map.mp (mem_inter.mp hi').2
        exact hβ k k' hkk' j j' (hj.trans hj'.symm)
      rw [← card_biUnion hdisj, Nat.sub_zero]
      refine card_le_card fun i hi => ?_
      obtain ⟨k, -, hk⟩ := mem_biUnion.mp hi
      obtain ⟨hiS, hik⟩ := mem_inter.mp hk
      obtain ⟨j, -, rfl⟩ := mem_map.mp hik
      exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, disjoint_right.mp hGB (hβB k j)⟩, hiS⟩
    · intro k x T hx
      unfold voteErr
      have hsub : (univ.filter fun j => x (β k j) ≠ b).map (β k) ⊆
          S ∩ univ.map (β k) ∪ (univ \ G) ∩ T := by
        intro i hi
        obtain ⟨j, hj, rfl⟩ := mem_map.mp hi
        have hjb := (mem_filter.mp hj).2
        by_cases hS : β k j ∈ S
        · exact mem_union_left _ (mem_inter.mpr ⟨hS, mem_map_of_mem _ (mem_univ j)⟩)
        · refine mem_union_right _ (mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,
            disjoint_right.mp hGB (hβB k j)⟩, ?_⟩)
          by_contra hT
          exact hjb (hx _ (mem_sdiff.mpr ⟨mem_univ _, disjoint_right.mp hGB (hβB k j)⟩) hS hT)
      have := (card_le_card hsub).trans (card_union_le _ _)
      rw [card_map] at this
      exact this
  have := voteErrorBound_prepend (U := univ \ G) disjoint_sdiff hGB _ hch (by omega)
  rw [hU, add_zero] at this
  exact this

end B0113
