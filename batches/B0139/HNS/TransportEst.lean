module

public import HNS.TransportIso
public import HNS.Complete

/-!
# Transport of permutations along a partial matching

A `Link V V'` is a map `θ : V → V'` that is injective off a set `E`.  Every
permutation `p` of `V` has a transport `Λ.tr p`, a permutation of `V'` with
`tr p (θ x) = θ (p x)` whenever `x` and `p x` avoid `E`.

All estimates are instances of one counting lemma (`Link.card_add_le`): a set of
points of `V'` that `θ` avoids off a set `Bd ⊇ E` has at most
`|V'| - |V| + |Bd|` points.

* `pdist_tr_tr_le`: transport increases distances by at most `|V'| - |V| + 3|E|`;
* `pdist_tr_mul_le`: transport is multiplicative up to `|V'| - |V| + 3|E|`;
* `pdist_round_le`: transport there and back moves at most `2|E|` points;
* `defect_tr_le`: the commutation defect of a transport;
* `pdist_tr_le_of_intertwine`: a permutation that `θ` intertwines with `m'` is
  transported close to `m'`.

`exists_iso_of_links` turns two mutually inverse links between expanding cluster
systems into an isomorphism of their cluster groups.
-/

@[expose] public section

namespace HNS

open Finset

section Helpers

variable {α : Type*} [DecidableEq α]

theorem card_union3_le (A B C : Finset α) : (A ∪ B ∪ C).card ≤ A.card + B.card + C.card := by
  have h1 := Finset.card_union_le (A ∪ B) C
  have h2 := Finset.card_union_le A B
  omega

theorem card_union4_le (A B C D : Finset α) :
    (A ∪ B ∪ C ∪ D).card ≤ A.card + B.card + C.card + D.card := by
  have h1 := Finset.card_union_le (A ∪ B ∪ C) D
  have h2 := card_union3_le A B C
  omega

theorem card_union5_le (A B C D E : Finset α) :
    (A ∪ B ∪ C ∪ D ∪ E).card ≤ A.card + B.card + C.card + D.card + E.card := by
  have h1 := Finset.card_union_le (A ∪ B ∪ C ∪ D) E
  have h2 := card_union4_le A B C D
  omega

end Helpers

variable {V V' ι : Type} [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V']
  [Fintype ι]

/-- The preimage of a finite set under a permutation. -/
def pre (m : Equiv.Perm V) (E : Finset V) : Finset V := univ.filter fun x ↦ m x ∈ E

theorem mem_pre {m : Equiv.Perm V} {E : Finset V} {x : V} : x ∈ pre m E ↔ m x ∈ E := by
  simp [pre]

theorem card_pre (m : Equiv.Perm V) (E : Finset V) : (pre m E).card = E.card :=
  card_filter_apply_mem m E

theorem pdist_eq_card (p q : Equiv.Perm V) :
    pdist p q = (univ.filter fun x ↦ p x ≠ q x).card := rfl

/-- The points where a permutation fails to commute with the evaluation of a
word number at most the length of the word times its commutation defect. -/
theorem card_not_comm_evalWord_le {G : Type} [Group G] {S : Finset G}
    (ρ : ↥S → Equiv.Perm V) (p : Equiv.Perm V) (u : List ↥S) :
    (univ.filter fun x ↦ p (evalWord ρ u x) ≠ evalWord ρ u (p x)).card ≤
      u.length * defect ρ p := by
  classical
  induction u with
  | nil => simp [evalWord_nil]
  | cons s u ih =>
      have hsub : (univ.filter fun x ↦ p (evalWord ρ (s :: u) x) ≠ evalWord ρ (s :: u) (p x)) ⊆
          (univ.filter fun x ↦ evalWord ρ u x ∈
            univ.filter (fun z ↦ p (ρ s z) ≠ ρ s (p z))) ∪
          (univ.filter fun x ↦ p (evalWord ρ u x) ≠ evalWord ρ u (p x)) := by
        intro x hx
        rw [Finset.mem_filter] at hx
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hcomm : p (evalWord ρ u x) = evalWord ρ u (p x)
        · left
          intro hEq
          apply hx.2
          rw [evalWord_cons, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hEq, hcomm]
        · right
          exact hcomm
      have h1 : (univ.filter fun x ↦ evalWord ρ u x ∈
          univ.filter (fun z ↦ p (ρ s z) ≠ ρ s (p z))).card ≤ defect ρ p := by
        rw [card_filter_apply_mem]
        change _ ≤ SoficGroups.permutationCommutationDefect ρ p
        unfold SoficGroups.permutationCommutationDefect
        exact Finset.single_le_sum
          (f := fun i ↦ (univ.filter fun z ↦ p (ρ i z) ≠ ρ i (p z)).card)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ s)
      calc _ ≤ _ := Finset.card_le_card hsub
        _ ≤ _ := Finset.card_union_le _ _
        _ ≤ defect ρ p + u.length * defect ρ p := Nat.add_le_add h1 ih
        _ = (s :: u).length * defect ρ p := by rw [List.length_cons]; ring

/-- A map between two finite sets that is injective off a set `E`. -/
structure Link (V V' : Type) where
  /-- the map -/
  θ : V → V'
  /-- the exceptional set -/
  E : Finset V
  inj : ∀ x, x ∉ E → ∀ y, y ∉ E → θ x = θ y → x = y

namespace Link

variable (Λ : Link V V')

theorem exists_tr (p : Equiv.Perm V) :
    ∃ q : Equiv.Perm V', ∀ x, x ∉ Λ.E → p x ∉ Λ.E → q (Λ.θ x) = Λ.θ (p x) := by
  classical
  obtain ⟨q, hq⟩ := Equiv.Perm.exists_extending_pair
    (fun a : {x : V // x ∉ Λ.E ∧ p x ∉ Λ.E} ↦ Λ.θ a.1)
    (fun a : {x : V // x ∉ Λ.E ∧ p x ∉ Λ.E} ↦ Λ.θ (p a.1))
    (fun a b hab ↦ Subtype.ext (Λ.inj a.1 a.2.1 b.1 b.2.1 hab))
    (fun a b hab ↦ Subtype.ext (p.injective (Λ.inj _ a.2.2 _ b.2.2 hab)))
  exact ⟨q, fun x hx hpx ↦ hq ⟨x, hx, hpx⟩⟩

/-- The transport of a permutation along the link. -/
noncomputable def tr (p : Equiv.Perm V) : Equiv.Perm V' := (Λ.exists_tr p).choose

theorem tr_apply (p : Equiv.Perm V) {x : V} (hx : x ∉ Λ.E) (hpx : p x ∉ Λ.E) :
    Λ.tr p (Λ.θ x) = Λ.θ (p x) :=
  (Λ.exists_tr p).choose_spec x hx hpx

/-- **Counting through the link.**  A set of points of `V'` that `θ` avoids off a
set `Bd ⊇ E` has at most `|V'| - |V| + |Bd|` points. -/
theorem card_add_le (Bd : Finset V) (hE : Λ.E ⊆ Bd) (N : Finset V')
    (h : ∀ x, x ∉ Bd → Λ.θ x ∉ N) :
    N.card + Fintype.card V ≤ Fintype.card V' + Bd.card := by
  classical
  have himg : Bdᶜ.image Λ.θ ⊆ Nᶜ := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_compl.mpr (h x (Finset.mem_compl.mp hx))
  have hcard : (Bdᶜ.image Λ.θ).card = Bdᶜ.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    have hx' : x ∉ Bd := Finset.mem_compl.mp (Finset.mem_coe.mp hx)
    have hy' : y ∉ Bd := Finset.mem_compl.mp (Finset.mem_coe.mp hy)
    exact Λ.inj x (fun hxE ↦ hx' (hE hxE)) y (fun hyE ↦ hy' (hE hyE)) hxy
  have h1 : Bdᶜ.card ≤ Nᶜ.card := by
    rw [← hcard]
    exact Finset.card_le_card himg
  have h2 : Bdᶜ.card + Bd.card = Fintype.card V := by
    rw [Finset.card_compl]
    have := Finset.card_le_univ Bd
    omega
  have h3 : Nᶜ.card + N.card = Fintype.card V' := by
    rw [Finset.card_compl]
    have := Finset.card_le_univ N
    omega
  omega

theorem card_le : Fintype.card V ≤ Fintype.card V' + Λ.E.card := by
  have := Λ.card_add_le Λ.E (Finset.Subset.refl _) ∅ (fun x _ ↦ by simp)
  simpa using this

/-- A permutation that the link intertwines with `m'` is transported close to
`m'`. -/
theorem pdist_tr_le_of_intertwine (m : Equiv.Perm V) (m' : Equiv.Perm V')
    (hm : ∀ x, x ∉ Λ.E → Λ.θ (m x) = m' (Λ.θ x)) :
    pdist (Λ.tr m) m' + Fintype.card V ≤ Fintype.card V' + 2 * Λ.E.card := by
  classical
  obtain ⟨Bd, hBd⟩ : ∃ Bd : Finset V, Bd = Λ.E ∪ pre m Λ.E := ⟨_, rfl⟩
  have hcard : Bd.card ≤ 2 * Λ.E.card := by
    rw [hBd]
    have h1 := Finset.card_union_le Λ.E (pre m Λ.E)
    rw [card_pre] at h1
    omega
  have hsub : Λ.E ⊆ Bd := by
    rw [hBd]
    exact Finset.subset_union_left
  rw [pdist_eq_card]
  refine le_trans (Λ.card_add_le Bd hsub _ ?_) (by omega)
  intro x hx hmem
  rw [hBd] at hx
  simp only [Finset.mem_union, mem_pre, not_or] at hx
  rw [Finset.mem_filter] at hmem
  apply hmem.2
  rw [Λ.tr_apply m hx.1 hx.2, hm x hx.1]

/-- Transport increases distances by at most `|V'| - |V| + 3|E|`. -/
theorem pdist_tr_tr_le (p q : Equiv.Perm V) :
    pdist (Λ.tr p) (Λ.tr q) + Fintype.card V ≤
      Fintype.card V' + 3 * Λ.E.card + pdist p q := by
  classical
  obtain ⟨Bd, hBd⟩ : ∃ Bd : Finset V, Bd = Λ.E ∪ pre p Λ.E ∪ pre q Λ.E ∪
      univ.filter (fun x ↦ p x ≠ q x) := ⟨_, rfl⟩
  have hcard : Bd.card ≤ 3 * Λ.E.card + pdist p q := by
    rw [hBd, pdist_eq_card]
    have h1 := card_union4_le Λ.E (pre p Λ.E) (pre q Λ.E) (univ.filter (fun x ↦ p x ≠ q x))
    rw [card_pre, card_pre] at h1
    omega
  have hsub : Λ.E ⊆ Bd := by
    rw [hBd]
    intro x hx
    simp only [Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl hx))
  rw [pdist_eq_card (Λ.tr p) (Λ.tr q)]
  refine le_trans (Λ.card_add_le Bd hsub _ ?_) (by omega)
  intro x hx hmem
  rw [hBd] at hx
  simp only [Finset.mem_union, mem_pre, Finset.mem_filter, Finset.mem_univ, true_and, not_or,
    ne_eq, not_not] at hx
  obtain ⟨⟨⟨hx1, hx2⟩, hx3⟩, hx4⟩ := hx
  rw [Finset.mem_filter] at hmem
  apply hmem.2
  rw [Λ.tr_apply p hx1 hx2, Λ.tr_apply q hx1 hx3, hx4]

/-- Transport is multiplicative up to `|V'| - |V| + 3|E|` points. -/
theorem pdist_tr_mul_le (p q : Equiv.Perm V) :
    pdist (Λ.tr (p * q)) (Λ.tr p * Λ.tr q) + Fintype.card V ≤
      Fintype.card V' + 3 * Λ.E.card := by
  classical
  obtain ⟨Bd, hBd⟩ : ∃ Bd : Finset V, Bd = Λ.E ∪ pre q Λ.E ∪ pre (p * q) Λ.E := ⟨_, rfl⟩
  have hcard : Bd.card ≤ 3 * Λ.E.card := by
    rw [hBd]
    have h1 := card_union3_le Λ.E (pre q Λ.E) (pre (p * q) Λ.E)
    rw [card_pre, card_pre] at h1
    omega
  have hsub : Λ.E ⊆ Bd := by
    rw [hBd]
    intro x hx
    simp only [Finset.mem_union]
    exact Or.inl (Or.inl hx)
  rw [pdist_eq_card]
  refine le_trans (Λ.card_add_le Bd hsub _ ?_) (by omega)
  intro x hx hmem
  rw [hBd] at hx
  simp only [Finset.mem_union, mem_pre, not_or, Equiv.Perm.mul_apply] at hx
  obtain ⟨⟨hx1, hx2⟩, hx3⟩ := hx
  rw [Finset.mem_filter] at hmem
  apply hmem.2
  have h3 : (p * q) x ∉ Λ.E := hx3
  rw [Λ.tr_apply (p * q) hx1 h3, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
    Λ.tr_apply q hx1 hx2, Λ.tr_apply p hx2 hx3]

/-- Transport there and back moves at most `2|E|` points. -/
theorem pdist_round_le (Λ' : Link V' V)
    (hback : ∀ x, x ∉ Λ.E → Λ.θ x ∉ Λ'.E ∧ Λ'.θ (Λ.θ x) = x) (p : Equiv.Perm V) :
    pdist (Λ'.tr (Λ.tr p)) p ≤ 2 * Λ.E.card := by
  classical
  have hsub : (univ.filter fun x ↦ Λ'.tr (Λ.tr p) x ≠ p x) ⊆ Λ.E ∪ pre p Λ.E := by
    intro x hx
    rw [Finset.mem_filter] at hx
    by_contra hnot
    simp only [Finset.mem_union, mem_pre, not_or] at hnot
    obtain ⟨hx1, hx2⟩ := hnot
    apply hx.2
    have h1 := Λ.tr_apply p hx1 hx2
    obtain ⟨hb1, hb2⟩ := hback x hx1
    obtain ⟨hb3, hb4⟩ := hback (p x) hx2
    have h2 := Λ'.tr_apply (Λ.tr p) hb1 (by rw [h1]; exact hb3)
    rw [hb2, h1, hb4] at h2
    exact h2
  rw [pdist_eq_card]
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le Λ.E (pre p Λ.E)
  rw [card_pre] at h2
  omega

/-- **The commutation defect of a transport.**  If `θ` intertwines permutations
`c i` of `V` with the generators `ρ' i` of `V'`, and each `c i` commutes with a
permutation `p` off `L · defect p` points, then the transport of `p` has defect
at most `|ι| (|V'| - |V| + 4|E| + L · defect p)`. -/
theorem defect_tr_le (ρ : ι → Equiv.Perm V) (ρ' : ι → Equiv.Perm V')
    (c : ι → Equiv.Perm V) (L : ℕ)
    (hc : ∀ i x, x ∉ Λ.E → Λ.θ (c i x) = ρ' i (Λ.θ x))
    (hL : ∀ i (p : Equiv.Perm V),
      (univ.filter fun x ↦ p (c i x) ≠ c i (p x)).card ≤ L * defect ρ p)
    (p : Equiv.Perm V) :
    defect ρ' (Λ.tr p) + Fintype.card ι * Fintype.card V ≤
      Fintype.card ι * (Fintype.card V' + 4 * Λ.E.card + L * defect ρ p) := by
  classical
  have hper : ∀ i, (univ.filter fun y ↦ Λ.tr p (ρ' i y) ≠ ρ' i (Λ.tr p y)).card +
      Fintype.card V ≤ Fintype.card V' + 4 * Λ.E.card + L * defect ρ p := by
    intro i
    obtain ⟨Bd, hBd⟩ : ∃ Bd : Finset V, Bd = Λ.E ∪ pre p Λ.E ∪ pre (c i) Λ.E ∪
        pre (p * c i) Λ.E ∪ univ.filter (fun x ↦ p (c i x) ≠ c i (p x)) := ⟨_, rfl⟩
    have hcard : Bd.card ≤ 4 * Λ.E.card + L * defect ρ p := by
      rw [hBd]
      have h1 := card_union5_le Λ.E (pre p Λ.E) (pre (c i) Λ.E) (pre (p * c i) Λ.E)
        (univ.filter (fun x ↦ p (c i x) ≠ c i (p x)))
      rw [card_pre, card_pre, card_pre] at h1
      have h2 := hL i p
      omega
    have hsub : Λ.E ⊆ Bd := by
      rw [hBd]
      intro x hx
      simp only [Finset.mem_union]
      exact Or.inl (Or.inl (Or.inl (Or.inl hx)))
    refine le_trans (Λ.card_add_le Bd hsub _ ?_) (by omega)
    intro x hx hmem
    rw [hBd] at hx
    simp only [Finset.mem_union, mem_pre, Finset.mem_filter, Finset.mem_univ, true_and, not_or,
      ne_eq, not_not, Equiv.Perm.mul_apply] at hx
    obtain ⟨⟨⟨⟨hx1, hx2⟩, hx3⟩, hx4⟩, hx5⟩ := hx
    rw [Finset.mem_filter] at hmem
    apply hmem.2
    rw [← hc i x hx1, Λ.tr_apply p hx3 hx4, Λ.tr_apply p hx1 hx2, ← hc i (p x) hx2, hx5]
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ (univ : Finset ι)) ↦ hper i)
  rw [Finset.sum_add_distrib] at hsum
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  change SoficGroups.permutationCommutationDefect ρ' (Λ.tr p) + _ ≤ _
  unfold SoficGroups.permutationCommutationDefect
  exact hsum

end Link

/-- One direction of the transport between two expanding cluster systems. -/
theorem link_half (X : ClusterSystem V ι) (X' : ClusterSystem V' ι) {h : ℝ} (hh : 0 < h)
    (hexp : ∀ A : Finset V, h * min (A.card : ℝ) ((Fintype.card V : ℝ) - A.card) ≤
      (bdry X.ρ A : ℝ))
    (hexp' : ∀ A : Finset V', h * min (A.card : ℝ) ((Fintype.card V' : ℝ) - A.card) ≤
      (bdry X'.ρ A : ℝ))
    (Λ : Link V V') (Λ' : Link V' V)
    (hback : ∀ x, x ∉ Λ.E → Λ.θ x ∉ Λ'.E ∧ Λ'.θ (Λ.θ x) = x)
    (c : ι → Equiv.Perm V) (L : ℕ)
    (hc : ∀ i x, x ∉ Λ.E → Λ.θ (c i x) = X'.ρ i (Λ.θ x))
    (hL : ∀ i (p : Equiv.Perm V),
      (univ.filter fun x ↦ p (c i x) ≠ c i (p x)).card ≤ L * defect X.ρ p)
    (T₀ T₀' : ℕ) (hT : 4 * T₀ ≤ X.tol) (hT' : 4 * T₀' ≤ X'.tol)
    (hd : 2 * (Fintype.card ι * (Λ'.E.card + 4 * Λ.E.card + 2 * (L * T₀))) ≤ X'.tol)
    (hgap : 5 * (X.tol : ℝ) < 4 * h * Fintype.card V)
    (hgap' : 5 * (X'.tol : ℝ) < 4 * h * Fintype.card V')
    (ha : 5 * (h * (3 * (Λ.E.card : ℝ) + 3 * Λ'.E.card) + X.tol) ≤ h * Fintype.card V')
    (hb : 5 * (h * (3 * (Λ.E.card : ℝ) + 3 * Λ'.E.card) + X'.tol) ≤ h * Fintype.card V) :
    (∀ p, defect X.ρ p ≤ 2 * T₀ → 2 * defect X'.ρ (Λ.tr p) ≤ X'.tol) ∧
    (∀ p q, defect X.ρ p ≤ 2 * T₀ → defect X.ρ q ≤ 2 * T₀ →
      5 * pdist p q ≤ Fintype.card V → 5 * pdist (Λ.tr p) (Λ.tr q) ≤ Fintype.card V') ∧
    (∀ p q, 5 * pdist (Λ.tr (p * q)) (Λ.tr p * Λ.tr q) ≤ Fintype.card V') ∧
    (∀ p q', defect X.ρ p ≤ T₀ → defect X'.ρ q' ≤ T₀' →
      5 * pdist (Λ.tr p) q' ≤ Fintype.card V' → 5 * pdist (Λ'.tr q') p ≤ Fintype.card V) ∧
    (∀ (m : Equiv.Perm V) (m' : Equiv.Perm V'),
      (∀ x, x ∉ Λ.E → Λ.θ (m x) = m' (Λ.θ x)) → 5 * pdist (Λ.tr m) m' ≤ Fintype.card V') := by
  classical
  have hN := Λ.card_le
  have hN' := Λ'.card_le
  have he : (0 : ℝ) ≤ h * (Λ.E.card : ℝ) := by positivity
  have he' : (0 : ℝ) ≤ h * (Λ'.E.card : ℝ) := by positivity
  have htol : (0 : ℝ) ≤ (X.tol : ℝ) := by positivity
  have htol' : (0 : ℝ) ≤ (X'.tol : ℝ) := by positivity
  -- the defect of a transport
  have hdef : ∀ p, defect X.ρ p ≤ 2 * T₀ → 2 * defect X'.ρ (Λ.tr p) ≤ X'.tol := by
    intro p hp
    have hE4 := Λ.defect_tr_le X.ρ X'.ρ c L hc hL p
    have hA : L * defect X.ρ p ≤ 2 * (L * T₀) := by
      calc L * defect X.ρ p ≤ L * (2 * T₀) := Nat.mul_le_mul_left L hp
        _ = 2 * (L * T₀) := by ring
    have h1 : Fintype.card V' + 4 * Λ.E.card + L * defect X.ρ p ≤
        Fintype.card V + (Λ'.E.card + 4 * Λ.E.card + 2 * (L * T₀)) := by omega
    have h2 : Fintype.card ι * (Fintype.card V' + 4 * Λ.E.card + L * defect X.ρ p) ≤
        Fintype.card ι * Fintype.card V +
          Fintype.card ι * (Λ'.E.card + 4 * Λ.E.card + 2 * (L * T₀)) := by
      rw [← Nat.mul_add]
      exact Nat.mul_le_mul_left _ h1
    omega
  -- the gap on both sides
  have hreal : ∀ p q : Equiv.Perm V, defect X.ρ p + defect X.ρ q ≤ X.tol →
      5 * pdist p q ≤ Fintype.card V → h * (pdist p q : ℝ) ≤ X.tol := by
    intro p q hpq hclose
    have hpqR : (defect X.ρ p : ℝ) + defect X.ρ q ≤ X.tol := by exact_mod_cast hpq
    have := dist_le_of_close X.ρ hh hexp p q hclose (by linarith)
    linarith
  have hreal' : ∀ p q : Equiv.Perm V', defect X'.ρ p + defect X'.ρ q ≤ X'.tol →
      5 * pdist p q ≤ Fintype.card V' → h * (pdist p q : ℝ) ≤ X'.tol := by
    intro p q hpq hclose
    have hpqR : (defect X'.ρ p : ℝ) + defect X'.ρ q ≤ X'.tol := by exact_mod_cast hpq
    have := dist_le_of_close X'.ρ hh hexp' p q hclose (by linarith)
    linarith
  refine ⟨hdef, ?_, ?_, ?_, ?_⟩
  · intro p q hp hq hclose
    have hg := hreal p q (by omega) hclose
    have hE1 := Λ.pdist_tr_tr_le p q
    have hnat : pdist (Λ.tr p) (Λ.tr q) ≤ Λ'.E.card + 3 * Λ.E.card + pdist p q := by omega
    have hnatR : (pdist (Λ.tr p) (Λ.tr q) : ℝ) ≤ Λ'.E.card + 3 * Λ.E.card + pdist p q := by
      exact_mod_cast hnat
    have h1 := mul_le_mul_of_nonneg_left hnatR hh.le
    have hfin : h * (5 * (pdist (Λ.tr p) (Λ.tr q) : ℝ)) ≤ h * Fintype.card V' := by
      linarith
    have := le_of_mul_le_mul_left hfin hh
    exact_mod_cast this
  · intro p q
    have hE2 := Λ.pdist_tr_mul_le p q
    have hnat : pdist (Λ.tr (p * q)) (Λ.tr p * Λ.tr q) ≤ Λ'.E.card + 3 * Λ.E.card := by omega
    have hnatR : (pdist (Λ.tr (p * q)) (Λ.tr p * Λ.tr q) : ℝ) ≤ Λ'.E.card + 3 * Λ.E.card := by
      exact_mod_cast hnat
    have h1 := mul_le_mul_of_nonneg_left hnatR hh.le
    have hfin : h * (5 * (pdist (Λ.tr (p * q)) (Λ.tr p * Λ.tr q) : ℝ)) ≤
        h * Fintype.card V' := by
      linarith
    have := le_of_mul_le_mul_left hfin hh
    exact_mod_cast this
  · intro p q' hp hq' hclose
    have hdp := hdef p (by omega)
    have hg := hreal' (Λ.tr p) q' (by omega) hclose
    have hE1 := Λ'.pdist_tr_tr_le q' (Λ.tr p)
    have hE3 := Λ.pdist_round_le Λ' hback p
    have htri := pdist_triangle (Λ'.tr q') (Λ'.tr (Λ.tr p)) p
    have hcomm := pdist_comm q' (Λ.tr p)
    have hnat : pdist (Λ'.tr q') p ≤ 3 * Λ.E.card + 3 * Λ'.E.card + pdist (Λ.tr p) q' := by
      omega
    have hnatR : (pdist (Λ'.tr q') p : ℝ) ≤
        3 * Λ.E.card + 3 * Λ'.E.card + pdist (Λ.tr p) q' := by
      exact_mod_cast hnat
    have h1 := mul_le_mul_of_nonneg_left hnatR hh.le
    have hfin : h * (5 * (pdist (Λ'.tr q') p : ℝ)) ≤ h * Fintype.card V := by
      linarith
    have := le_of_mul_le_mul_left hfin hh
    exact_mod_cast this
  · intro m m' hm
    have hE5 := Λ.pdist_tr_le_of_intertwine m m' hm
    have hnat : pdist (Λ.tr m) m' ≤ Λ'.E.card + 2 * Λ.E.card := by omega
    have hnatR : (pdist (Λ.tr m) m' : ℝ) ≤ Λ'.E.card + 2 * Λ.E.card := by
      exact_mod_cast hnat
    have h1 := mul_le_mul_of_nonneg_left hnatR hh.le
    have hfin : h * (5 * (pdist (Λ.tr m) m' : ℝ)) ≤ h * Fintype.card V' := by
      linarith
    have := le_of_mul_le_mul_left hfin hh
    exact_mod_cast this

/-- **Transport isomorphism from a pair of mutually inverse links.**  The
isomorphism carries the class of a permutation `m` of small defect to the class
of any `m'` that the link intertwines with `m`. -/
theorem exists_iso_of_links (X : ClusterSystem V ι) (X' : ClusterSystem V' ι) {h : ℝ}
    (hh : 0 < h)
    (hexp : ∀ A : Finset V, h * min (A.card : ℝ) ((Fintype.card V : ℝ) - A.card) ≤
      (bdry X.ρ A : ℝ))
    (hexp' : ∀ A : Finset V', h * min (A.card : ℝ) ((Fintype.card V' : ℝ) - A.card) ≤
      (bdry X'.ρ A : ℝ))
    (Λ : Link V V') (Λ' : Link V' V)
    (hback : ∀ x, x ∉ Λ.E → Λ.θ x ∉ Λ'.E ∧ Λ'.θ (Λ.θ x) = x)
    (hback' : ∀ y, y ∉ Λ'.E → Λ'.θ y ∉ Λ.E ∧ Λ.θ (Λ'.θ y) = y)
    (c : ι → Equiv.Perm V) (c' : ι → Equiv.Perm V') (L : ℕ)
    (hc : ∀ i x, x ∉ Λ.E → Λ.θ (c i x) = X'.ρ i (Λ.θ x))
    (hc' : ∀ i y, y ∉ Λ'.E → Λ'.θ (c' i y) = X.ρ i (Λ'.θ y))
    (hL : ∀ i (p : Equiv.Perm V),
      (univ.filter fun x ↦ p (c i x) ≠ c i (p x)).card ≤ L * defect X.ρ p)
    (hL' : ∀ i (p : Equiv.Perm V'),
      (univ.filter fun y ↦ p (c' i y) ≠ c' i (p y)).card ≤ L * defect X'.ρ p)
    (T₀ T₀' : ℕ) (hT : 4 * T₀ ≤ X.tol) (hT' : 4 * T₀' ≤ X'.tol)
    (hrep : ∀ p, defect X.ρ p ≤ X.tol →
      ∃ q, defect X.ρ q ≤ T₀ ∧ 5 * pdist p q ≤ Fintype.card V)
    (hrep' : ∀ p, defect X'.ρ p ≤ X'.tol →
      ∃ q, defect X'.ρ q ≤ T₀' ∧ 5 * pdist p q ≤ Fintype.card V')
    (hd : 2 * (Fintype.card ι * (Λ'.E.card + 4 * Λ.E.card + 2 * (L * T₀))) ≤ X'.tol)
    (hd' : 2 * (Fintype.card ι * (Λ.E.card + 4 * Λ'.E.card + 2 * (L * T₀'))) ≤ X.tol)
    (hgap : 5 * (X.tol : ℝ) < 4 * h * Fintype.card V)
    (hgap' : 5 * (X'.tol : ℝ) < 4 * h * Fintype.card V')
    (ha : 5 * (h * (3 * (Λ.E.card : ℝ) + 3 * Λ'.E.card) + X.tol) ≤ h * Fintype.card V')
    (hb : 5 * (h * (3 * (Λ.E.card : ℝ) + 3 * Λ'.E.card) + X'.tol) ≤ h * Fintype.card V) :
    ∃ ψ : X.H ≃* X'.H,
      ∀ (m : Equiv.Perm V) (m' : Equiv.Perm V') (_ : defect X.ρ m ≤ T₀)
        (hm : defect X.ρ m ≤ X.tol) (hm' : defect X'.ρ m' ≤ X'.tol),
        (∀ x, x ∉ Λ.E → Λ.θ (m x) = m' (Λ.θ x)) →
          ψ (X.cls m hm) = X'.cls m' hm' := by
  obtain ⟨f1, f2, f3, f4, f5⟩ := link_half X X' hh hexp hexp' Λ Λ' hback c L hc hL T₀ T₀'
    hT hT' hd hgap hgap' ha hb
  obtain ⟨g1, g2, -, g4, -⟩ := link_half X' X hh hexp' hexp Λ' Λ hback' c' L hc' hL' T₀' T₀
    hT' hT hd' hgap' hgap (by linarith) (by linarith)
  obtain ⟨ψ, hψ⟩ := TransportData.exists_iso (X := X) (X' := X')
    { tr := Λ.tr
      tr' := Λ'.tr
      T₀ := T₀
      T₀' := T₀'
      hT := by omega
      hT' := by omega
      rep := hrep
      rep' := hrep'
      tr_defect := f1
      tr'_defect := g1
      tr_close := f2
      tr_mul := fun p q _ _ ↦ f3 p q
      round := f4
      round' := g4 }
  refine ⟨ψ, ?_⟩
  intro m m' hm0 hm hm' hint
  exact hψ m hm0 m' hm' (f5 m m' hint)

end HNS
