module

public import B0162.Statements.Main
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Max

@[expose] public section

namespace B0162

open Finset

theorem signType_neg_neg (s : SignType) : - -s = s := by
  revert s; decide

theorem signType_neg_eq_zero {s : SignType} : -s = 0 ↔ s = 0 := by
  revert s; decide

theorem signType_ne_neg_self {s : SignType} (h : s ≠ 0) : s ≠ -s := by
  revert s; decide

theorem signType_neg_inj {s r : SignType} : -s = -r ↔ s = r := by
  revert s r; decide

theorem signType_cases (s : SignType) : s = 0 ∨ s = -1 ∨ s = 1 := by
  revert s; decide

variable {n : ℕ}

def negPair (p : Fin n × SignType) : Fin n × SignType := (p.1, -p.2)

@[simp]
theorem negPair_negPair (p : Fin n × SignType) : negPair (negPair p) = p := by
  simp [negPair]

theorem negPair_injective : Function.Injective (negPair (n := n)) := fun p q h => by
  rw [← negPair_negPair p, h, negPair_negPair]

def signedSupport (x : Fin n → SignType) : Finset (Fin n × SignType) :=
  univ.filter fun p => p.2 ≠ 0 ∧ x p.1 = p.2

theorem mem_signedSupport {x : Fin n → SignType} {j : Fin n} {s : SignType} :
    (j, s) ∈ signedSupport x ↔ s ≠ 0 ∧ x j = s := by
  simp [signedSupport]

theorem ne_zero_of_mem_signedSupport {x : Fin n → SignType} {p : Fin n × SignType}
    (h : p ∈ signedSupport x) : p.2 ≠ 0 :=
  (mem_signedSupport.1 h).1

theorem negPair_notMem_signedSupport {x : Fin n → SignType} {p : Fin n × SignType}
    (h : p ∈ signedSupport x) : negPair p ∉ signedSupport x := by
  intro h'
  obtain ⟨h1, h2⟩ := mem_signedSupport.1 h
  obtain ⟨-, h3⟩ := mem_signedSupport.1 h'
  exact signType_ne_neg_self h1 (h2.symm.trans h3)

theorem isOnFace_iff_subset {x y : Fin n → SignType} :
    IsOnFace x y ↔ signedSupport x ⊆ signedSupport y := by
  constructor
  · rintro h ⟨j, s⟩ hp
    rw [mem_signedSupport] at hp ⊢
    exact ⟨hp.1, (h j (by rw [hp.2]; exact hp.1)).trans hp.2⟩
  · intro h j hj
    exact (mem_signedSupport.1 (h (mem_signedSupport.2 ⟨hj, rfl⟩))).2

theorem signedSupport_injective : Function.Injective (signedSupport (n := n)) := by
  intro x y h
  funext j
  by_cases hx : x j = 0
  · by_contra hne
    have hy : y j ≠ 0 := fun hy => hne (hx.trans hy.symm)
    have hm : (j, y j) ∈ signedSupport x := by
      rw [h]
      exact mem_signedSupport.2 ⟨hy, rfl⟩
    exact hne (mem_signedSupport.1 hm).2
  · have hm : (j, x j) ∈ signedSupport y := by
      rw [← h]
      exact mem_signedSupport.2 ⟨hx, rfl⟩
    exact (mem_signedSupport.1 hm).2.symm

@[simp]
theorem signedSupport_zero : signedSupport (0 : Fin n → SignType) = ∅ := by
  ext ⟨j, s⟩
  rw [mem_signedSupport]
  simp only [Pi.zero_apply, notMem_empty, iff_false, not_and]
  intro hs h
  exact hs h.symm

theorem eq_zero_of_signedSupport_eq_empty {x : Fin n → SignType} (h : signedSupport x = ∅) :
    x = 0 :=
  signedSupport_injective (h.trans signedSupport_zero.symm)

theorem signedSupport_neg (x : Fin n → SignType) :
    signedSupport (-x) = (signedSupport x).image negPair := by
  ext ⟨j, s⟩
  rw [mem_image, mem_signedSupport, Pi.neg_apply]
  constructor
  · rintro ⟨hs, h⟩
    refine ⟨(j, -s), mem_signedSupport.2 ⟨fun h0 => hs (signType_neg_eq_zero.1 h0), ?_⟩, ?_⟩
    · rw [← h, signType_neg_neg]
    · simp [negPair]
  · rintro ⟨⟨i, r⟩, hr, he⟩
    obtain ⟨hr0, hr1⟩ := mem_signedSupport.1 hr
    simp only [negPair, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨fun h0 => hr0 (signType_neg_eq_zero.1 h0), by rw [hr1]⟩

theorem neg_eq_zero_iff_eq_zero {x : Fin n → SignType} : -x = 0 ↔ x = 0 := by
  constructor
  · intro h
    funext j
    exact signType_neg_eq_zero.1 (congrFun h j)
  · rintro rfl
    funext j
    exact signType_neg_eq_zero.2 rfl

theorem neg_neg_signVector (x : Fin n → SignType) : - -x = x := by
  funext j
  exact signType_neg_neg (x j)

theorem neg_injective_signVector : Function.Injective fun x : Fin n → SignType => -x :=
  fun x y h => by
    have h' : -x = -y := h
    rw [← neg_neg_signVector x, h', neg_neg_signVector]

def ofSignedSet (T : Finset (Fin n × SignType)) : Fin n → SignType :=
  fun j => if (j, 1) ∈ T then 1 else if (j, -1) ∈ T then -1 else 0

theorem ofSignedSet_eq_iff {T : Finset (Fin n × SignType)} (hneg : ∀ p ∈ T, negPair p ∉ T)
    {j : Fin n} {s : SignType} (hs : s ≠ 0) : ofSignedSet T j = s ↔ (j, s) ∈ T := by
  have h1 : (1 : SignType) ≠ -1 := by decide
  have h2 : (0 : SignType) ≠ -1 := by decide
  have h3 : (0 : SignType) ≠ 1 := by decide
  have hneg1 : (j, (1 : SignType)) ∈ T → (j, (-1 : SignType)) ∉ T := fun h => hneg _ h
  rcases signType_cases s with rfl | rfl | rfl
  · exact (hs rfl).elim
  · unfold ofSignedSet
    by_cases ha : (j, (1 : SignType)) ∈ T
    · rw [ite_eq_left ha]
      exact ⟨fun h => absurd h h1, fun h => absurd h (hneg1 ha)⟩
    · rw [ite_eq_right ha]
      by_cases hb : (j, (-1 : SignType)) ∈ T
      · rw [ite_eq_left hb]
        exact ⟨fun _ => hb, fun _ => rfl⟩
      · rw [ite_eq_right hb]
        exact ⟨fun h => absurd h h2, fun h => absurd h hb⟩
  · unfold ofSignedSet
    by_cases ha : (j, (1 : SignType)) ∈ T
    · rw [ite_eq_left ha]
      exact ⟨fun _ => ha, fun _ => rfl⟩
    · rw [ite_eq_right ha]
      by_cases hb : (j, (-1 : SignType)) ∈ T
      · rw [ite_eq_left hb]
        exact ⟨fun h => absurd h.symm h1, fun h => absurd h ha⟩
      · rw [ite_eq_right hb]
        exact ⟨fun h => absurd h h3, fun h => absurd h ha⟩

theorem signedSupport_ofSignedSet {T : Finset (Fin n × SignType)} (h0 : ∀ p ∈ T, p.2 ≠ 0)
    (hneg : ∀ p ∈ T, negPair p ∉ T) : signedSupport (ofSignedSet T) = T := by
  ext ⟨j, s⟩
  rw [mem_signedSupport]
  by_cases hs : s = 0
  · subst hs
    exact ⟨fun h => (h.1 rfl).elim, fun h => (h0 _ h rfl).elim⟩
  · rw [ofSignedSet_eq_iff hneg hs]
    exact ⟨fun h => h.2, fun h => ⟨hs, h⟩⟩

theorem signedSupport_ofSignedSet_of_subset {T : Finset (Fin n × SignType)}
    {x : Fin n → SignType} (h : T ⊆ signedSupport x) : signedSupport (ofSignedSet T) = T :=
  signedSupport_ofSignedSet (fun _ hp => ne_zero_of_mem_signedSupport (h hp))
    fun _ hp hq => negPair_notMem_signedSupport (h hp) (h hq)

theorem isOnFace_refl (x : Fin n → SignType) : IsOnFace x x := fun _ _ => rfl

theorem isOnFace_trans {x y z : Fin n → SignType} (h1 : IsOnFace x y) (h2 : IsOnFace y z) :
    IsOnFace x z :=
  isOnFace_iff_subset.2 ((isOnFace_iff_subset.1 h1).trans (isOnFace_iff_subset.1 h2))

theorem isOnFace_neg {x y : Fin n → SignType} (h : IsOnFace x y) : IsOnFace (-x) (-y) := by
  rw [isOnFace_iff_subset, signedSupport_neg, signedSupport_neg]
  exact image_subset_image (isOnFace_iff_subset.1 h)

theorem zero_isOnFace (x : Fin n → SignType) : IsOnFace 0 x := by
  rw [isOnFace_iff_subset, signedSupport_zero]
  exact empty_subset _

theorem card_le_of_isOnFace {x y : Fin n → SignType} (h : IsOnFace x y) :
    (signedSupport x).card ≤ (signedSupport y).card :=
  card_le_card (isOnFace_iff_subset.1 h)

theorem eq_of_isOnFace_of_card_le {x y : Fin n → SignType} (h : IsOnFace x y)
    (hc : (signedSupport y).card ≤ (signedSupport x).card) : x = y :=
  signedSupport_injective (eq_of_subset_of_card_le (isOnFace_iff_subset.1 h) hc)

theorem eq_zero_of_isOnFace_neg {x : Fin n → SignType} (h : IsOnFace x (-x) ∨ IsOnFace (-x) x) :
    x = 0 := by
  funext j
  by_contra hj
  rcases h with h | h
  · have e : -x j = x j := h j hj
    exact signType_ne_neg_self hj e.symm
  · have hj' : (-x) j ≠ 0 := fun h0 => hj (signType_neg_eq_zero.1 h0)
    have e : x j = -x j := h j hj'
    exact signType_ne_neg_self hj e

def IsFaceChain (σ : Finset (Fin n → SignType)) : Prop :=
  ∀ x ∈ σ, ∀ y ∈ σ, IsOnFace x y ∨ IsOnFace y x

theorem IsFaceChain.mono {σ τ : Finset (Fin n → SignType)} (h : IsFaceChain τ) (hs : σ ⊆ τ) :
    IsFaceChain σ :=
  fun x hx y hy => h x (hs hx) y (hs hy)

theorem IsFaceChain.insert {σ : Finset (Fin n → SignType)} {z : Fin n → SignType}
    (h : IsFaceChain σ) (hz : ∀ x ∈ σ, IsOnFace x z ∨ IsOnFace z x) :
    IsFaceChain (insert z σ) := by
  intro a ha b hb
  rcases mem_insert.1 ha with ha | ha
  · rcases mem_insert.1 hb with hb | hb
    · rw [ha, hb]
      exact Or.inl (isOnFace_refl _)
    · rw [ha]
      exact (hz b hb).symm
  · rcases mem_insert.1 hb with hb | hb
    · rw [hb]
      exact hz a ha
    · exact h a ha b hb

theorem IsFaceChain.image_neg {σ : Finset (Fin n → SignType)} (h : IsFaceChain σ) :
    IsFaceChain (σ.image fun x => -x) := by
  intro a ha b hb
  obtain ⟨x, hx, rfl⟩ := mem_image.1 ha
  obtain ⟨y, hy, rfl⟩ := mem_image.1 hb
  rcases h x hx y hy with h' | h'
  · exact Or.inl (isOnFace_neg h')
  · exact Or.inr (isOnFace_neg h')

theorem IsFaceChain.eq_of_card_eq {σ : Finset (Fin n → SignType)} (h : IsFaceChain σ)
    {x y : Fin n → SignType} (hx : x ∈ σ) (hy : y ∈ σ)
    (hc : (signedSupport x).card = (signedSupport y).card) : x = y := by
  rcases h x hx y hy with h' | h'
  · exact eq_of_isOnFace_of_card_le h' hc.ge
  · exact (eq_of_isOnFace_of_card_le h' hc.le).symm

theorem IsFaceChain.isOnFace_of_card_le {σ : Finset (Fin n → SignType)} (h : IsFaceChain σ)
    {x y : Fin n → SignType} (hx : x ∈ σ) (hy : y ∈ σ)
    (hc : (signedSupport x).card ≤ (signedSupport y).card) : IsOnFace x y := by
  rcases h x hx y hy with h' | h'
  · exact h'
  · obtain rfl := eq_of_isOnFace_of_card_le h' hc
    exact isOnFace_refl _

theorem IsFaceChain.exists_top {σ : Finset (Fin n → SignType)} (h : IsFaceChain σ)
    (hne : σ.Nonempty) : ∃ y ∈ σ, ∀ x ∈ σ, IsOnFace x y := by
  obtain ⟨y, hy, hmax⟩ := exists_max_image σ (fun x => (signedSupport x).card) hne
  exact ⟨y, hy, fun x hx => h.isOnFace_of_card_le hx hy (hmax x hx)⟩

def chainSupport (σ : Finset (Fin n → SignType)) : Finset (Fin n × SignType) :=
  σ.biUnion signedSupport

theorem chainSupport_eq_of_top {σ : Finset (Fin n → SignType)} {y : Fin n → SignType}
    (hy : y ∈ σ) (htop : ∀ x ∈ σ, IsOnFace x y) : chainSupport σ = signedSupport y :=
  Subset.antisymm (biUnion_subset.2 fun x hx => isOnFace_iff_subset.1 (htop x hx))
    (subset_biUnion_of_mem signedSupport hy)

theorem chainSupport_mono {σ τ : Finset (Fin n → SignType)} (h : σ ⊆ τ) :
    chainSupport σ ⊆ chainSupport τ :=
  biUnion_subset_biUnion_of_subset_left _ h

theorem chainSupport_insert (σ : Finset (Fin n → SignType)) (z : Fin n → SignType) :
    chainSupport (insert z σ) = signedSupport z ∪ chainSupport σ :=
  biUnion_insert

theorem chainSupport_image_neg (σ : Finset (Fin n → SignType)) :
    chainSupport (σ.image fun x => -x) = (chainSupport σ).image negPair := by
  unfold chainSupport
  rw [image_biUnion, biUnion_image]
  exact biUnion_congr rfl fun x _ => signedSupport_neg x

theorem sizes_subset_range {σ : Finset (Fin n → SignType)} {y : Fin n → SignType}
    (htop : ∀ x ∈ σ, IsOnFace x y) :
    σ.image (fun x => (signedSupport x).card) ⊆ range ((signedSupport y).card + 1) := by
  intro i hi
  obtain ⟨x, hx, rfl⟩ := mem_image.1 hi
  exact mem_range.2 (Nat.lt_succ_of_le (card_le_of_isOnFace (htop x hx)))

theorem IsFaceChain.card_sizes {σ : Finset (Fin n → SignType)} (h : IsFaceChain σ) :
    (σ.image fun x => (signedSupport x).card).card = σ.card :=
  card_image_of_injOn fun _ hx _ hy he => h.eq_of_card_eq hx hy he

theorem IsFaceChain.card_le {σ : Finset (Fin n → SignType)} (h : IsFaceChain σ)
    {y : Fin n → SignType} (htop : ∀ x ∈ σ, IsOnFace x y) :
    σ.card ≤ (signedSupport y).card + 1 := by
  have := card_le_card (sizes_subset_range htop)
  rwa [h.card_sizes, card_range] at this

end B0162
