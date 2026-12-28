module

public import B0175.Entropy.Coinduction
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.Order.Filter.Finite
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Tactic.Group

@[expose] public section

namespace B0175

open Filter

variable {G B : Type*} [Group G] {L N : Subgroup G}

theorem smul_ne_of_not_mem_sup [hN : N.Normal] {g g' : G} (h : g⁻¹ * g' ∉ L ⊔ N)
    (v : G ⧸ N) (l : L) : (l : G) • g⁻¹ • v ≠ g'⁻¹ • v := by
  intro he
  apply h
  have h1 : (g' * l * g⁻¹) • v = v := by
    rw [mul_smul, mul_smul, he, smul_inv_smul]
  have h2 : g' * l * g⁻¹ ∈ N := mem_of_smul_eq_self h1
  have h3 : g⁻¹ * g' * l ∈ N := by
    have h4 := hN.conj_mem _ h2 g⁻¹
    have e : g⁻¹ * (g' * l * g⁻¹) * g⁻¹⁻¹ = g⁻¹ * g' * l := by group
    rwa [e] at h4
  have e : g⁻¹ * g' = (g⁻¹ * g' * l) * (l : G)⁻¹ := by group
  rw [e, sup_comm]
  exact Subgroup.mul_mem_sup h3 (inv_mem l.2)

variable (L)

theorem coset_out_inv_mul_mem (w : G) : ((w : G ⧸ L).out)⁻¹ * w ∈ L :=
  QuotientGroup.eq.mp (QuotientGroup.out_eq' (w : G ⧸ L))

noncomputable def cosetOffset (w : G) : L :=
  ⟨_, coset_out_inv_mul_mem L w⟩

theorem out_mul_cosetOffset (w : G) : (w : G ⧸ L).out * (cosetOffset L w : G) = w := by
  simp [cosetOffset]

theorem cosetOffset_mul (g : G) (l : L) : cosetOffset L (g * l) = cosetOffset L g * l := by
  apply Subtype.ext
  simp only [cosetOffset, Subgroup.coe_mul, QuotientGroup.mk_mul_of_mem g l.2, mul_assoc]

def orbitName (φ : G ⧸ N → B) (u : G ⧸ N) : L → B :=
  fun l => φ ((l : G)⁻¹ • u)

def cosetPatterns (W : Finset G) (S : Set (L → B)) : Set (W → B) :=
  {π | ∃ n : G ⧸ L → L → B, (∀ c, n c ∈ S) ∧
    ∀ w : W, π w = n ((w : G) : G ⧸ L) (cosetOffset L w)}

variable {L}

theorem image_coinduced_eq_cosetPatterns (W : Finset G) {S : Set (L → B)}
    (hS : ∀ l₀ : L, ∀ y ∈ S, (fun l => y (l₀ * l)) ∈ S) :
    (fun x : G → B => fun w : W => x w) '' coinduced L S = cosetPatterns L W S := by
  ext π
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨fun c l => x (c.out * l), fun c => hx c.out, fun w => ?_⟩
    show x w = x ((((w : G) : G ⧸ L).out) * (cosetOffset L w : G))
    rw [out_mul_cosetOffset]
  · rintro ⟨n, hn, hπ⟩
    refine ⟨fun g => n (g : G ⧸ L) (cosetOffset L g), fun g => ?_, funext fun w => (hπ w).symm⟩
    have e : (fun l : L => n ((g * l : G) : G ⧸ L) (cosetOffset L (g * l))) =
        fun l => n (g : G ⧸ L) (cosetOffset L g * l) := by
      funext l
      rw [QuotientGroup.mk_mul_of_mem g l.2, cosetOffset_mul]
    show (fun l : L => n ((g * l : G) : G ⧸ L) (cosetOffset L (g * l))) ∈ S
    rw [e]
    exact hS _ _ (hn _)

theorem cosetPatterns_subset (W : Finset G) {S T : Set (L → B)} (F : Finset L)
    (hF : ∀ w : W, cosetOffset L w ∈ F)
    (h : (fun y : L → B => fun f : F => y f) '' S ⊆ (fun y : L → B => fun f : F => y f) '' T) :
    cosetPatterns L W S ⊆ cosetPatterns L W T := by
  rintro π ⟨n, hn, hπ⟩
  have hc : ∀ c, ∃ t ∈ T, (fun f : F => t f) = fun f : F => n c f := fun c =>
    h ⟨n c, hn c, rfl⟩
  choose t ht htn using hc
  refine ⟨t, ht, fun w => ?_⟩
  rw [hπ w]
  exact (congr_fun (htn _) ⟨cosetOffset L w, hF w⟩).symm

theorem cosetPatterns_eq (W : Finset G) {S T : Set (L → B)} (F : Finset L)
    (hF : ∀ w : W, cosetOffset L w ∈ F)
    (h : (fun y : L → B => fun f : F => y f) '' S = (fun y : L → B => fun f : F => y f) '' T) :
    cosetPatterns L W S = cosetPatterns L W T :=
  (cosetPatterns_subset W F hF h.le).antisymm (cosetPatterns_subset W F hF h.ge)

theorem orbitName_eq_equiv [N.Normal] {Y : Set (L → B)}
    (hY : ∀ l₀ : L, ∀ y ∈ Y, (fun l => y (l₀ * l)) ∈ Y)
    (φ : exactMicrostates N (coinduced L Y)) (u : G ⧸ N) :
    orbitName L φ.1 u = fun l =>
      (exactMicrostatesCoinducedEquiv hY φ (Quotient.mk _ u)).1 (orbitElement (L := L) u * l) := by
  funext l
  show φ.1 ((l : G)⁻¹ • u) = φ.1 (((orbitElement (L := L) u * l : L) : G)⁻¹ •
    (Quotient.mk (MulAction.orbitRel L (G ⧸ N)) u).out)
  rw [← orbitElement_smul (L := L) u, Subgroup.coe_mul, mul_inv_rev, mul_smul, inv_smul_smul]

variable [AddCommGroup B] (C : AddSubgroup (L → B))

theorem orbitName_mem {φ : G ⧸ N → B} (hφ : φ ∈ exactMicrostates N (coinduced L (C : Set _)))
    (u : G ⧸ N) : orbitName L φ u ∈ C :=
  (mem_exactMicrostates_coinduced_iff L N _ φ).mp hφ u

theorem exists_orbitName_eq [hN : N.Normal]
    (hCinv : ∀ l₀ : L, ∀ y ∈ C, (fun l => y (l₀ * l)) ∈ C)
    (hCper : ∀ y ∈ C, ∀ m : L, (m : G) ∈ N → ∀ l, y (m * l) = y l)
    {I : Type*} (u : I → G ⧸ N) (hu : ∀ i i' (l : L), (l : G) • u i = u i' → i = i')
    (n : I → L → B) (hn : ∀ i, n i ∈ C) :
    ∃ φ ∈ exactMicrostates N (coinduced L (C : Set (L → B))), ∀ i, orbitName L φ (u i) = n i := by
  classical
  have hY : ∀ l₀ : L, ∀ y ∈ (C : Set (L → B)), (fun l => y (l₀ * l)) ∈ (C : Set (L → B)) :=
    fun l₀ y hy => hCinv l₀ y hy
  have hshift : ∀ (y : L → B) (e : L), y ∈ C →
      (fun l => y (e⁻¹ * l)) ∈ periodicPoints L N (C : Set (L → B)) := by
    intro y e hy
    refine ⟨hCinv _ _ hy, fun m hm l => ?_⟩
    have hm' : ((e⁻¹ * m * e : L) : G) ∈ N := by
      have := hN.conj_mem _ hm (e⁻¹ : L)
      simpa [mul_assoc] using this
    have h := hCper y hy (e⁻¹ * m * e) hm' (e⁻¹ * l)
    have e1 : e⁻¹ * m * e * (e⁻¹ * l) = e⁻¹ * (m * l) := by group
    rwa [e1] at h
  let f : MulAction.orbitRel.Quotient L (G ⧸ N) → periodicPoints L N (C : Set (L → B)) :=
    fun O => if h : ∃ i, Quotient.mk _ (u i) = O then
      ⟨fun l => n h.choose ((orbitElement (L := L) (u h.choose))⁻¹ * l),
        hshift _ _ (hn h.choose)⟩
      else ⟨0, C.zero_mem, fun _ _ _ => rfl⟩
  refine ⟨((exactMicrostatesCoinducedEquiv hY).symm f).1,
    ((exactMicrostatesCoinducedEquiv hY).symm f).2, fun i => ?_⟩
  rw [orbitName_eq_equiv hY ((exactMicrostatesCoinducedEquiv hY).symm f) (u i),
    Equiv.apply_symm_apply]
  have hx : ∃ i', Quotient.mk (MulAction.orbitRel L (G ⧸ N)) (u i') =
      Quotient.mk (MulAction.orbitRel L (G ⧸ N)) (u i) := ⟨i, rfl⟩
  have hch : hx.choose = i := by
    obtain ⟨l, hl⟩ := MulAction.orbitRel_apply.mp (Quotient.exact hx.choose_spec)
    exact (hu i _ l hl).symm
  funext l
  simp only [f, dite_eq_left hx]
  rw [hch, ← mul_assoc, inv_mul_cancel, one_mul]

variable {C}

theorem image_namePatterns_eq [N.Normal]
    (hCinv : ∀ l₀ : L, ∀ y ∈ C, (fun l => y (l₀ * l)) ∈ C)
    (hCper : ∀ y ∈ C, ∀ m : L, (m : G) ∈ N → ∀ l, y (m * l) = y l)
    (W : Finset G) {J : Type*} (v : J → G ⧸ N)
    (hsep : ∀ (j j' : J) (w w' : W) (l : L),
      (l : G) • (((w : G) : G ⧸ L).out⁻¹ • v j) = ((w' : G) : G ⧸ L).out⁻¹ • v j' →
        j = j' ∧ ((w : G) : G ⧸ L) = ((w' : G) : G ⧸ L)) :
    (fun φ : G ⧸ N → B => fun p : J × W => φ ((p.2 : G)⁻¹ • v p.1)) ''
        exactMicrostates N (coinduced L (C : Set (L → B))) =
      {π | ∀ j, (fun w : W => π (j, w)) ∈ cosetPatterns L W (C : Set (L → B))} := by
  have hpat : ∀ (φ : G ⧸ N → B) (j : J) (w : W), φ ((w : G)⁻¹ • v j) =
      orbitName L φ (((w : G) : G ⧸ L).out⁻¹ • v j) (cosetOffset L w) := by
    intro φ j w
    conv_lhs => rw [← out_mul_cosetOffset L (w : G)]
    simp only [orbitName, mul_inv_rev, mul_smul]
  ext π
  constructor
  · rintro ⟨φ, hφ, rfl⟩ j
    exact ⟨fun c => orbitName L φ (c.out⁻¹ • v j), fun c => orbitName_mem C hφ _,
      fun w => hpat φ j w⟩
  · intro hπ
    choose n hn hnπ using hπ
    have hu : ∀ (i i' : {p : J × (G ⧸ L) // ∃ w : W, ((w : G) : G ⧸ L) = p.2}) (l : L),
        (l : G) • ((i.1.2.out)⁻¹ • v i.1.1) = (i'.1.2.out)⁻¹ • v i'.1.1 → i = i' := by
      rintro ⟨⟨j, c⟩, w, hw⟩ ⟨⟨j', c'⟩, w', hw'⟩ l hl
      dsimp only at hw hw' hl
      subst hw hw'
      obtain ⟨rfl, hc⟩ := hsep j j' w w' l hl
      exact Subtype.ext (Prod.ext rfl hc)
    obtain ⟨φ, hφ, hφn⟩ := exists_orbitName_eq C hCinv hCper
      (fun p : {p : J × (G ⧸ L) // ∃ w : W, ((w : G) : G ⧸ L) = p.2} => (p.1.2.out)⁻¹ • v p.1.1)
      hu (fun p => n p.1.1 p.1.2) fun p => hn _ _
    refine ⟨φ, hφ, funext fun p => ?_⟩
    show φ ((p.2 : G)⁻¹ • v p.1) = π p
    rw [hpat φ p.1 p.2, hφn ⟨(p.1, ((p.2 : G) : G ⧸ L)), p.2, rfl⟩]
    exact (hnπ p.1 p.2).symm

theorem card_orbit_eq_index [N.Normal] (u : G ⧸ N) :
    Nat.card (MulAction.orbit L u) = (N.subgroupOf L).index := by
  rw [← stabilizer_eq_subgroupOf u, MulAction.index_stabilizer, Nat.card_coe_set_eq]

variable (L N) in
open Classical in
noncomputable def overlapPairs [Fintype (G ⧸ N)] (W : Finset G) :
    Finset ((G ⧸ N) × (G ⧸ N)) :=
  Finset.univ.filter fun p => ∃ w ∈ W, ∃ w' ∈ W, ∃ l : L,
    (l : G) • (((w : G) : G ⧸ L).out⁻¹ • p.1) = ((w' : G) : G ⧸ L).out⁻¹ • p.2

theorem card_overlapPairs_le [N.Normal] [Fintype (G ⧸ N)] (W : Finset G) :
    (overlapPairs L N W).card ≤
      Fintype.card (G ⧸ N) * (W.card * (W.card * (N.subgroupOf L).index)) := by
  classical
  have hsub : overlapPairs L N W ⊆ Finset.univ.biUnion fun v => W.biUnion fun w =>
      W.biUnion fun w' => (MulAction.orbit L (((w : G) : G ⧸ L).out⁻¹ • v)).toFinset.image
        fun u => (v, ((w' : G) : G ⧸ L).out • u) := by
    intro p hp
    simp only [overlapPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    obtain ⟨w, hw, w', hw', l, hl⟩ := hp
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
      Set.mem_toFinset]
    refine ⟨p.1, w, hw, w', hw', (l : G) • (((w : G) : G ⧸ L).out⁻¹ • p.1), ⟨l, rfl⟩, ?_⟩
    rw [hl, smul_inv_smul]
  refine (Finset.card_le_card hsub).trans ?_
  rw [← Finset.card_univ]
  refine Finset.card_biUnion_le_card_mul _ _ _ fun v _ => ?_
  refine Finset.card_biUnion_le_card_mul _ _ _ fun w _ => ?_
  refine Finset.card_biUnion_le_card_mul _ _ _ fun w' _ => ?_
  refine Finset.card_image_le.trans (le_of_eq ?_)
  rw [Set.toFinset_card, ← Nat.card_eq_fintype_card, card_orbit_eq_index]

theorem eventually_not_mem_sup {c : ℕ → Subgroup G}
    (hsep : ∀ g ∉ L, ∀ᶠ j in atTop, g ∉ L ⊔ c j) (t : Finset (G ⧸ L)) :
    ∀ᶠ j in atTop, ∀ a ∈ t, ∀ b ∈ t, a ≠ b → a.out⁻¹ * b.out ∉ L ⊔ c j := by
  rw [eventually_all_finset]
  intro a _
  rw [eventually_all_finset]
  intro b _
  by_cases hab : a = b
  · exact Eventually.of_forall fun _ h => absurd hab h
  · have hn : a.out⁻¹ * b.out ∉ L := fun h => hab (by
      rw [← QuotientGroup.out_eq' a, ← QuotientGroup.out_eq' b]
      exact QuotientGroup.eq.mpr h)
    exact (hsep _ hn).mono fun _ h _ => h

theorem tendsto_card_orbits {c : ℕ → Subgroup G} [∀ j, (c j).Normal] [∀ j, (c j).FiniteIndex]
    [Infinite (G ⧸ L)] (hsep : ∀ g ∉ L, ∀ᶠ j in atTop, g ∉ L ⊔ c j) :
    Tendsto (fun j => Nat.card (MulAction.orbitRel.Quotient L (G ⧸ c j))) atTop atTop := by
  refine tendsto_atTop.mpr fun M => ?_
  obtain ⟨t, -, ht⟩ := (Set.infinite_univ (α := G ⧸ L)).exists_subset_card_eq M
  refine (eventually_not_mem_sup hsep t).mono fun j hj => ?_
  have : Finite (G ⧸ c j) := Subgroup.finite_quotient_of_finiteIndex
  have : Finite (MulAction.orbitRel.Quotient L (G ⧸ c j)) := Quotient.finite _
  let f : t → MulAction.orbitRel.Quotient L (G ⧸ c j) :=
    fun a => Quotient.mk _ (((a : G ⧸ L).out)⁻¹ • (1 : G ⧸ c j))
  have hf : Function.Injective f := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
    by_contra hne
    have hne' : b ≠ a := fun h => hne (Subtype.ext h.symm)
    change Quotient.mk _ _ = Quotient.mk _ _ at hab
    obtain ⟨l, hl⟩ := MulAction.orbitRel_apply.mp (Quotient.exact hab)
    exact smul_ne_of_not_mem_sup (hj b hb a ha hne') _ l hl
  calc M = Nat.card t := by rw [Nat.card_eq_fintype_card, Fintype.card_coe, ht]
    _ ≤ _ := Nat.card_le_card_of_injective f hf

end B0175
