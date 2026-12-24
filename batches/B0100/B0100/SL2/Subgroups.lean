module

public import B0100.SL2.BinaryIcosahedral
public import B0100.Marks
public import Mathlib.GroupTheory.Solvable
public import Mathlib.Data.Nat.Find
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.Positivity
public import Mathlib.GroupTheory.Commutator.Basic

@[expose] public section

namespace B0100

open Matrix

open scoped commutatorElement

local notation "SL₂" => SpecialLinearGroup (Fin 2) (ZMod 29)

def generatorSet (j : ℕ) : Set SL₂ :=
  {g | ∃ t < 2, subgroupGenerator j t < 120 ∧ g = elementOf (subgroupGenerator j t)}

def enumSubgroup (j : ℕ) : Subgroup SL₂ := Subgroup.closure (generatorSet j)

theorem codeIn_generator {j t : ℕ} (ht : t < 2) (hlt : subgroupGenerator j t < 120) :
    CodeIn (enumSubgroup j) (elementCode (subgroupGenerator j t)) := by
  rw [← encode_elementOf hlt, codeIn_encode_iff]
  exact Subgroup.subset_closure ⟨t, ht, hlt, rfl⟩

theorem enumSubgroup_le (j : ℕ) : enumSubgroup j ≤ binaryIcosahedral₁ := by
  rw [enumSubgroup, Subgroup.closure_le]
  rintro _ ⟨t, -, hlt, rfl⟩
  exact elementOf_mem hlt

theorem lt_of_inMask {j i : ℕ} (h : inMask j i = true) : i < 120 := by
  by_contra hi
  push Not at hi
  have hm : subgroupMask j < 2 ^ 120 := Nat.mod_lt _ (by positivity)
  have : subgroupMask j >>> i = 0 := by
    rw [Nat.shiftRight_eq_div_pow]
    apply Nat.div_eq_of_lt
    exact lt_of_lt_of_le hm (Nat.pow_le_pow_right (by norm_num) hi)
  simp [inMask, entry, this] at h

theorem codeIn_of_inMask {j i : ℕ} (hj : j < 76) (h : inMask j i = true) :
    CodeIn (enumSubgroup j) (elementCode i) := by
  have htree := (allBelow_eq_true _ _).mp subgroupTreesCorrect_eq j hj
  suffices ∀ n, ∀ i, depth j i = n → inMask j i = true →
      CodeIn (enumSubgroup j) (elementCode i) from this _ i rfl h
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro i hd hm
  have hi := lt_of_inMask hm
  have := (allBelow_eq_true _ _).mp htree i hi
  simp only [hm, Bool.not_true, Bool.false_or, Bool.or_eq_true, Nat.beq_eq] at this
  rcases this with rfl | hs
  · rw [elementCode_zero]
    exact codeIn_identity
  · simp only [treeStep, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at hs
    obtain ⟨⟨⟨hpm, hpd⟩, hglt⟩, he⟩ := hs
    rw [← he]
    exact (ih _ (by omega) _ rfl hpm).mul
      (codeIn_generator (Nat.mod_lt _ (by norm_num)) hglt)

theorem codeIn_of_memSubgroup {j c : ℕ} (hj : j < 76) (h : memSubgroup j c = true) :
    CodeIn (enumSubgroup j) c := by
  simp only [memSubgroup, memH1, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
  obtain ⟨⟨-, he⟩, hm⟩ := h
  rw [← he]
  exact codeIn_of_inMask hj hm

theorem generatorSet_zero : generatorSet 0 = ∅ := by
  have h := generatorsCorrect_eq
  simp only [generatorsCorrect, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨⟨h0, h1⟩, -⟩, -⟩, -⟩, -⟩ := h
  ext g
  simp only [generatorSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨t, ht, hlt, -⟩
  interval_cases t <;> omega

theorem enumSubgroup_zero : enumSubgroup 0 = ⊥ := by
  rw [enumSubgroup, generatorSet_zero, Subgroup.closure_empty]

theorem enumSubgroup_last : enumSubgroup 75 = binaryIcosahedral₁ := by
  have h := generatorsCorrect_eq
  simp only [generatorsCorrect, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨⟨-, -⟩, hx⟩, hy⟩, hx'⟩, hy'⟩ := h
  have ex : elementOf (subgroupGenerator 75 0) = sl2x := by
    apply encode_injective
    rw [encode_elementOf hx', hx, encode_sl2x]
  have ey : elementOf (subgroupGenerator 75 1) = sl2y := by
    apply encode_injective
    rw [encode_elementOf hy', hy, encode_sl2y]
  rw [enumSubgroup, binaryIcosahedral₁]
  congr 1
  ext g
  simp only [generatorSet, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨t, ht, -, rfl⟩
    interval_cases t
    · exact Or.inl ex
    · exact Or.inr ey
  · rintro (rfl | rfl)
    · exact ⟨0, by norm_num, hx', ex.symm⟩
    · exact ⟨1, by norm_num, hy', ey.symm⟩

theorem beq_false_of_ne {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hb) h

theorem wordProduct_succ (q t h n : ℕ) :
    wordProduct q t h (n + 1) = mulCode (wordProduct q t h n) (letterCode h (wordLetter q t n)) :=
  rfl

theorem codeIn_wordProduct {U : Subgroup SL₂} {j q t h : ℕ} (hj : j < 76)
    (hU : enumSubgroup j ≤ U) (hh : CodeIn U h)
    (hl : ∀ u < 12, letterAllowed j (wordLetter q t u) = true) :
    ∀ n ≤ 12, CodeIn U (wordProduct q t h n) := by
  intro n
  induction n with
  | zero => intro _; exact codeIn_identity
  | succ n ih =>
    intro hn
    rw [wordProduct_succ]
    refine (ih (by omega)).mul ?_
    have := hl n (by omega)
    simp only [letterAllowed, Bool.or_eq_true, Nat.beq_eq] at this
    unfold letterCode
    rcases this with (h1 | h2) | h3
    · simp [h1, hh]
    · simp [h2, codeIn_identity]
    · have hlt := lt_of_inMask h3
      have h126 : wordLetter q t n ≠ 126 := by omega
      have h127 : wordLetter q t n ≠ 127 := by omega
      simp only [beq_false_of_ne h126, beq_false_of_ne h127, Bool.cond_false]
      exact (codeIn_of_inMask hj h3).mono hU

theorem exists_eq_enumSubgroup (U : Subgroup SL₂) (hU : U ≤ binaryIcosahedral₁) :
    ∃ j < 76, U = enumSubgroup j := by
  classical
  let P : ℕ → Prop := fun j => enumSubgroup j ≤ U
  have hP0 : P 0 := by
    show enumSubgroup 0 ≤ U
    rw [enumSubgroup_zero]
    exact bot_le
  have hPj : P (Nat.findGreatest P 75) := Nat.findGreatest_spec (Nat.zero_le _) hP0
  have hj75 : Nat.findGreatest P 75 ≤ 75 := Nat.findGreatest_le 75
  by_cases hj : Nat.findGreatest P 75 = 75
  · refine ⟨75, by norm_num, le_antisymm ?_ ?_⟩
    · rw [enumSubgroup_last]
      exact hU
    · have := hPj
      rw [hj] at this
      exact this
  have hjlt : Nat.findGreatest P 75 < 75 := lt_of_le_of_ne hj75 hj
  refine ⟨Nat.findGreatest P 75, by omega, ?_⟩
  set j := Nat.findGreatest P 75 with hjdef
  have hPj' : enumSubgroup j ≤ U := hPj
  by_contra hne
  obtain ⟨h, hhU, hhj⟩ : ∃ h ∈ U, h ∉ enumSubgroup j := by
    by_contra hcon
    push Not at hcon
    exact hne (le_antisymm hcon hPj')
  obtain ⟨i, hi, rfl⟩ := exists_elementOf (hU hhU)
  have hcov := (allBelow_eq_true _ _).mp ((allBelow_eq_true _ _).mp coverCorrect_eq j hjlt) i hi
  simp only [Bool.or_eq_true] at hcov
  rcases hcov with hm | hc
  · apply hhj
    rw [← codeIn_encode_iff, encode_elementOf hi]
    exact codeIn_of_inMask (by omega) hm
  simp only [coverStep, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at hc
  obtain ⟨⟨⟨hr, hs⟩, hs'⟩, he⟩ := hc
  have hstep := (allBelow_eq_true _ _).mp
    ((allBelow_eq_true _ _).mp representativesCorrect_eq j hjlt) _ hr
  simp only [representativeStep, Bool.and_eq_true, Nat.blt_eq] at hstep
  obtain ⟨⟨⟨⟨hq, hjk⟩, hk⟩, hw0⟩, hw1⟩ := hstep
  obtain ⟨a, ha, hae⟩ := (codeIn_of_inMask (by omega) hs).mono hPj'
  obtain ⟨c, hc, hce⟩ := (codeIn_of_inMask (by omega) hs').mono hPj'
  have hhq : CodeIn U
      (elementCode (representative (representativeOffset j + coverEntry j i % 128))) := by
    refine ⟨a⁻¹ * elementOf i * c⁻¹, U.mul_mem (U.mul_mem (U.inv_mem ha) hhU) (U.inv_mem hc), ?_⟩
    have hrel : elementOf i =
        a * elementOf (representative (representativeOffset j + coverEntry j i % 128)) * c := by
      apply encode_injective
      rw [encode_mul, encode_mul, hae, hce, encode_elementOf hq, encode_elementOf hi, he]
    rw [hrel]
    have hg : a⁻¹ * (a * elementOf (representative (representativeOffset j +
        coverEntry j i % 128)) * c) * c⁻¹ =
        elementOf (representative (representativeOffset j + coverEntry j i % 128)) := by
      group
    rw [hg, encode_elementOf hq]
  have hkU : enumSubgroup (representativeTarget (representativeOffset j +
      coverEntry j i % 128)) ≤ U := by
    rw [enumSubgroup, Subgroup.closure_le]
    rintro _ ⟨t, ht, hlt, rfl⟩
    have hw : wordCorrect j (representativeOffset j + coverEntry j i % 128) t
        (representativeTarget (representativeOffset j + coverEntry j i % 128)) = true := by
      interval_cases t
      · exact hw0
      · exact hw1
    simp only [wordCorrect, Bool.or_eq_true, Nat.ble_eq, Bool.and_eq_true, Nat.beq_eq] at hw
    rcases hw with hge | ⟨hl, hprod⟩
    · omega
    · rw [SetLike.mem_coe, ← codeIn_encode_iff, encode_elementOf hlt, ← hprod]
      exact codeIn_wordProduct (by omega) hPj' hhq
        (fun u hu => (allBelow_eq_true _ _).mp hl u hu) 12 le_rfl
  exact Nat.findGreatest_is_greatest hjk (by omega) hkU

theorem map_diagAut_enumSubgroup {j : ℕ} (hj : j < 75) :
    (enumSubgroup j).map diagAut.toMonoidHom =
      (enumSubgroup j).map (MulAut.conj (ofCode (conjugator j))).toMonoidHom := by
  have hw := (allBelow_eq_true _ _).mp conjugatorsCorrect_eq j hj
  simp only [Bool.and_eq_true] at hw
  obtain ⟨hvalid, hgen⟩ := hw
  have hle : (enumSubgroup j).map (MulAut.conj (ofCode (conjugator j))).toMonoidHom ≤
      (enumSubgroup j).map diagAut.toMonoidHom := by
    rw [enumSubgroup, MonoidHom.map_closure, Subgroup.closure_le]
    rintro _ ⟨γ, ⟨t, ht, hlt, rfl⟩, rfl⟩
    rw [SetLike.mem_coe, Subgroup.mem_map_equiv]
    have := (allBelow_eq_true _ _).mp hgen t ht
    simp only [Bool.or_eq_true, Nat.ble_eq] at this
    rcases this with hge | hm
    · omega
    rw [← codeIn_encode_iff, encode_diagAut_symm]
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, encode_mul, encode_inv,
      encode_elementOf hlt, encode_ofCode hvalid]
    simp only [conjCode] at hm
    exact codeIn_of_memSubgroup (by omega) hm
  refine (Subgroup.eq_of_le_of_card_ge hle ?_).symm
  rw [Subgroup.card_map_of_injective diagAut.injective,
    Subgroup.card_map_of_injective (MulAut.conj _).injective]

theorem commutator_product_mem {u : ℕ} (hu : u + 3 < 8) {g : SL₂}
    (hg : encode g = mulCode (commCode (commutatorFactor u) (commutatorFactor (u + 1)))
      (commCode (commutatorFactor (u + 2)) (commutatorFactor (u + 3)))) :
    g ∈ ⁅binaryIcosahedral₁, binaryIcosahedral₁⁆ := by
  have h := commutatorsCorrect_eq
  simp only [commutatorsCorrect, Bool.and_eq_true] at h
  have hlt' := (allBelow_eq_true _ _).mp h.2
  simp only [Nat.blt_eq] at hlt'
  have hel : ∀ v < 8, encode (elementOf (entry commutatorFactors 7 v)) = commutatorFactor v :=
    fun v hv => encode_elementOf (hlt' v hv)
  have hmem : ∀ v < 8, elementOf (entry commutatorFactors 7 v) ∈ binaryIcosahedral₁ :=
    fun v hv => elementOf_mem (hlt' v hv)
  have hcomm : ∀ a b : SL₂, encode ⁅a, b⁆ = commCode (encode a) (encode b) := by
    intro a b
    rw [commutatorElement_def, mul_assoc (a * b), encode_mul, encode_mul, encode_mul,
      encode_inv, encode_inv, commCode]
  have : g = ⁅elementOf (entry commutatorFactors 7 u),
      elementOf (entry commutatorFactors 7 (u + 1))⁆ *
      ⁅elementOf (entry commutatorFactors 7 (u + 2)),
        elementOf (entry commutatorFactors 7 (u + 3))⁆ := by
    apply encode_injective
    rw [hg, encode_mul, hcomm, hcomm, hel u (by omega), hel (u + 1) (by omega),
      hel (u + 2) (by omega), hel (u + 3) (by omega)]
  rw [this]
  exact Subgroup.mul_mem _
    (Subgroup.commutator_mem_commutator (hmem u (by omega)) (hmem (u + 1) (by omega)))
    (Subgroup.commutator_mem_commutator (hmem (u + 2) (by omega)) (hmem (u + 3) (by omega)))

theorem binaryIcosahedral₁_le_commutator :
    binaryIcosahedral₁ ≤ ⁅binaryIcosahedral₁, binaryIcosahedral₁⁆ := by
  have h := commutatorsCorrect_eq
  simp only [commutatorsCorrect, Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨⟨hx, hy⟩, -⟩ := h
  show Subgroup.closure {sl2x, sl2y} ≤ _
  rw [Subgroup.closure_le]
  rintro g (rfl | rfl)
  · exact commutator_product_mem (u := 0) (by norm_num) (by rw [encode_sl2x, ← hx])
  · exact commutator_product_mem (u := 4) (by norm_num) (by rw [encode_sl2y, ← hy])

theorem not_isSolvable_binaryIcosahedral₁ : ¬Group.IsSolvable binaryIcosahedral₁ := by
  intro hs
  have hnt : Nontrivial binaryIcosahedral₁ := by
    rw [← Finite.one_lt_card_iff_nontrivial, card_binaryIcosahedral₁]
    norm_num
  apply (Group.IsSolvable.commutator_lt_top_of_nontrivial (G := binaryIcosahedral₁)).ne
  rw [eq_top_iff, ← Subgroup.map_le_map_iff_of_injective binaryIcosahedral₁.subtype_injective,
    ← MonoidHom.range_eq_map, Subgroup.range_subtype, commutator_def, Subgroup.map_commutator,
    ← MonoidHom.range_eq_map, Subgroup.range_subtype]
  exact binaryIcosahedral₁_le_commutator

theorem conjugatorCount_map_diagAut {L : Subgroup SL₂} (hL : L ≤ binaryIcosahedral₁)
    (hs : Group.IsSolvable L) (H : Subgroup SL₂) :
    conjugatorCount H (L.map diagAut.toMonoidHom) = conjugatorCount H L := by
  obtain ⟨j, hj, rfl⟩ := exists_eq_enumSubgroup L hL
  have hj75 : j ≠ 75 := by
    rintro rfl
    rw [enumSubgroup_last] at hs
    exact not_isSolvable_binaryIcosahedral₁ hs
  rw [map_diagAut_enumSubgroup (by omega), conjugatorCount_map_conj]

theorem exists_conj_le_of_conjugatorCount {H L : Subgroup SL₂} (h : conjugatorCount H L ≠ 0) :
    ∃ s : SL₂, L.map (MulAut.conj s⁻¹).toMonoidHom ≤ H := by
  rw [conjugatorCount] at h
  obtain ⟨⟨s, hs⟩⟩ := (Nat.card_ne_zero.mp h).1
  refine ⟨s, ?_⟩
  rintro _ ⟨l, hl, rfl⟩
  simpa using hs l hl

theorem conjugatorCount_eq_of_le_one {L : Subgroup SL₂} (hL : L ≤ binaryIcosahedral₁)
    (hs : Group.IsSolvable L) :
    conjugatorCount binaryIcosahedral₁ L = conjugatorCount binaryIcosahedral₂ L := by
  rw [← conjugatorCount_map_diagAut hL hs binaryIcosahedral₂, binaryIcosahedral₂_eq,
    conjugatorCount_map_mulEquiv]

theorem conjugatorCount_eq_of_le_two {L : Subgroup SL₂} (hL : L ≤ binaryIcosahedral₂)
    (hs : Group.IsSolvable L) :
    conjugatorCount binaryIcosahedral₁ L = conjugatorCount binaryIcosahedral₂ L := by
  let L₀ := L.map diagAut.symm.toMonoidHom
  have hL₀ : L₀ ≤ binaryIcosahedral₁ := by
    rintro _ ⟨x, hx, rfl⟩
    have := hL hx
    rw [binaryIcosahedral₂_eq, Subgroup.mem_map_equiv] at this
    exact this
  have hs₀ : Group.IsSolvable L₀ :=
    Group.isSolvable_of_surjective (diagAut.symm.toMonoidHom.subgroupMap_surjective L)
  have hLeq : L = L₀.map diagAut.toMonoidHom := by
    rw [Subgroup.map_map]
    ext x
    simp
  rw [hLeq, conjugatorCount_map_diagAut hL₀ hs₀, binaryIcosahedral₂_eq,
    conjugatorCount_map_mulEquiv]

theorem solvablyEquivalent_binaryIcosahedral :
    SolvablyEquivalent binaryIcosahedral₁ binaryIcosahedral₂ := by
  rw [solvablyEquivalent_iff_conjugatorCount (by
    rw [card_binaryIcosahedral₁, card_binaryIcosahedral₂])]
  intro L hL
  by_cases h1 : conjugatorCount binaryIcosahedral₁ L = 0
  · by_cases h2 : conjugatorCount binaryIcosahedral₂ L = 0
    · rw [h1, h2]
    · obtain ⟨s, hs⟩ := exists_conj_le_of_conjugatorCount h2
      have hs' : Group.IsSolvable (L.map (MulAut.conj s⁻¹).toMonoidHom) :=
        Group.isSolvable_of_surjective ((MulAut.conj s⁻¹).toMonoidHom.subgroupMap_surjective L)
      have := conjugatorCount_eq_of_le_two hs hs'
      rwa [conjugatorCount_map_conj, conjugatorCount_map_conj] at this
  · obtain ⟨s, hs⟩ := exists_conj_le_of_conjugatorCount h1
    have hs' : Group.IsSolvable (L.map (MulAut.conj s⁻¹).toMonoidHom) :=
      Group.isSolvable_of_surjective ((MulAut.conj s⁻¹).toMonoidHom.subgroupMap_surjective L)
    have := conjugatorCount_eq_of_le_one hs hs'
    rwa [conjugatorCount_map_conj, conjugatorCount_map_conj] at this

end B0100
