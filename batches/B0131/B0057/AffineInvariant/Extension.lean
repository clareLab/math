module

public import B0057.AffineInvariant.Basic

@[expose] public section

namespace B0057

open Finset Statements
open scoped BigOperators

section Signs

variable {A : Type*} [AddCommGroup A]

theorem sum_powerset_ite_subset {ι : Type*} [DecidableEq ι] (I J : Finset ι) (b : A) :
    ∑ L ∈ J.powerset, ((-1 : ℤ) ^ (J.card - L.card)) • (if I ⊆ L then b else 0) =
      if I = J then b else 0 := by
  by_cases hIJ : I = J
  · subst hIJ
    rw [sum_eq_single I]
    · simp
    · intro L hL hne
      have hLs := mem_powerset.1 hL
      have : ¬ I ⊆ L := fun h => hne (Subset.antisymm hLs h)
      simp [this]
    · intro h
      exact absurd (mem_powerset_self I) h
  · simp only [hIJ, ↓reduceIte]
    by_cases hsub : I ⊆ J
    · obtain ⟨i, hiJ, hiI⟩ : ∃ i ∈ J, i ∉ I :=
        Finset.not_subset.1 fun h => hIJ (Subset.antisymm hsub h)
      refine sum_powerset_sign_smul_eq_zero hiJ _ fun L _ => ?_
      simp only [subset_insert_iff_of_notMem hiI]
    · refine sum_eq_zero fun L hL => ?_
      have : ¬ I ⊆ L := fun h => hsub (h.trans (mem_powerset.1 hL))
      simp [this]

end Signs

theorem sum_single_one_apply {R : Type*} [Semiring R] {s : ℕ} (S : Finset (Fin s)) (j : Fin s) :
    (∑ i ∈ S, Pi.single i (1 : R) : Fin s → R) j = if j ∈ S then 1 else 0 := by
  rw [Finset.sum_apply]
  simp only [Pi.single_apply]
  rw [sum_ite_eq]

def HasLeftInverse {q r n : ℕ} (y : Fin r → Fin n → ZMod q) : Prop :=
  ∃ L : (Fin n → ZMod q) →ₗ[ZMod q] (Fin r → ZMod q), ∀ i, L (y i) = Pi.single i 1

namespace AffineInvariantFamily

variable {q : ℕ} {E : Type} [AddCommGroup E] (R : AffineInvariantFamily q E)

def unitCube {s : ℕ} (S : Finset (Fin s)) : Fin (s + 1) → ZMod q :=
  Fin.cons 1 fun i => if i ∈ S then 1 else 0

theorem combination_unitCube {n s : ℕ} (c : Fin (s + 1) → Fin n → ZMod q) (S : Finset (Fin s)) :
    combination c (unitCube S) = c 0 + ∑ i ∈ S, c i.succ := by
  rw [combination_apply, Fin.sum_univ_succ]
  simp only [unitCube, Fin.cons_zero, Fin.cons_succ, one_smul, ite_smul, zero_smul]
  rw [← sum_filter]
  simp

def filtration (M : ℕ) (j : ℕ) : AddSubgroup (R.derivSubgroup M 1) :=
  (R.derivSubgroup M j).addSubgroupOf (R.derivSubgroup M 1)

theorem filtration_antitone (M : ℕ) : Antitone (R.filtration M) := fun _ _ h _ hx =>
  AddSubgroup.mem_addSubgroupOf.2
    (R.derivSubgroup_antitone M h (AddSubgroup.mem_addSubgroupOf.1 hx))

theorem filtration_one (M : ℕ) : R.filtration M 1 = ⊤ :=
  AddSubgroup.addSubgroupOf_self _

theorem mobiusCoefficient_mem_one {M n s : ℕ} (h : Fin M → Fin n → ZMod q)
    (c : Fin (s + 1) → Fin n → ZMod q) {V : (Fin n → ZMod q) → E} (hV : V ∈ R.carrier n)
    (I : Finset (Fin s)) : mobiusCoefficient h c V I ∈ R.derivSubgroup M 1 :=
  R.derivSubgroup_antitone M (le_max_right _ _) (R.mobiusCoefficient_mem h c hV I)

theorem mobiusCoefficient_mem_card {M n s : ℕ} (h : Fin M → Fin n → ZMod q)
    (c : Fin (s + 1) → Fin n → ZMod q) {V : (Fin n → ZMod q) → E} (hV : V ∈ R.carrier n)
    (I : Finset (Fin s)) : mobiusCoefficient h c V I ∈ R.derivSubgroup M I.card :=
  R.derivSubgroup_antitone M (le_max_left _ _) (R.mobiusCoefficient_mem h c hV I)

def mobiusHom {M n s : ℕ} (h : Fin M → Fin n → ZMod q) (c : Fin (s + 1) → Fin n → ZMod q) :
    R.carrier n →+ CubeParameter (R.filtration M) s where
  toFun V I := ⟨⟨mobiusCoefficient h c V I, R.mobiusCoefficient_mem_one h c V.2 I⟩,
    AddSubgroup.mem_addSubgroupOf.2 (R.mobiusCoefficient_mem_card h c V.2 I)⟩
  map_zero' := by
    funext I
    apply Subtype.ext
    apply Subtype.ext
    funext t
    simp [mobiusCoefficient, mixedDiff]
  map_add' V V' := by
    funext I
    apply Subtype.ext
    apply Subtype.ext
    exact mobiusCoefficient_add h c (V : (Fin n → ZMod q) → E) V' I

def restrictionHom {M n : ℕ} (h : Fin M → Fin n → ZMod q) : R.carrier n →+ R.carrier M where
  toFun V := ⟨restriction h V 0, R.restriction_zero_mem h V.2⟩
  map_zero' := rfl
  map_add' _ _ := rfl

def cubeMap {M n s : ℕ} (h : Fin M → Fin n → ZMod q) (c c' : Fin (s + 1) → Fin n → ZMod q) :
    R.carrier n →+ R.carrier M × CubeParameter (R.filtration M) s ×
      CubeParameter (R.filtration M) s :=
  (R.restrictionHom h).prod ((R.mobiusHom h c).prod (R.mobiusHom h c'))

theorem mobiusCoefficient_apply {M n s : ℕ} (h : Fin M → Fin n → ZMod q)
    (c : Fin (s + 1) → Fin n → ZMod q) (V : (Fin n → ZMod q) → E) (I : Finset (Fin s))
    (t : Fin M → ZMod q) : mobiusCoefficient h c V I t = ∑ L ∈ I.powerset,
      ((-1 : ℤ) ^ (I.card - L.card)) • (V (combination c (unitCube L) + combination h t) -
        V (combination h t)) := by
  simp only [mobiusCoefficient, mixedDiff, combination_unitCube]

theorem exists_mem_carrier_of_mem_derivSubgroup {M n s : ℕ}
    (P₀ : (Fin n → ZMod q) →+ (Fin M → ZMod q))
    (P₁ : (Fin n → ZMod q) →+ (Fin (s + 1) → ZMod q)) (I : Finset (Fin s))
    {a : (Fin M → ZMod q) → E} (ha : a ∈ R.derivSubgroup M (max I.card 1)) :
    ∃ V ∈ R.carrier n, ∀ y, (P₁ y = 0 → V y = 0) ∧
      ∀ S, P₁ y = unitCube S → V y = if I ⊆ S then a (P₀ y) else 0 := by
  rcases I.eq_empty_or_nonempty with rfl | hI
  · rw [show max (∅ : Finset (Fin s)).card 1 = 1 by simp] at ha
    obtain ⟨Q, hQ, rfl⟩ := ha
    let P₁' : (Fin n → ZMod q) →+ (Fin 1 → ZMod q) :=
      { toFun := fun y _ => P₁ y 0
        map_zero' := by funext; simp
        map_add' := fun _ _ => by funext; simp }
    refine ⟨fun y => Q (Fin.append (P₀ y) (P₁' y)) - Q (Fin.append (P₀ y) 0),
      AddSubgroup.sub_mem _ ?_ ?_, fun y => ⟨fun hy => ?_, fun S hy => ?_⟩⟩
    · have := R.comp_mem ((injLeft M 1).comp P₀ + (injRight M 1).comp P₁') 0 hQ
      convert this using 2 with y
      simp [fin_append_eq_add]
    · have := R.comp_mem ((injLeft M 1).comp P₀) 0 hQ
      convert this using 2 with y
      simp [fin_append_eq_add]
    · have : P₁' y = 0 := by
        funext
        simp [P₁', hy]
      simp [this]
    · have h1 : P₁' y = 0 + Pi.single 0 1 := by
        funext i
        simp [P₁', hy, unitCube, Subsingleton.elim i 0]
      simp only [empty_subset, ↓reduceIte]
      change _ = unitDerivative Q (P₀ y)
      have h2 : (fun i : Fin 1 => (Pi.single i (1 : ZMod q) : Fin 1 → ZMod q)) =
          fun _ => Pi.single 0 1 := by
        funext i
        rw [Subsingleton.elim i 0]
      rw [unitDerivative, h2, cubeDiff_eq_mixedDiff, mixedDiff_single, h1]
  · have hc : max I.card 1 = I.card :=
      max_eq_left (Nat.one_le_iff_ne_zero.2 (card_ne_zero.2 hI))
    rw [hc] at ha
    obtain ⟨Q, hQ, rfl⟩ := ha
    set ι := I.orderEmbOfFin rfl with hι
    let selection : Finset (Fin s) → (Fin n → ZMod q) →+ (Fin I.card → ZMod q) := fun K =>
      { toFun := fun y l => if ι l ∈ K then P₁ y (ι l).succ else 0
        map_zero' := by funext; simp
        map_add' := fun y y' => by
          funext l
          simp only [map_add, Pi.add_apply]
          split_ifs <;> simp }
    refine ⟨∑ K ∈ I.powerset, ((-1 : ℤ) ^ (I.card - K.card)) •
      (fun y => Q (Fin.append (P₀ y) (selection K y))), AddSubgroup.sum_mem _ fun K _ =>
        AddSubgroup.zsmul_mem _ ?_ _, fun y => ⟨fun hy => ?_, fun S hy => ?_⟩⟩
    · have := R.comp_mem ((injLeft M I.card).comp P₀ + (injRight M I.card).comp (selection K)) 0 hQ
      convert this using 2 with y
      simp [fin_append_eq_add]
    · obtain ⟨i, hi⟩ := hI
      simp only [Finset.sum_apply, Pi.smul_apply]
      refine sum_powerset_sign_smul_eq_zero hi _ fun L _ => ?_
      have h0 : ∀ K, selection K y = 0 := fun K => by
        funext l
        simp [selection, hy]
      rw [h0, h0]
    · simp only [Finset.sum_apply, Pi.smul_apply]
      have hselection : ∀ K l, selection K y l = if ι l ∈ K ∧ ι l ∈ S then 1 else 0 := by
        intro K l
        simp only [selection, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hy, unitCube, Fin.cons_succ]
        split_ifs <;> simp_all
      by_cases hIS : I ⊆ S
      · simp only [hIS, ↓reduceIte]
        change _ = unitDerivative Q (P₀ y)
        rw [unitDerivative, cubeDiff]
        symm
        refine sum_nbij' (fun T => T.map ι.toEmbedding) (fun K => univ.filter fun l => ι l ∈ K)
          ?_ ?_ ?_ ?_ ?_
        · intro T _
          rw [mem_powerset]
          intro x hx
          obtain ⟨l, -, rfl⟩ := mem_map.1 hx
          exact orderEmbOfFin_mem I rfl l
        · intro K _
          exact mem_univ _
        · intro T _
          ext l
          simp
        · intro K hK
          rw [mem_powerset] at hK
          ext x
          simp only [mem_map, mem_filter, mem_univ, true_and, RelEmbedding.coe_toEmbedding]
          constructor
          · rintro ⟨l, hl, rfl⟩
            exact hl
          · intro hx
            have hxI := hK hx
            have hxr : x ∈ Set.range ι := by
              rw [hι, range_orderEmbOfFin]
              exact mem_coe.2 hxI
            obtain ⟨l, hl⟩ := hxr
            exact ⟨l, by rw [hl]; exact hx, hl⟩
        · intro T _
          rw [card_map]
          have e : (0 + ∑ i ∈ T, Pi.single i (1 : ZMod q)) = selection (T.map ι.toEmbedding) y := by
            funext l
            rw [hselection, zero_add, sum_single_one_apply]
            have hlI : ι l ∈ S := hIS (orderEmbOfFin_mem I rfl l)
            have hm : ι l ∈ T.map ι.toEmbedding ↔ l ∈ T := Finset.mem_map' ι.toEmbedding
            simp only [hlI, and_true, hm]
          rw [e]
      · simp only [hIS, ↓reduceIte]
        obtain ⟨i, hiI, hiS⟩ : ∃ i ∈ I, i ∉ S := Finset.not_subset.1 hIS
        refine sum_powerset_sign_smul_eq_zero hiI _ fun K _ => ?_
        congr 2
        funext l
        rw [hselection, hselection]
        by_cases hl : ι l = i
        · simp [hl, hiS]
        · simp [hl]

theorem combination_append {n a b : ℕ} (y₁ : Fin a → Fin n → ZMod q)
    (y₂ : Fin b → Fin n → ZMod q) (u₁ : Fin a → ZMod q) (u₂ : Fin b → ZMod q) :
    combination (Fin.append y₁ y₂) (Fin.append u₁ u₂) = combination y₁ u₁ + combination y₂ u₂ := by
  simp only [combination_apply, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

theorem apply_combination_of_left_inverse {r n : ℕ} {y : Fin r → Fin n → ZMod q}
    {L : (Fin n → ZMod q) →ₗ[ZMod q] (Fin r → ZMod q)} (hL : ∀ i, L (y i) = Pi.single i 1)
    (w : Fin r → ZMod q) : L (combination y w) = w := by
  rw [combination_apply, map_sum]
  simp only [map_smul, hL]
  funext j
  simp [Finset.sum_apply, Pi.single_apply]

theorem cubeParameter_ext {M s : ℕ} {κ κ' : CubeParameter (R.filtration M) s}
    (h : ∀ I, (((κ I : R.derivSubgroup M 1) : (Fin M → ZMod q) → E)) =
      ((κ' I : R.derivSubgroup M 1) : _)) :
    κ = κ' := by
  funext I
  exact Subtype.ext (Subtype.ext (h I))

theorem cubeMap_surjective {M n s : ℕ} (h : Fin M → Fin n → ZMod q)
    (c c' : Fin (s + 1) → Fin n → ZMod q) (hL : HasLeftInverse (Fin.append h (Fin.append c c'))) :
    Function.Surjective (R.cubeMap h c c') := by
  obtain ⟨L, hL⟩ := hL
  have hLc : ∀ t u u', L (combination h t + (combination c u + combination c' u')) =
      Fin.append t (Fin.append u u') := by
    intro t u u'
    rw [← combination_append, ← combination_append, apply_combination_of_left_inverse hL]
  let P₀ : (Fin n → ZMod q) →+ (Fin M → ZMod q) := (projLeft M _).comp L.toAddMonoidHom
  let P₁ : (Fin n → ZMod q) →+ (Fin (s + 1) → ZMod q) :=
    (projLeft (s + 1) (s + 1)).comp ((projRight M _).comp L.toAddMonoidHom)
  let P₂ : (Fin n → ZMod q) →+ (Fin (s + 1) → ZMod q) :=
    (projRight (s + 1) (s + 1)).comp ((projRight M _).comp L.toAddMonoidHom)
  have hP : ∀ t u u', P₀ (combination h t + (combination c u + combination c' u')) = t ∧
      P₁ (combination h t + (combination c u + combination c' u')) = u ∧
      P₂ (combination h t + (combination c u + combination c' u')) = u' := by
    intro t u u'
    refine ⟨?_, ?_, ?_⟩ <;> funext i
    · show L _ (Fin.castAdd _ i) = t i
      rw [hLc, Fin.append_left]
    · show L _ (Fin.natAdd M (Fin.castAdd (s + 1) i)) = u i
      rw [hLc, Fin.append_right, Fin.append_left]
    · show L _ (Fin.natAdd M (Fin.natAdd (s + 1) i)) = u' i
      rw [hLc, Fin.append_right, Fin.append_right]
  have hbase : ∀ t, P₀ (combination h t) = t ∧ P₁ (combination h t) = 0 ∧
      P₂ (combination h t) = 0 := by
    intro t
    have := hP t 0 0
    simpa only [map_zero, add_zero] using this
  have hcube : ∀ t S, P₀ (combination c (unitCube S) + combination h t) = t ∧
      P₁ (combination c (unitCube S) + combination h t) = unitCube S ∧
      P₂ (combination c (unitCube S) + combination h t) = 0 := by
    intro t S
    have := hP t (unitCube S) 0
    simpa only [map_zero, add_zero, add_comm (combination h t)] using this
  have hcube' : ∀ t S, P₀ (combination c' (unitCube S) + combination h t) = t ∧
      P₁ (combination c' (unitCube S) + combination h t) = 0 ∧
      P₂ (combination c' (unitCube S) + combination h t) = unitCube S := by
    intro t S
    have := hP t 0 (unitCube S)
    simpa only [map_zero, zero_add, add_comm (combination h t)] using this
  have hzero : ∀ (d : Fin (s + 1) → Fin n → ZMod q) (V : (Fin n → ZMod q) → E),
      (∀ t S, V (combination d (unitCube S) + combination h t) = V (combination h t)) →
      ∀ I, mobiusCoefficient h d V I = 0 := by
    intro d V hV I
    funext t
    rw [mobiusCoefficient_apply]
    simp [hV]
  rintro ⟨ρ, κ, κ'⟩
  suffices H : (ρ, κ, κ') ∈ (R.cubeMap h c c').range from H
  have e : ((ρ, κ, κ') : R.carrier M × CubeParameter (R.filtration M) s ×
      CubeParameter (R.filtration M) s) = (ρ, 0, 0) + ((0, κ, 0) + (0, 0, κ')) := by simp
  rw [e]
  have hsingle : ∀ (P : (Fin n → ZMod q) →+ (Fin (s + 1) → ZMod q)),
      (∀ t, P (combination h t) = 0) → ∀ (I : Finset (Fin s)) (a : R.filtration M I.card),
      ∃ V ∈ R.carrier n, (∀ t, V (combination h t) = 0) ∧
        ∀ y, (P y = 0 → V y = 0) ∧ ∀ S, P y = unitCube S →
          V y = if I ⊆ S then ((a : R.derivSubgroup M 1) : (Fin M → ZMod q) → E) (P₀ y)
            else 0 := by
    intro P hPb I a
    have ha : ((a : R.derivSubgroup M 1) : (Fin M → ZMod q) → E) ∈
        R.derivSubgroup M (max I.card 1) := by
      rcases le_total I.card 1 with hI | hI
      · rw [max_eq_right hI]
        exact (a : R.derivSubgroup M 1).2
      · rw [max_eq_left hI]
        exact AddSubgroup.mem_addSubgroupOf.1 a.2
    obtain ⟨V, hV, hVp⟩ := R.exists_mem_carrier_of_mem_derivSubgroup P₀ P I ha
    exact ⟨V, hV, fun t => (hVp _).1 (hPb t), hVp⟩
  have hres : ∀ {V : (Fin n → ZMod q) → E} (hV : V ∈ R.carrier n) (ρ' : R.carrier M),
      (∀ t, V (combination h t) = (ρ' : (Fin M → ZMod q) → E) t) →
      (R.cubeMap h c c' ⟨V, hV⟩).1 = ρ' := by
    intro V hV ρ' hρ'
    apply Subtype.ext
    funext t
    show restriction h V 0 t = _
    rw [restriction, zero_add, hρ']
  have hval : ∀ {V : (Fin n → ZMod q) → E} (I : Finset (Fin s)) (a : R.filtration M I.card)
      (d : Fin (s + 1) → Fin n → ZMod q), (∀ t, V (combination h t) = 0) →
      (∀ t S, V (combination d (unitCube S) + combination h t) =
        if I ⊆ S then ((a : R.derivSubgroup M 1) : (Fin M → ZMod q) → E) t else 0) →
      ∀ J t, mobiusCoefficient h d V J t =
        (((Pi.single I a : CubeParameter (R.filtration M) s) J : R.derivSubgroup M 1) :
          (Fin M → ZMod q) → E) t := by
    intro V I a d hV0 hVd J t
    calc mobiusCoefficient h d V J t = ∑ L ∈ J.powerset, ((-1 : ℤ) ^ (J.card - L.card)) •
          (if I ⊆ L then ((a : R.derivSubgroup M 1) : (Fin M → ZMod q) → E) t else 0) := by
          rw [mobiusCoefficient_apply]
          refine sum_congr rfl fun L _ => ?_
          rw [hVd, hV0, sub_zero]
      _ = if I = J then ((a : R.derivSubgroup M 1) : (Fin M → ZMod q) → E) t else 0 :=
          sum_powerset_ite_subset I J _
      _ = _ := by
          by_cases hJ : J = I
          · subst hJ
            simp
          · simp [hJ, Ne.symm hJ]
  refine AddSubgroup.add_mem _ ?_ (AddSubgroup.add_mem _ ?_ ?_)
  · have hV : (fun y => (ρ : (Fin M → ZMod q) → E) (P₀ y)) ∈ R.carrier n := by
      have := R.comp_mem P₀ 0 ρ.2
      simpa using this
    refine ⟨⟨_, hV⟩, Prod.ext (hres hV ρ fun t => by simp only [(hbase t).1])
      (Prod.ext ?_ ?_)⟩
    · refine R.cubeParameter_ext fun I => ?_
      exact hzero c _ (fun t S => by simp only [(hcube t S).1, (hbase t).1]) I
    · refine R.cubeParameter_ext fun I => ?_
      exact hzero c' _ (fun t S => by simp only [(hcube' t S).1, (hbase t).1]) I
  · let ι₁ : CubeParameter (R.filtration M) s →+ R.carrier M × CubeParameter (R.filtration M) s ×
        CubeParameter (R.filtration M) s := (AddMonoidHom.inr _ _).comp (AddMonoidHom.inl _ _)
    have hmem : ∀ κ, κ ∈ (R.cubeMap h c c').range.comap ι₁ := by
      intro κ
      rw [← Finset.univ_sum_single κ]
      refine AddSubgroup.sum_mem _ fun I _ => ?_
      obtain ⟨V, hV, hV0, hVp⟩ := hsingle P₁ (fun t => (hbase t).2.1) I (κ I)
      refine ⟨⟨V, hV⟩, Prod.ext (hres hV 0 fun t => hV0 t) (Prod.ext ?_ ?_)⟩
      · refine R.cubeParameter_ext fun J => ?_
        funext t
        refine hval I (κ I) c hV0 (fun t S => ?_) J t
        rw [(hVp _).2 S (hcube t S).2.1, (hcube t S).1]
      · refine R.cubeParameter_ext fun J => ?_
        exact hzero c' V (fun t S => by rw [(hVp _).1 (hcube' t S).2.1, hV0]) J
    exact hmem κ
  · let ι₂ : CubeParameter (R.filtration M) s →+ R.carrier M × CubeParameter (R.filtration M) s ×
        CubeParameter (R.filtration M) s := (AddMonoidHom.inr _ _).comp (AddMonoidHom.inr _ _)
    have hmem : ∀ κ, κ ∈ (R.cubeMap h c c').range.comap ι₂ := by
      intro κ
      rw [← Finset.univ_sum_single κ]
      refine AddSubgroup.sum_mem _ fun I _ => ?_
      obtain ⟨V, hV, hV0, hVp⟩ := hsingle P₂ (fun t => (hbase t).2.2) I (κ I)
      refine ⟨⟨V, hV⟩, Prod.ext (hres hV 0 fun t => hV0 t) (Prod.ext ?_ ?_)⟩
      · refine R.cubeParameter_ext fun J => ?_
        exact hzero c V (fun t S => by rw [(hVp _).1 (hcube t S).2.2, hV0]) J
      · refine R.cubeParameter_ext fun J => ?_
        funext t
        refine hval I (κ I) c' hV0 (fun t S => ?_) J t
        rw [(hVp _).2 S (hcube' t S).2.2, (hcube' t S).1]
    exact hmem κ'

end AffineInvariantFamily

end B0057
