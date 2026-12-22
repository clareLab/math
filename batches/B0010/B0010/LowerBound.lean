module

public import B0010.SectionFamily
public import B0010.FlowSections
public import B0010.Lift

@[expose] public section

namespace B0010

open B0010.Statements B0010.Flows B0010.Encoding

variable {t N : ℕ}

theorem robust_of_le {G : CycleUnion N} {R R' : ℕ} (hG : Robust G R) (h : R' ≤ R) :
    Robust G R' :=
  fun D hD => hG D (hD.trans h)

theorem not_mem_giantAfter_of_incident {G : CycleUnion N} {E : Finset (Fin (2 * N))} {h : Fin N}
    (hE : incident G h ⊆ E) (hN : 2 ≤ N) : h ∉ giantAfter G E := by
  have hj : ∀ v, Joined G E h v → v = h := by
    intro v hv
    induction hv with
    | refl => rfl
    | tail _ hadj ih =>
      subst ih
      exfalso
      obtain ⟨e, he, hd⟩ := hadj
      apply he
      apply hE
      simp only [incident, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hd with ⟨h1, -⟩ | ⟨-, h2⟩
      · exact Or.inl h1
      · exact Or.inr h2
  simp only [giantAfter, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
  refine le_trans (Nat.mul_le_mul_left 2 (Finset.card_le_one.2 fun x hx y hy => ?_))
    (by omega)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
  rw [hj x hx, hj y hy]

section Lift

variable (G : CycleUnion N) {m : ℕ}

noncomputable def extDep (B : Fin m → Finset (Fin (numVars t G)))
    (y : Fin (numVars t G + m)) : Finset (FlowVar t N) :=
  Fin.addCases (motive := fun _ => Finset (FlowVar t N)) (dep G)
    (fun j => (B j).biUnion (dep G)) y

noncomputable def extLift (f : Fin m → (Fin (numVars t G) → Bool) → Bool)
    (a : FlowAssignment t N) : Fin (numVars t G + m) → Bool :=
  Fin.append (lift G a) fun j => f j (lift G a)

noncomputable def scopeDep (B : Fin m → Finset (Fin (numVars t G)))
    (U : Finset (Fin (numVars t G + m))) : Finset (FlowVar t N) :=
  U.biUnion (extDep G B)

noncomputable def layerFamily (B : Fin m → Finset (Fin (numVars t G)))
    (f : Fin m → (Fin (numVars t G) → Bool) → Bool) (k : ℕ) (i : Fin t) :
    Family (numVars t G + m) :=
  fun U s => U.card ≤ k ∧
    ∃ a, LocallyAdmissible G i (scopeDep G B U) a ∧ s = fun x => extLift G f a x.1

variable {G} {B : Fin m → Finset (Fin (numVars t G))}
  {f : Fin m → (Fin (numVars t G) → Bool) → Bool}

theorem extDep_castAdd (x : Fin (numVars t G)) : extDep G B (Fin.castAdd m x) = dep G x := by
  simp [extDep]

theorem extDep_natAdd (j : Fin m) :
    extDep G B (Fin.natAdd (numVars t G) j) = (B j).biUnion (dep G) := by
  simp [extDep]

theorem extLift_castAdd (a : FlowAssignment t N) (x : Fin (numVars t G)) :
    extLift G f a (Fin.castAdd m x) = lift G a x := by
  simp [extLift]

theorem extLift_natAdd (a : FlowAssignment t N) (j : Fin m) :
    extLift G f a (Fin.natAdd (numVars t G) j) = f j (lift G a) := by
  simp [extLift]

theorem extLift_congr
    (hf : ∀ j (x x' : Fin (numVars t G) → Bool), (∀ i ∈ B j, x i = x' i) → f j x = f j x')
    {a b : FlowAssignment t N} (y : Fin (numVars t G + m))
    (h : ∀ v ∈ extDep G B y, a v = b v) : extLift G f a y = extLift G f b y := by
  revert h
  induction y using Fin.addCases with
  | left x =>
    intro h
    rw [extDep_castAdd] at h
    rw [extLift_castAdd, extLift_castAdd]
    exact lift_congr G a b x h
  | right j =>
    intro h
    rw [extDep_natAdd] at h
    rw [extLift_natAdd, extLift_natAdd]
    refine hf j _ _ fun x hx => lift_congr G a b x fun v hv => h v ?_
    exact Finset.mem_biUnion.2 ⟨x, hx, hv⟩

theorem card_extDep_le {b : ℕ} (hB : ∀ j, (B j).card ≤ b) (hb : 1 ≤ b)
    (y : Fin (numVars t G + m)) : (extDep G B y).card ≤ 6 * b := by
  induction y using Fin.addCases with
  | left x =>
    rw [extDep_castAdd]
    have := card_dep_le G x
    omega
  | right j =>
    rw [extDep_natAdd]
    have h1 : ((B j).biUnion (dep G)).card ≤ (B j).card * 6 :=
      Finset.card_biUnion_le_card_mul _ _ _ fun x _ => card_dep_le G x
    have := hB j
    omega

theorem scopeDep_mono {U W : Finset (Fin (numVars t G + m))} (h : U ⊆ W) :
    scopeDep G B U ⊆ scopeDep G B W :=
  Finset.biUnion_subset_biUnion_of_subset_left _ h

theorem extDep_subset {U : Finset (Fin (numVars t G + m))} {y : Fin (numVars t G + m)}
    (hy : y ∈ U) : extDep G B y ⊆ scopeDep G B U :=
  Finset.subset_biUnion_of_mem _ hy

theorem scopeDep_empty : scopeDep G B (∅ : Finset (Fin (numVars t G + m))) = ∅ :=
  Finset.biUnion_empty

theorem card_scopeDep_le {b k H : ℕ} (hB : ∀ j, (B j).card ≤ b) (hb : 1 ≤ b)
    (hH : k * (6 * b) ≤ H) {U : Finset (Fin (numVars t G + m))} (hU : U.card ≤ k) :
    (scopeDep G B U).card ≤ H :=
  (Finset.card_biUnion_le_card_mul _ _ _ fun y _ => card_extDep_le hB hb y).trans
    ((Nat.mul_le_mul_right _ hU).trans hH)

theorem extLift_eq_on
    (hf : ∀ j (x x' : Fin (numVars t G) → Bool), (∀ i ∈ B j, x i = x' i) → f j x = f j x')
    {a b : FlowAssignment t N} {U : Finset (Fin (numVars t G + m))}
    (h : ∀ v ∈ scopeDep G B U, a v = b v) :
    (fun x : {x // x ∈ U} => extLift G f a x.1) = fun x => extLift G f b x.1 :=
  funext fun x => extLift_congr hf x.1 fun v hv => h v (extDep_subset x.2 hv)

theorem layerFamily_downward (k : ℕ) (i : Fin t) : DownwardClosed (layerFamily G B f k i) := by
  rintro U W h s ⟨hW, a, ha, rfl⟩
  exact ⟨(Finset.card_le_card h).trans hW, a, locallyAdmissible_mono (scopeDep_mono h) ha, rfl⟩

theorem layerFamily_forth
    (hf : ∀ j (x x' : Fin (numVars t G) → Bool), (∀ i ∈ B j, x i = x' i) → f j x = f j x')
    {b k H : ℕ} (hB : ∀ j, (B j).card ≤ b) (hb : 1 ≤ b) (hH : k * (6 * b) ≤ H)
    (hG : Robust G (2 * H)) (i : Fin t) : Forth k (layerFamily G B f k i) := by
  rintro U s ⟨hU, a, ha, rfl⟩ hlt x
  have hsub : U ⊆ insert x U := Finset.subset_insert x U
  have hW : (insert x U).card ≤ k := (Finset.card_insert_le x U).trans (by omega)
  have hD : (scopeDep G B (insert x U)).card ≤ 2 * H := by
    have := card_scopeDep_le hB hb hH hW
    omega
  obtain ⟨c, hc, hca⟩ := locallyAdmissible_extend hG (scopeDep_mono hsub) hD ha
  refine ⟨fun y => extLift G f c y.1, ⟨hW, c, hc, rfl⟩, ?_⟩
  funext y
  exact extLift_congr hf y.1 fun v hv => hca v (extDep_subset y.2 hv)

theorem layerFamily_consistent
    (hf : ∀ j (x x' : Fin (numVars t G) → Bool), (∀ i ∈ B j, x i = x' i) → f j x = f j x')
    {b k H : ℕ} (hB : ∀ j, (B j).card ≤ b) (hb : 1 ≤ b) (hH : k * (6 * b) ≤ H)
    (hG : Robust G (2 * H)) (i : Fin t) : Consistent k (layerFamily G B f k i) :=
  ⟨layerFamily_downward k i, layerFamily_forth hf hB hb hH hG i⟩

theorem layerFamily_nest {b k H : ℕ} (hB : ∀ j, (B j).card ≤ b) (hb : 1 ≤ b)
    (hH : k * (6 * b) ≤ H) (hG : Robust G (2 * H)) (hN : 4 * H ≤ N) {i i' : Fin t}
    (hi : i'.val = i.val + 1) : Subfamily (layerFamily G B f k i') (layerFamily G B f k i) := by
  rintro U s ⟨hU, a, ha, rfl⟩
  have hD := card_scopeDep_le hB hb hH hU
  exact ⟨hU, a, locallyAdmissible_nested hG (by omega) (by omega) hi ha, rfl⟩

theorem layerFamily_nonempty (k : ℕ) {i : Fin t} (hi : i.val + 1 = t) :
    ∃ U s, layerFamily G B f k i U s := by
  obtain ⟨a, ha⟩ := locallyAdmissible_top G hi
  refine ⟨∅, fun x => extLift G f a x.1, by simp, a, ?_, rfl⟩
  rw [scopeDep_empty]
  exact ha

theorem card_union_scopeDep_le {b k H : ℕ} (hB : ∀ j, (B j).card ≤ b) (hb : 1 ≤ b)
    (hH : k * (6 * b) ≤ H) {C U : Finset (Fin (numVars t G + m))} (hC : C.card ≤ k)
    (hU : U.card ≤ k) : (scopeDep G B C ∪ scopeDep G B U).card ≤ 2 * H := by
  have h1 := card_scopeDep_le hB hb hH hC
  have h2 := card_scopeDep_le hB hb hH hU
  have h3 := Finset.card_union_le (scopeDep G B C) (scopeDep G B U)
  omega

noncomputable def liftFlowSections
    (hf : ∀ j (x x' : Fin (numVars t G) → Bool), (∀ i ∈ B j, x i = x' i) → f j x = f j x')
    {b k H : ℕ} (hB : ∀ j, (B j).card ≤ b) (hb : 1 ≤ b) (hH : k * (6 * b) ≤ H) {i : Fin t}
    {C : Finset (Fin (numVars t G + m))} (hC : C.card ≤ k) {a : FlowAssignment t N} {q : ℕ}
    (A : FlowSections (LocallyAdmissible G i) (2 * H) (scopeDep G B C) a q) :
    SectionFamily (layerFamily G B f k i) k C (fun x => extLift G f a x.1) q where
  view U r := fun x => extLift G f (A.view (scopeDep G B U) r) x.1
  supported U hU r :=
    ⟨hU, _, locallyAdmissible_mono Finset.subset_union_right
      (A.supported _ (card_union_scopeDep_le hB hb hH hC hU) r), rfl⟩
  pinned r := extLift_eq_on hf fun v hv => A.pinned _ r v hv
  transport U W h hW := by
    obtain ⟨e, he⟩ := A.transport _ _ (scopeDep_mono h) (card_union_scopeDep_le hB hb hH hC hW)
    exact ⟨e, fun r => extLift_eq_on hf fun v hv => he r v hv⟩

theorem layerFamily_ext
    (hf : ∀ j (x x' : Fin (numVars t G) → Bool), (∀ i ∈ B j, x i = x' i) → f j x = f j x')
    {b k H : ℕ} (hB : ∀ j, (B j).card ≤ b) (hb : 1 ≤ b) (hH : k * (6 * b) ≤ H)
    (hG : Robust G (2 * H)) (hN : 4 * H ≤ N) {i i' : Fin t} (hi : i'.val = i.val + 1)
    (C : Finset (Fin (numVars t G + m))) (s : Partial C) (hs : layerFamily G B f k i' C s) :
    IntegerExtendable k (layerFamily G B f k i) C s := by
  obtain ⟨hC, a, ha, rfl⟩ := hs
  have hP := card_scopeDep_le hB hb hH hC
  obtain ⟨m₁, m₂, ⟨A₁⟩, ⟨A₂⟩⟩ := two_flowSections hG (by omega) hi (by omega) ha
  exact integerExtendable_of_sectionFamilies hC (liftFlowSections hf hB hb hH hC A₁)
    (liftFlowSections hf hB hb hH hC A₂) (modulus_coprime hi m₁ m₂)

theorem layerFamily_start {G' : CNF (numVars t G + m)}
    (hsat : ∀ x : Fin (numVars t G) → Bool, Satisfies (Fin.append x fun j => f j x) G')
    (hf : ∀ j (x x' : Fin (numVars t G) → Bool), (∀ i ∈ B j, x i = x' i) → f j x = f j x')
    (hN : 2 ≤ N) (k : ℕ) (i : Fin t) :
    Subfamily (layerFamily G B f k i) (localHom (extend (formula t G) G') k) := by
  rintro U s ⟨hU, a₀, ⟨a, ha, hagree⟩, rfl⟩
  rw [extLift_eq_on hf fun v hv => (hagree v hv).symm]
  refine ⟨hU, ?_⟩
  intro c hc hcU
  unfold extend at hc
  rcases List.mem_append.1 hc with hc | hc
  · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 hc
    by_contra hv
    have hv' : ¬ ∃ l ∈ c₀, lift G a l.1 = l.2 := by
      rintro ⟨l, hl, hl'⟩
      apply hv
      have hm : (Fin.castAdd m l.1, l.2) ∈ embedClause m c₀ := List.mem_map.2 ⟨l, hl, rfl⟩
      refine ⟨_, hm, ?_⟩
      show extLift G f a (Fin.castAdd m l.1) = l.2
      rw [extLift_castAdd]
      exact hl'
    obtain ⟨j, h, h1, -, -, h4, -, h6, h7⟩ := ha
    rcases lift_sat_local G a c₀ hc₀ hv' with hu | ⟨τ, hτ, l, hl, hdep⟩
    · exact hu ⟨fun v => h1 0 (by simp) v, h7⟩
    · have hτe : τ = (i, j, h) := by
        by_contra hne
        exact hτ (h6 τ hne)
      subst hτe
      have hlU : Fin.castAdd m l.1 ∈ U := hcU _ (List.mem_map.2 ⟨l, hl, rfl⟩)
      have hsc : tableScope G (i, j, h) ⊆ scopeDep G B U := by
        rw [← hdep, ← extDep_castAdd (B := B)]
        exact extDep_subset hlU
      refine not_mem_giantAfter_of_incident ?_ hN h4
      intro e he
      simp only [readEdges, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hsc (Finset.mem_insert_of_mem
        (Finset.mem_union_left _ (Finset.mem_image_of_mem (FlowVar.edge i j) he)))
  · obtain ⟨l, hl, hv⟩ := hsat (lift G a) c hc
    exact ⟨l, hl, hv⟩

end Lift

theorem not_rejectsWithin_extend (G : CycleUnion N) {k b H m : ℕ} (hb : 1 ≤ b)
    (hH : k * (6 * b) ≤ H) (hG : Robust G (2 * H)) (hN : 4 * H ≤ N) (hN2 : 2 ≤ N)
    (ht : 1 ≤ t) (G' : CNF (numVars t G + m))
    (hdef : BoundedDefinitions (numVars t G) m b G') :
    ¬ RejectsWithin (extend (formula t G) G') k (t - 1) := by
  obtain ⟨B, f, hB, hf, hsat⟩ := hdef
  let A : ℕ → Family (numVars t G + m) :=
    fun r U s => ∃ h : r < t, layerFamily G B f k ⟨r, h⟩ U s
  have hA : ∀ r (h : r < t), A r = layerFamily G B f k ⟨r, h⟩ := by
    intro r h
    funext U s
    exact propext ⟨fun ⟨_, hs⟩ => hs, fun hs => ⟨h, hs⟩⟩
  refine not_rejectsWithin_of_chain A ?_ ?_ ?_ ?_ ?_
  · rw [hA 0 (by omega)]
    exact layerFamily_start hsat hf hN2 k _
  · intro r hr
    rw [hA r (by omega)]
    exact layerFamily_consistent hf hB hb hH hG _
  · intro r hr
    rw [hA r (by omega), hA (r + 1) (by omega)]
    exact layerFamily_nest hB hb hH hG hN (i := ⟨r, _⟩) (i' := ⟨r + 1, _⟩) rfl
  · intro r hr U s hs
    rw [hA r (by omega)]
    rw [hA (r + 1) (by omega)] at hs
    exact layerFamily_ext hf hB hb hH hG hN (i := ⟨r, _⟩) (i' := ⟨r + 1, _⟩) rfl U s hs
  · rw [hA (t - 1) (by omega)]
    exact layerFamily_nonempty k (i := ⟨t - 1, _⟩) (show t - 1 + 1 = t by omega)

theorem lowerBound (G : CycleUnion N) {k m : ℕ} (hk : 1 ≤ k) (hN : 1200 * k ≤ N)
    (hG : Robust G (N / 100)) (ht : 1 ≤ t) (G' : CNF (numVars t G + m))
    (hdef : BoundedDefinitions (numVars t G) m (N / (1200 * k)) G') :
    ¬ RejectsWithin (extend (formula t G) G') k (t - 1) := by
  have hb : 1 ≤ N / (1200 * k) := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  have hbN : N / (1200 * k) * (1200 * k) ≤ N := Nat.div_mul_le_self N (1200 * k)
  generalize N / (1200 * k) = b at hb hbN hdef
  have h1 : k * (6 * b) * 200 ≤ N := by
    have e : k * (6 * b) * 200 = b * (1200 * k) := by ring
    omega
  refine not_rejectsWithin_extend G hb le_rfl (robust_of_le hG ?_) (by omega) (by omega) ht G'
    hdef
  exact (Nat.le_div_iff_mul_le (by norm_num)).2 (by omega)

end B0010
