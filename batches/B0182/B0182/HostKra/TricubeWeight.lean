module

public import B0182.HostKra.InnerTricube

@[expose] public section

namespace B0182

attribute [local simp] append_addNat

variable {n : ℕ}

def firstBlock (x : Fin (n + n) → Bool) : Fin n → Bool := fun i => x (Fin.castAdd n i)
def secondBlock (x : Fin (n + n) → Bool) : Fin n → Bool := fun i => x (Fin.natAdd n i)

def IsTricubeVertex (x : Fin (n + n) → Bool) : Prop :=
  ∀ i, firstBlock x i = true → secondBlock x i = false

def tricubeBall (n j : ℕ) : Set (innerIndices n) :=
  {u | IsTricubeVertex u.val ∧ vertexWeight u.val ≤ j}

theorem firstBlock_section (w v : Fin n → Bool) : firstBlock (tricubeSection w v) = v := by
  funext i
  simp [firstBlock, tricubeSection]

theorem secondBlock_section (w v : Fin n → Bool) (i : Fin n) :
    secondBlock (tricubeSection w v) i = (w i && !(v i)) := by
  simp only [secondBlock, tricubeSection, Fin.append_right]

theorem isTricubeVertex_section (w v : Fin n → Bool) : IsTricubeVertex (tricubeSection w v) := by
  intro i hi
  rw [firstBlock_section] at hi
  simp [secondBlock_section, hi]

theorem tricubeSection_blocks {x : Fin (n + n) → Bool} (hx : IsTricubeVertex x) :
    tricubeSection (secondBlock x) (firstBlock x) = x := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · exact congrFun (firstBlock_section _ _) i
  · change secondBlock (tricubeSection _ _) i = secondBlock x i
    rw [secondBlock_section]
    cases h : firstBlock x i
    · simp
    · simp [hx i h]

theorem vertexWeight_eq_weight_sup {x : Fin (n + n) → Bool} (hx : IsTricubeVertex x) :
    vertexWeight x = vertexWeight (firstBlock x ⊔ secondBlock x) := by
  rw [vertexWeight_eq_sum, vertexWeight_eq_sum, Fin.sum_univ_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (if firstBlock x i then 1 else 0) + (if secondBlock x i then 1 else 0) = _
  rw [Pi.sup_apply]
  cases h : firstBlock x i
  · cases h' : secondBlock x i <;> rfl
  · rw [hx i h]
    rfl

theorem vertexWeight_strictMono : StrictMono (vertexWeight (n := n)) := by
  intro a b hab
  rw [vertexWeight, vertexWeight, Fintype.card_subtype, Fintype.card_subtype]
  apply Finset.card_lt_card
  have h : ∀ i, a i = true → b i = true := fun i hi =>
    top_le_iff.1 (show true ≤ b i by rw [← hi]; exact hab.le i)
  refine ⟨fun i hi => Finset.mem_filter.2 ⟨Finset.mem_univ _, h i (Finset.mem_filter.1 hi).2⟩,
    fun he => hab.not_ge ?_⟩
  intro i
  cases hb : b i
  · exact Bool.false_le _
  · have ha := (Finset.mem_filter.1 (he (Finset.mem_filter.2 ⟨Finset.mem_univ i, hb⟩))).2
    exact ha.ge

theorem vertexWeight_pos_of_inner (u : innerIndices n) : 0 < vertexWeight u.val := by
  by_contra! h
  have he := eq_bot_of_vertexWeight_zero _ (Nat.eq_zero_of_le_zero h)
  exact u.property (rightFace_mem_range_iff.2 fun i => by rw [he]; rfl)

theorem secondBlock_ne_top (u : innerIndices n) (hu : IsTricubeVertex u.val) :
    secondBlock u.val ≠ fun _ => true := by
  intro h
  apply u.property
  refine rightFace_mem_range_iff.2 fun i => Bool.eq_false_iff.2 fun hi => ?_
  exact Bool.false_ne_true ((hu i hi).symm.trans (congrFun h i))

theorem tricubeSection_weight_lt (u : innerIndices n) (hu : IsTricubeVertex u.val)
    {r : Fin n → Bool} (hr : r ≤ firstBlock u.val ⊔ secondBlock u.val)
    (hne : r ≠ firstBlock u.val) :
    let v := tricubeSection (secondBlock u.val) r
    vertexWeight v ≤ vertexWeight u.val ∧
      (vertexWeight v < vertexWeight u.val ∨
        vertexWeight (secondBlock v) < vertexWeight (secondBlock u.val)) := by
  intro v
  have hv := isTricubeVertex_section (secondBlock u.val) r
  have h2 : secondBlock v ≤ secondBlock u.val := by
    intro i
    unfold v
    rw [secondBlock_section]
    cases r i <;> simp
  have h1 : firstBlock v ⊔ secondBlock v ≤ firstBlock u.val ⊔ secondBlock u.val :=
    sup_le (by rw [show firstBlock v = r from firstBlock_section _ _]; exact hr)
      (h2.trans le_sup_right)
  rw [vertexWeight_eq_weight_sup hu, vertexWeight_eq_weight_sup hv]
  refine ⟨vertexWeight_mono h1, ?_⟩
  rcases h1.eq_or_lt with he | hlt
  · right
    refine vertexWeight_strictMono (lt_of_le_of_ne h2 ?_)
    intro he'
    apply hne
    rw [he'] at he
    rw [← show firstBlock v = r from firstBlock_section _ _]
    funext i
    have e := congrFun he i
    simp only [Pi.sup_apply] at e
    have h := hv i
    change firstBlock v i = true → secondBlock v i = false at h
    rw [he'] at h
    have h' := hu i
    cases ha : firstBlock v i <;> cases hb : firstBlock u.val i <;>
      cases hc : secondBlock u.val i <;> simp [ha, hb, hc] at e h h' ⊢
  · exact Or.inl (vertexWeight_strictMono hlt)

end B0182
