module

public import B0171.Magnus.Submonoid
public import Mathlib.Data.Finsupp.Lex
public import Mathlib.Data.List.Lex
public import Mathlib.Order.Prod.Lex.Basic

@[expose] public section

namespace B0171

open B0096

noncomputable section

local instance (α : Type*) : Zero (List α) :=
  ⟨[]⟩

variable {W : Type*} [LinearOrder W] (Gr : SimpleGraph W)

theorem map_lt_map_of_strictMono {σ : W → W} (hσ : StrictMono σ) {l l' : List W} (h : l < l') :
    l.map σ < l'.map σ := by
  change List.Lex (· < ·) l l' at h
  change List.Lex (· < ·) (l.map σ) (l'.map σ)
  induction h with
  | nil => exact List.Lex.nil
  | rel h => exact List.Lex.rel (hσ h)
  | cons _ ih => exact List.Lex.cons ih

open Classical in
def projectionEntry (m : ProjectionMonoid Gr) (u v : W) : List W :=
  if h : u = v ∨ ¬ Gr.Adj u v then
    if u ∈ (m ⟨(u, v), h⟩).toList ∧ v ∈ (m ⟨(u, v), h⟩).toList then (m ⟨(u, v), h⟩).toList
    else []
  else []

def projectionKey (m : ProjectionMonoid Gr) (q : W ×ₗ W) : List W :=
  projectionEntry Gr m (ofLex q).1 (ofLex q).2

theorem projectionKey_prod (l : List W) {u v : W} (h : u = v ∨ ¬ Gr.Adj u v) :
    projectionKey Gr (l.map (projectionLetter Gr)).prod (toLex (u, v)) =
      if u ∈ l.filter (fun x => u = x ∨ v = x) ∧ v ∈ l.filter (fun x => u = x ∨ v = x) then
        l.filter (fun x => u = x ∨ v = x)
      else [] := by
  change projectionEntry Gr _ u v = _
  unfold projectionEntry
  rw [dite_eq_left h, toList_prod_apply]

theorem filter_pair_eq (l : List W) (u v : W)
    (h : ¬ (u ∈ l.filter (fun x => u = x ∨ v = x) ∧ v ∈ l.filter (fun x => u = x ∨ v = x))) :
    l.filter (fun x => u = x ∨ v = x) =
      l.filter (fun x => u = x ∨ u = x) ++ l.filter (fun x => v = x ∨ v = x) := by
  by_cases hu : u ∈ l
  · have hv : v ∉ l := fun hv => h ⟨List.mem_filter.2 ⟨hu, by simp⟩,
      List.mem_filter.2 ⟨hv, by simp⟩⟩
    have h2 : l.filter (fun x => v = x ∨ v = x) = [] :=
      List.filter_eq_nil_iff.2 fun x hx hvx => hv (by simp at hvx; exact hvx ▸ hx)
    rw [h2, List.append_nil]
    refine List.filter_congr fun x hx => ?_
    have : v ≠ x := fun e => hv (e ▸ hx)
    simp [this]
  · have h2 : l.filter (fun x => u = x ∨ u = x) = [] :=
      List.filter_eq_nil_iff.2 fun x hx hux => hu (by simp at hux; exact hux ▸ hx)
    rw [h2, List.nil_append]
    refine List.filter_congr fun x hx => ?_
    have : u ≠ x := fun e => hu (e ▸ hx)
    simp [this]

theorem projectionKey_prod_diagonal (l : List W) (u : W) :
    projectionKey Gr (l.map (projectionLetter Gr)).prod (toLex (u, u)) =
      l.filter (fun x => u = x ∨ u = x) := by
  rw [projectionKey_prod Gr l (Or.inl rfl)]
  split_ifs with h
  · rfl
  · refine (List.eq_nil_iff_forall_not_mem.2 fun x hx => h ⟨?_, ?_⟩).symm <;>
    · have hx' := List.mem_filter.1 hx
      have : u = x := by simpa using hx'.2
      exact this ▸ hx

theorem eq_of_projectionKey_eq {m m' : ProjectionMonoid Gr} (hm : m ∈ projectionSubmonoid Gr)
    (hm' : m' ∈ projectionSubmonoid Gr) (h : projectionKey Gr m = projectionKey Gr m') :
    m = m' := by
  obtain ⟨l, rfl⟩ := exists_list_of_mem_projectionSubmonoid Gr hm
  obtain ⟨l', rfl⟩ := exists_list_of_mem_projectionSubmonoid Gr hm'
  funext q
  obtain ⟨⟨u, v⟩, hq⟩ := q
  apply FreeMonoid.ext
  rw [toList_prod_apply, toList_prod_apply]
  change l.filter (fun x => u = x ∨ v = x) = l'.filter (fun x => u = x ∨ v = x)
  have hk := congrFun h (toLex (u, v))
  have hku := congrFun h (toLex (u, u))
  have hkv := congrFun h (toLex (v, v))
  rw [projectionKey_prod Gr l hq, projectionKey_prod Gr l' hq] at hk
  rw [projectionKey_prod_diagonal, projectionKey_prod_diagonal] at hku hkv
  split_ifs at hk with h1 h2 h2
  · exact hk
  · exact absurd (hk ▸ h1.1) List.not_mem_nil
  · exact absurd (hk ▸ h2.1) List.not_mem_nil
  · rw [filter_pair_eq l u v h1, filter_pair_eq l' u v h2, hku, hkv]

theorem finite_support_projectionKey {m : ProjectionMonoid Gr} (hm : m ∈ projectionSubmonoid Gr) :
    (Function.support (projectionKey Gr m)).Finite := by
  obtain ⟨l, rfl⟩ := exists_list_of_mem_projectionSubmonoid Gr hm
  refine (((l.toFinset ×ˢ l.toFinset : Finset (W × W)) : Set (W × W)).toFinite.image
    toLex).subset fun q hq => ?_
  refine ⟨ofLex q, ?_, toLex_ofLex q⟩
  have hq' : projectionKey Gr (l.map (projectionLetter Gr)).prod q ≠ [] := hq
  unfold projectionKey projectionEntry at hq'
  split_ifs at hq' with h1 h2
  · rw [toList_prod_apply] at h2
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, List.mem_toFinset]
    exact ⟨(List.mem_filter.1 h2.1).1, (List.mem_filter.1 h2.2).1⟩
  · exact absurd rfl hq'
  · exact absurd rfl hq'

def projectionKeyLex (m : projectionSubmonoid Gr) : Lex ((W ×ₗ W) →₀ List W) :=
  toLex (Finsupp.ofSupportFinite (projectionKey Gr m.1) (finite_support_projectionKey Gr m.2))

theorem projectionKeyLex_injective : Function.Injective (projectionKeyLex Gr) := by
  intro m m' h
  refine Subtype.ext (eq_of_projectionKey_eq Gr m.2 m'.2 ?_)
  have h' : ⇑(ofLex (projectionKeyLex Gr m)) = ⇑(ofLex (projectionKeyLex Gr m')) := by rw [h]
  simpa [projectionKeyLex, Finsupp.ofSupportFinite_coe] using h'

instance : LinearOrder (projectionSubmonoid Gr) :=
  LinearOrder.lift' (projectionKeyLex Gr) (projectionKeyLex_injective Gr)

theorem projectionSubmonoid_lt_iff {m m' : projectionSubmonoid Gr} :
    m < m' ↔ ∃ q, (∀ q' < q, projectionKey Gr m.1 q' = projectionKey Gr m'.1 q') ∧
      projectionKey Gr m.1 q < projectionKey Gr m'.1 q := by
  change projectionKeyLex Gr m < projectionKeyLex Gr m' ↔ _
  rw [Finsupp.Lex.lt_iff]
  simp [projectionKeyLex, Finsupp.ofSupportFinite_coe]

section Automorphism

variable {Gr}

def indexMap (σ : Gr ≃g Gr) (q : ProjectionIndex Gr) : ProjectionIndex Gr :=
  ⟨(σ q.1.1, σ q.1.2), q.2.imp (congrArg σ) fun h h' => h (σ.map_rel_iff.1 h')⟩

def projectionAut (σ : Gr ≃g Gr) : ProjectionMonoid Gr →* ProjectionMonoid Gr where
  toFun m q := FreeMonoid.map σ (m (indexMap σ.symm q))
  map_one' := by
    funext q
    simp
  map_mul' m m' := by
    funext q
    simp

theorem projectionAut_projectionLetter (σ : Gr ≃g Gr) (w : W) :
    projectionAut σ (projectionLetter Gr w) = projectionLetter Gr (σ w) := by
  funext q
  obtain ⟨⟨u, v⟩, hq⟩ := q
  simp only [projectionAut, MonoidHom.coe_mk, OneHom.coe_mk, indexMap, projectionLetter]
  have e1 : σ.symm u = w ↔ u = σ w := RelIso.symm_apply_eq σ
  have e2 : σ.symm v = w ↔ v = σ w := RelIso.symm_apply_eq σ
  by_cases h : u = σ w ∨ v = σ w
  · have h' : σ.symm u = w ∨ σ.symm v = w := by rwa [e1, e2]
    simp only [ite_eq_left h, ite_eq_left h', FreeMonoid.map_of]
  · have h' : ¬ (σ.symm u = w ∨ σ.symm v = w) := by rwa [e1, e2]
    simp only [ite_eq_right h, ite_eq_right h', map_one]

theorem projectionAut_prod (σ : Gr ≃g Gr) (l : List W) :
    projectionAut σ (l.map (projectionLetter Gr)).prod =
      ((l.map σ).map (projectionLetter Gr)).prod := by
  rw [map_list_prod, List.map_map, List.map_map]
  congr 1
  exact List.map_congr_left fun w _ => projectionAut_projectionLetter σ w

theorem projectionAut_mem (σ : Gr ≃g Gr) (m : projectionSubmonoid Gr) :
    projectionAut σ m.1 ∈ projectionSubmonoid Gr := by
  obtain ⟨l, hl⟩ := exists_list_of_mem_projectionSubmonoid Gr m.2
  rw [← hl, projectionAut_prod]
  exact prod_mem_projectionSubmonoid Gr _

def submonoidAut (σ : Gr ≃g Gr) : projectionSubmonoid Gr →* projectionSubmonoid Gr :=
  ((projectionAut σ).comp (projectionSubmonoid Gr).subtype).codRestrict _ (projectionAut_mem σ)

theorem submonoidAut_letterGenerator (σ : Gr ≃g Gr) (w : W) :
    submonoidAut σ (letterGenerator Gr w) = letterGenerator Gr (σ w) :=
  Subtype.ext (projectionAut_projectionLetter σ w)

omit [LinearOrder W] in
theorem projectionAut_symm_projectionAut (σ : Gr ≃g Gr) (m : ProjectionMonoid Gr) :
    projectionAut σ.symm (projectionAut σ m) = m := by
  funext q
  apply FreeMonoid.ext
  simp only [projectionAut, MonoidHom.coe_mk, OneHom.coe_mk, indexMap, FreeMonoid.toList_map,
    List.map_map]
  simp

theorem submonoidAut_injective (σ : Gr ≃g Gr) : Function.Injective (submonoidAut σ) := by
  intro m m' h
  apply Subtype.ext
  have h' := congrArg (fun x : projectionSubmonoid Gr => projectionAut σ.symm x.1) h
  change projectionAut σ.symm (projectionAut σ m.1) =
    projectionAut σ.symm (projectionAut σ m'.1) at h'
  rwa [projectionAut_symm_projectionAut, projectionAut_symm_projectionAut] at h'

theorem letterDegree_submonoidAut (σ : Gr ≃g Gr) (m : projectionSubmonoid Gr) :
    letterDegree Gr (submonoidAut σ m) = letterDegree Gr m := by
  obtain ⟨l, hl⟩ := exists_list_of_mem_projectionSubmonoid Gr m.2
  rw [letterDegree_eq Gr hl, letterDegree_eq Gr (l := l.map σ), List.length_map]
  change _ = projectionAut σ m.1
  rw [← hl, projectionAut_prod]

def lexMap (σ : Gr ≃g Gr) (q : W ×ₗ W) : W ×ₗ W :=
  toLex (σ (ofLex q).1, σ (ofLex q).2)

theorem lexMap_strictMono (σ : Gr ≃g Gr) (hσ : StrictMono σ) : StrictMono (lexMap σ) := by
  intro q q' h
  have h' : toLex (ofLex q) < toLex (ofLex q') := h
  rw [Prod.Lex.toLex_lt_toLex] at h'
  change toLex (σ (ofLex q).1, σ (ofLex q).2) < toLex (σ (ofLex q').1, σ (ofLex q').2)
  rw [Prod.Lex.toLex_lt_toLex]
  rcases h' with h' | ⟨h1, h2⟩
  · exact Or.inl (hσ h')
  · exact Or.inr ⟨congrArg σ h1, hσ h2⟩

omit [LinearOrder W] in
theorem lexMap_symm_lexMap (σ : Gr ≃g Gr) (q : W ×ₗ W) : lexMap σ.symm (lexMap σ q) = q := by
  simp [lexMap]

omit [LinearOrder W] in
theorem lexMap_lexMap_symm (σ : Gr ≃g Gr) (q : W ×ₗ W) : lexMap σ (lexMap σ.symm q) = q := by
  simp [lexMap]

theorem projectionKey_projectionAut (σ : Gr ≃g Gr) (m : ProjectionMonoid Gr) (q : W ×ₗ W) :
    projectionKey Gr (projectionAut σ m) q =
      (projectionKey Gr m (lexMap σ.symm q)).map σ := by
  obtain ⟨⟨u, v⟩, rfl⟩ : ∃ p : W × W, toLex p = q := ⟨ofLex q, toLex_ofLex q⟩
  have hl : lexMap σ.symm (toLex (u, v)) = toLex (σ.symm u, σ.symm v) := rfl
  rw [hl]
  have hiff : (σ.symm u = σ.symm v ∨ ¬ Gr.Adj (σ.symm u) (σ.symm v)) ↔
      (u = v ∨ ¬ Gr.Adj u v) := by
    rw [σ.symm.injective.eq_iff, σ.symm.map_rel_iff]
  by_cases h : u = v ∨ ¬ Gr.Adj u v
  · have h' := hiff.2 h
    change projectionEntry Gr _ u v = (projectionEntry Gr m (σ.symm u) (σ.symm v)).map σ
    unfold projectionEntry
    rw [dite_eq_left h, dite_eq_left h']
    have hK : ((projectionAut σ m) ⟨(u, v), h⟩).toList =
        (m ⟨(σ.symm u, σ.symm v), h'⟩).toList.map σ := rfl
    have hmem : ∀ x, x ∈ (m ⟨(σ.symm u, σ.symm v), h'⟩).toList.map σ ↔
        σ.symm x ∈ (m ⟨(σ.symm u, σ.symm v), h'⟩).toList := fun x => by
      rw [List.mem_map]
      constructor
      · rintro ⟨a, ha, rfl⟩
        simpa using ha
      · intro hx
        exact ⟨σ.symm x, hx, by simp⟩
    simp only [hK, hmem]
    split_ifs <;> rfl
  · have h' : ¬ (σ.symm u = σ.symm v ∨ ¬ Gr.Adj (σ.symm u) (σ.symm v)) :=
      fun h'' => h (hiff.1 h'')
    change projectionEntry Gr _ u v = (projectionEntry Gr m (σ.symm u) (σ.symm v)).map σ
    unfold projectionEntry
    rw [dite_eq_right h, dite_eq_right h', List.map_nil]

theorem strictMono_submonoidAut (σ : Gr ≃g Gr) (hσ : StrictMono σ) :
    StrictMono (submonoidAut σ) := by
  intro m m' h
  rw [projectionSubmonoid_lt_iff] at h ⊢
  obtain ⟨q, hlt, hq⟩ := h
  refine ⟨lexMap σ q, fun q' hq' => ?_, ?_⟩
  · have hq'' : lexMap σ.symm q' < q := by
      rw [← (lexMap_strictMono σ hσ).lt_iff_lt, lexMap_lexMap_symm]
      exact hq'
    change projectionKey Gr (projectionAut σ m.1) q' = projectionKey Gr (projectionAut σ m'.1) q'
    rw [projectionKey_projectionAut, projectionKey_projectionAut, hlt _ hq'']
  · change projectionKey Gr (projectionAut σ m.1) _ < projectionKey Gr (projectionAut σ m'.1) _
    rw [projectionKey_projectionAut, projectionKey_projectionAut, lexMap_symm_lexMap]
    exact map_lt_map_of_strictMono hσ hq

end Automorphism

end

end B0171
