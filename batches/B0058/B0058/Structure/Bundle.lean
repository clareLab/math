module

public import B0058.Structure.Commutative
public import B0058.Cube.Degree

@[expose] public section

namespace B0058

open Function Finset

namespace Nilspace

variable {X : Type*} {N : Nilspace X} {m : ℕ} {hk : N.IsStep (m + 1)}

namespace StructureGroup

theorem arrow_vadd_mem_fin (τ : N.StructureGroup m hk) :
    ∀ (n : ℕ) {g : (Fin n → Fin 2) → X}, g ∈ N.cubeOn (Fin n) →
      arrow (α := Fin (m + 1)) g (fun y => τ +ᵥ g y) ∈ N.cubeOn (Fin (m + 1) ⊕ Fin n)
  | 0, g, _ => by
    have h : arrow (α := Fin (m + 1)) (fun _ : Fin 0 → Fin 2 => g (fun i => i.elim0))
        (fun _ => τ +ᵥ g (fun i => i.elim0)) ∈ N.cubeOn (Fin (m + 1) ⊕ Fin 0) :=
      arrow_const_mem_iff.2 ((rel_iff_of_card (Fintype.card_fin _)).1 (τ.rel_vadd _))
    have hg : ∀ y : Fin 0 → Fin 2, g y = g (fun i => i.elim0) :=
      fun y => congrArg g (funext fun i => i.elim0)
    convert h using 2
    · funext y
      exact hg y
    · funext y
      rw [hg y]
  | n + 1, g, hg => by
    classical
    have hcorner : N.IsCorner (arrow (α := Fin (m + 1)) g (fun y => τ +ᵥ g y)) := by
      intro i
      rcases i with a | j
      · have h := comp_mem_cubeOn hg
          (IsDiscreteCubeMorphism.reindex (Sum.inr : Fin (n + 1) → Fin (m + 1) ⊕ Fin (n + 1)))
        convert h using 1
        funext v
        have : ¬ ∀ b, Function.update v (Sum.inl a) 0 (Sum.inl b) = 1 := fun h' => by
          simpa using h' a
        rw [arrow_of_not this]
        simp only [Function.comp_apply]
        congr 1
      · have hins : IsDiscreteCubeMorphism (fun w : Fin n → Fin 2 => Fin.insertNth j 0 w) := by
          refine IsDiscreteCubeMorphism.of_forall fun x => ?_
          by_cases hx : x = j
          · subst hx
            exact Or.inl ⟨0, fun w => by simp⟩
          · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hx
            exact Or.inr ⟨l, fun y => y, fun w => by simp⟩
        have ih := arrow_vadd_mem_fin τ n (comp_mem_cubeOn hg hins)
        have hψ : IsDiscreteCubeMorphism (fun v : Fin (m + 1) ⊕ Fin (n + 1) → Fin 2 =>
            Sum.elim (fun a => v (Sum.inl a)) (fun l : Fin n => v (Sum.inr (j.succAbove l)))) :=
          IsDiscreteCubeMorphism.of_forall fun i => by
            rcases i with a | l
            · exact Or.inr ⟨Sum.inl a, fun x => x, fun _ => rfl⟩
            · exact Or.inr ⟨Sum.inr (j.succAbove l), fun x => x, fun _ => rfl⟩
        convert comp_mem_cubeOn ih hψ using 1
        funext v
        have hy : (fun b => Function.update v (Sum.inr j) 0 (Sum.inr b)) =
            Fin.insertNth j 0 (fun l => v (Sum.inr (j.succAbove l))) := by
          funext b
          by_cases hb : b = j
          · subst hb
            simp
          · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hb
            simp
        have hb : ∀ a, Function.update v (Sum.inr j) 0 (Sum.inl a) = v (Sum.inl a) :=
          fun a => Function.update_of_ne (by simp) _ _
        simp only [arrow, Function.comp_apply, hb, hy, Sum.elim_inl, Sum.elim_inr]
        exact ite_eq_ite_of_iff Iff.rfl
    obtain ⟨c, hc, hcl⟩ := exists_completion hcorner
    set e₀ : Fin (n + 1) → Fin 2 := fun b => if b = Fin.last n then 0 else 1 with he₀
    have hφ : IsDiscreteCubeMorphism (fun v : Fin (m + 1) ⊕ Unit → Fin 2 =>
        Sum.elim (fun a => v (Sum.inl a))
          (fun b : Fin (n + 1) => if b = Fin.last n then v (Sum.inr ()) else 1)) :=
      IsDiscreteCubeMorphism.of_forall fun i => by
        rcases i with a | b
        · exact Or.inr ⟨Sum.inl a, fun x => x, fun _ => rfl⟩
        · by_cases hb : b = Fin.last n
          · exact Or.inr ⟨Sum.inr (), fun x => x, fun _ => by simp [hb]⟩
          · exact Or.inl ⟨1, fun _ => by simp [hb]⟩
    have hpar : N.IsParallel (m + 1) (g e₀) (τ +ᵥ g e₀) (g (fun _ => 1)) (c 1) := by
      unfold IsParallel
      convert comp_mem_cubeOn hc hφ using 1
      funext v
      simp only [Function.comp_apply]
      by_cases hv : v = 1
      · have h1 : Sum.elim (fun a => v (Sum.inl a))
            (fun b : Fin (n + 1) => if b = Fin.last n then v (Sum.inr ()) else 1) = 1 := by
          subst hv
          funext i
          rcases i with a | b <;> simp
        rw [h1, hv]
        simp [arrow, pointArrow_unit]
      · have hv' : Sum.elim (fun a => v (Sum.inl a))
            (fun b : Fin (n + 1) => if b = Fin.last n then v (Sum.inr ()) else 1) ≠ 1 := by
          intro h
          apply hv
          funext i
          rcases i with a | u
          · simpa using congrFun h (Sum.inl a)
          · simpa using congrFun h (Sum.inr (Fin.last n))
        rw [hcl _ hv']
        by_cases h1 : ∀ a, v (Sum.inl a) = 1
        · have h2 : v (Sum.inr ()) = 0 := by
            refine (fin_two_cases _).resolve_right fun h2 => hv (funext fun i => ?_)
            rcases i with a | u
            · exact h1 a
            · exact h2
          simp only [arrow, pointArrow_unit, Sum.elim_inl, Sum.elim_inr, h1, h2, implies_true,
            ite_true, he₀]
          simp
        · simp only [arrow, pointArrow_unit, Sum.elim_inl, Sum.elim_inr, h1, ite_false, he₀]
          rcases fin_two_cases (v (Sum.inr ())) with h2 | h2 <;> simp [h2]
    have htop : c 1 = τ +ᵥ g (fun _ => 1) := hpar.unique hk (τ.2 (g e₀) (g (fun _ => 1)))
    convert hc using 1
    funext v
    by_cases hv : v = 1
    · subst hv
      rw [htop]
      simp [arrow]
    · rw [hcl v hv]

theorem arrow_vadd_mem (τ : N.StructureGroup m hk) {β : Type*} [Fintype β] [DecidableEq β]
    {g : (β → Fin 2) → X} (hg : g ∈ N.cubeOn β) :
    arrow (α := Fin (m + 1)) g (fun y => τ +ᵥ g y) ∈ N.cubeOn (Fin (m + 1) ⊕ β) := by
  set e := Fintype.equivFin β
  have hg' := comp_mem_cubeOn hg (IsDiscreteCubeMorphism.reindex e)
  have h := arrow_vadd_mem_fin τ _ hg'
  have hψ : IsDiscreteCubeMorphism (fun v : Fin (m + 1) ⊕ β → Fin 2 =>
      Sum.elim (fun a => v (Sum.inl a)) (fun l => v (Sum.inr (e.symm l)))) :=
    IsDiscreteCubeMorphism.of_forall fun i => by
      rcases i with a | l
      · exact Or.inr ⟨Sum.inl a, fun x => x, fun _ => rfl⟩
      · exact Or.inr ⟨Sum.inr (e.symm l), fun x => x, fun _ => rfl⟩
  convert comp_mem_cubeOn h hψ using 1
  funext v
  simp [arrow, Function.comp_def]

theorem arrow_vadd_mem_of_card_le (τ : N.StructureGroup m hk) {α β : Type*} [Fintype α]
    [DecidableEq α] [Fintype β] [DecidableEq β] (hα : Fintype.card α ≤ m + 1)
    {g : (β → Fin 2) → X} (hg : g ∈ N.cubeOn β) :
    arrow (α := α) g (fun y => τ +ᵥ g y) ∈ N.cubeOn (α ⊕ β) := by
  set j : α → Fin (m + 1) := fun a => Fin.castLEEmb hα (Fintype.equivFin α a)
  have hj : Injective j := (Fin.castLEEmb hα).injective.comp (Fintype.equivFin α).injective
  have hψ : IsDiscreteCubeMorphism (fun v : α ⊕ β → Fin 2 =>
      Sum.elim (Function.extend j (fun a => v (Sum.inl a)) 1) (fun b => v (Sum.inr b))) := by
    refine IsDiscreteCubeMorphism.of_forall fun i => ?_
    rcases i with i | b
    · by_cases h : ∃ a, j a = i
      · obtain ⟨a, rfl⟩ := h
        exact Or.inr ⟨Sum.inl a, fun x => x, fun v => by simp [hj.extend_apply]⟩
      · exact Or.inl ⟨1, fun v => by simp [Function.extend_apply' _ _ _ h]⟩
    · exact Or.inr ⟨Sum.inr b, fun x => x, fun _ => rfl⟩
  convert comp_mem_cubeOn (arrow_vadd_mem τ hg) hψ using 1
  funext v
  have hc : (∀ a, Function.extend j (fun a => v (Sum.inl a)) 1 a = 1) ↔
      ∀ a, v (Sum.inl a) = 1 := by
    have := extend_one_eq_one_iff hj (fun a => v (Sum.inl a))
    constructor
    · intro h a
      exact congrFun (this.1 (funext h)) a
    · intro h a
      exact congrFun (this.2 (funext h)) a
  simp only [arrow, Function.comp_apply, Sum.elim_inl, Sum.elim_inr]
  exact ite_eq_ite_of_iff hc.symm

end StructureGroup

theorem ite_vadd_mem {ι : Type*} [Fintype ι] [DecidableEq ι] {c : (ι → Fin 2) → X}
    (hc : c ∈ N.cubeOn ι) {S : Finset ι} (hS : S.card ≤ m + 1) (τ : N.StructureGroup m hk) :
    (fun v => if ∀ i ∈ S, v i = 1 then τ +ᵥ c v else c v) ∈ N.cubeOn ι := by
  classical
  have hc' : (fun u => c (u ∘ (Equiv.sumCompl (fun i => i ∈ S)).symm))
      ∈ N.cubeOn ({i // i ∈ S} ⊕ {i // ¬ i ∈ S}) :=
    (mem_cubeOn_equiv (Equiv.sumCompl (fun i => i ∈ S))).2 hc
  have hφ : IsDiscreteCubeMorphism (fun y : {i // ¬ i ∈ S} → Fin 2 =>
      (Sum.elim (fun _ => 1) y : {i // i ∈ S} ⊕ {i // ¬ i ∈ S} → Fin 2)) :=
    IsDiscreteCubeMorphism.of_forall fun i => by
      rcases i with a | b
      · exact Or.inl ⟨1, fun _ => rfl⟩
      · exact Or.inr ⟨b, fun x => x, fun _ => rfl⟩
  have hg := comp_mem_cubeOn hc' hφ
  have harrow := τ.arrow_vadd_mem_of_card_le (α := {i // i ∈ S}) (by simpa using hS) hg
  have key := update_mem_of_arrow hc' harrow
  rw [← mem_cubeOn_equiv (Equiv.sumCompl (fun i => i ∈ S))]
  convert key using 1
  funext v
  have hcond : (∀ i ∈ S, (v ∘ (Equiv.sumCompl (fun i => i ∈ S)).symm) i = 1) ↔
      ∀ a : {i // i ∈ S}, v (Sum.inl a) = 1 := by
    constructor
    · intro h a
      have := h a.1 a.2
      simpa [Equiv.sumCompl_symm_apply_of_pos a.2] using this
    · intro h i hi
      simpa [Equiv.sumCompl_symm_apply_of_pos hi] using h ⟨i, hi⟩
  by_cases h : ∀ a : {i // i ∈ S}, v (Sum.inl a) = 1
  · rw [ite_eq_left (hcond.2 h), ite_eq_left h]
    simp only [Function.comp_apply]
    rw [sumElim_eq_of_forall h]
  · rw [ite_eq_right (fun h' => h (hcond.1 h')), ite_eq_right h]

theorem vadd_mem_of_isDegreeLT {ι : Type*} [Fintype ι] [DecidableEq ι] {c : (ι → Fin 2) → X}
    (hc : c ∈ N.cubeOn ι) {d : (ι → Fin 2) → N.StructureGroup m hk}
    (hd : IsDegreeLT ι (m + 2) d) : (fun v => d v +ᵥ c v) ∈ N.cubeOn ι := by
  classical
  obtain ⟨a, ha, hda⟩ := hd
  suffices key : ∀ s : Finset (Finset ι), (fun v => (∑ S ∈ s,
      (if ∀ i ∈ S, v i = 1 then a S else 0)) +ᵥ c v) ∈ N.cubeOn ι by
    convert key Finset.univ using 1
    funext v
    rw [hda v]
    unfold monomialSum
    congr 1
    exact Finset.sum_congr rfl fun S _ => ite_eq_ite_of_iff Iff.rfl
  intro s
  induction s using Finset.induction_on with
  | empty =>
    convert hc using 1
    funext v
    simp
  | insert S s hS ih =>
    have hsplit : ∀ v, (∑ S' ∈ insert S s, (if ∀ i ∈ S', v i = 1 then a S' else 0)) +ᵥ c v =
        (if ∀ i ∈ S, v i = 1 then a S else 0) +ᵥ
          ((∑ S' ∈ s, (if ∀ i ∈ S', v i = 1 then a S' else 0)) +ᵥ c v) := by
      intro v
      rw [Finset.sum_insert hS, add_vadd]
    simp_rw [hsplit]
    by_cases hcard : S.card ≤ m + 1
    · convert ite_vadd_mem ih hcard (a S) using 1
      funext v
      by_cases h : ∀ i ∈ S, v i = 1
      · rw [ite_eq_left h, ite_eq_left h]
      · rw [ite_eq_right h, ite_eq_right h, zero_vadd]
    · convert ih using 1
      funext v
      rw [ha S (by omega)]
      simp

theorem isDegreeLT_difference {ι : Type*} [Fintype ι] [DecidableEq ι] {c c' : (ι → Fin 2) → X}
    (hc : c ∈ N.cubeOn ι) (hc' : c' ∈ N.cubeOn ι) (h : ∀ v, N.Rel m (c v) (c' v)) :
    IsDegreeLT ι (m + 2) (fun v => difference hk (c v) (c' v)) := by
  classical
  set d : (ι → Fin 2) → N.StructureGroup m hk := fun v => difference hk (c v) (c' v) with hd
  have hdv : ∀ v, d v +ᵥ c v = c' v := fun v => difference_vadd (h v)
  rw [isDegreeLT_iff]
  suffices key : ∀ n, ∀ S : Finset ι, S.card = n → m + 2 ≤ n → mobius d S = 0 from
    fun S hS => key _ S rfl hS
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih => ?_
  intro S hSn hn
  set a' : Finset ι → N.StructureGroup m hk := fun S' => if S' ⊂ S then mobius d S' else 0
    with ha'
  have hD' : IsDegreeLT ι (m + 2) (monomialSum a') := by
    refine ⟨a', fun S' hS' => ?_, fun v => rfl⟩
    simp only [ha']
    split_ifs with hsub
    · exact ih _ (hSn ▸ Finset.card_lt_card hsub) S' rfl hS'
    · rfl
  have hcS : (fun v => c (faceProj S v)) ∈ N.cubeOn ι :=
    comp_mem_cubeOn hc (IsDiscreteCubeMorphism.faceProj S)
  have hc'S : (fun v => c' (faceProj S v)) ∈ N.cubeOn ι :=
    comp_mem_cubeOn hc' (IsDiscreteCubeMorphism.faceProj S)
  have hc'' := vadd_mem_of_isDegreeLT hcS hD'
  have hsplit : ∀ v, d (faceProj S v) =
      monomialSum a' v + (if ∀ i ∈ S, v i = 1 then mobius d S else 0) := by
    intro v
    rw [show d (faceProj S v) = monomialSum (mobius (fun v => d (faceProj S v))) v from
      (sum_mobius (fun v => d (faceProj S v)) v).symm, ← monomialSum_single S (mobius d S) v,
      ← monomialSum_add]
    congr 1
    funext S'
    rw [mobius_comp_faceProj]
    simp only [ha']
    by_cases h1 : S' ⊆ S
    · by_cases h2 : S' = S
      · subst h2
        simp
      · have h3 : S' ⊂ S := Finset.ssubset_iff_subset_ne.2 ⟨h1, h2⟩
        simp [h1, h2, h3]
    · have h3 : ¬ S' ⊂ S := fun h3 => h1 h3.1
      have h2 : S' ≠ S := fun h2 => h1 (h2 ▸ subset_rfl)
      simp [h1, h2, h3]
  have hface₁ := comp_mem_cubeOn hc'' (IsDiscreteCubeMorphism.faceMap S 0)
  have hface₂ := comp_mem_cubeOn hc'S (IsDiscreteCubeMorphism.faceMap S 0)
  have hcardS : m + 1 + 1 ≤ Fintype.card {i // i ∈ S} := by simp; omega
  have heq := hk.eq hcardS hface₁ hface₂ (fun w hw => by
    have hnot : ¬ ∀ i ∈ S, faceMap S 0 w i = 1 := fun h' => hw (funext fun j => by
      have := h' j.1 j.2
      rwa [faceMap_apply_val] at this)
    have hs := hsplit (faceMap S 0 w)
    rw [faceProj_faceMap, ite_eq_right hnot, add_zero] at hs
    simp only [Function.comp_apply, faceProj_faceMap]
    rw [← hdv, hs])
  have h1 := congrFun heq 1
  simp only [Function.comp_apply, faceProj_faceMap] at h1
  have hall : ∀ i ∈ S, faceMap S 0 1 i = 1 := fun i hi => by
    simp [faceMap, hi]
  have h2 := hsplit (faceMap S 0 1)
  rw [faceProj_faceMap, ite_eq_left hall] at h2
  rw [← hdv (faceMap S 0 1), h2] at h1
  have h3 := StructureGroup.eq_of_vadd_eq h1
  rw [← add_sub_cancel_left (monomialSum a' (faceMap S 0 1)) (mobius d S), ← h3, sub_self]

end Nilspace

end B0058
