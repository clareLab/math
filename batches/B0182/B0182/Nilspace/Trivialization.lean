module

public import B0182.Nilspace.StructureTopology
public import Mathlib.GroupTheory.QuotientGroup.Defs

@[expose] public section

namespace B0182

open B0058 B0058.Nilspace Function Topology

variable {X : Type*} [TopologicalSpace X] {N : Nilspace X} {m : ℕ} {hk : N.IsStep (m + 1)}

omit [TopologicalSpace X] in
theorem difference_apply_eq_parallelCompletion {x y : X} (hxy : N.Rel m x y) (z : X) :
    (difference hk x y).1 z = parallelCompletion N m ⟨((x, y), z), hxy⟩ :=
  structureGroup_apply_eq_parallelCompletion_of_eq _ hxy (difference_vadd hxy) z

theorem continuous_difference [CompactSpace X] (h : HasClosedCubes N) :
    Continuous fun r : {r : X × X // N.Rel m r.1 r.2} => difference hk r.1.1 r.1.2 := by
  refine continuous_structureGroup_iff.2 fun z => ?_
  have e : (fun r : {r : X × X // N.Rel m r.1 r.2} => (difference hk r.1.1 r.1.2).1 z) =
      fun r => parallelCompletion N m ⟨((r.1.1, r.1.2), z), r.2⟩ :=
    funext fun r => difference_apply_eq_parallelCompletion r.2 z
  rw [e]
  exact (continuous_parallelCompletion h hk).comp (Continuous.subtype_mk
    ((continuous_subtype_val.fst.prodMk continuous_subtype_val.snd).prodMk continuous_const) _)

theorem exists_isClopen_difference_mem [CompactSpace X] [T2Space X]
    [TotallyDisconnectedSpace X] (h : HasClosedCubes N) {B : AddSubgroup (N.StructureGroup m hk)}
    (hB : IsOpen (B : Set (N.StructureGroup m hk))) (x : X) :
    ∃ V : Set X, IsClopen V ∧ x ∈ V ∧
      ∀ y ∈ V, ∀ y' ∈ V, ∀ _ : N.Rel m y y', difference hk y y' ∈ B := by
  obtain ⟨O, hO, hOE⟩ :=
    isOpen_induced_iff.1 (hB.preimage (continuous_difference (hk := hk) h))
  have hx : (x, x) ∈ O := by
    have hm : (⟨(x, x), Rel.refl m x⟩ : {r : X × X // N.Rel m r.1 r.2}) ∈
        Subtype.val ⁻¹' O := by
      rw [hOE]
      change difference hk x x ∈ B
      rw [difference_eq (zero_vadd _ x)]
      exact B.zero_mem
    exact hm
  obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.1 (hO.mem_nhds hx)
  obtain ⟨V, hV, hxV, hVW⟩ := exists_isClopen_mem_of_isOpen isOpen_interior
    (mem_interior_iff_mem_nhds.2 (Filter.inter_mem hu hv))
  refine ⟨V, hV, hxV, fun y hy y' hy' hyy' => ?_⟩
  have hW : ∀ z ∈ V, z ∈ u ∩ v := fun z hz => interior_subset (hVW hz)
  have hm : (⟨(y, y'), hyy'⟩ : {r : X × X // N.Rel m r.1 r.2}) ∈ Subtype.val ⁻¹' O :=
    huv ⟨(hW y hy).1, (hW y' hy').2⟩
  rw [hOE] at hm
  exact hm

theorem isLocallyConstant_filter_mem {Y : Type*} [TopologicalSpace Y] {n : ℕ}
    {S : Fin n → Set Y} (hS : ∀ j, IsClopen (S j)) [∀ j y, Decidable (y ∈ S j)] :
    IsLocallyConstant fun y => Finset.univ.filter fun j => y ∈ S j := by
  refine (IsLocallyConstant.iff_exists_open _).2 fun y₀ => ?_
  refine ⟨⋂ j, {y | y ∈ S j ↔ y₀ ∈ S j}, isOpen_iInter_of_finite fun j => ?_,
    Set.mem_iInter.2 fun j => Iff.rfl, fun y hy => Finset.filter_congr fun j _ =>
      Set.mem_iInter.1 hy j⟩
  by_cases hj : y₀ ∈ S j
  · have e : {y | y ∈ S j ↔ y₀ ∈ S j} = S j := Set.ext fun y => by simp [hj]
    rw [e]
    exact (hS j).isOpen
  · have e : {y | y ∈ S j ↔ y₀ ∈ S j} = (S j)ᶜ := Set.ext fun y => by simp [hj]
    rw [e]
    exact (hS j).compl.isOpen

theorem exists_section_isLocallyConstant [CompactSpace X] [T2Space X]
    [TotallyDisconnectedSpace X] (h : HasClosedCubes N) {B : AddSubgroup (N.StructureGroup m hk)}
    (hB : IsOpen (B : Set (N.StructureGroup m hk))) :
    ∃ σ : N.Factor m → X, (∀ f, N.factorMap m (σ f) = f) ∧
      IsLocallyConstant fun x =>
        (QuotientAddGroup.mk (difference hk (σ (N.factorMap m x)) x) :
          N.StructureGroup m hk ⧸ B) := by
  classical
  have := t2Space_factor h hk
  choose V hV hxV hVB using exists_isClopen_difference_mem (hk := hk) h hB
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x : X => V x)
    (fun x => (hV x).isOpen) (fun x _ => Set.mem_iUnion.2 ⟨x, hxV x⟩)
  let e := t.equivFin
  let S : Fin t.card → Set (N.Factor m) := fun j => N.factorMap m '' V (e.symm j)
  have hS : ∀ j, IsClopen (S j) := fun j =>
    ⟨((hV _).isClosed.isCompact.image (continuous_factorMap m)).isClosed,
      isOpenMap_factorMap h hk _ (hV _).isOpen⟩
  let I : N.Factor m → Finset (Fin t.card) := fun f => Finset.univ.filter fun j => f ∈ S j
  have hI : ∀ f, (I f).Nonempty := by
    intro f
    obtain ⟨x, rfl⟩ := surjective_factorMap m f
    obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ x))
    refine ⟨e ⟨i, hi⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, x, ?_, rfl⟩⟩
    rw [Equiv.symm_apply_apply]
    exact hxi
  let ι : N.Factor m → Fin t.card := fun f => (I f).min' (hI f)
  have hιS : ∀ f, f ∈ S (ι f) := fun f => (Finset.mem_filter.1 ((I f).min'_mem (hI f))).2
  have hmin : ∀ (s s' : Finset (Fin t.card)) (hs : s.Nonempty) (hs' : s'.Nonempty), s = s' →
      s.min' hs = s'.min' hs' := by
    rintro s _ hs hs' rfl
    rfl
  have hιc : ∀ f₀, ∃ U : Set (N.Factor m), IsOpen U ∧ f₀ ∈ U ∧ ∀ f ∈ U, ι f = ι f₀ := by
    intro f₀
    obtain ⟨U, hU, hf₀, hUc⟩ := (IsLocallyConstant.iff_exists_open _).1
      (isLocallyConstant_filter_mem hS) f₀
    exact ⟨U, hU, hf₀, fun f hf => hmin _ _ _ _ (hUc f hf)⟩
  have hσ : ∀ f, ∃ x ∈ V (e.symm (ι f)), N.factorMap m x = f := fun f => hιS f
  choose σ hσV hσπ using hσ
  refine ⟨σ, hσπ, (IsLocallyConstant.iff_exists_open _).2 fun x₀ => ?_⟩
  let τ := difference hk (σ (N.factorMap m x₀)) x₀
  have hrel : ∀ x, N.Rel m (σ (N.factorMap m x)) x := fun x => factorMap_eq_iff.1 (hσπ _)
  have hτ : τ.1 (σ (N.factorMap m x₀)) = x₀ := difference_vadd (hrel x₀)
  obtain ⟨U, hU, hfU, hUc⟩ := hιc (N.factorMap m x₀)
  refine ⟨N.factorMap m ⁻¹' U ∩ (fun x => (-τ).1 x) ⁻¹' V (e.symm (ι (N.factorMap m x₀))),
    (hU.preimage (continuous_factorMap m)).inter
      ((hV _).isOpen.preimage (continuous_structureGroup_apply h (-τ))), ⟨hfU, ?_⟩, ?_⟩
  · change (-τ).1 x₀ ∈ V (e.symm (ι (N.factorMap m x₀)))
    have e1 : (-τ).1 x₀ = σ (N.factorMap m x₀) := by
      have e2 := StructureGroup.neg_apply_apply τ (σ (N.factorMap m x₀))
      rwa [hτ] at e2
    rw [e1]
    exact hσV _
  · rintro x ⟨hxU, hxV⟩
    have hι : ι (N.factorMap m x) = ι (N.factorMap m x₀) := hUc _ hxU
    have h1 : σ (N.factorMap m x) ∈ V (e.symm (ι (N.factorMap m x₀))) := by
      rw [← hι]
      exact hσV _
    have h2 : N.Rel m (σ (N.factorMap m x)) ((-τ).1 x) :=
      (hrel x).trans (StructureGroup.rel_apply (-τ) x)
    have hd := hVB (e.symm (ι (N.factorMap m x₀))) (σ (N.factorMap m x)) h1 ((-τ).1 x)
      hxV h2
    have he : difference hk (σ (N.factorMap m x)) x =
        τ + difference hk (σ (N.factorMap m x)) ((-τ).1 x) := by
      apply difference_eq
      change τ.1 ((difference hk (σ (N.factorMap m x)) ((-τ).1 x)).1 (σ (N.factorMap m x))) = x
      rw [show (difference hk (σ (N.factorMap m x)) ((-τ).1 x)).1 (σ (N.factorMap m x)) =
        (-τ).1 x from difference_vadd h2, StructureGroup.apply_neg_apply]
    change (QuotientAddGroup.mk (difference hk (σ (N.factorMap m x)) x) :
      N.StructureGroup m hk ⧸ B) = QuotientAddGroup.mk τ
    rw [he, QuotientAddGroup.mk_add, (QuotientAddGroup.eq_zero_iff _).2 hd, add_zero]

end B0182
