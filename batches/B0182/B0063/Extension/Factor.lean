module

public import B0063.Extension.Lifting

@[expose] public section

namespace B0063

open Finset Function B0058 B0058.Nilspace Nilspace

variable {W E A : Type*} [AddCommGroup A] [AddAction A E] {NW : Nilspace W} {NE : Nilspace E}
  {P : E → W} {t : ℕ}

theorem factorMap_surjective {X : Type*} (N : Nilspace X) (s : ℕ) : Surjective (N.factorMap s) :=
  fun q => ⟨Quotient.out q, factorMap_out q⟩

namespace IsExtension

theorem rel_map (hP : IsExtension A NW NE.toCubeStructure P t) {s : ℕ} {x y : E}
    (h : NE.Rel s x y) : NW.Rel s (P x) (P y) := by
  have := hP.map_mem_cubeOn h
  unfold Nilspace.Rel
  convert this using 1
  funext v
  unfold pointArrow
  split_ifs <;> rfl

theorem rel_vadd (hP : IsExtension A NW NE.toCubeStructure P t) {x y : E}
    (h : NE.Rel t x y) (a : A) : NE.Rel t (a +ᵥ x) (a +ᵥ y) := by
  have := hP.vadd_mem_cubeOn h (d := fun _ => a) ((IsDegreeLT.const a).mono (by omega))
  unfold Nilspace.Rel
  convert this using 1
  funext v
  unfold pointArrow
  split_ifs <;> rfl

theorem eq_zero_of_rel (hP : IsExtension A NW NE.toCubeStructure P t) {x : E} {a : A}
    (h : NE.Rel t x (a +ᵥ x)) : a = 0 := by
  classical
  have hd := hP.isDegreeLT_of_vadd_cubeOn (const_mem_cubeOn (ι := Fin (t + 1)) x) h
    (d := fun v => if v = 1 then a else 0) (fun v => by
      by_cases hv : v = 1
      · subst hv
        simp [pointArrow]
      · have : ¬ ∀ i, v i = 1 := fun h' => hv (funext h')
        simp [pointArrow, hv, this])
  have := mobius_univ_eq_zero hd (by simp)
  rwa [mobius_univ_single_one] at this

theorem exists_rel (hP : IsExtension A NW NE.toCubeStructure P t) (ht : 1 ≤ t) {x : E} {w : W}
    (h : NW.Rel t (P x) w) : ∃ x', NE.Rel t x x' ∧ P x' = w := by
  classical
  obtain ⟨c, hc, hcx, hc1⟩ := hP.exists_lift_of_eq ht h (x := x) (fun v hv => by
    have : ¬ ∀ i, v i = 1 := fun h' => hv (funext h')
    simp [pointArrow, this])
  refine ⟨c 1, ?_, by rw [hc1]; simp [pointArrow]⟩
  unfold Nilspace.Rel
  convert hc using 1
  funext v
  by_cases hv : v = 1
  · subst hv
    simp [pointArrow]
  · have : ¬ ∀ i, v i = 1 := fun h' => hv (funext h')
    simp [pointArrow, this, hcx v hv]

theorem exists_cube_rel (hP : IsExtension A NW NE.toCubeStructure P t) (ht : 1 ≤ t) {ι : Type*}
    [Fintype ι] [DecidableEq ι] {c₁ c₂ : (ι → Fin 2) → E} (hc₁ : c₁ ∈ NE.cubeOn ι)
    (hc₂ : c₂ ∈ NE.cubeOn ι) (h : ∀ v, NW.Rel t (P (c₂ v)) (P (c₁ v))) :
    ∃ c₂' ∈ NE.cubeOn ι, (∀ v, P (c₂' v) = P (c₁ v)) ∧ ∀ v, NE.Rel t (c₂' v) (c₂ v) := by
  choose c₂' hrel hP' using fun v => hP.exists_rel ht (h v)
  refine ⟨c₂', hP.mem_cubeOn_of_faces ht ?_ fun T hT b => ?_, hP', fun v => (hrel v).symm⟩
  · have := hP.map_mem_cubeOn hc₁
    convert this using 1
    funext v
    exact hP' v
  · exact mem_of_rel (by simp [hT]) (comp_mem_cubeOn hc₂ (IsDiscreteCubeMorphism.faceMap T b))
      (fun w => (hrel _).symm)

variable (hP : IsExtension A NW NE.toCubeStructure P t)

def factorMapOf : NE.Factor t → NW.Factor t :=
  Quotient.lift (fun x => NW.factorMap t (P x))
    (fun _ _ h => factorMap_eq_iff.2 (hP.rel_map h))

theorem factorMapOf_factorMap (x : E) :
    hP.factorMapOf (NE.factorMap t x) = NW.factorMap t (P x) :=
  rfl

@[instance_reducible]
def factorAction : AddAction A (NE.Factor t) where
  vadd a := Quotient.lift (fun x => NE.factorMap t (a +ᵥ x))
    (fun _ _ h => factorMap_eq_iff.2 (hP.rel_vadd h a))
  zero_vadd q := by
    induction q using Quotient.ind
    exact congrArg (NE.factorMap t) (zero_vadd A _)
  add_vadd a b q := by
    induction q using Quotient.ind
    exact congrArg (NE.factorMap t) (add_vadd a b _)

theorem factor (ht : 1 ≤ t) :
    @IsExtension (NW.Factor t) (NE.Factor t) A _ hP.factorAction (NW.factor t)
      (NE.factor t).toCubeStructure hP.factorMapOf t := by
  classical
  let _ := hP.factorAction
  have hva : ∀ (a : A) (x : E), a +ᵥ NE.factorMap t x = NE.factorMap t (a +ᵥ x) :=
    fun a x => rfl
  have hfree : ∀ (a b : A) (x : E), NE.factorMap t (a +ᵥ x) = NE.factorMap t (b +ᵥ x) →
      a = b := by
    intro a b x h
    have h1 := factorMap_eq_iff.1 h
    have h2 : b +ᵥ x = (b - a) +ᵥ (a +ᵥ x) := by rw [← add_vadd, sub_add_cancel]
    rw [h2] at h1
    exact (sub_eq_zero.1 (hP.eq_zero_of_rel h1)).symm
  refine ⟨fun a q => ?_, fun q q' hqq => ?_, fun a b q h => ?_, fun n c d hc hd => ?_,
    fun n c c' d hc hc' hd => ?_, fun n c hc => ?_, fun n c hc => ?_⟩
  · obtain ⟨x, rfl⟩ := factorMap_surjective NE t q
    rw [hva]
    show NW.factorMap t (P (a +ᵥ x)) = NW.factorMap t (P x)
    rw [hP.map_vadd]
  · obtain ⟨x, rfl⟩ := factorMap_surjective NE t q
    obtain ⟨y, rfl⟩ := factorMap_surjective NE t q'
    have h1 : NW.Rel t (P x) (P y) := factorMap_eq_iff.1 hqq
    obtain ⟨x', hx', hx'y⟩ := hP.exists_rel ht h1
    obtain ⟨a, ha⟩ := hP.exists_vadd x' y hx'y
    refine ⟨a, ?_⟩
    rw [← ha, hva]
    exact factorMap_eq_iff.2 (hP.rel_vadd hx' a)
  · obtain ⟨x, rfl⟩ := factorMap_surjective NE t q
    exact hfree a b x h
  · obtain ⟨c', hc', rfl⟩ := hc
    exact ⟨fun v => d v +ᵥ c' v, hP.vadd_mem n c' d hc' hd, rfl⟩
  · obtain ⟨c₁, hc₁, rfl⟩ := hc
    obtain ⟨c₂, hc₂, rfl⟩ := hc'
    have hrel : ∀ v, NW.Rel t (P (c₂ v)) (P (c₁ v)) := by
      intro v
      have h1 := congrArg hP.factorMapOf (hd v)
      simp only [Function.comp_apply] at h1
      rw [hva, factorMapOf_factorMap, factorMapOf_factorMap, hP.map_vadd] at h1
      exact factorMap_eq_iff.1 h1.symm
    obtain ⟨c₂', hc₂', hPc, hrel'⟩ := hP.exists_cube_rel ht (mem_cubeOn_fin.2 hc₁)
      (mem_cubeOn_fin.2 hc₂) hrel
    obtain ⟨d', hd'⟩ := hP.exists_vadd_fun (c := c₁) (c' := c₂') (fun v => (hPc v).symm)
    have hdeg := hP.isDegreeLT_of_vadd_cubeOn (mem_cubeOn_fin.2 hc₁) hc₂' hd'
    convert hdeg using 1
    funext v
    refine hfree _ _ (c₁ v) ?_
    have h1 := hd v
    simp only [Function.comp_apply] at h1
    rw [hva] at h1
    rw [h1, hd' v]
    exact factorMap_eq_iff.2 (hrel' v).symm
  · obtain ⟨c', hc', rfl⟩ := hc
    obtain ⟨c'', hc'', hc''c⟩ := hP.exists_lift n c' hc'
    exact ⟨fun v => NE.factorMap t (c'' v), ⟨c'', hc'', rfl⟩, fun v => by
      rw [factorMapOf_factorMap, hc''c]
      rfl⟩
  · obtain ⟨c', hc', rfl⟩ := hc
    exact ⟨fun v => P (c' v), hP.map_mem n c' hc', rfl⟩

theorem exists_section_of_factor (ht : 1 ≤ t) {σ : NW.Factor t → NE.Factor t}
    (hσ : (NW.factor t).toCubeStructure.IsMorphism (NE.factor t).toCubeStructure σ)
    (hσP : ∀ q, hP.factorMapOf (σ q) = q) :
    ∃ s : W → E, NW.toCubeStructure.IsMorphism NE.toCubeStructure s ∧ ∀ w, P (s w) = w := by
  classical
  let _ := hP.factorAction
  have hF := hP.factor ht
  have hex : ∀ w : W, ∃ x : E, P x = w ∧ NE.factorMap t x = σ (NW.factorMap t w) := by
    intro w
    obtain ⟨x₀, hx₀⟩ := hP.surjective w
    obtain ⟨a, ha⟩ := hF.exists_vadd (NE.factorMap t x₀) (σ (NW.factorMap t w))
      (by rw [hσP, factorMapOf_factorMap, hx₀])
    exact ⟨a +ᵥ x₀, by rw [hP.map_vadd, hx₀], by rw [← ha]; rfl⟩
  choose s hsP hsσ using hex
  have huniq : ∀ (w : W) (x : E), P x = w → NE.factorMap t x = σ (NW.factorMap t w) →
      x = s w := by
    intro w x hx hxσ
    obtain ⟨a, ha⟩ := hP.exists_vadd (s w) x (by rw [hsP, hx])
    have h1 : a +ᵥ NE.factorMap t (s w) = (0 : A) +ᵥ NE.factorMap t (s w) := by
      rw [zero_vadd]
      show NE.factorMap t (a +ᵥ s w) = NE.factorMap t (s w)
      rw [ha, hxσ, hsσ]
    rw [← ha, hF.eq_of_vadd_eq _ _ _ h1, zero_vadd]
  refine ⟨s, fun n c hc => ?_, hsP⟩
  obtain ⟨ch, hch, hchc⟩ := hP.exists_lift n c hc
  have hσc : (fun v => σ (NW.factorMap t (c v))) ∈ (NE.factor t).cube n :=
    hσ n _ ⟨c, hc, rfl⟩
  have hπ : (fun v => NE.factorMap t (ch v)) ∈ (NE.factor t).cube n := ⟨ch, hch, rfl⟩
  obtain ⟨d, hd⟩ := hF.exists_vadd_fun (c := fun v => NE.factorMap t (ch v))
    (c' := fun v => σ (NW.factorMap t (c v))) (fun v => by
      rw [hσP, factorMapOf_factorMap, hchc])
  have hdeg := hF.isDegreeLT_of_vadd n _ _ d hπ hσc hd
  have hcube := hP.vadd_mem n ch d hch hdeg
  convert hcube using 1
  funext v
  symm
  refine huniq (c v) _ (by rw [hP.map_vadd, hchc]) ?_
  rw [← hd v]
  rfl

end IsExtension

end B0063
