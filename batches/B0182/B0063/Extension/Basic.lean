module

public import B0063.Filtered.Basic
public import B0058.Nilspace.Simplicial
public import B0058.Structure.Bundle

@[expose] public section

namespace B0063

open Finset Function B0058

section Degree

variable (A : Type*) [AddCommGroup A]

def degreeFiltration (t : ℕ) : ℕ → AddSubgroup A :=
  fun i => if i ≤ t then ⊤ else ⊥

variable {A}

theorem isFiltration_degreeFiltration {t : ℕ} (ht : 1 ≤ t) :
    IsFiltration (degreeFiltration A t) := by
  refine ⟨by simp [degreeFiltration], by simp [degreeFiltration, ht], fun i => ?_⟩
  unfold degreeFiltration
  split_ifs with h1 h2 h2 <;> first | exact le_rfl | exact bot_le | omega

theorem isHostKraCube_degreeFiltration_iff {ι : Type*} [Fintype ι] {t : ℕ}
    {c : (ι → Fin 2) → A} : IsHostKraCube (degreeFiltration A t) c ↔ IsDegreeLT ι (t + 1) c := by
  classical
  rw [isHostKraCube_iff, isDegreeLT_iff]
  constructor
  · intro h S hS
    have := h S
    simpa [degreeFiltration, show ¬ S.card ≤ t by omega] using this
  · intro h S
    by_cases hS : S.card ≤ t
    · simp [degreeFiltration, hS]
    · simp [degreeFiltration, hS, h S (by omega)]

variable (A) in
def degreeNilspace (t : ℕ) (ht : 1 ≤ t) : Nilspace A :=
  Nilspace.ofFiltration (degreeFiltration A t) (isFiltration_degreeFiltration ht)

theorem mem_degreeNilspace_cubeOn_iff {ι : Type*} [Fintype ι] {t : ℕ} {ht : 1 ≤ t}
    {c : (ι → Fin 2) → A} : c ∈ (degreeNilspace A t ht).cubeOn ι ↔ IsDegreeLT ι (t + 1) c :=
  (mem_cubeOn_ofFiltration_iff _).trans isHostKraCube_degreeFiltration_iff

theorem mem_degreeNilspace_cube_iff {n t : ℕ} {ht : 1 ≤ t} {c : (Fin n → Fin 2) → A} :
    c ∈ (degreeNilspace A t ht).cube n ↔ IsDegreeLT (Fin n) (t + 1) c :=
  mem_filtered_iff.trans isHostKraCube_degreeFiltration_iff

theorem isStep_degreeNilspace {t : ℕ} (ht : 1 ≤ t) : (degreeNilspace A t ht).IsStep t :=
  isStep_ofFiltration _ (by simp [degreeFiltration])

theorem exists_isDegreeLT_extend {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] {t : ℕ} (ht : 1 ≤ t) (e : (α ⊕ β → Fin 2) → A)
    (he : ∀ a, IsDegreeLT (α ⊕ β) (t + 1) (fun v => e (Function.update v (Sum.inl a) 0))) :
    ∃ e' : (α ⊕ β → Fin 2) → A, IsDegreeLT (α ⊕ β) (t + 1) e' ∧
      ∀ v, (¬ ∀ a, v (Sum.inl a) = 1) → e' v = e v := by
  obtain ⟨c, hc, hce⟩ := Nilspace.exists_cube_of_downward_closed (N := degreeNilspace A t ht)
    (fun T => ∃ a, Sum.inl a ∉ T) (fun S T hTS ⟨a, ha⟩ => ⟨a, fun h => ha (hTS h)⟩) e
    (fun T ⟨a, ha⟩ => by
      have h1 : e ∘ faceProj T = (fun v => e (Function.update v (Sum.inl a) 0)) ∘ faceProj T := by
        funext v
        simp only [Function.comp_apply]
        congr 1
        funext i
        by_cases hi : i = Sum.inl a
        · subst hi
          simp [faceProj, ha]
        · simp [Function.update_of_ne hi]
      rw [h1]
      exact Nilspace.comp_mem_cubeOn (mem_degreeNilspace_cubeOn_iff.2 (he a))
        (IsDiscreteCubeMorphism.faceProj T))
  refine ⟨c, mem_degreeNilspace_cubeOn_iff.1 hc, fun v hv => hce v ?_⟩
  obtain ⟨a, ha⟩ := not_forall.1 hv
  exact ⟨a, fun h => ha (mem_support.1 h)⟩

end Degree

theorem IsDiscreteCubeMorphism.insertNth {n : ℕ} (i : Fin (n + 1)) (b : Fin 2) :
    IsDiscreteCubeMorphism
      (fun w : Fin n → Fin 2 => (Fin.insertNth i b w : Fin (n + 1) → Fin 2)) := by
  refine IsDiscreteCubeMorphism.of_forall fun j => ?_
  by_cases hj : j = i
  · subst hj
    exact Or.inl ⟨b, fun w => by simp⟩
  · obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hj
    exact Or.inr ⟨j', fun x => x, fun w => by simp⟩

theorem IsDiscreteCubeMorphism.update {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) (b : Fin 2) :
    IsDiscreteCubeMorphism (fun v : ι → Fin 2 => Function.update v i b) := by
  refine IsDiscreteCubeMorphism.of_forall fun l => ?_
  by_cases h : l = i
  · subst h
    exact Or.inl ⟨b, fun v => by simp⟩
  · exact Or.inr ⟨l, fun x => x, fun v => by simp [h]⟩

theorem Nilspace.mem_cubeOn_iff_equivFin {X : Type*} {N : Nilspace X} {ι : Type*} [Fintype ι]
    {c : (ι → Fin 2) → X} :
    c ∈ N.cubeOn ι ↔ (fun v => c (v ∘ Fintype.equivFin ι)) ∈ N.cube (Fintype.card ι) := by
  constructor
  · intro hc
    exact Nilspace.mem_cubeOn_fin.1
      (Nilspace.comp_mem_cubeOn hc (IsDiscreteCubeMorphism.reindex (Fintype.equivFin ι)))
  · intro hc
    exact ⟨Fintype.card ι, (Fintype.equivFin ι).symm, hc⟩

theorem isDegreeLT_iff_equivFin {A : Type*} [AddCommGroup A] {ι : Type*} [Fintype ι] {r : ℕ}
    {d : (ι → Fin 2) → A} :
    IsDegreeLT ι r d ↔
      IsDegreeLT (Fin (Fintype.card ι)) r (fun v => d (v ∘ Fintype.equivFin ι)) := by
  constructor
  · intro hd
    exact hd.comp (IsDiscreteCubeMorphism.reindex _)
  · intro hd
    have h : IsDegreeLT ι r
        (fun v : ι → Fin 2 => d ((v ∘ (Fintype.equivFin ι).symm) ∘ Fintype.equivFin ι)) :=
      hd.comp (IsDiscreteCubeMorphism.reindex (Fintype.equivFin ι).symm)
    have e : (fun v : ι → Fin 2 => d ((v ∘ (Fintype.equivFin ι).symm) ∘ Fintype.equivFin ι)) =
        d := by
      funext v
      congr 1
      funext i
      simp
    rwa [e] at h

variable {W E : Type*}

structure IsExtension (A : Type*) [AddCommGroup A] [AddAction A E] (NW : Nilspace W)
    (CE : CubeStructure E) (P : E → W) (t : ℕ) : Prop where
  map_vadd : ∀ (a : A) (x : E), P (a +ᵥ x) = P x
  exists_vadd : ∀ x y : E, P x = P y → ∃ a : A, a +ᵥ x = y
  eq_of_vadd_eq : ∀ (a b : A) (x : E), a +ᵥ x = b +ᵥ x → a = b
  vadd_mem : ∀ (n : ℕ) (c : (Fin n → Fin 2) → E) (d : (Fin n → Fin 2) → A), c ∈ CE.cube n →
    IsDegreeLT (Fin n) (t + 1) d → (fun v => d v +ᵥ c v) ∈ CE.cube n
  isDegreeLT_of_vadd : ∀ (n : ℕ) (c c' : (Fin n → Fin 2) → E) (d : (Fin n → Fin 2) → A),
    c ∈ CE.cube n → c' ∈ CE.cube n → (∀ v, d v +ᵥ c v = c' v) → IsDegreeLT (Fin n) (t + 1) d
  exists_lift : ∀ (n : ℕ) (c : (Fin n → Fin 2) → W), c ∈ NW.cube n →
    ∃ c' ∈ CE.cube n, ∀ v, P (c' v) = c v
  map_mem : ∀ (n : ℕ) (c : (Fin n → Fin 2) → E), c ∈ CE.cube n → (fun v => P (c v)) ∈ NW.cube n

variable {A : Type*} [AddCommGroup A] [AddAction A E]

namespace IsExtension

variable {NW : Nilspace W} {P : E → W} {t : ℕ}

theorem exists_vadd_fun {CE : CubeStructure E} (hP : IsExtension A NW CE P t) {ι : Type*}
    {c c' : ι → E} (h : ∀ v, P (c v) = P (c' v)) : ∃ d : ι → A, ∀ v, d v +ᵥ c v = c' v := by
  choose d hd using fun v => hP.exists_vadd (c v) (c' v) (h v)
  exact ⟨d, hd⟩

theorem surjective {CE : CubeStructure E} (hP : IsExtension A NW CE P t) : Surjective P := by
  intro w
  obtain ⟨c, _, hc⟩ := hP.exists_lift 0 (fun _ => w) (NW.cube_zero _)
  exact ⟨c 0, hc 0⟩

theorem comp_isIsomorphism {W' : Type*} {NW' : Nilspace W'} {CE : CubeStructure E}
    (hP : IsExtension A NW CE P t) {e : W ≃ W'}
    (he : CubeStructure.IsIsomorphism NW.toCubeStructure NW'.toCubeStructure e) :
    IsExtension A NW' CE (fun x => e (P x)) t where
  map_vadd a x := by rw [hP.map_vadd]
  exists_vadd x y h := hP.exists_vadd x y (e.injective h)
  eq_of_vadd_eq := hP.eq_of_vadd_eq
  vadd_mem := hP.vadd_mem
  isDegreeLT_of_vadd := hP.isDegreeLT_of_vadd
  exists_lift n c hc := by
    obtain ⟨c', hc', hc'c⟩ := hP.exists_lift n (fun v => e.symm (c v)) (he.2 n c hc)
    exact ⟨c', hc', fun v => by rw [hc'c]; simp⟩
  map_mem n c hc := he.1 n _ (hP.map_mem n c hc)

theorem corner_completion {CE : CubeStructure E} (hP : IsExtension A NW CE P t) (ht : 1 ≤ t)
    (hcomp : ∀ {m n : ℕ} (φ : (Fin m → Fin 2) → Fin n → Fin 2), IsDiscreteCubeMorphism φ →
      ∀ c ∈ CE.cube n, c ∘ φ ∈ CE.cube m)
    (n : ℕ) (l : (Fin (n + 1) → Fin 2) → E)
    (hl : ∀ i : Fin (n + 1), (fun w => l (Fin.insertNth i 0 w)) ∈ CE.cube n) :
    ∃ c' ∈ CE.cube (n + 1), ∀ v, v ≠ 1 → c' v = l v := by
  obtain ⟨cb, hcb, hcbl⟩ := NW.corner_completion n (fun v => P (l v))
    (fun i => hP.map_mem n _ (hl i))
  obtain ⟨ch, hch, hchb⟩ := hP.exists_lift (n + 1) cb hcb
  have hex : ∀ v, ∃ a : A, v ≠ 1 → a +ᵥ ch v = l v := by
    intro v
    by_cases hv : v = 1
    · exact ⟨0, fun h => absurd hv h⟩
    · obtain ⟨a, ha⟩ := hP.exists_vadd (ch v) (l v) (by rw [hchb, hcbl v hv])
      exact ⟨a, fun _ => ha⟩
  choose e he using hex
  have hne : ∀ (i : Fin (n + 1)) (w : Fin n → Fin 2), (Fin.insertNth i 0 w : Fin (n + 1) → Fin 2)
      ≠ 1 := by
    intro i w h
    have := congrFun h i
    simp at this
  have hface : ∀ i : Fin (n + 1),
      (fun w => e (Fin.insertNth i 0 w)) ∈ (degreeNilspace A t ht).cube n := by
    intro i
    rw [mem_degreeNilspace_cube_iff]
    exact hP.isDegreeLT_of_vadd n _ _ _
      (hcomp _ ((IsDiscreteCubeMorphism.insertNth i 0)) ch hch) (hl i)
      (fun w => he _ (hne i w))
  obtain ⟨e', he', he'e⟩ := (degreeNilspace A t ht).corner_completion n e hface
  refine ⟨fun v => e' v +ᵥ ch v, hP.vadd_mem _ _ _ hch (mem_degreeNilspace_cube_iff.1 he'),
    fun v hv => ?_⟩
  simp only
  rw [he'e v hv, he v hv]

end IsExtension

def Nilspace.ofExtension {NW : Nilspace W} {CE : CubeStructure E} {P : E → W} {t : ℕ}
    (hP : IsExtension A NW CE P t) (ht : 1 ≤ t)
    (hcomp : ∀ {m n : ℕ} (φ : (Fin m → Fin 2) → Fin n → Fin 2), IsDiscreteCubeMorphism φ →
      ∀ c ∈ CE.cube n, c ∘ φ ∈ CE.cube m)
    (h1 : ∀ c : (Fin 1 → Fin 2) → E, c ∈ CE.cube 1) : Nilspace E where
  toCubeStructure := CE
  comp_mem := hcomp
  ergodic := h1
  corner_completion := hP.corner_completion ht hcomp

namespace IsExtension

variable {NW : Nilspace W} {NE : Nilspace E} {P : E → W} {t : ℕ}

theorem isStep (hP : IsExtension A NW NE.toCubeStructure P t) {k : ℕ} (hW : NW.IsStep k)
    (htk : t ≤ k) : NE.IsStep k := by
  classical
  intro c hc c' hc' h
  have hPc : (fun v => P (c v)) = fun v => P (c' v) :=
    hW _ (hP.map_mem _ _ hc) _ (hP.map_mem _ _ hc') (fun v hv => by simp only [h v hv])
  obtain ⟨d, hd⟩ := hP.exists_vadd_fun (fun v => congrFun hPc v)
  have hd0 : ∀ v, v ≠ 1 → d v = 0 := by
    intro v hv
    refine hP.eq_of_vadd_eq _ _ (c v) ?_
    rw [hd v, zero_vadd, h v hv]
  have hdeg := hP.isDegreeLT_of_vadd _ _ _ _ hc hc' hd
  have hm := mobius_univ_eq_zero hdeg (by simp; omega)
  have hdd : d = fun v => if v = 1 then d 1 else 0 := by
    funext v
    by_cases hv : v = 1
    · subst hv
      simp
    · simp [hv, hd0 v hv]
  rw [hdd, mobius_univ_single_one] at hm
  funext v
  by_cases hv : v = 1
  · subst hv
    rw [← hd 1, hm, zero_vadd]
  · exact h v hv

theorem vadd_mem_cubeOn (hP : IsExtension A NW NE.toCubeStructure P t) {ι : Type*} [Fintype ι]
    {c : (ι → Fin 2) → E} (hc : c ∈ NE.cubeOn ι) {d : (ι → Fin 2) → A}
    (hd : IsDegreeLT ι (t + 1) d) : (fun v => d v +ᵥ c v) ∈ NE.cubeOn ι := by
  rw [Nilspace.mem_cubeOn_iff_equivFin] at hc ⊢
  exact hP.vadd_mem _ _ _ hc (isDegreeLT_iff_equivFin.1 hd)

theorem isDegreeLT_of_vadd_cubeOn (hP : IsExtension A NW NE.toCubeStructure P t) {ι : Type*}
    [Fintype ι] {c c' : (ι → Fin 2) → E} (hc : c ∈ NE.cubeOn ι) (hc' : c' ∈ NE.cubeOn ι)
    {d : (ι → Fin 2) → A} (hd : ∀ v, d v +ᵥ c v = c' v) : IsDegreeLT ι (t + 1) d := by
  rw [Nilspace.mem_cubeOn_iff_equivFin] at hc hc'
  exact isDegreeLT_iff_equivFin.2 (hP.isDegreeLT_of_vadd _ _ _
    (fun v => d (v ∘ Fintype.equivFin ι)) hc hc' fun v => hd _)

theorem exists_lift_cubeOn (hP : IsExtension A NW NE.toCubeStructure P t) {ι : Type*}
    [Fintype ι] {c : (ι → Fin 2) → W} (hc : c ∈ NW.cubeOn ι) :
    ∃ c' ∈ NE.cubeOn ι, ∀ v, P (c' v) = c v := by
  rw [Nilspace.mem_cubeOn_iff_equivFin] at hc
  obtain ⟨c', hc', hcc'⟩ := hP.exists_lift _ _ hc
  refine ⟨fun v => c' (v ∘ (Fintype.equivFin ι).symm), ⟨_, (Fintype.equivFin ι).symm, ?_⟩,
    fun v => ?_⟩
  · convert hc' using 1
    funext w
    simp [Function.comp_def]
  · rw [hcc']
    simp [Function.comp_def]

theorem map_mem_cubeOn (hP : IsExtension A NW NE.toCubeStructure P t) {ι : Type*} [Fintype ι]
    {c : (ι → Fin 2) → E} (hc : c ∈ NE.cubeOn ι) : (fun v => P (c v)) ∈ NW.cubeOn ι := by
  rw [Nilspace.mem_cubeOn_iff_equivFin] at hc ⊢
  exact hP.map_mem _ _ hc

theorem exists_lift_of_eq (hP : IsExtension A NW NE.toCubeStructure P t) (ht : 1 ≤ t)
    {ι : Type*} [Fintype ι] [DecidableEq ι] {x : E} {c : (ι → Fin 2) → W}
    (hc : c ∈ NW.cubeOn ι) (hcx : ∀ v, v ≠ 1 → c v = P x) :
    ∃ c' ∈ NE.cubeOn ι, (∀ v, v ≠ 1 → c' v = x) ∧ P (c' 1) = c 1 := by
  obtain ⟨ch, hch, hchc⟩ := hP.exists_lift_cubeOn hc
  have hex : ∀ v, ∃ a : A, v ≠ 1 → a +ᵥ x = ch v := by
    intro v
    by_cases hv : v = 1
    · exact ⟨0, fun h => absurd hv h⟩
    · obtain ⟨a, ha⟩ := hP.exists_vadd x (ch v) (by rw [hchc, hcx v hv])
      exact ⟨a, fun _ => ha⟩
  choose e he using hex
  have hcorner : (degreeNilspace A t ht).IsCorner e := by
    intro i
    rw [mem_degreeNilspace_cubeOn_iff]
    have hne : ∀ v : ι → Fin 2, Function.update v i 0 ≠ 1 := by
      intro v h
      have := congrFun h i
      simp at this
    exact hP.isDegreeLT_of_vadd_cubeOn (Nilspace.const_mem_cubeOn x)
      (Nilspace.comp_mem_cubeOn hch (IsDiscreteCubeMorphism.update i 0))
      (fun v => he _ (hne v))
  obtain ⟨e', he', he'e⟩ := Nilspace.exists_completion hcorner
  refine ⟨fun v => -e' v +ᵥ ch v,
    hP.vadd_mem_cubeOn hch (mem_degreeNilspace_cubeOn_iff.1 he').neg, fun v hv => ?_, ?_⟩
  · simp only
    rw [he'e v hv, ← he v hv, neg_vadd_vadd]
  · simp only
    rw [hP.map_vadd, hchc]

theorem mem_cubeOn_of_faces (hP : IsExtension A NW NE.toCubeStructure P t) (ht : 1 ≤ t)
    {ι : Type*} [Fintype ι] [DecidableEq ι] {c : (ι → Fin 2) → E}
    (hc : (fun v => P (c v)) ∈ NW.cubeOn ι)
    (hf : ∀ T : Finset ι, T.card = t + 1 → ∀ b : ι → Fin 2,
      (fun w : T → Fin 2 => c (faceMap T b w)) ∈ NE.cubeOn T) : c ∈ NE.cubeOn ι := by
  obtain ⟨ch, hch, hchc⟩ := hP.exists_lift_cubeOn hc
  obtain ⟨d, hd⟩ := hP.exists_vadd_fun (c := ch) (c' := c) hchc
  have hdeg : d ∈ (degreeNilspace A t ht).cubeOn ι := by
    refine Nilspace.mem_cubeOn_of_faces (isStep_degreeNilspace ht) fun T hT b => ?_
    rw [mem_degreeNilspace_cubeOn_iff]
    rcases Nat.lt_or_ge T.card (t + 1) with hlt | hge
    · exact IsDegreeLT.of_card_lt (by simpa using hlt) _
    · exact hP.isDegreeLT_of_vadd_cubeOn
        (Nilspace.comp_mem_cubeOn hch (IsDiscreteCubeMorphism.faceMap T b))
        (hf T (by omega) b) (fun w => hd _)
  have := hP.vadd_mem_cubeOn hch (mem_degreeNilspace_cubeOn_iff.1 hdeg)
  convert this using 1
  funext v
  exact (hd v).symm

end IsExtension

theorem isExtension_factorMap {X : Type*} {N : Nilspace X} {m : ℕ} (hk : N.IsStep (m + 1)) :
    IsExtension (N.StructureGroup m hk) (N.factor m) N.toCubeStructure (N.factorMap m)
      (m + 1) := by
  classical
  refine ⟨fun τ x => (Nilspace.factorMap_eq_iff.2 (Nilspace.StructureGroup.rel_vadd τ x)).symm,
    fun x y hxy => Nilspace.StructureGroup.exists_vadd_eq (Nilspace.factorMap_eq_iff.1 hxy),
    fun a b x h => Nilspace.StructureGroup.eq_of_vadd_eq h, fun n c d hc hd => ?_,
    fun n c c' d hc hc' hd => ?_, fun n c hc => ?_, fun n c hc => ⟨c, hc, rfl⟩⟩
  · exact Nilspace.mem_cubeOn_fin.1
      (Nilspace.vadd_mem_of_isDegreeLT (Nilspace.mem_cubeOn_fin.2 hc) hd)
  · have hrel : ∀ v, N.Rel m (c v) (c' v) := fun v => by
      rw [← hd v]
      exact Nilspace.StructureGroup.rel_vadd _ _
    have h := Nilspace.isDegreeLT_difference (hk := hk) (Nilspace.mem_cubeOn_fin.2 hc)
      (Nilspace.mem_cubeOn_fin.2 hc') hrel
    convert h using 1
    funext v
    exact (Nilspace.difference_eq (hd v)).symm
  · obtain ⟨c', hc', rfl⟩ := hc
    exact ⟨c', hc', fun v => rfl⟩

end B0063
