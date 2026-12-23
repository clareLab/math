module

public import B0075.Nilspace.Relation

@[expose] public section

namespace B0075

open Function Finset

theorem eq_of_support_eq {ι : Type*} [Fintype ι] {u v : ι → Fin 2} (h : support u = support v) :
    u = v := by
  funext i
  have := congrArg (i ∈ ·) h
  simp only [mem_support, eq_iff_iff] at this
  rcases fin_two_cases (u i) with hu | hu <;> rcases fin_two_cases (v i) with hv | hv <;>
    simp_all

theorem support_update_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → Fin 2) (j : ι) :
    support (Function.update v j 0) = (support v).erase j := by
  ext i
  by_cases hij : i = j
  · subst hij
    simp [mem_support]
  · simp [mem_support, hij]

theorem faceMap_support_one {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → Fin 2) :
    faceMap (support v) 0 1 = v := by
  funext i
  by_cases h : i ∈ support v
  · simp only [faceMap, h, dite_true, Pi.one_apply]
    exact (mem_support.1 h).symm
  · simp only [faceMap, h, dite_false, Pi.zero_apply]
    rw [mem_support] at h
    exact ((fin_two_cases _).resolve_right h).symm

theorem faceProjection_faceMap {ι : Type*} [DecidableEq ι] (T : Finset ι) (w : T → Fin 2) :
    faceProjection T (faceMap T 0 w) = faceMap T 0 w := by
  funext i
  by_cases h : i ∈ T <;> simp [faceProjection, faceMap, h]

namespace Nilspace

variable {X : Type*} {N : Nilspace X} {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem rel_one_of_rel_of_card {s : ℕ} (hι : Fintype.card ι = s + 1) {c₁ c₂ : (ι → Fin 2) → X}
    (h₁ : c₁ ∈ N.cubeOn ι) (h₂ : c₂ ∈ N.cubeOn ι) (h : ∀ v, v ≠ 1 → N.Rel s (c₁ v) (c₂ v)) :
    N.Rel s (c₁ 1) (c₂ 1) := by
  have hd : Function.update c₁ 1 (c₂ 1) ∈ N.cubeOn ι := by
    refine mem_of_rel hι.le h₂ (fun v => ?_)
    by_cases hv : v = 1
    · rw [hv, Function.update_self]
      exact Rel.refl _ _
    · rw [Function.update_of_ne hv]
      exact h v hv
  have := rel_of_eqOn hι h₁ hd (fun v hv => (Function.update_of_ne hv _ _).symm)
  rwa [Function.update_self] at this

omit [DecidableEq ι] in
theorem rel_one_of_rel {s : ℕ} (hι : s + 1 ≤ Fintype.card ι) {c₁ c₂ : (ι → Fin 2) → X}
    (h₁ : c₁ ∈ N.cubeOn ι) (h₂ : c₂ ∈ N.cubeOn ι) (h : ∀ v, v ≠ 1 → N.Rel s (c₁ v) (c₂ v)) :
    N.Rel s (c₁ 1) (c₂ 1) := by
  set j : Fin (s + 1) → ι := fun a => (Fintype.equivFin ι).symm (Fin.castLEEmb hι a)
  have hj : Injective j := (Fintype.equivFin ι).symm.injective.comp (Fin.castLEEmb hι).injective
  have hψ := IsCubeMorphism.extend hj (1 : ι → Fin 2)
  have := rel_one_of_rel_of_card (Fintype.card_fin _) (comp_mem_cubeOn h₁ hψ)
    (comp_mem_cubeOn h₂ hψ) (fun w hw => h _ (fun h0 => hw ((extend_one_eq_one_iff hj w).1 h0)))
  simp only [Function.comp_apply] at this
  rwa [(extend_one_eq_one_iff hj 1).2 rfl] at this

theorem exists_update_mem {s : ℕ} {l : (ι → Fin 2) → X} (hl : N.IsCorner l)
    {c : (ι → Fin 2) → X} (hc : c ∈ N.cubeOn ι) (h : ∀ v, v ≠ 1 → N.Rel s (l v) (c v)) :
    ∃ x, N.Rel s x (c 1) ∧ Function.update l 1 x ∈ N.cubeOn ι := by
  by_cases hn : Fintype.card ι ≤ s + 1
  · refine ⟨c 1, Rel.refl _ _, mem_of_rel hn hc (fun v => ?_)⟩
    by_cases hv : v = 1
    · rw [hv, Function.update_self]
      exact Rel.refl _ _
    · rw [Function.update_of_ne hv]
      exact h v hv
  · obtain ⟨c', hc', hcl⟩ := exists_completion hl
    refine ⟨c' 1, rel_one_of_rel (by omega) hc' hc (fun v hv => by rw [hcl v hv]; exact h v hv),
      ?_⟩
    convert hc' using 1
    funext v
    by_cases hv : v = 1
    · rw [hv, Function.update_self]
    · rw [Function.update_of_ne hv, hcl v hv]

theorem exists_lift_of_downward_closed {s : ℕ} (D : Finset (ι → Fin 2))
    (hD : ∀ u v, v ∈ D → (∀ i, u i = 1 → v i = 1) → u ∈ D) (b : (ι → Fin 2) → X)
    (hb : ∀ v ∈ D, ∃ c ∈ N.cubeOn ι, ∀ u, N.Rel s (b (faceProjection (support v) u)) (c u)) :
    ∃ a : (ι → Fin 2) → X, (∀ v ∈ D, N.Rel s (a v) (b v)) ∧
      ∀ v ∈ D, a ∘ faceProjection (support v) ∈ N.cubeOn ι := by
  classical
  induction D using Finset.strongInduction with
  | H D ih => ?_
  rcases D.eq_empty_or_nonempty with rfl | hne
  · exact ⟨b, fun v hv => absurd hv (Finset.notMem_empty v),
      fun v hv => absurd hv (Finset.notMem_empty v)⟩
  obtain ⟨ω, hω, hmax⟩ := Finset.exists_max_image D (fun v => (support v).card) hne
  have hle : ∀ v ∈ D, (∀ i, ω i = 1 → v i = 1) → v = ω := by
    intro v hv hωv
    have hsub : support ω ⊆ support v := fun i hi => mem_support.2 (hωv i (mem_support.1 hi))
    exact (eq_of_support_eq (Finset.eq_of_subset_of_card_le hsub (hmax v hv))).symm
  have hD'D : D.erase ω ⊂ D := Finset.erase_ssubset hω
  have hdown : ∀ u v, v ∈ D.erase ω → (∀ i, u i = 1 → v i = 1) → u ∈ D.erase ω := by
    intro u v hv huv
    rw [Finset.mem_erase] at hv ⊢
    refine ⟨fun hu => hv.1 ?_, hD u v hv.2 huv⟩
    rw [hu] at huv
    exact hle v hv.2 huv
  obtain ⟨a', ha'b, ha'c⟩ :=
    ih (D.erase ω) hD'D hdown (fun v hv => hb v (Finset.mem_of_mem_erase hv))
  have hfaceω : ∀ w : support ω → Fin 2, w ≠ 1 → faceMap (support ω) 0 w ∈ D.erase ω := by
    intro w hw
    rw [Finset.mem_erase]
    refine ⟨fun h => hw ?_, hD _ ω hω (fun i hi => ?_)⟩
    · exact faceMap_injective _ 0 (h.trans (faceMap_support_one ω).symm)
    · by_cases hiS : i ∈ support ω
      · exact mem_support.1 hiS
      · simp [faceMap, hiS] at hi
  have hcorner : N.IsCorner (fun w : support ω → Fin 2 => a' (faceMap (support ω) 0 w)) := by
    intro j
    have hj : Function.update ω j 0 ∈ D.erase ω := by
      rw [Finset.mem_erase]
      refine ⟨fun h => ?_, hD _ ω hω (fun i hi => ?_)⟩
      · have := congrFun h j
        rw [Function.update_self] at this
        have h1 := mem_support.1 j.2
        rw [← this] at h1
        exact zero_ne_one h1
      · by_cases hij : i = j
        · subst hij
          simp at hi
        · rwa [Function.update_of_ne hij] at hi
    have h := comp_mem_cubeOn (ha'c _ hj) (IsCubeMorphism.faceMap (support ω) 0)
    rw [support_update_zero] at h
    convert h using 1
    funext w
    simp only [Function.comp_apply]
    congr 1
    funext i
    by_cases hi : i ∈ support ω
    · by_cases hij : i = j
      · subst hij
        simp [faceMap, faceProjection]
      · have hij' : (⟨i, hi⟩ : support ω) ≠ j := fun h => hij (congrArg Subtype.val h)
        simp [faceMap, faceProjection, hi, hij, Function.update_of_ne hij']
    · simp [faceMap, faceProjection, hi]
  obtain ⟨c, hc, hcb⟩ := hb ω hω
  have hcS := comp_mem_cubeOn hc (IsCubeMorphism.faceMap (support ω) 0)
  obtain ⟨x, hx, hxc⟩ := exists_update_mem hcorner hcS (fun w hw => by
    have h1 := ha'b _ (hfaceω w hw)
    have h2 := hcb (faceMap (support ω) 0 w)
    rw [faceProjection_faceMap] at h2
    exact h1.trans h2)
  refine ⟨Function.update a' ω x, fun v hv => ?_, fun v hv => ?_⟩
  · by_cases hvω : v = ω
    · rw [hvω, Function.update_self]
      have h2 := hcb (faceMap (support ω) 0 1)
      rw [faceProjection_faceMap, faceMap_support_one] at h2
      simp only [Function.comp_apply, faceMap_support_one] at hx
      exact hx.trans h2.symm
    · rw [Function.update_of_ne hvω]
      exact ha'b v (Finset.mem_erase.2 ⟨hvω, hv⟩)
  · by_cases hvω : v = ω
    · rw [hvω]
      convert comp_mem_cubeOn hxc
        (IsCubeMorphism.reindex (Subtype.val : support ω → ι)) using 1
      funext u
      show Function.update a' ω x (faceProjection (support ω) u) =
        Function.update (fun w : support ω → Fin 2 => a' (faceMap (support ω) 0 w)) 1 x
          (fun j : support ω => u j)
      rw [faceProjection_eq_faceMap]
      by_cases hu : (fun j : support ω => u j) = 1
      · rw [hu, Function.update_self, faceMap_support_one, Function.update_self]
      · rw [Function.update_of_ne hu, Function.update_of_ne]
        intro h
        apply hu
        apply faceMap_injective (support ω) 0
        rw [h, faceMap_support_one]
    · have hv' : v ∈ D.erase ω := Finset.mem_erase.2 ⟨hvω, hv⟩
      convert ha'c v hv' using 1
      funext u
      simp only [Function.comp_apply]
      rw [Function.update_of_ne]
      intro h
      apply hvω
      refine hle v hv (fun i hi => ?_)
      have := congrFun h i
      rw [← this] at hi
      by_contra hvi
      have : i ∉ support v := fun h' => hvi (mem_support.1 h')
      simp [faceProjection, this] at hi

variable (N) in
def relSetoid (s : ℕ) : Setoid X where
  r := N.Rel s
  iseqv := ⟨Rel.refl s, Rel.symm, Rel.trans⟩

variable (N) in
def Factor (s : ℕ) : Type _ :=
  Quotient (N.relSetoid s)

variable (N) in
def factorMap (s : ℕ) (x : X) : N.Factor s :=
  Quotient.mk _ x

theorem factorMap_eq_iff {s : ℕ} {x y : X} : N.factorMap s x = N.factorMap s y ↔ N.Rel s x y :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

theorem factorMap_out {s : ℕ} (q : N.Factor s) : N.factorMap s (Quotient.out q) = q :=
  Quotient.out_eq q

theorem factor_corner_completion (s n : ℕ) (c : (Fin (n + 1) → Fin 2) → N.Factor s)
    (hc : ∀ i : Fin (n + 1), ∃ c' ∈ N.cube n,
      (fun w => c (Fin.insertNth i 0 w)) = N.factorMap s ∘ c') :
    ∃ c' : (Fin (n + 1) → Fin 2) → N.Factor s, (∃ c'' ∈ N.cube (n + 1),
      c' = N.factorMap s ∘ c'') ∧ ∀ v, v ≠ 1 → c' v = c v := by
  classical
  set b : (Fin (n + 1) → Fin 2) → X := fun v => Quotient.out (c v) with hbdef
  have hcb : ∀ v, N.factorMap s (b v) = c v := fun v => factorMap_out _
  obtain ⟨a, hab, hac⟩ := exists_lift_of_downward_closed (N := N) (s := s)
    (Finset.univ.filter fun v => v ≠ 1)
    (fun u v hv huv => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      rintro rfl
      exact hv (funext fun i => huv i rfl))
    b (fun v hv => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      obtain ⟨i, hi⟩ : ∃ i, v i = 0 := by
        by_contra h
        simp only [not_exists] at h
        exact hv (funext fun i => (fin_two_cases _).resolve_left (h i))
      obtain ⟨c', hc', hcc'⟩ := hc i
      have hφ : IsCubeMorphism (fun u : Fin (n + 1) → Fin 2 =>
          Fin.removeNth i (faceProjection (support v) u)) :=
        (IsCubeMorphism.of_forall fun j => Or.inr ⟨i.succAbove j, fun x => x,
          fun _ => rfl⟩).comp (IsCubeMorphism.faceProjection _)
      refine ⟨c' ∘ fun u => Fin.removeNth i (faceProjection (support v) u),
        comp_mem_cubeOn (mem_cubeOn_fin.2 hc') hφ, fun u => ?_⟩
      rw [← factorMap_eq_iff, hcb]
      have hmi : faceProjection (support v) u i = 0 := by
        simp [faceProjection, mem_support, hi]
      have := congrFun hcc' (Fin.removeNth i (faceProjection (support v) u))
      simp only [Function.comp_apply] at this ⊢
      rw [← this]
      congr 1
      funext j
      by_cases hj : j = i
      · subst hj
        simp [hmi]
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
        simp [Fin.removeNth])
  have hcorner : N.IsCorner a := by
    intro i
    have hv : Function.update (1 : Fin (n + 1) → Fin 2) i 0 ∈
        Finset.univ.filter fun v => v ≠ 1 := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro h
      have := congrFun h i
      simp at this
    convert hac _ hv using 1
    funext u
    simp only [Function.comp_apply]
    congr 1
    funext j
    by_cases hj : j = i
    · subst hj
      simp [faceProjection, mem_support]
    · simp [faceProjection, mem_support, hj]
  obtain ⟨c', hc', hca⟩ := exists_completion hcorner
  refine ⟨N.factorMap s ∘ c', ⟨c', mem_cubeOn_fin.1 hc', rfl⟩, fun v hv => ?_⟩
  simp only [Function.comp_apply]
  rw [hca v hv, ← hcb v, factorMap_eq_iff]
  exact hab v (by simpa using hv)

variable (N) in
def factor (s : ℕ) : Nilspace (N.Factor s) where
  cube n := {c | ∃ c' ∈ N.cube n, c = N.factorMap s ∘ c'}
  comp_mem := by
    rintro m n φ hφ _ ⟨c', hc', rfl⟩
    exact ⟨c' ∘ φ, N.comp_mem φ hφ c' hc', rfl⟩
  cube_zero := fun c => ⟨fun v => Quotient.out (c v), N.cube_zero _,
    by funext v; exact (factorMap_out _).symm⟩
  ergodic := fun c => ⟨fun v => Quotient.out (c v), N.ergodic _,
    by funext v; exact (factorMap_out _).symm⟩
  corner_completion := fun n c hc => by
    obtain ⟨c', hc', h⟩ := factor_corner_completion s n c hc
    exact ⟨c', hc', h⟩

theorem factor_isStep (s : ℕ) : (N.factor s).IsStep s := by
  rintro _ ⟨c₁, hc₁, rfl⟩ _ ⟨c₂, hc₂, rfl⟩ h
  funext v
  by_cases hv : v = 1
  · rw [hv]
    exact factorMap_eq_iff.2 (rel_one_of_rel_of_card (Fintype.card_fin _)
      (mem_cubeOn_fin.2 hc₁) (mem_cubeOn_fin.2 hc₂) (fun v hv => factorMap_eq_iff.1 (h v hv)))
  · exact h v hv

end Nilspace

end B0075
