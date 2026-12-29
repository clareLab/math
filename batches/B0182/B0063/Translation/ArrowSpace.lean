module

public import B0063.Extension.Block
public import B0063.Extension.Lifting
public import B0063.Filtered.AdaptedBasis

@[expose] public section

namespace B0063

open Finset Function B0058 B0058.Nilspace Nilspace

theorem IsDiscreteCubeMorphism.sumElim_comp {α κ μ : Type*} [Fintype α] [Fintype κ]
    {φ : (κ → Fin 2) → μ → Fin 2} (hφ : IsDiscreteCubeMorphism φ) :
    IsDiscreteCubeMorphism (fun v : α ⊕ κ → Fin 2 =>
      (Sum.elim (fun a => v (Sum.inl a)) (φ (fun b => v (Sum.inr b))) : α ⊕ μ → Fin 2)) := by
  classical
  obtain ⟨M, t, hM⟩ := hφ
  refine IsDiscreteCubeMorphism.of_coord fun l => ?_
  rcases l with a | i
  · refine ⟨fun x => if x = Sum.inl a then 1 else 0, 0, fun v => ?_⟩
    simp
  · refine ⟨Sum.elim (fun _ => 0) (M i), t i, fun v => ?_⟩
    simp [Fintype.sum_sum_type, hM]

variable {Y A A₀ : Type*} [AddCommGroup A] [AddCommGroup A₀] [AddAction A₀ Y]

abbrev ArrowPair (P : Y → A) (g : A) : Type _ :=
  {q : Y × Y // P q.2 = P q.1 + g}

variable (A₀) in
def arrowSetoid (P : Y → A) (g : A) : Setoid (ArrowPair P g) where
  r q q' := ∃ a : A₀, q'.1.1 = a +ᵥ q.1.1 ∧ q'.1.2 = a +ᵥ q.1.2
  iseqv := ⟨fun q => ⟨0, by simp, by simp⟩, fun ⟨a, h1, h2⟩ => ⟨-a, by rw [h1, neg_vadd_vadd],
    by rw [h2, neg_vadd_vadd]⟩, fun ⟨a, h1, h2⟩ ⟨b, h3, h4⟩ => ⟨b + a, by rw [h3, h1, add_vadd],
    by rw [h4, h2, add_vadd]⟩⟩

variable (A₀) in
abbrev ArrowSpace (P : Y → A) (g : A) : Type _ :=
  Quotient (arrowSetoid A₀ P g)

variable {G : ℕ → AddSubgroup A} {hG : IsFiltration G} {NY : Nilspace Y} {P : Y → A} {k : ℕ}
  {g : A}

def arrowClass (q : ArrowPair P g) : ArrowSpace A₀ P g :=
  Quotient.mk _ q

theorem arrowClass_eq_iff {q q' : ArrowPair P g} :
    (arrowClass q : ArrowSpace A₀ P g) = arrowClass q' ↔
      ∃ a : A₀, q'.1.1 = a +ᵥ q.1.1 ∧ q'.1.2 = a +ᵥ q.1.2 :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

theorem arrowClass_surjective : Surjective (arrowClass : ArrowPair P g → ArrowSpace A₀ P g) :=
  fun q => Quotient.exists_rep q |>.imp fun _ h => h

variable (hP : IsExtension A₀ (Nilspace.ofFiltration G hG) NY.toCubeStructure P k)

def arrowBase : ArrowSpace A₀ P g → A :=
  Quotient.lift (fun q : ArrowPair P g => P q.1.1) (fun q q' ⟨a, h1, _⟩ => by
    show P q.1.1 = P q'.1.1
    rw [h1, hP.map_vadd])

theorem arrowBase_arrowClass (q : ArrowPair P g) : arrowBase hP (arrowClass q) = P q.1.1 :=
  rfl

def arrowShift (a : A₀) (q : ArrowPair P g) : ArrowPair P g :=
  ⟨(q.1.1, a +ᵥ q.1.2), by rw [hP.map_vadd]; exact q.2⟩

@[instance_reducible]
def arrowAction : AddAction A₀ (ArrowSpace A₀ P g) where
  vadd a := Quotient.lift (fun q => arrowClass (arrowShift hP a q)) (fun q q' ⟨b, h1, h2⟩ => by
    refine arrowClass_eq_iff.2 ⟨b, h1, ?_⟩
    show a +ᵥ q'.1.2 = b +ᵥ a +ᵥ q.1.2
    rw [h2, vadd_comm])
  zero_vadd x := by
    obtain ⟨q, rfl⟩ := arrowClass_surjective x
    exact congrArg arrowClass (Subtype.ext (Prod.ext rfl (zero_vadd A₀ _)))
  add_vadd a b x := by
    obtain ⟨q, rfl⟩ := arrowClass_surjective x
    exact congrArg arrowClass (Subtype.ext (Prod.ext rfl (add_vadd a b _)))

variable (ℓ : ℕ) in
def arrowCubes : CubeStructure (ArrowSpace A₀ P g) where
  cube n := {c | ∃ (c₁ c₂ : (Fin n → Fin 2) → Y) (h : ∀ v, P (c₂ v) = P (c₁ v) + g),
    arrow (α := Fin ℓ) c₁ c₂ ∈ NY.cubeOn (Fin ℓ ⊕ Fin n) ∧
      ∀ v, c v = arrowClass ⟨(c₁ v, c₂ v), h v⟩}

include hP in
theorem exists_arrow_lift (hk : 1 ≤ k) {ℓ : ℕ} (hg : g ∈ G ℓ) {β : Type*} [Fintype β]
    [DecidableEq β] {c : (β → Fin 2) → Y} (hc : c ∈ NY.cubeOn β) :
    ∃ c' : (β → Fin 2) → Y, (∀ v, P (c' v) = P (c v) + g) ∧
      arrow (α := Fin ℓ) c c' ∈ NY.cubeOn (Fin ℓ ⊕ β) := by
  classical
  have hPc : IsHostKraCube G (fun v => P (c v)) :=
    (mem_cubeOn_ofFiltration_iff hG).1 (hP.map_mem_cubeOn hc)
  have hQ : arrow (α := Fin ℓ) (fun v => P (c v)) (fun v => P (c v) + g) ∈
      (Nilspace.ofFiltration G hG).cubeOn (Fin ℓ ⊕ β) :=
    (mem_cubeOn_ofFiltration_iff hG).2 (hPc.arrow_add hG.antitone (by simpa using hg))
  obtain ⟨C, hC, hCP⟩ := hP.exists_lift_cubeOn hQ
  set e : (Fin ℓ ⊕ β → Fin 2) → A₀ :=
    fun v => actionDifference A₀ (c (fun b => v (Sum.inr b))) (C v) with he
  have hface : ∀ a, IsDegreeLT (Fin ℓ ⊕ β) (k + 1)
      (fun v => e (Function.update v (Sum.inl a) 0)) := by
    intro a
    have h1 : (fun v : Fin ℓ ⊕ β → Fin 2 =>
        c (fun b => Function.update v (Sum.inl a) 0 (Sum.inr b))) ∈ NY.cubeOn (Fin ℓ ⊕ β) := by
      have := comp_mem_cubeOn hc (IsDiscreteCubeMorphism.reindex (Sum.inr : β → Fin ℓ ⊕ β))
      convert this using 1
      funext v
      simp [Function.comp_def]
    have h2 := comp_mem_cubeOn hC (IsDiscreteCubeMorphism.update (Sum.inl a) 0)
    exact hP.isDegreeLT_actionDifference h1 h2 (fun v => by
      rw [hCP, arrow_of_not (fun h' => by simpa using h' a)])
  obtain ⟨ê, hê, hêe⟩ := exists_isDegreeLT_extend hk e hface
  refine ⟨fun y => (-ê (Sum.elim (fun _ => 1) y)) +ᵥ C (Sum.elim (fun _ => 1) y),
    fun y => ?_, ?_⟩
  · rw [hP.map_vadd, hCP, arrow_of_forall (fun _ => rfl)]
    rfl
  · have hcube := hP.vadd_mem_cubeOn hC hê.neg
    convert hcube using 1
    funext v
    by_cases hv : ∀ a, v (Sum.inl a) = 1
    · rw [arrow_of_forall hv]
      rw [sumElim_eq_of_forall hv]
    · rw [arrow_of_not hv, hêe v hv]
      have hPv : P (c (fun b => v (Sum.inr b))) = P (C v) := by rw [hCP, arrow_of_not hv]
      have h := hP.vadd_actionDifference hPv
      rw [← h, neg_vadd_vadd]

include hP in
theorem arrow_mem_of_card_le (hk : 1 ≤ k) {ℓ : ℕ} (hg : g ∈ G ℓ) {β : Type*} [Fintype β]
    [DecidableEq β] (hcard : ℓ + Fintype.card β ≤ k) {c₁ c₂ : (β → Fin 2) → Y}
    (hc₁ : c₁ ∈ NY.cubeOn β) (h : ∀ v, P (c₂ v) = P (c₁ v) + g) :
    arrow (α := Fin ℓ) c₁ c₂ ∈ NY.cubeOn (Fin ℓ ⊕ β) := by
  classical
  obtain ⟨c', hc'P, hc'⟩ := exists_arrow_lift hP hk hg hc₁
  obtain ⟨d, hd⟩ := hP.exists_vadd_fun (c := c') (c' := c₂) (fun v => by rw [hc'P, h])
  have hD := hP.vadd_mem_cubeOn hc' (d := fun u => if ∀ a, u (Sum.inl a) = 1 then
    d (fun b => u (Sum.inr b)) else 0) (IsDegreeLT.of_card_lt (by simp; omega) _)
  convert hD using 1
  funext u
  by_cases hu : ∀ a, u (Sum.inl a) = 1
  · rw [arrow_of_forall hu, arrow_of_forall hu, ite_eq_left hu, hd]
  · rw [arrow_of_not hu, arrow_of_not hu, ite_eq_right hu, zero_vadd]

theorem mem_cubeOn_of_arrow {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {β : Type*} [Fintype β] [DecidableEq β]
    {c₁ c₂ : (β → Fin 2) → Y} (h : arrow (α := Fin ℓ) c₁ c₂ ∈ NY.cubeOn (Fin ℓ ⊕ β)) :
    c₁ ∈ NY.cubeOn β := by
  have hφ : IsDiscreteCubeMorphism (fun y : β → Fin 2 =>
      (Sum.elim (fun _ => 0) y : Fin ℓ ⊕ β → Fin 2)) :=
    IsDiscreteCubeMorphism.of_forall fun j => by
      rcases j with a | b
      · exact Or.inl ⟨0, fun _ => rfl⟩
      · exact Or.inr ⟨b, fun x => x, fun _ => rfl⟩
  convert comp_mem_cubeOn h hφ using 1
  funext y
  simp only [Function.comp_apply]
  rw [arrow_of_not (fun h' => by simpa using h' ⟨0, by omega⟩)]
  rfl

theorem arrowClass_vadd (a : A₀) (q : ArrowPair P g) :
    (letI := arrowAction (g := g) hP; a +ᵥ (arrowClass q : ArrowSpace A₀ P g)) =
      arrowClass (arrowShift hP a q) :=
  rfl

theorem isExtension_arrowSpace (hk : 1 ≤ k) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓk : ℓ ≤ k) (hg : g ∈ G ℓ) :
    @IsExtension A (ArrowSpace A₀ P g) A₀ _ (arrowAction hP) (Nilspace.ofFiltration G hG)
      (arrowCubes (NY := NY) ℓ) (arrowBase hP) (k - ℓ) := by
  classical
  let _ := arrowAction (g := g) hP
  have hdeg : k + 1 - Fintype.card (Fin ℓ) = k - ℓ + 1 := by rw [Fintype.card_fin]; omega
  refine ⟨fun a x => ?_, fun x y hxy => ?_, fun a b x h => ?_, fun n c d hc hd => ?_,
    fun n c c' d hc hc' hd => ?_, fun n c hc => ?_, fun n c hc => ?_⟩
  · obtain ⟨q, rfl⟩ := arrowClass_surjective x
    rfl
  · obtain ⟨q, rfl⟩ := arrowClass_surjective x
    obtain ⟨q', rfl⟩ := arrowClass_surjective y
    have h1 : P q.1.1 = P q'.1.1 := hxy
    obtain ⟨b, hb⟩ := hP.exists_vadd _ _ h1
    have h2 : P q.1.2 = P (-b +ᵥ q'.1.2) := by rw [hP.map_vadd, q.2, q'.2, h1]
    obtain ⟨a, ha⟩ := hP.exists_vadd _ _ h2
    refine ⟨a, ?_⟩
    rw [arrowClass_vadd]
    refine arrowClass_eq_iff.2 ⟨b, hb.symm, ?_⟩
    show q'.1.2 = b +ᵥ a +ᵥ q.1.2
    rw [ha, vadd_neg_vadd]
  · obtain ⟨q, rfl⟩ := arrowClass_surjective x
    rw [arrowClass_vadd, arrowClass_vadd] at h
    obtain ⟨c, h1, h2⟩ := arrowClass_eq_iff.1 h
    change q.1.1 = c +ᵥ q.1.1 at h1
    change b +ᵥ q.1.2 = c +ᵥ a +ᵥ q.1.2 at h2
    have hc : c = 0 := hP.eq_of_vadd_eq c 0 q.1.1 (by rw [zero_vadd]; exact h1.symm)
    rw [hc, zero_vadd] at h2
    exact hP.eq_of_vadd_eq a b q.1.2 h2.symm
  · obtain ⟨c₁, c₂, h, harr, hcv⟩ := hc
    refine ⟨c₁, fun v => d v +ᵥ c₂ v, fun v => by rw [hP.map_vadd]; exact h v, ?_, fun v => ?_⟩
    · have hD := IsDegreeLT.ite_block (α := Fin ℓ) (β := Fin n) (r := k + 1) (h := d)
          (by rw [Fintype.card_fin]; omega) (by rw [hdeg]; exact hd)
      convert hP.vadd_mem_cubeOn harr hD using 1
      funext u
      by_cases hu : ∀ a, u (Sum.inl a) = 1
      · rw [arrow_of_forall hu, arrow_of_forall hu, ite_eq_left hu]
      · rw [arrow_of_not hu, arrow_of_not hu, ite_eq_right hu, zero_vadd]
    · show d v +ᵥ c v = _
      rw [hcv v]
      rfl
  · obtain ⟨c₁, c₂, h, harr, hcv⟩ := hc
    obtain ⟨c₁', c₂', h', harr', hcv'⟩ := hc'
    have hrel : ∀ v, ∃ b : A₀, c₁' v = b +ᵥ c₁ v ∧ c₂' v = b +ᵥ d v +ᵥ c₂ v := fun v => by
      have := hd v
      rw [hcv v, hcv' v, arrowClass_vadd] at this
      exact arrowClass_eq_iff.1 this
    choose b hb1 hb2 using hrel
    have hc₁ := mem_cubeOn_of_arrow hℓ harr
    have hc₁' := mem_cubeOn_of_arrow hℓ harr'
    have hbdeg : IsDegreeLT (Fin n) (k + 1) b :=
      hP.isDegreeLT_of_vadd_cubeOn hc₁ hc₁' (fun v => (hb1 v).symm)
    have hsum : IsDegreeLT (Fin ℓ ⊕ Fin n) (k + 1) (fun u => b (fun j => u (Sum.inr j)) +
        (if ∀ a, u (Sum.inl a) = 1 then d (fun j => u (Sum.inr j)) else 0)) :=
      hP.isDegreeLT_of_vadd_cubeOn harr harr' (fun u => by
        by_cases hu : ∀ a, u (Sum.inl a) = 1
        · rw [arrow_of_forall hu, arrow_of_forall hu, ite_eq_left hu, hb2, add_vadd]
        · rw [arrow_of_not hu, arrow_of_not hu, ite_eq_right hu, add_zero, hb1])
    have hB : IsDegreeLT (Fin ℓ ⊕ Fin n) (k + 1) (fun u => b (fun j => u (Sum.inr j))) :=
      hbdeg.comp (IsDiscreteCubeMorphism.reindex Sum.inr)
    have hdiff := hsum.sub hB
    have := isDegreeLT_of_ite_block (h := d) (by
      convert hdiff using 1
      funext u
      simp)
    rwa [hdeg] at this
  · obtain ⟨c', hc', hc'c⟩ := hP.exists_lift n c hc
    obtain ⟨c'', hc''P, harr⟩ := exists_arrow_lift hP hk hg (mem_cubeOn_fin.2 hc')
    exact ⟨fun v => arrowClass ⟨(c' v, c'' v), hc''P v⟩, ⟨c', c'', hc''P, harr, fun v => rfl⟩,
      fun v => hc'c v⟩
  · obtain ⟨c₁, c₂, h, harr, hcv⟩ := hc
    have := hP.map_mem n c₁ (mem_cubeOn_fin.1 (mem_cubeOn_of_arrow hℓ harr))
    convert this using 1
    funext v
    rw [hcv v]
    rfl

theorem arrowCubes_comp {ℓ : ℕ} {m n : ℕ} (φ : (Fin m → Fin 2) → Fin n → Fin 2)
    (hφ : IsDiscreteCubeMorphism φ) (c : (Fin n → Fin 2) → ArrowSpace A₀ P g)
    (hc : c ∈ (arrowCubes (NY := NY) ℓ).cube n) : c ∘ φ ∈ (arrowCubes (NY := NY) ℓ).cube m := by
  obtain ⟨c₁, c₂, h, harr, hcv⟩ := hc
  refine ⟨c₁ ∘ φ, c₂ ∘ φ, fun v => h (φ v), ?_, fun v => hcv (φ v)⟩
  have := comp_mem_cubeOn harr
    (IsDiscreteCubeMorphism.sumElim_comp (α := Fin ℓ) (hφ))
  convert this using 1
  funext u
  simp only [Function.comp_apply]
  by_cases hu : ∀ a, u (Sum.inl a) = 1
  · rw [arrow_of_forall hu, arrow_of_forall (by simpa using hu)]
    rfl
  · rw [arrow_of_not hu, arrow_of_not (by simpa using hu)]
    rfl

include hP in
theorem arrowCubes_mem_of_card_le (hk : 1 ≤ k) {ℓ : ℕ} (hg : g ∈ G ℓ) {n : ℕ} (hn : ℓ + n ≤ k)
    (c : (Fin n → Fin 2) → ArrowSpace A₀ P g) (hn1 : n ≤ 1) :
    c ∈ (arrowCubes (NY := NY) ℓ).cube n := by
  classical
  refine ⟨fun v => (c v).out.1.1, fun v => (c v).out.1.2, fun v => (c v).out.2, ?_,
    fun v => (Quotient.out_eq (c v)).symm⟩
  exact arrow_mem_of_card_le hP hk hg (by rw [Fintype.card_fin]; exact hn)
    (mem_cubeOn_of_card_le_one (by rw [Fintype.card_fin]; exact hn1) _)
    (fun v => (c v).out.2)

def arrowNilspace (hk : 1 ≤ k) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓk : ℓ + 1 ≤ k) (hg : g ∈ G ℓ) :
    Nilspace (ArrowSpace A₀ P g) :=
  let _ := arrowAction (g := g) hP
  Nilspace.ofExtension (isExtension_arrowSpace hP hk hℓ (by omega) hg) (by omega)
    (fun φ hφ c hc => arrowCubes_comp φ hφ c hc)
    (fun c => arrowCubes_mem_of_card_le hP hk hg (by omega) c le_rfl)

theorem isExtension_arrowNilspace (hk : 1 ≤ k) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓk : ℓ + 1 ≤ k)
    (hg : g ∈ G ℓ) :
    @IsExtension A (ArrowSpace A₀ P g) A₀ _ (arrowAction hP) (Nilspace.ofFiltration G hG)
      (arrowNilspace hP hk hℓ hℓk hg).toCubeStructure (arrowBase hP) (k - ℓ) :=
  isExtension_arrowSpace hP hk hℓ (by omega) hg

theorem isStep_arrowNilspace (hk : 1 ≤ k) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓk : ℓ + 1 ≤ k)
    (hg : g ∈ G ℓ) (hGk : G (k + 1) = ⊥) : (arrowNilspace hP hk hℓ hℓk hg).IsStep k :=
  let _ := arrowAction (g := g) hP
  (isExtension_arrowNilspace hP hk hℓ hℓk hg).isStep (isStep_ofFiltration hG hGk) (by omega)

end B0063
