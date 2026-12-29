module

public import B0063.Extension.Basic
public import B0058.Structure.Lifting

@[expose] public section

namespace B0063

open Finset Function B0058 B0058.Nilspace Nilspace

variable {W E A : Type*} [AddCommGroup A] [AddAction A E]

variable (A) in
noncomputable def actionDifference (x y : E) : A :=
  Classical.epsilon fun a : A => a +ᵥ x = y

theorem actionDifference_vadd {x y : E} (h : ∃ a : A, a +ᵥ x = y) :
    actionDifference A x y +ᵥ x = y :=
  Classical.epsilon_spec h

namespace IsExtension

variable {NW : Nilspace W} {NE : Nilspace E} {P : E → W} {t : ℕ}

theorem vadd_actionDifference (hP : IsExtension A NW NE.toCubeStructure P t) {x y : E}
    (hxy : P x = P y) : actionDifference A x y +ᵥ x = y :=
  actionDifference_vadd (hP.exists_vadd x y hxy)

theorem actionDifference_eq (hP : IsExtension A NW NE.toCubeStructure P t) {x y : E} {a : A}
    (h : a +ᵥ x = y) : actionDifference A x y = a :=
  hP.eq_of_vadd_eq _ _ x ((actionDifference_vadd ⟨a, h⟩).trans h.symm)

theorem actionDifference_trans (hP : IsExtension A NW NE.toCubeStructure P t) {x y z : E}
    (hxy : P x = P y) (hyz : P y = P z) :
    actionDifference A y z + actionDifference A x y = actionDifference A x z := by
  refine (hP.actionDifference_eq ?_).symm
  rw [add_vadd, hP.vadd_actionDifference hxy, hP.vadd_actionDifference hyz]

theorem actionDifference_vadd_right (hP : IsExtension A NW NE.toCubeStructure P t) {x y : E}
    (hxy : P x = P y) (a : A) : actionDifference A x (a +ᵥ y) = a + actionDifference A x y := by
  refine hP.actionDifference_eq ?_
  rw [add_vadd, hP.vadd_actionDifference hxy]

theorem isDegreeLT_actionDifference (hP : IsExtension A NW NE.toCubeStructure P t) {ι : Type*}
    [Fintype ι] {c c' : (ι → Fin 2) → E} (hc : c ∈ NE.cubeOn ι) (hc' : c' ∈ NE.cubeOn ι)
    (h : ∀ v, P (c v) = P (c' v)) :
    IsDegreeLT ι (t + 1) (fun v => actionDifference A (c v) (c' v)) :=
  hP.isDegreeLT_of_vadd_cubeOn hc hc' fun v => hP.vadd_actionDifference (h v)

end IsExtension

theorem concat_mem {X : Type*} {N : Nilspace X} {r : ℕ} {c₁ c₂ : (Fin (r + 1) → Fin 2) → X}
    (h₁ : c₁ ∈ N.cubeOn (Fin (r + 1))) (h₂ : c₂ ∈ N.cubeOn (Fin (r + 1)))
    (h : ∀ w, c₁ (Fin.snoc w 1) = c₂ (Fin.snoc w 0)) :
    (fun v => if v (Fin.last r) = 1 then c₂ (Fin.snoc (Fin.init v) 1)
      else c₁ (Fin.snoc (Fin.init v) 0)) ∈ N.cubeOn (Fin (r + 1)) := by
  have e : ∀ (v : Fin (r + 1) → Fin 2) (b : Fin 2),
      (Fin.snoc (Fin.init v) b : Fin (r + 1) → Fin 2) = Function.update v (Fin.last r) b := by
    intro v b
    conv_rhs => rw [← Fin.snoc_init_self v]
    rw [Fin.update_snoc_last]
  simp only [e]
  exact concat_mem_at (Fin.last r) h₁ h₂ fun v => by rw [← e, ← e]; exact h _

section Cocycle

variable {NW : Nilspace W} {NE : Nilspace E} {P : E → W} {t : ℕ}
  (hP : IsExtension A NW NE.toCubeStructure P t) {n : ℕ} {b : (Fin n → ℤ) → W}
  (L : (Fin n → ℤ) → (Fin (t + 1) → Fin n → ℤ) → (Fin (t + 1) → Fin 2) → E)

variable (A) in
noncomputable def extensionCocycle (g : (Fin n → ℤ) → E) (x : Fin n → ℤ)
    (h : Fin (t + 1) → Fin n → ℤ) : A :=
  mobius (fun v => actionDifference A (L x h v) (g (parallelepiped x h v))) univ

variable {L}
variable (hL : ∀ x h, L x h ∈ NE.cubeOn (Fin (t + 1)))
  (hLb : ∀ x h v, P (L x h v) = b (parallelepiped x h v))
  {g : (Fin n → ℤ) → E} (hg : ∀ x, P (g x) = b x)
include hP hL hLb hg

theorem extensionCocycle_eq_of_cube (x : Fin n → ℤ) (h : Fin (t + 1) → Fin n → ℤ)
    {c : (Fin (t + 1) → Fin 2) → E} (hc : c ∈ NE.cubeOn (Fin (t + 1)))
    (hcb : ∀ v, P (c v) = b (parallelepiped x h v)) :
    mobius (fun v => actionDifference A (c v) (g (parallelepiped x h v))) univ =
      extensionCocycle A L g x h := by
  have hr1 : ∀ v, P (c v) = P (L x h v) := fun v => (hcb v).trans (hLb x h v).symm
  have hr2 : ∀ v, P (L x h v) = P (g (parallelepiped x h v)) := fun v =>
    (hLb x h v).trans (hg _).symm
  have hsplit : (fun v => actionDifference A (c v) (g (parallelepiped x h v))) =
      fun v => actionDifference A (L x h v) (g (parallelepiped x h v)) +
        actionDifference A (c v) (L x h v) := by
    funext v
    exact (hP.actionDifference_trans (hr1 v) (hr2 v)).symm
  rw [hsplit, mobius_add]
  have h0 := mobius_univ_eq_zero (hP.isDegreeLT_actionDifference hc (hL x h) hr1) (by simp)
  rw [h0, add_zero]
  rfl

theorem extensionCocycle_comp_perm (x : Fin n → ℤ) (h : Fin (t + 1) → Fin n → ℤ)
    (σ : Equiv.Perm (Fin (t + 1))) :
    extensionCocycle A L g x (h ∘ σ) = extensionCocycle A L g x h := by
  have hc := comp_mem_cubeOn (hL x h) (IsDiscreteCubeMorphism.reindex σ.symm)
  rw [← extensionCocycle_eq_of_cube hP hL hLb hg x (h ∘ σ) hc (fun v => by
    simp only [Function.comp_apply]
    rw [hLb, parallelepiped_comp_equiv])]
  have : (fun v : Fin (t + 1) → Fin 2 => actionDifference A ((L x h ∘ fun v => v ∘ σ.symm) v)
      (g (parallelepiped x (h ∘ σ) v))) = fun v => (fun w => actionDifference A (L x h w)
        (g (parallelepiped x h w))) (v ∘ σ.symm) := by
    funext v
    simp only [Function.comp_apply]
    rw [parallelepiped_comp_equiv]
  rw [this]
  exact mobius_univ_comp_equiv σ
    (fun w => actionDifference A (L x h w) (g (parallelepiped x h w)))

theorem extensionCocycle_snoc_add (x : Fin n → ℤ) (h : Fin t → Fin n → ℤ) (a a' : Fin n → ℤ) :
    extensionCocycle A L g x (Fin.snoc h (a + a')) =
      extensionCocycle A L g x (Fin.snoc h a) +
        extensionCocycle A L g (x + a) (Fin.snoc h a') := by
  classical
  have hface : ∀ w : Fin t → Fin 2, P (L (x + a) (Fin.snoc h a') (Fin.snoc w 0)) =
      P (L x (Fin.snoc h a) (Fin.snoc w 1)) := by
    intro w
    rw [hLb, hLb, parallelepiped_snoc, parallelepiped_snoc]
    simp
  have hD : IsDegreeLT (Fin (t + 1)) (t + 1) (fun v : Fin (t + 1) → Fin 2 =>
      actionDifference A (L (x + a) (Fin.snoc h a') (Fin.snoc (Fin.init v) 0))
        (L x (Fin.snoc h a) (Fin.snoc (Fin.init v) 1))) :=
    (IsDegreeLT.of_card_lt (by simp) (fun w : Fin t → Fin 2 =>
      actionDifference A (L (x + a) (Fin.snoc h a') (Fin.snoc w 0))
        (L x (Fin.snoc h a) (Fin.snoc w 1)))).comp
      (IsDiscreteCubeMorphism.reindex Fin.castSucc)
  obtain ⟨c₂, hc₂def⟩ : ∃ c₂ : (Fin (t + 1) → Fin 2) → E, c₂ = fun v =>
      actionDifference A (L (x + a) (Fin.snoc h a') (Fin.snoc (Fin.init v) 0))
        (L x (Fin.snoc h a) (Fin.snoc (Fin.init v) 1)) +ᵥ L (x + a) (Fin.snoc h a') v :=
    ⟨_, rfl⟩
  have hc₂ : c₂ ∈ NE.cubeOn (Fin (t + 1)) := by
    rw [hc₂def]
    exact hP.vadd_mem_cubeOn (hL (x + a) (Fin.snoc h a')) hD
  have hc₂0 : ∀ w, L x (Fin.snoc h a) (Fin.snoc w 1) = c₂ (Fin.snoc w 0) := by
    intro w
    rw [hc₂def]
    simp only [Fin.init_snoc]
    rw [hP.vadd_actionDifference (hface w)]
  have hc₂b : ∀ v, P (c₂ v) = b (parallelepiped (x + a) (Fin.snoc h a') v) := by
    intro v
    rw [← hLb (x + a) (Fin.snoc h a') v, hc₂def]
    exact hP.map_vadd _ _
  have hcat := concat_mem (hL x (Fin.snoc h a)) hc₂ hc₂0
  obtain ⟨G, hGdef⟩ : ∃ G : (Fin (t + 1) → Fin 2) → E, G = fun v =>
      if v (Fin.last t) = 1 then c₂ (Fin.snoc (Fin.init v) 1)
      else L x (Fin.snoc h a) (Fin.snoc (Fin.init v) 0) := ⟨_, rfl⟩
  rw [← hGdef] at hcat
  have hGs : ∀ w s, G (Fin.snoc w s) =
      if s = 1 then c₂ (Fin.snoc w 1) else L x (Fin.snoc h a) (Fin.snoc w 0) := by
    intro w s
    rw [hGdef]
    simp
  have hGb : ∀ v, P (G v) = b (parallelepiped x (Fin.snoc h (a + a')) v) := by
    intro v
    rw [← Fin.snoc_init_self v, hGs]
    rcases fin_two_cases (v (Fin.last t)) with h0 | h0
    · rw [h0, ite_eq_right (show ¬ ((0 : Fin 2) = 1) by decide), hLb, parallelepiped_snoc,
        parallelepiped_snoc]
      simp
    · rw [h0, ite_eq_left (show (1 : Fin 2) = 1 from rfl), hc₂b, parallelepiped_snoc,
        parallelepiped_snoc]
      simp [add_assoc]
  have e1 : extensionCocycle A L g x (Fin.snoc h (a + a')) =
      mobius (fun w => actionDifference A (c₂ (Fin.snoc w 1))
        (g (parallelepiped (x + (a + a')) h w))) univ -
      mobius (fun w => actionDifference A (L x (Fin.snoc h a) (Fin.snoc w 0))
        (g (parallelepiped x h w))) univ := by
    rw [← extensionCocycle_eq_of_cube hP hL hLb hg x (Fin.snoc h (a + a')) hcat hGb,
      mobius_univ_snoc]
    congr 2 <;> funext w <;> simp [hGs, parallelepiped_snoc]
  have e2 : extensionCocycle A L g x (Fin.snoc h a) =
      mobius (fun w => actionDifference A (L x (Fin.snoc h a) (Fin.snoc w 1))
        (g (parallelepiped (x + a) h w))) univ -
      mobius (fun w => actionDifference A (L x (Fin.snoc h a) (Fin.snoc w 0))
        (g (parallelepiped x h w))) univ := by
    rw [extensionCocycle, mobius_univ_snoc]
    congr 2 <;> funext w <;> simp [parallelepiped_snoc]
  have e3 : extensionCocycle A L g (x + a) (Fin.snoc h a') =
      mobius (fun w => actionDifference A (c₂ (Fin.snoc w 1))
        (g (parallelepiped (x + (a + a')) h w))) univ -
      mobius (fun w => actionDifference A (L x (Fin.snoc h a) (Fin.snoc w 1))
        (g (parallelepiped (x + a) h w))) univ := by
    rw [← extensionCocycle_eq_of_cube hP hL hLb hg (x + a) (Fin.snoc h a') hc₂ hc₂b,
      mobius_univ_snoc]
    congr 2 <;> funext w <;> simp [parallelepiped_snoc, hc₂0, add_assoc]
  rw [e1, e2, e3]
  abel

omit hL in
theorem extensionCocycle_vadd (φ : (Fin n → ℤ) → A) (x : Fin n → ℤ)
    (h : Fin (t + 1) → Fin n → ℤ) :
    extensionCocycle A L (fun y => φ y +ᵥ g y) x h =
      extensionCocycle A L g x h + iteratedDiff h φ x := by
  have hr : ∀ v, P (L x h v) = P (g (parallelepiped x h v)) := fun v =>
    (hLb x h v).trans (hg _).symm
  unfold extensionCocycle iteratedDiff
  simp only [hP.actionDifference_vadd_right (hr _)]
  rw [mobius_add, add_comm]

theorem isPolynomialMap_of_extensionCocycle (ht : 1 ≤ t) (hb : NW.IsPolynomialMap b)
    (h0 : ∀ x h, extensionCocycle A L g x h = 0) : NE.IsPolynomialMap g := by
  classical
  have hcube : ∀ (x : Fin n → ℤ) (h : Fin (t + 1) → Fin n → ℤ),
      (fun v => g (parallelepiped x h v)) ∈ NE.cubeOn (Fin (t + 1)) := by
    intro x h
    have hr : ∀ v, P (L x h v) = P (g (parallelepiped x h v)) := fun v =>
      (hLb x h v).trans (hg _).symm
    have hd : IsDegreeLT (Fin (t + 1)) (t + 1)
        (fun v => actionDifference A (L x h v) (g (parallelepiped x h v))) := by
      rw [isDegreeLT_iff]
      intro S hS
      have hcard : S.card = Fintype.card (Fin (t + 1)) :=
        le_antisymm (Finset.card_le_univ S) (by simpa using hS)
      rw [Finset.eq_univ_of_card S hcard]
      exact h0 x h
    have := hP.vadd_mem_cubeOn (hL x h) hd
    convert this using 1
    funext v
    exact (hP.vadd_actionDifference (hr v)).symm
  intro m x h
  rw [← mem_cubeOn_fin]
  refine hP.mem_cubeOn_of_faces ht ?_ fun T hT b' => ?_
  · have := hb.mem_cubeOn x h
    convert this using 1
    funext v
    exact hg _
  · show (fun w : T → Fin 2 => g (parallelepiped x h (faceMap T b' w))) ∈ NE.cubeOn T
    simp only [parallelepiped_faceMap]
    set e : Fin (t + 1) ≃ T := (Fintype.equivFinOfCardEq (by simpa using hT)).symm
    have h2 := hcube (x + ∑ i ∈ Tᶜ, ((b' i : ℕ) : ℤ) • h i) ((fun s : T => h s) ∘ e)
    rw [← mem_cubeOn_equiv e]
    convert h2 using 1
    funext v
    simp only [parallelepiped_comp_equiv]

end Cocycle

theorem IsExtension.exists_lift_polynomialMap {NW : Nilspace W} {NE : Nilspace E} {P : E → W}
    {t : ℕ} (hP : IsExtension A NW NE.toCubeStructure P t) (ht : 1 ≤ t) {n : ℕ}
    {b : (Fin n → ℤ) → W} (hb : NW.IsPolynomialMap b) :
    ∃ g : (Fin n → ℤ) → E, NE.IsPolynomialMap g ∧ ∀ x, P (g x) = b x := by
  classical
  have hlift : ∀ (x : Fin n → ℤ) (h : Fin (t + 1) → Fin n → ℤ),
      ∃ c ∈ NE.cubeOn (Fin (t + 1)), ∀ v, P (c v) = b (parallelepiped x h v) := fun x h =>
    hP.exists_lift_cubeOn (hb.mem_cubeOn x h)
  choose L hL hLb using hlift
  choose g₀ hg₀' using fun x => hP.surjective (b x)
  have hg₀ : ∀ x, P (g₀ x) = b x := hg₀'
  have hupd : ∀ (H : Fin (t + 1) → Fin n → ℤ) (l : Fin (t + 1)) (c : Fin n → ℤ),
      Function.update H l c ∘ Equiv.swap l (Fin.last t) =
        Fin.snoc (Fin.init (H ∘ Equiv.swap l (Fin.last t))) c := by
    intro H l c
    funext k
    refine Fin.lastCases ?_ (fun q => ?_) k
    · simp [Equiv.swap_apply_right]
    · simp only [Function.comp_apply, Fin.snoc_castSucc, Fin.init]
      by_cases hq : q.castSucc = l
      · rw [hq, Equiv.swap_apply_left]
        rw [Function.update_of_ne]
        intro h'
        rw [← h'] at hq
        exact Fin.castSucc_ne_last q hq
      · rw [Equiv.swap_apply_of_ne_of_ne hq (Fin.castSucc_ne_last q)]
        rw [Function.update_of_ne hq]
  have hupdate_add : ∀ g : (Fin n → ℤ) → E, (∀ x, P (g x) = b x) →
      ∀ x (H : Fin (t + 1) → Fin n → ℤ) (l : Fin (t + 1)) (c c' : Fin n → ℤ),
        extensionCocycle A L g x (Function.update H l (c + c')) =
          extensionCocycle A L g x (Function.update H l c) +
            extensionCocycle A L g (x + c) (Function.update H l c') := by
    intro g hg x H l c c'
    have hp : ∀ y d, extensionCocycle A L g y (Function.update H l d) =
        extensionCocycle A L g y (Fin.snoc (Fin.init (H ∘ Equiv.swap l (Fin.last t))) d) := by
      intro y d
      rw [← hupd, extensionCocycle_comp_perm hP hL hLb hg]
    rw [hp, hp, hp, extensionCocycle_snoc_add hP hL hLb hg]
  set δ : (Fin (t + 1) → Fin n) → (Fin n → ℤ) → A :=
    fun j x => -extensionCocycle A L g₀ x (fun l => unitVector (j l)) with hδ
  have hδsym : ∀ j (σ : Equiv.Perm (Fin (t + 1))), δ (j ∘ σ) = δ j := by
    intro j σ
    funext x
    simp only [hδ]
    exact congrArg Neg.neg
      (extensionCocycle_comp_perm hP hL hLb hg₀ x (fun l => unitVector (j l)) σ)
  have hδcomp : ∀ j l i, fwdDiff (unitVector i) (δ j) =
      fwdDiff (unitVector (j l)) (δ (Function.update j l i)) := by
    intro j l i
    funext x
    have hH : (fun l' => unitVector (Function.update j l i l')) =
        Function.update (fun l' => unitVector (j l')) l (unitVector i) := by
      funext l'
      by_cases hl' : l' = l
      · subst hl'
        simp
      · simp [Function.update_of_ne hl']
    have hself : Function.update (fun l' => unitVector (j l')) l (unitVector (j l)) =
        fun l' => unitVector (j l') := by
      simp
    have h1 := hupdate_add g₀ hg₀ x (fun l' => unitVector (j l')) l (unitVector (j l))
      (unitVector i)
    have h2 := hupdate_add g₀ hg₀ x (fun l' => unitVector (j l')) l (unitVector i)
      (unitVector (j l))
    rw [add_comm (unitVector i) (unitVector (j l))] at h2
    rw [hself] at h1 h2
    have key := h1.symm.trans h2
    simp only [fwdDiff, hδ, hH]
    rw [show extensionCocycle A L g₀ (x + unitVector i) (fun l' => unitVector (j l')) =
        extensionCocycle A L g₀ x (fun l' => unitVector (j l')) +
          extensionCocycle A L g₀ (x + unitVector (j l))
            (Function.update (fun l' => unitVector (j l')) l (unitVector i)) -
          extensionCocycle A L g₀ x
            (Function.update (fun l' => unitVector (j l')) l (unitVector i)) by
      rw [key]
      abel]
    abel
  obtain ⟨φ, hφ⟩ := exists_iteratedDiff_eq (t + 1) δ hδsym hδcomp
  set g : (Fin n → ℤ) → E := fun x => φ x +ᵥ g₀ x with hgdef
  have hg : ∀ x, P (g x) = b x := by
    intro x
    rw [← hg₀ x]
    exact hP.map_vadd _ _
  have hzero : ∀ x h, extensionCocycle A L g x h = 0 := by
    refine cocycle_eq_zero (r := t) (extensionCocycle A L g)
      (extensionCocycle_comp_perm hP hL hLb hg) (extensionCocycle_snoc_add hP hL hLb hg)
      (fun x j => ?_)
    rw [hgdef, extensionCocycle_vadd hP hLb hg₀, hφ]
    simp [hδ]
  exact ⟨g, isPolynomialMap_of_extensionCocycle hP hL hLb hg ht hb hzero, hg⟩

end B0063
