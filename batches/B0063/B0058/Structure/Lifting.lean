module

public import B0058.Structure.Bundle
public import B0058.Lattice.Cocycle

@[expose] public section

namespace B0058

open Finset Function

namespace Nilspace

variable {X : Type*} {N : Nilspace X} {m : ℕ} {hk : N.IsStep (m + 1)}

theorem difference_trans {x y z : X} (hxy : N.Rel m x y) (hyz : N.Rel m y z) :
    difference hk y z + difference hk x y = difference hk x z := by
  refine (difference_eq ?_).symm
  rw [add_vadd, difference_vadd hxy, difference_vadd hyz]

theorem difference_vadd_right {x y : X} (hxy : N.Rel m x y) (τ : N.StructureGroup m hk) :
    difference hk x (τ +ᵥ y) = τ + difference hk x y := by
  refine difference_eq ?_
  rw [add_vadd, difference_vadd hxy]

theorem rel_of_factorMap_eq {x y : X} (h : N.factorMap m x = N.factorMap m y) : N.Rel m x y :=
  factorMap_eq_iff.1 h

def mergeVertex {ι : Type*} [DecidableEq ι] (i₀ : ι) (b : Fin 2) (y : {i // ¬ i = i₀} → Fin 2) :
    ι → Fin 2 :=
  fun i => if h : i = i₀ then b else y ⟨i, h⟩

theorem concat_mem_at {ι : Type*} [Fintype ι] [DecidableEq ι] (i₀ : ι)
    {c₁ c₂ : (ι → Fin 2) → X} (h₁ : c₁ ∈ N.cubeOn ι) (h₂ : c₂ ∈ N.cubeOn ι)
    (h : ∀ v, c₁ (Function.update v i₀ 1) = c₂ (Function.update v i₀ 0)) :
    (fun v => if v i₀ = 1 then c₂ (Function.update v i₀ 1) else c₁ (Function.update v i₀ 0))
      ∈ N.cubeOn ι := by
  classical
  set e : {i // i = i₀} ⊕ {i // ¬ i = i₀} ≃ ι := Equiv.sumCompl (fun i => i = i₀) with he
  have hu : ∀ u : {i // i = i₀} ⊕ {i // ¬ i = i₀} → Fin 2,
      u ∘ e.symm = mergeVertex i₀ (u (Sum.inl ⟨i₀, rfl⟩)) (fun j => u (Sum.inr j)) := by
    intro u
    funext i
    by_cases hi : i = i₀
    · subst hi
      simp [he, mergeVertex, Equiv.sumCompl_symm_apply_of_pos]
    · simp [he, mergeVertex, hi, Equiv.sumCompl_symm_apply_of_neg]
  have hcond : ∀ u : {i // i = i₀} ⊕ {i // ¬ i = i₀} → Fin 2,
      (∀ a : {i // i = i₀}, u (Sum.inl a) = 1) ↔ u (Sum.inl ⟨i₀, rfl⟩) = 1 := by
    intro u
    constructor
    · intro hu'
      exact hu' _
    · intro hu' a
      obtain ⟨a, rfl⟩ := a
      exact hu'
  have key : ∀ c : (ι → Fin 2) → X,
      (fun u => c (u ∘ e.symm)) = arrow (α := {i // i = i₀})
        (fun y => c (mergeVertex i₀ 0 y)) (fun y => c (mergeVertex i₀ 1 y)) := by
    intro c
    funext u
    rw [hu]
    by_cases h1 : u (Sum.inl ⟨i₀, rfl⟩) = 1
    · rw [arrow_of_forall ((hcond u).2 h1), h1]
    · rw [arrow_of_not (fun h' => h1 ((hcond u).1 h')),
        (fin_two_cases _).resolve_right h1]
  have hupd : ∀ (y : {i // ¬ i = i₀} → Fin 2) (b b' : Fin 2),
      Function.update (mergeVertex i₀ b y) i₀ b' = mergeVertex i₀ b' y := by
    intro y b b'
    funext i
    by_cases hi : i = i₀
    · subst hi
      simp [mergeVertex]
    · simp [mergeVertex, hi]
  have h₁' := (mem_cubeOn_equiv e).2 h₁
  have h₂' := (mem_cubeOn_equiv e).2 h₂
  rw [key] at h₁' h₂'
  have hf : (fun y => c₂ (mergeVertex i₀ 0 y)) = (fun y => c₁ (mergeVertex i₀ 1 y)) := by
    funext y
    have := h (mergeVertex i₀ 0 y)
    rw [hupd, hupd] at this
    exact this.symm
  rw [hf] at h₂'
  have h3 := arrow_trans h₁' h₂'
  rw [← mem_cubeOn_equiv e]
  convert h3 using 1
  funext u
  rw [hu, hupd, hupd]
  by_cases h1 : u (Sum.inl ⟨i₀, rfl⟩) = 1
  · rw [arrow_of_forall ((hcond u).2 h1)]
    simp [mergeVertex, h1]
  · rw [arrow_of_not (fun h' => h1 ((hcond u).1 h'))]
    simp [mergeVertex, h1]

section Cocycle

variable (hk : N.IsStep (m + 1)) {n : ℕ} {b : (Fin n → ℤ) → N.Factor m}
  (L : (Fin n → ℤ) → (Fin (m + 2) → Fin n → ℤ) → (Fin (m + 2) → Fin 2) → X)

noncomputable def cocycle (g : (Fin n → ℤ) → X) (x : Fin n → ℤ) (h : Fin (m + 2) → Fin n → ℤ) :
    N.StructureGroup m hk :=
  mobius (fun v => difference hk (L x h v) (g (parallelepiped x h v))) univ

variable {hk L}
variable (hL : ∀ x h, L x h ∈ N.cubeOn (Fin (m + 2)))
  (hLb : ∀ x h v, N.factorMap m (L x h v) = b (parallelepiped x h v))
  {g : (Fin n → ℤ) → X} (hg : ∀ x, N.factorMap m (g x) = b x)
include hL hLb hg

theorem cocycle_eq_of_cube (x : Fin n → ℤ) (h : Fin (m + 2) → Fin n → ℤ)
    {c : (Fin (m + 2) → Fin 2) → X} (hc : c ∈ N.cubeOn (Fin (m + 2)))
    (hcb : ∀ v, N.factorMap m (c v) = b (parallelepiped x h v)) :
    mobius (fun v => difference hk (c v) (g (parallelepiped x h v))) univ =
      cocycle hk L g x h := by
  have hr1 : ∀ v, N.Rel m (c v) (L x h v) := fun v =>
    rel_of_factorMap_eq ((hcb v).trans (hLb x h v).symm)
  have hr2 : ∀ v, N.Rel m (L x h v) (g (parallelepiped x h v)) := fun v =>
    rel_of_factorMap_eq ((hLb x h v).trans (hg _).symm)
  have hsplit : (fun v => difference hk (c v) (g (parallelepiped x h v))) =
      fun v => difference hk (L x h v) (g (parallelepiped x h v)) +
        difference hk (c v) (L x h v) := by
    funext v
    exact (difference_trans (hr1 v) (hr2 v)).symm
  rw [hsplit, mobius_add]
  have h0 := mobius_univ_eq_zero (isDegreeLT_difference (hk := hk) hc (hL x h) hr1)
    (by simp)
  rw [h0, add_zero]
  rfl

theorem cocycle_comp_perm (x : Fin n → ℤ) (h : Fin (m + 2) → Fin n → ℤ)
    (σ : Equiv.Perm (Fin (m + 2))) : cocycle hk L g x (h ∘ σ) = cocycle hk L g x h := by
  have hc := comp_mem_cubeOn (hL x h) (IsDiscreteCubeMorphism.reindex σ.symm)
  rw [← cocycle_eq_of_cube hL hLb hg x (h ∘ σ) hc (fun v => by
    simp only [Function.comp_apply]
    rw [hLb, parallelepiped_comp_equiv])]
  have : (fun v : Fin (m + 2) → Fin 2 => difference hk ((L x h ∘ fun v => v ∘ σ.symm) v)
      (g (parallelepiped x (h ∘ σ) v))) = fun v => (fun w => difference hk (L x h w)
        (g (parallelepiped x h w))) (v ∘ σ.symm) := by
    funext v
    simp only [Function.comp_apply]
    rw [parallelepiped_comp_equiv]
  rw [this]
  exact mobius_univ_comp_equiv σ
    (fun w => difference hk (L x h w) (g (parallelepiped x h w)))

theorem cocycle_snoc_add (x : Fin n → ℤ) (h : Fin (m + 1) → Fin n → ℤ) (a a' : Fin n → ℤ) :
    cocycle hk L g x (Fin.snoc h (a + a')) =
      cocycle hk L g x (Fin.snoc h a) + cocycle hk L g (x + a) (Fin.snoc h a') := by
  classical
  have hface : ∀ w : Fin (m + 1) → Fin 2, N.Rel m (L (x + a) (Fin.snoc h a') (Fin.snoc w 0))
      (L x (Fin.snoc h a) (Fin.snoc w 1)) := by
    intro w
    apply rel_of_factorMap_eq
    rw [hLb, hLb, parallelepiped_snoc, parallelepiped_snoc]
    simp
  have hD : IsDegreeLT (Fin (m + 2)) (m + 2) (fun v : Fin (m + 2) → Fin 2 =>
      difference hk (L (x + a) (Fin.snoc h a') (Fin.snoc (Fin.init v) 0))
        (L x (Fin.snoc h a) (Fin.snoc (Fin.init v) 1))) :=
    (IsDegreeLT.of_card_lt (by simp) (fun w : Fin (m + 1) → Fin 2 =>
      difference hk (L (x + a) (Fin.snoc h a') (Fin.snoc w 0))
        (L x (Fin.snoc h a) (Fin.snoc w 1)))).comp
      (IsDiscreteCubeMorphism.reindex Fin.castSucc)
  obtain ⟨c₂, hc₂def⟩ : ∃ c₂ : (Fin (m + 2) → Fin 2) → X, c₂ = fun v =>
      difference hk (L (x + a) (Fin.snoc h a') (Fin.snoc (Fin.init v) 0))
        (L x (Fin.snoc h a) (Fin.snoc (Fin.init v) 1)) +ᵥ L (x + a) (Fin.snoc h a') v :=
    ⟨_, rfl⟩
  have hc₂ : c₂ ∈ N.cubeOn (Fin (m + 2)) := by
    rw [hc₂def]
    exact vadd_mem_of_isDegreeLT (hL (x + a) (Fin.snoc h a')) hD
  have hc₂0 : ∀ w, L x (Fin.snoc h a) (Fin.snoc w 1) = c₂ (Fin.snoc w 0) := by
    intro w
    rw [hc₂def]
    simp only [Fin.init_snoc]
    rw [difference_vadd (hface w)]
  have hc₂b : ∀ v, N.factorMap m (c₂ v) = b (parallelepiped (x + a) (Fin.snoc h a') v) := by
    intro v
    rw [← hLb (x + a) (Fin.snoc h a') v, hc₂def]
    exact factorMap_eq_iff.2 (StructureGroup.rel_vadd _ _).symm
  have hcat := concat_mem_at (Fin.last (m + 1)) (hL x (Fin.snoc h a)) hc₂ fun v => by
    rw [← Fin.snoc_init_self v, Fin.update_snoc_last, Fin.update_snoc_last]
    exact hc₂0 _
  obtain ⟨G, hGdef⟩ : ∃ G : (Fin (m + 2) → Fin 2) → X, G = fun v =>
      if v (Fin.last (m + 1)) = 1 then c₂ (Function.update v (Fin.last (m + 1)) 1)
      else L x (Fin.snoc h a) (Function.update v (Fin.last (m + 1)) 0) := ⟨_, rfl⟩
  rw [← hGdef] at hcat
  have hGs : ∀ w s, G (Fin.snoc w s) =
      if s = 1 then c₂ (Fin.snoc w 1) else L x (Fin.snoc h a) (Fin.snoc w 0) := by
    intro w s
    rw [hGdef]
    simp [Fin.update_snoc_last]
  have hGb : ∀ v, N.factorMap m (G v) = b (parallelepiped x (Fin.snoc h (a + a')) v) := by
    intro v
    rw [← Fin.snoc_init_self v, hGs]
    rcases fin_two_cases (v (Fin.last (m + 1))) with h0 | h0
    · rw [h0, ite_eq_right (show ¬ ((0 : Fin 2) = 1) by decide), hLb, parallelepiped_snoc,
        parallelepiped_snoc]
      simp
    · rw [h0, ite_eq_left (show (1 : Fin 2) = 1 from rfl), hc₂b, parallelepiped_snoc,
        parallelepiped_snoc]
      simp [add_assoc]
  have e1 : cocycle hk L g x (Fin.snoc h (a + a')) =
      mobius (fun w => difference hk (c₂ (Fin.snoc w 1)) (g (parallelepiped (x + (a + a')) h w)))
        univ - mobius (fun w => difference hk (L x (Fin.snoc h a) (Fin.snoc w 0))
          (g (parallelepiped x h w))) univ := by
    rw [← cocycle_eq_of_cube hL hLb hg x (Fin.snoc h (a + a')) hcat hGb, mobius_univ_snoc]
    congr 2 <;> funext w <;> simp [hGs, parallelepiped_snoc]
  have e2 : cocycle hk L g x (Fin.snoc h a) =
      mobius (fun w => difference hk (L x (Fin.snoc h a) (Fin.snoc w 1))
        (g (parallelepiped (x + a) h w))) univ -
      mobius (fun w => difference hk (L x (Fin.snoc h a) (Fin.snoc w 0))
        (g (parallelepiped x h w))) univ := by
    rw [cocycle, mobius_univ_snoc]
    congr 2 <;> funext w <;> simp [parallelepiped_snoc]
  have e3 : cocycle hk L g (x + a) (Fin.snoc h a') =
      mobius (fun w => difference hk (c₂ (Fin.snoc w 1)) (g (parallelepiped (x + (a + a')) h w)))
        univ - mobius (fun w => difference hk (L x (Fin.snoc h a) (Fin.snoc w 1))
          (g (parallelepiped (x + a) h w))) univ := by
    rw [← cocycle_eq_of_cube hL hLb hg (x + a) (Fin.snoc h a') hc₂ hc₂b, mobius_univ_snoc]
    congr 2 <;> funext w <;> simp [parallelepiped_snoc, hc₂0, add_assoc]
  rw [e1, e2, e3]
  abel

omit hL in
theorem cocycle_vadd (φ : (Fin n → ℤ) → N.StructureGroup m hk) (x : Fin n → ℤ)
    (h : Fin (m + 2) → Fin n → ℤ) :
    cocycle hk L (fun y => φ y +ᵥ g y) x h = cocycle hk L g x h + iteratedDiff h φ x := by
  have hr : ∀ v, N.Rel m (L x h v) (g (parallelepiped x h v)) := fun v =>
    rel_of_factorMap_eq ((hLb x h v).trans (hg _).symm)
  unfold cocycle iteratedDiff
  simp only [difference_vadd_right (hr _)]
  rw [mobius_add, add_comm]

theorem isPolynomialMap_of_cocycle (hb : (N.factor m).IsPolynomialMap b)
    (h0 : ∀ x h, cocycle hk L g x h = 0) : N.IsPolynomialMap g := by
  refine isPolynomialMap_of_le hk (fun m' hm' x h => ?_)
  rcases Nat.lt_or_ge m' (m + 2) with hlt | hge
  · rw [← mem_cubeOn_fin]
    refine mem_cubeOn_of_factor (s := m) (by simp; omega) ?_
    have := mem_cubeOn_fin.2 (hb m' x h)
    convert this using 1
    funext v
    exact hg _
  · obtain rfl : m' = m + 2 := by omega
    have hr : ∀ v, N.Rel m (L x h v) (g (parallelepiped x h v)) := fun v =>
      rel_of_factorMap_eq ((hLb x h v).trans (hg _).symm)
    have hd : IsDegreeLT (Fin (m + 2)) (m + 2)
        (fun v => difference hk (L x h v) (g (parallelepiped x h v))) := by
      rw [isDegreeLT_iff]
      intro S hS
      have hcard : S.card = Fintype.card (Fin (m + 2)) :=
        le_antisymm (Finset.card_le_univ S) (by simpa using hS)
      rw [Finset.eq_univ_of_card S hcard]
      exact h0 x h
    have := vadd_mem_of_isDegreeLT (hL x h) hd
    rw [← mem_cubeOn_fin]
    convert this using 1
    funext v
    exact (difference_vadd (hr v)).symm

end Cocycle

theorem exists_lift (hk : N.IsStep (m + 1)) {n : ℕ} {b : (Fin n → ℤ) → N.Factor m}
    (hb : (N.factor m).IsPolynomialMap b) :
    ∃ g : (Fin n → ℤ) → X, N.IsPolynomialMap g ∧ ∀ x, N.factorMap m (g x) = b x := by
  classical
  have hlift : ∀ (x : Fin n → ℤ) (h : Fin (m + 2) → Fin n → ℤ), ∃ c ∈ N.cubeOn (Fin (m + 2)),
      ∀ v, N.factorMap m (c v) = b (parallelepiped x h v) := by
    intro x h
    obtain ⟨c, hc, he⟩ := hb (m + 2) x h
    exact ⟨c, mem_cubeOn_fin.2 hc, fun v => (congrFun he v).symm⟩
  choose L hL hLb using hlift
  set g₀ : (Fin n → ℤ) → X := fun x => Quotient.out (b x) with hg₀def
  have hg₀ : ∀ x, N.factorMap m (g₀ x) = b x := fun x => factorMap_out _
  have hupd : ∀ (H : Fin (m + 2) → Fin n → ℤ) (l : Fin (m + 2)) (c : Fin n → ℤ),
      Function.update H l c ∘ Equiv.swap l (Fin.last (m + 1)) =
        Fin.snoc (Fin.init (H ∘ Equiv.swap l (Fin.last (m + 1)))) c := by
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
  have hupdate_add : ∀ g : (Fin n → ℤ) → X, (∀ x, N.factorMap m (g x) = b x) →
      ∀ x (H : Fin (m + 2) → Fin n → ℤ) (l : Fin (m + 2)) (c c' : Fin n → ℤ),
        cocycle hk L g x (Function.update H l (c + c')) =
          cocycle hk L g x (Function.update H l c) +
            cocycle hk L g (x + c) (Function.update H l c') := by
    intro g hg x H l c c'
    have hp : ∀ y d, cocycle hk L g y (Function.update H l d) =
        cocycle hk L g y (Fin.snoc (Fin.init (H ∘ Equiv.swap l (Fin.last (m + 1)))) d) := by
      intro y d
      rw [← hupd, cocycle_comp_perm hL hLb hg]
    rw [hp, hp, hp, cocycle_snoc_add hL hLb hg]
  set δ : (Fin (m + 2) → Fin n) → (Fin n → ℤ) → N.StructureGroup m hk :=
    fun j x => -cocycle hk L g₀ x (fun l => unitVector (j l)) with hδ
  have hδsym : ∀ j (σ : Equiv.Perm (Fin (m + 2))), δ (j ∘ σ) = δ j := by
    intro j σ
    funext x
    simp only [hδ]
    exact congrArg Neg.neg (cocycle_comp_perm hL hLb hg₀ x (fun l => unitVector (j l)) σ)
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
    rw [show cocycle hk L g₀ (x + unitVector i) (fun l' => unitVector (j l')) =
        cocycle hk L g₀ x (fun l' => unitVector (j l')) +
          cocycle hk L g₀ (x + unitVector (j l))
            (Function.update (fun l' => unitVector (j l')) l (unitVector i)) -
          cocycle hk L g₀ x (Function.update (fun l' => unitVector (j l')) l (unitVector i)) by
      rw [key]
      abel]
    abel
  obtain ⟨φ, hφ⟩ := exists_iteratedDiff_eq (m + 2) δ hδsym hδcomp
  set g : (Fin n → ℤ) → X := fun x => φ x +ᵥ g₀ x with hgdef
  have hg : ∀ x, N.factorMap m (g x) = b x := by
    intro x
    rw [← hg₀ x]
    exact factorMap_eq_iff.2 (StructureGroup.rel_vadd _ _).symm
  have hzero : ∀ x h, cocycle hk L g x h = 0 := by
    refine cocycle_eq_zero (r := m + 1) (cocycle hk L g) (cocycle_comp_perm hL hLb hg)
      (cocycle_snoc_add hL hLb hg) (fun x j => ?_)
    rw [hgdef, cocycle_vadd hLb hg₀, hφ]
    simp [hδ]
  exact ⟨g, isPolynomialMap_of_cocycle hL hLb hg hb hzero, hg⟩

end Nilspace

end B0058
