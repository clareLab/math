module

public import B0058.Homogeneity.Weak

@[expose] public section

namespace B0058

open Finset Function

namespace Nilspace

variable {X : Type*} {N : Nilspace X}

def scaleLast (m : ℕ) (j : ℤ) : (Fin (m + 1) → ℤ) →+ (Fin (m + 1) → ℤ) where
  toFun y l := if l = Fin.last m then j * y l else y l
  map_zero' := by
    funext l
    simp
  map_add' y y' := by
    funext l
    by_cases hl : l = Fin.last m <;> simp [hl, mul_add]

def lastPoint {m : ℕ} (a j : ℤ) (w : Fin (m + 1) → Fin 2) : Fin (m + 1) → ℤ :=
  scaleLast m j (fun i => ((w i : ℕ) : ℤ)) + a • unitVector (Fin.last m)

theorem lastPoint_apply {m : ℕ} (a j : ℤ) (w : Fin (m + 1) → Fin 2) (l : Fin (m + 1)) :
    lastPoint a j w l = if l = Fin.last m then j * ((w l : ℕ) : ℤ) + a else ((w l : ℕ) : ℤ) := by
  by_cases hl : l = Fin.last m <;> simp [lastPoint, scaleLast, unitVector, hl]

theorem parallelepiped_eq_lastPoint {m : ℕ} (a d j : ℤ) (v : Unit ⊕ Fin (m + 1) → Fin 2) :
    parallelepiped (a • unitVector (Fin.last m))
      (Sum.elim (fun _ => d • unitVector (Fin.last m)) (fun i => scaleLast m j (unitVector i))) v =
      lastPoint (a + d * ((v (Sum.inl ()) : ℕ) : ℤ)) j (fun i => v (Sum.inr i)) := by
  funext l
  rw [lastPoint_apply]
  simp only [parallelepiped, Fintype.sum_sum_type, Pi.add_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Sum.elim_inl, Sum.elim_inr, Finset.univ_unique,
    Finset.sum_singleton]
  by_cases hl : l = Fin.last m
  · subst hl
    simp only [scaleLast, AddMonoidHom.coe_mk, ZeroHom.coe_mk, unitVector, ite_true]
    rw [Finset.sum_eq_single (Fin.last m)]
    · simp
      ring
    · intro i _ hi
      simp [Ne.symm hi]
    · simp
  · simp only [scaleLast, AddMonoidHom.coe_mk, ZeroHom.coe_mk, unitVector, hl, ite_false,
      mul_zero, zero_add]
    rw [Finset.sum_eq_single l]
    · simp
    · intro i _ hi
      simp [Ne.symm hi]
    · simp

theorem arrow_lastPoint_mem {m : ℕ} {F : (Fin (m + 1) → ℤ) → X} (hF : N.IsPolynomialMap F)
    (a d j : ℤ) :
    arrow (α := Unit) (fun w => F (lastPoint a j w)) (fun w => F (lastPoint (a + d) j w))
      ∈ N.cubeOn (Unit ⊕ Fin (m + 1)) := by
  have := hF.mem_cubeOn (ι := Unit ⊕ Fin (m + 1)) (a • unitVector (Fin.last m))
    (Sum.elim (fun _ => d • unitVector (Fin.last m)) (fun i => scaleLast m j (unitVector i)))
  convert this using 1
  funext v
  rw [parallelepiped_eq_lastPoint]
  rcases fin_two_cases (v (Sum.inl ())) with h0 | h0
  · rw [arrow_of_not (fun h => by have := h (); rw [h0] at this; exact zero_ne_one this), h0]
    simp
  · rw [arrow_of_forall (fun u => h0), h0]
    simp

theorem lastPoint_update_one {m : ℕ} (j : ℤ) (w : Fin (m + 1) → Fin 2) :
    lastPoint 0 j (Function.update w (Fin.last m) 1) =
      lastPoint j 1 (Function.update w (Fin.last m) 0) := by
  funext l
  rw [lastPoint_apply, lastPoint_apply]
  by_cases hl : l = Fin.last m
  · subst hl
    simp
  · simp [hl]

theorem lastPoint_succ {m : ℕ} (j : ℤ) (w : Fin (m + 1) → Fin 2) :
    lastPoint 0 (j + 1) w = if w (Fin.last m) = 1 then
      lastPoint j 1 (Function.update w (Fin.last m) 1)
      else lastPoint 0 j (Function.update w (Fin.last m) 0) := by
  funext l
  by_cases hw : w (Fin.last m) = 1
  · rw [ite_eq_left hw, lastPoint_apply, lastPoint_apply]
    by_cases hl : l = Fin.last m
    · subst hl
      simp [hw]
      ring
    · simp [hl]
  · rw [ite_eq_right hw, lastPoint_apply, lastPoint_apply]
    by_cases hl : l = Fin.last m
    · subst hl
      simp [(fin_two_cases _).resolve_right hw]
    · simp [hl]

theorem nsmul_eq_zero_of_isWeaklyHomogeneousInDimension {m : ℕ} (hk : N.IsStep (m + 1))
    {p : ℕ} [NeZero p] (hw : N.IsWeaklyHomogeneousInDimension p (m + 1))
    (τ : N.StructureGroup m hk) : p • τ = 0 := by
  classical
  by_cases hX : Nonempty X
  swap
  · exact StructureGroup.ext fun x => absurd ⟨x⟩ hX
  obtain ⟨x⟩ := hX
  have hc : pointArrow (α := Fin (m + 1)) x (τ +ᵥ x) ∈ N.cube (m + 1) :=
    mem_cubeOn_fin.1 ((rel_iff_of_card (Fintype.card_fin _)).1 (StructureGroup.rel_vadd τ x))
  obtain ⟨f, hf, hfc⟩ := hw _ hc
  rw [isMorphism_degree_one_iff, isPolynomialMap_zmod_iff] at hf
  set β : (Fin (m + 1) → ℤ) → X := fun y => f (fun i => (y i : ZMod p)) with hβ
  have hβper : ∀ y d, β (y + (p : ℤ) • d) = β y := by
    intro y d
    simp only [hβ]
    congr 1
    funext i
    simp
  set g : (Fin (m + 1) → ℤ) → X := fun y => (∏ l, y l) • τ +ᵥ x with hgdef
  have hg : N.IsPolynomialMap g := by
    intro m' y h
    rw [← mem_cubeOn_fin]
    refine vadd_mem_of_isDegreeLT (const_mem_cubeOn x) ?_
    have h1 := (IsDegreeLT.prod (Finset.univ : Finset (Fin (m + 1)))
      fun i _ => isDegreeLT_two_parallelepiped_apply y h i).smul
        (IsDegreeLT.const (ι := Fin m') τ)
    simpa using h1
  have hι : ∀ w : Fin (m + 1) → Fin 2, lastPoint 0 1 w = fun i => ((w i : ℕ) : ℤ) := by
    intro w
    funext l
    rw [lastPoint_apply]
    by_cases hl : l = Fin.last m <;> simp [hl]
  have hβc : ∀ w, β (fun i => ((w i : ℕ) : ℤ)) = pointArrow x (τ +ᵥ x) w := by
    intro w
    rw [← hfc w]
    simp [hβ]
  have hgc : ∀ w, g (fun i => ((w i : ℕ) : ℤ)) = pointArrow x (τ +ᵥ x) w := by
    intro w
    simp only [hgdef, pointArrow]
    by_cases h1 : ∀ a, w a = 1
    · rw [ite_eq_left h1, Finset.prod_eq_one (fun i _ => by simp [h1 i]), one_smul]
    · rw [ite_eq_right h1]
      obtain ⟨i, hi⟩ := not_forall.1 h1
      rw [Finset.prod_eq_zero (Finset.mem_univ i)
        (by rw [(fin_two_cases _).resolve_right hi]; rfl), zero_smul, zero_vadd]
  have hmid : (fun w => g (lastPoint 0 1 w)) = (fun w => β (lastPoint 0 1 w)) := by
    funext w
    rw [hι, hgc, hβc]
  have hD : ∀ i : ℤ, arrow (α := Unit) (fun w => g (lastPoint i 1 w))
      (fun w => β (lastPoint i 1 w)) ∈ N.cubeOn (Unit ⊕ Fin (m + 1)) := by
    intro i
    have S1 := arrow_lastPoint_mem hg i (-i) 1
    have S2 := arrow_lastPoint_mem hf 0 i 1
    rw [add_neg_cancel] at S1
    rw [zero_add] at S2
    rw [hmid] at S1
    exact arrow_trans S1 S2
  have hupd : ∀ (v : Unit ⊕ Fin (m + 1) → Fin 2) (t : Fin 2),
      (fun b => if b = Fin.last m then t else v (Sum.inr b)) =
        Function.update (fun b => v (Sum.inr b)) (Fin.last m) t := by
    intro v t
    funext b
    simp [Function.update_apply]
  have hE : ∀ j : ℕ, arrow (α := Unit) (fun w => g (lastPoint 0 ((j : ℤ) + 1) w))
      (fun w => β (lastPoint 0 ((j : ℤ) + 1) w)) ∈ N.cubeOn (Unit ⊕ Fin (m + 1)) := by
    intro j
    induction j with
    | zero => simpa using hD 0
    | succ j ih =>
      have h := concat_mem_at (Sum.inr (Fin.last m)) ih (hD ((j : ℤ) + 1)) (fun v => by
        simp only [arrow, Function.update_apply, reduceCtorEq, ite_false, Sum.inr.injEq]
        rw [hupd v 1, hupd v 0, lastPoint_update_one])
      convert h using 1
      funext v
      push_cast
      rw [show (j : ℤ) + 1 + 1 = ((j : ℤ) + 1) + 1 from rfl]
      simp only [arrow, Function.update_apply, reduceCtorEq, ite_false, Sum.inr.injEq]
      rw [lastPoint_succ, hupd v 1, hupd v 0]
      split_ifs <;> rfl
  have hEp := hE (p - 1)
  have hp1 : ((p - 1 : ℕ) : ℤ) + 1 = (p : ℤ) := by
    have := NeZero.pos p
    omega
  rw [hp1] at hEp
  have hgp : (fun w => g (lastPoint 0 (p : ℤ) w)) = pointArrow x (p • τ +ᵥ x) := by
    funext w
    simp only [hgdef, pointArrow]
    by_cases h1 : ∀ a, w a = 1
    · rw [ite_eq_left h1]
      have : ∏ l, lastPoint 0 (p : ℤ) w l = p := by
        rw [Fin.prod_univ_castSucc]
        simp [lastPoint_apply, h1, Fin.castSucc_ne_last]
      rw [this, natCast_zsmul]
    · rw [ite_eq_right h1]
      obtain ⟨i, hi⟩ := not_forall.1 h1
      have hi0 := (fin_two_cases _).resolve_right hi
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by
        rw [lastPoint_apply, hi0]
        split_ifs <;> simp), zero_smul, zero_vadd]
  have hβp : (fun w => β (lastPoint 0 (p : ℤ) w)) = pointArrow x x := by
    funext w
    have hsplit : lastPoint 0 (p : ℤ) w = (fun i => ((Function.update w (Fin.last m) 0 i : ℕ) :
        ℤ)) + (p : ℤ) • (((w (Fin.last m) : ℕ) : ℤ) • unitVector (Fin.last m)) := by
      funext l
      rw [lastPoint_apply]
      by_cases hl : l = Fin.last m
      · subst hl
        simp [unitVector]
      · simp [hl, unitVector]
    rw [hsplit, hβper, hβc]
    have hne : ¬ ∀ a, Function.update w (Fin.last m) 0 a = 1 := fun h => by
      have := h (Fin.last m)
      simp at this
    simp [pointArrow, hne]
  rw [hgp, hβp] at hEp
  have hpar := isParallel_iff_swap.2 hEp
  have href := IsParallel.refl (StructureGroup.rel_vadd (p • τ) x)
  have h1 := hpar.unique hk href
  refine StructureGroup.eq_of_vadd_eq (x := x) ?_
  rw [zero_vadd]
  exact h1.symm

end Nilspace

end B0058
