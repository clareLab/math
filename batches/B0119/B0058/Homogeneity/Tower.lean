module

public import B0058.Homogeneity.Torsion
public import B0058.Lattice.Planes

@[expose] public section

namespace B0058

open Finset Function

def snocHom {n : ℕ} (g : (Fin n → ℤ) →+ (Fin n → ℤ)) (f : (Fin n → ℤ) →+ ℤ) :
    (Fin n → ℤ) →+ (Fin (n + 1) → ℤ) :=
  AddMonoidHom.mk' (fun x => Fin.snoc (g x) (f x)) (fun x y => by
    funext l
    refine Fin.lastCases ?_ (fun j => ?_) l
    · simp
    · simp)

theorem snocHom_apply {n : ℕ} (g : (Fin n → ℤ) →+ (Fin n → ℤ)) (f : (Fin n → ℤ) →+ ℤ)
    (x : Fin n → ℤ) : snocHom g f x = Fin.snoc (g x) (f x) :=
  rfl

theorem snoc_sub_one_eq (n : ℕ) (i : Fin n) (x : Fin n → ℤ) :
    (Fin.snoc x (x i - 1) : Fin (n + 1) → ℤ) =
      snocHom (AddMonoidHom.id _) (Pi.evalAddMonoidHom (fun _ => ℤ) i) x + Fin.snoc 0 (-1) := by
  funext l
  refine Fin.lastCases ?_ (fun j => ?_) l
  · simp [snocHom_apply, sub_eq_add_neg]
  · simp [snocHom_apply]

namespace Nilspace

variable {X : Type*} {N : Nilspace X}

theorem IsPolynomialMap.comp_affine {G H : Type*} [AddCommGroup G] [AddCommGroup H] {F : H → X}
    (hF : N.IsPolynomialMap F) (L : G →+ H) (c : H) : N.IsPolynomialMap (fun y => F (L y + c)) :=
  (hF.comp_add c).comp_addMonoidHom L

variable (N) in
def HasPeriodicLifts (p m : ℕ) : Prop :=
  ∀ (n : ℕ) (b : (Fin n → ℤ) → N.Factor m), (N.factor m).IsPolynomialMap b → IsPeriodic p b →
    ∃ g : (Fin n → ℤ) → X, N.IsPolynomialMap g ∧ IsPeriodic p g ∧ ∀ x, N.factorMap m (g x) = b x

variable (N) in
def ExtendsFromPlanes (p : ℕ) : Prop :=
  ∀ (n : ℕ) (i : Fin n) (b b' : (Fin n → ℤ) → X), N.IsPolynomialMap b → N.IsPolynomialMap b' →
    IsPeriodic p b → IsPeriodic p b' → (∀ x ∈ slab [i], b x = b' x) →
    ∃ c : (Fin (n + 1) → ℤ) → X, N.IsPolynomialMap c ∧ IsPeriodic p c ∧
      (∀ x, c (Fin.snoc x 0) = b x) ∧
      (∀ x, c (Fin.snoc (Function.update x i 0) (x i)) = b (Function.update x i 0)) ∧
      ∀ x, c (Fin.snoc x (x i - 1)) = b' x

variable (N) in
def ExtendsFromSlabs (p : ℕ) : Prop :=
  ∀ (n : ℕ) (i : Fin n) (l : List (Fin n)) (b b' : (Fin n → ℤ) → X), N.IsPolynomialMap b →
    N.IsPolynomialMap b' → IsPeriodic p b → IsPeriodic p b' →
    (∀ x ∈ slab (i :: l), b x = b' x) →
    ∃ c : (Fin n → ℤ) → X, N.IsPolynomialMap c ∧ IsPeriodic p c ∧
      (∀ x ∈ slab [i], c x = b x) ∧ ∀ x ∈ slab l, c x = b' x

theorem _root_.B0058.IsPeriodic.factorMap {p n : ℕ} {b : (Fin n → ℤ) → X}
    (hb : IsPeriodic p b) (s : ℕ) : IsPeriodic p (fun x => N.factorMap s (b x)) := by
  intro x j
  simp only
  rw [hb]

section

variable {m : ℕ} {hk : N.IsStep (m + 1)}

theorem isPolynomialLTOn_difference {n : ℕ} {U : Set (Fin n → ℤ)} {F G : (Fin n → ℤ) → X}
    (hF : N.IsPolynomialMap F) (hG : N.IsPolynomialMap G) (h : ∀ x ∈ U, N.Rel m (F x) (G x)) :
    IsPolynomialLTOn (m + 2) U (fun x => difference hk (F x) (G x)) :=
  fun _ x h' hU => isDegreeLT_difference (hF.mem_cubeOn x h') (hG.mem_cubeOn x h')
    (fun v => h _ (hU v))

theorem isPolynomialMap_vadd {n : ℕ} {E : (Fin n → ℤ) → N.StructureGroup m hk}
    (hE : IsPolynomialLT (m + 2) E) {F : (Fin n → ℤ) → X} (hF : N.IsPolynomialMap F) :
    N.IsPolynomialMap (fun x => E x +ᵥ F x) := by
  intro m' x h
  rw [← mem_cubeOn_fin]
  exact vadd_mem_of_isDegreeLT (hF.mem_cubeOn x h) (hE m' x h)

theorem _root_.B0058.IsPeriodic.difference {p n : ℕ} {F G : (Fin n → ℤ) → X}
    (hF : IsPeriodic p F) (hG : IsPeriodic p G) :
    IsPeriodic p (fun x => difference hk (F x) (G x)) := by
  intro x j
  simp only
  rw [hF, hG]

theorem _root_.B0058.IsPeriodic.vadd {p n : ℕ}
    {E : (Fin n → ℤ) → N.StructureGroup m hk} {F : (Fin n → ℤ) → X} (hE : IsPeriodic p E)
    (hF : IsPeriodic p F) : IsPeriodic p (fun x => E x +ᵥ F x) := by
  intro x j
  simp only
  rw [hE, hF]

end

theorem extendsFromPlanes_of_factor {m : ℕ} (hk : N.IsStep (m + 1)) {p : ℕ} (hp : p.Prime)
    (hτ : ∀ τ : N.StructureGroup m hk, p • τ = 0) (hL : N.HasPeriodicLifts p m)
    (hB : (N.factor m).ExtendsFromPlanes p) : N.ExtendsFromPlanes p := by
  intro n i b b' hb hb' hbp hb'p hbb'
  obtain ⟨c, hc, hcp, hc1, hc2, hc3⟩ := hB n i (fun x => N.factorMap m (b x))
    (fun x => N.factorMap m (b' x)) (hb.factorMap m) (hb'.factorMap m) (hbp.factorMap m)
    (hb'p.factorMap m) (fun x hx => by rw [hbb' x hx])
  obtain ⟨Λ, hΛ, hΛp, hΛc⟩ := hL (n + 1) c hc hcp
  set L1 := snocHom (AddMonoidHom.id (Fin n → ℤ)) 0
  set L2 := snocHom (coordinateProjection i) (Pi.evalAddMonoidHom (fun _ => ℤ) i)
  set L3 := snocHom (AddMonoidHom.id (Fin n → ℤ)) (Pi.evalAddMonoidHom (fun _ => ℤ) i)
  have e1 : ∀ x, L1 x = Fin.snoc x 0 := fun x => rfl
  have e2 : ∀ x, L2 x = Fin.snoc (Function.update x i 0) (x i) := fun x => rfl
  have e3 : ∀ x, L3 x + Fin.snoc 0 (-1) = Fin.snoc x (x i - 1) := fun x =>
    (snoc_sub_one_eq n i x).symm
  have hΛ1 : N.IsPolynomialMap (fun x => Λ (L1 x)) := hΛ.comp_addMonoidHom L1
  have hΛ2 : N.IsPolynomialMap (fun x => Λ (L2 x)) := hΛ.comp_addMonoidHom L2
  have hΛ3 : N.IsPolynomialMap (fun x => Λ (L3 x + Fin.snoc 0 (-1))) :=
    hΛ.comp_affine L3 _
  have hΛ1p : IsPeriodic p (fun x => Λ (L1 x)) := by simpa using hΛp.comp_affine L1 0
  have hΛ2p : IsPeriodic p (fun x => Λ (L2 x)) := by simpa using hΛp.comp_affine L2 0
  have hΛ3p : IsPeriodic p (fun x => Λ (L3 x + Fin.snoc 0 (-1))) := hΛp.comp_affine L3 _
  have hb0 : N.IsPolynomialMap (fun x => b (Function.update x i 0)) := by
    have := hb.comp_addMonoidHom (coordinateProjection i)
    simpa [coordinateProjection_apply] using this
  have hb0p : IsPeriodic p (fun x => b (Function.update x i 0)) := hbp.comp_update i 0
  have r1 : ∀ x, N.Rel m (Λ (L1 x)) (b x) := fun x =>
    rel_of_factorMap_eq ((hΛc _).trans (by rw [e1]; exact hc1 x))
  have r2 : ∀ x, N.Rel m (Λ (L2 x)) (b (Function.update x i 0)) := fun x =>
    rel_of_factorMap_eq ((hΛc _).trans (by rw [e2]; exact hc2 x))
  have r3 : ∀ x, N.Rel m (Λ (L3 x + Fin.snoc 0 (-1))) (b' x) := fun x =>
    rel_of_factorMap_eq ((hΛc _).trans (by rw [e3]; exact hc3 x))
  obtain ⟨E, hE, hEp, hE1, hE2, hE3⟩ := exists_eq_on_planes hp hτ i
    (P := fun x => difference hk (Λ (L1 x)) (b x))
    (Q := fun x => difference hk (Λ (L2 x)) (b (Function.update x i 0)))
    (S := fun x => difference hk (Λ (L3 x + Fin.snoc 0 (-1))) (b' x))
    (isPolynomialLTOn_univ.1 (isPolynomialLTOn_difference hΛ1 hb fun x _ => r1 x))
    (isPolynomialLTOn_univ.1 (isPolynomialLTOn_difference hΛ2 hb0 fun x _ => r2 x))
    (isPolynomialLTOn_univ.1 (isPolynomialLTOn_difference hΛ3 hb' fun x _ => r3 x))
    (hΛ1p.difference hbp) (hΛ2p.difference hb0p) (hΛ3p.difference hb'p)
    (fun x => by
      rw [e1, e2, Function.update_idem, Function.update_self])
    (fun x => by
      rw [e3, e1, Function.update_self, sub_self,
        hbb' _ (mem_slab_cons.2 ⟨by simp, by simp [slab]⟩)])
    (fun x => by
      rw [e3, e2, Function.update_self, Function.update_idem, Function.update_self, zero_sub,
        hbb' _ (mem_slab_cons.2 ⟨by simp, by simp [slab]⟩)])
  refine ⟨fun y => E y +ᵥ Λ y, isPolynomialMap_vadd hE hΛ, hEp.vadd hΛp, fun x => ?_,
    fun x => ?_, fun x => ?_⟩
  · simp only [hE1]
    rw [← e1, difference_vadd (r1 x)]
  · simp only [hE2]
    rw [← e2, difference_vadd (r2 x)]
  · simp only [hE3]
    rw [← e3, difference_vadd (r3 x)]

theorem extendsFromSlabs_of_factor {m : ℕ} (hk : N.IsStep (m + 1)) {p : ℕ}
    (hτ : ∀ τ : N.StructureGroup m hk, p • τ = 0) (hL : N.HasPeriodicLifts p m)
    (hB : (N.factor m).ExtendsFromSlabs p) : N.ExtendsFromSlabs p := by
  intro n i l b b' hb hb' hbp hb'p hbb'
  obtain ⟨c, hc, hcp, hc1, hc2⟩ := hB n i l (fun x => N.factorMap m (b x))
    (fun x => N.factorMap m (b' x)) (hb.factorMap m) (hb'.factorMap m) (hbp.factorMap m)
    (hb'p.factorMap m) (fun x hx => by rw [hbb' x hx])
  obtain ⟨Λ, hΛ, hΛp, hΛc⟩ := hL n c hc hcp
  have r1 : ∀ x ∈ slab [i], N.Rel m (Λ x) (b x) := fun x hx =>
    rel_of_factorMap_eq ((hΛc x).trans (hc1 x hx))
  have r2 : ∀ x ∈ slab l, N.Rel m (Λ x) (b' x) := fun x hx =>
    rel_of_factorMap_eq ((hΛc x).trans (hc2 x hx))
  obtain ⟨E, hE, hEp, hE1, hE2⟩ := exists_eq_on_slab hτ (r := m + 1) i l
    (P := fun x => difference hk (Λ x) (b x)) (Q := fun x => difference hk (Λ x) (b' x))
    (isPolynomialLTOn_difference hΛ hb r1) (isPolynomialLTOn_difference hΛ hb' r2)
    (hΛp.difference hbp) (hΛp.difference hb'p)
    (fun x hx => by rw [hbb' x hx])
  refine ⟨fun y => E y +ᵥ Λ y, isPolynomialMap_vadd hE hΛ, hEp.vadd hΛp, fun x hx => ?_,
    fun x hx => ?_⟩
  · simp only [hE1 x hx]
    rw [difference_vadd (r1 x hx)]
  · simp only [hE2 x hx]
    rw [difference_vadd (r2 x hx)]

end Nilspace

end B0058
