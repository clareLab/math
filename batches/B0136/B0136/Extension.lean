module

public import B0136.Space
public import B0136.Transport

@[expose] public section

namespace B0136

abbrev ElementaryAbelianGroup : Type := Multiplicative (Fin 3 → ZMod 2)

def character (l : Space) : ElementaryAbelianGroup →* ℤˣ where
  toFun g := if dot l (toSpace g) = 0 then (1 : ℤˣ) else -1
  map_one' := by simp [toSpace_one, dot_zero_right]
  map_mul' g k := by
    show (if dot l (toSpace (g * k)) = 0 then (1 : ℤˣ) else -1) =
      (if dot l (toSpace g) = 0 then (1 : ℤˣ) else -1) *
        (if dot l (toSpace k) = 0 then (1 : ℤˣ) else -1)
    rw [toSpace_mul, dot_add_right]
    generalize dot l (toSpace g) = a
    generalize dot l (toSpace k) = b
    revert a b
    decide

theorem character_coe (l : Space) (g : ElementaryAbelianGroup) :
    (character l g : ℤ) = sign (dot l (toSpace g)) := by
  simp only [character, MonoidHom.coe_mk, OneHom.coe_mk, sign]
  split_ifs <;> rfl

theorem character_mul_self (χ : ElementaryAbelianGroup →* ℤˣ) (g : ElementaryAbelianGroup) :
    (χ g : ℤ) * χ g = 1 := by
  rcases Int.units_eq_one_or (χ g) with h | h <;> simp [h]

def generator (j : Fin 3) : ElementaryAbelianGroup := Multiplicative.ofAdd (Pi.single j 1)

theorem eq_mul_generators (g : ElementaryAbelianGroup) :
    g = Multiplicative.ofAdd (Pi.single 0 (Multiplicative.toAdd g 0) : Fin 3 → ZMod 2) *
      Multiplicative.ofAdd (Pi.single 1 (Multiplicative.toAdd g 1) : Fin 3 → ZMod 2) *
      Multiplicative.ofAdd (Pi.single 2 (Multiplicative.toAdd g 2) : Fin 3 → ZMod 2) := by
  apply Multiplicative.toAdd.injective
  funext j
  fin_cases j <;> simp

theorem ofAdd_single_cases (j : Fin 3) (c : ZMod 2) :
    Multiplicative.ofAdd (Pi.single j c) = (1 : ElementaryAbelianGroup) ∨
      Multiplicative.ofAdd (Pi.single j c) = generator j := by
  rcases (by decide : ∀ e : ZMod 2, e = 0 ∨ e = 1) c with rfl | rfl
  · left
    simp
  · right
    rfl

variable {V V' : Type*} [AddCommGroup V] [AddCommGroup V']

def RepresentationIso {W W' : Type*} [AddCommGroup W] [AddCommGroup W']
    (ρ : Representation ℤ ElementaryAbelianGroup W)
    (ρ' : Representation ℤ ElementaryAbelianGroup W') : Prop :=
  ∃ f : W ≃ₗ[ℤ] W', ∀ g v, f (ρ g v) = ρ' g (f v)

theorem RepresentationIso.symm {ρ : Representation ℤ ElementaryAbelianGroup V}
    {ρ' : Representation ℤ ElementaryAbelianGroup V'} (h : RepresentationIso ρ ρ') :
    RepresentationIso ρ' ρ := by
  obtain ⟨f, hf⟩ := h
  refine ⟨f.symm, fun g v => ?_⟩
  apply f.injective
  rw [LinearEquiv.apply_symm_apply, hf, LinearEquiv.apply_symm_apply]

theorem RepresentationIso.trans {W : Type*} [AddCommGroup W]
    {ρ : Representation ℤ ElementaryAbelianGroup V}
    {ρ' : Representation ℤ ElementaryAbelianGroup V'}
    {ρ'' : Representation ℤ ElementaryAbelianGroup W}
    (h : RepresentationIso ρ ρ') (h' : RepresentationIso ρ' ρ'') : RepresentationIso ρ ρ'' := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨f', hf'⟩ := h'
  exact ⟨f.trans f', fun g v => by simp only [LinearEquiv.trans_apply, hf, hf']⟩

theorem representationIso_transport (e : V ≃ₗ[ℤ] V')
    (ρ : Representation ℤ ElementaryAbelianGroup V) :
    RepresentationIso ρ (transportRepresentation e ρ) :=
  ⟨e, fun g v => by rw [transportRepresentation_apply, LinearEquiv.symm_apply_apply]⟩

def IsCocycle (ρ : Representation ℤ ElementaryAbelianGroup V) (χ : ElementaryAbelianGroup →* ℤˣ)
    (h : ElementaryAbelianGroup → V) : Prop :=
  ∀ g k, h (g * k) = ρ g (h k) + (χ k : ℤ) • h g

theorem IsCocycle.apply_one {ρ : Representation ℤ ElementaryAbelianGroup V}
    {χ : ElementaryAbelianGroup →* ℤˣ} {h : ElementaryAbelianGroup → V} (hh : IsCocycle ρ χ h) :
    h 1 = 0 := by
  have := hh 1 1
  rw [mul_one, _root_.map_one ρ, _root_.map_one χ, one_apply_eq_self, Units.val_one,
    one_smul] at this
  have h2 : h 1 + h 1 = h 1 + 0 := by rw [add_zero]; exact this.symm
  exact add_left_cancel h2

theorem IsCocycle.sub {ρ : Representation ℤ ElementaryAbelianGroup V}
    {χ : ElementaryAbelianGroup →* ℤˣ} {h h' : ElementaryAbelianGroup → V}
    (hh : IsCocycle ρ χ h) (hh' : IsCocycle ρ χ h') : IsCocycle ρ χ (h' - h) := by
  intro g k
  simp only [Pi.sub_apply, hh g k, hh' g k, map_sub, smul_sub]
  abel

theorem IsCocycle.map (Q : V ≃ₗ[ℤ] V') {ρ : Representation ℤ ElementaryAbelianGroup V}
    {ρ' : Representation ℤ ElementaryAbelianGroup V'} (hQ : ∀ g v, Q (ρ g v) = ρ' g (Q v))
    {χ : ElementaryAbelianGroup →* ℤˣ} {h : ElementaryAbelianGroup → V} (hh : IsCocycle ρ χ h) :
    IsCocycle ρ' χ (fun g => Q (h g)) := by
  intro g k
  simp only [hh g k, map_add, map_zsmul, hQ]

def blockRepresentation (ρ : Representation ℤ ElementaryAbelianGroup V)
    (χ : ElementaryAbelianGroup →* ℤˣ) (h : ElementaryAbelianGroup → V) (hh : IsCocycle ρ χ h) :
    Representation ℤ ElementaryAbelianGroup (ℤ × V) where
  toFun g :=
    { toFun := fun p => ((χ g : ℤ) * p.1, ρ g p.2 + p.1 • h g)
      map_add' := fun p q => by
        refine Prod.ext ?_ ?_
        · simp only [Prod.fst_add]
          ring
        · simp only [Prod.snd_add, Prod.fst_add, map_add, add_smul]
          abel
      map_smul' := fun c p => by
        refine Prod.ext ?_ ?_
        · simp only [Prod.smul_fst, smul_eq_mul, RingHom.id_apply]
          ring
        · simp only [Prod.smul_snd, Prod.smul_fst, map_zsmul, smul_add, RingHom.id_apply,
            smul_eq_mul, mul_smul] }
  map_one' := by
    refine LinearMap.ext fun p => Prod.ext ?_ ?_
    · simp
    · simp [hh.apply_one]
  map_mul' g k := by
    refine LinearMap.ext fun p => Prod.ext ?_ ?_
    · simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, Units.val_mul, mul_apply_eq_comp]
      ring
    · simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, mul_apply_eq_comp, hh g k,
        map_add, map_zsmul, smul_add, add_assoc, smul_smul, mul_comm p.1]

theorem blockRepresentation_apply (ρ : Representation ℤ ElementaryAbelianGroup V)
    (χ : ElementaryAbelianGroup →* ℤˣ) (h : ElementaryAbelianGroup → V) (hh : IsCocycle ρ χ h)
    (g : ElementaryAbelianGroup) (p : ℤ × V) :
    blockRepresentation ρ χ h hh g p = ((χ g : ℤ) * p.1, ρ g p.2 + p.1 • h g) := rfl

theorem blockRepresentation_iso_map (Q : V ≃ₗ[ℤ] V') {ρ : Representation ℤ ElementaryAbelianGroup V}
    {ρ' : Representation ℤ ElementaryAbelianGroup V'} (hQ : ∀ g v, Q (ρ g v) = ρ' g (Q v))
    (χ : ElementaryAbelianGroup →* ℤˣ) (h : ElementaryAbelianGroup → V) (hh : IsCocycle ρ χ h) :
    RepresentationIso (blockRepresentation ρ χ h hh)
      (blockRepresentation ρ' χ (fun g => Q (h g)) (hh.map Q hQ)) := by
  refine ⟨LinearEquiv.prodCongr (LinearEquiv.refl ℤ ℤ) Q, fun g p => ?_⟩
  simp only [LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply, blockRepresentation_apply,
    map_add, map_zsmul, hQ]

theorem blockRepresentation_iso_of_coboundary (ρ : Representation ℤ ElementaryAbelianGroup V)
    (χ : ElementaryAbelianGroup →* ℤˣ) (h h' : ElementaryAbelianGroup → V) (hh : IsCocycle ρ χ h)
    (hh' : IsCocycle ρ χ h') (u : V) (hu : ∀ g, h' g = h g + ((χ g : ℤ) • u - ρ g u)) :
    RepresentationIso (blockRepresentation ρ χ h hh) (blockRepresentation ρ χ h' hh') := by
  let f : (ℤ × V) ≃ₗ[ℤ] (ℤ × V) :=
    { toFun := fun p => (p.1, p.2 + p.1 • u)
      invFun := fun p => (p.1, p.2 - p.1 • u)
      map_add' := fun p q => by
        refine Prod.ext rfl ?_
        simp only [Prod.snd_add, Prod.fst_add, add_smul]
        abel
      map_smul' := fun c p => by
        refine Prod.ext rfl ?_
        simp only [Prod.smul_snd, Prod.smul_fst, smul_add, RingHom.id_apply, smul_eq_mul,
          mul_smul]
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  refine ⟨f, fun g p => ?_⟩
  simp only [f, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, blockRepresentation_apply,
    hu g, map_add, map_zsmul]
  refine Prod.ext rfl ?_
  simp only [smul_add, smul_sub, smul_smul, mul_comm p.1]
  abel

end B0136
