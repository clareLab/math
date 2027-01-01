module

public import B0201.Compactness
public import B0184.Cost.Power

@[expose] public section

noncomputable section

namespace B0201

open B0184 Finset Real Classical

section Extensions

variable {A B : Type} [Fintype A] [Fintype B] {P : Table A B}

def IsCopyCoupling.firstExtension {Q : A × A × B → ℝ} (hQ : IsCopyCoupling P Q) :
    Extension P where
  Ω := A × A × B
  μ := Q
  isLaw := hQ.1
  X := fun z => z.1
  Y := fun z => z.2.2
  C := fun _ => 0
  D := fun _ => 0
  marginal := hQ.2.1

def IsCopyCoupling.secondExtension {Q : A × A × B → ℝ} (hQ : IsCopyCoupling P Q) :
    Extension P where
  Ω := A × A × B
  μ := Q
  isLaw := hQ.1
  X := fun z => z.2.1
  Y := fun z => z.2.2
  C := fun _ => 0
  D := fun _ => 0
  marginal := hQ.2.2

end Extensions

section Relabel

variable {A B A' B' : Type} [Fintype A] [Fintype B] [Fintype A'] [Fintype B']

def relabelEquiv (e₁ : A ≃ A') (e₂ : B ≃ B') : A × A × B ≃ A' × A' × B' :=
  e₁.prodCongr (e₁.prodCongr e₂)

theorem copyCoupling_relabel {P : Table A B} {P' : Table A' B'} (e₁ : A ≃ A') (e₂ : B ≃ B')
    (h : ∀ z, P' z = P (e₁.symm z.1, e₂.symm z.2)) {Q : A × A × B → ℝ}
    (hQ : IsCopyCoupling P Q) :
    IsCopyCoupling P' (fun w => Q ((relabelEquiv e₁ e₂).symm w)) ∧
      copyInfo (fun w => Q ((relabelEquiv e₁ e₂).symm w)) = copyInfo Q := by
  set σ := relabelEquiv e₁ e₂
  have hl : ∀ {γ : Type} (f : A' × A' × B' → γ) (x : γ),
      law (fun w => Q (σ.symm w)) f x = law Q (fun ω => f (σ ω)) x := fun f x => by
    rw [law_equiv σ.symm Q f x, Equiv.symm_symm]
  refine ⟨⟨isLaw_equiv hQ.1 σ.symm, ?_, ?_⟩, ?_⟩
  · funext z
    rw [hl, h]
    exact law_map_equiv hQ.firstExtension e₁ e₂ z
  · funext z
    rw [hl, h]
    exact law_map_equiv hQ.secondExtension e₁ e₂ z
  · have he : ∀ {γ : Type} (f : A' × A' × B' → γ),
        entropy (fun w => Q (σ.symm w)) f = entropy Q (fun ω => f (σ ω)) := fun f =>
      entropy_eq_of_law_eq (fun w => hQ.1.1 _) hQ.1.1 _ _ fun x => hl f x
    simp only [copyInfo, mutualInfo, he]
    have e1 : entropy Q (fun ω => (σ ω).1) = entropy Q (fun ω => ω.1) :=
      entropy_comp_injective hQ.1.1 (fun ω => ω.1) e₁.injective
    have e2 : entropy Q (fun ω => (σ ω).2.1) = entropy Q (fun ω => ω.2.1) :=
      entropy_comp_injective hQ.1.1 (fun ω => ω.2.1) e₁.injective
    have e3 : entropy Q (fun ω => ((σ ω).1, (σ ω).2.1)) = entropy Q (fun ω => (ω.1, ω.2.1)) :=
      entropy_congr hQ.1.1 fun _ _ _ _ => by
        simp only [σ, relabelEquiv, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd,
          Prod.mk.injEq, e₁.injective.eq_iff]
    rw [e1, e2, e3]

theorem copyInfo_image_subset {P : Table A B} {P' : Table A' B'} (e₁ : A ≃ A') (e₂ : B ≃ B')
    (h : ∀ z, P' z = P (e₁.symm z.1, e₂.symm z.2)) :
    copyInfo '' {Q | IsCopyCoupling P Q} ⊆ copyInfo '' {Q | IsCopyCoupling P' Q} := by
  rintro _ ⟨Q, hQ, rfl⟩
  obtain ⟨h₁, h₂⟩ := copyCoupling_relabel e₁ e₂ h hQ
  exact ⟨_, h₁, h₂⟩

theorem rowCopyBound_congr {P : Table A B} {P' : Table A' B'} (e₁ : A ≃ A') (e₂ : B ≃ B')
    (h : ∀ z, P' z = P (e₁.symm z.1, e₂.symm z.2)) : rowCopyBound P' = rowCopyBound P := by
  have h' : ∀ z, P z = P' (e₁.symm.symm z.1, e₂.symm.symm z.2) := fun z => by
    rw [h]
    simp
  unfold rowCopyBound
  rw [(copyInfo_image_subset e₁ e₂ h).antisymm (copyInfo_image_subset e₁.symm e₂.symm h')]

end Relabel

section Tensor

variable {A B U V : Type} [Fintype A] [Fintype B] [Fintype U] [Fintype V]
  {P : Table A B} {P' : Table U V}

theorem rowCopyBound_tensor_ge (hP : IsLaw P) (hP' : IsLaw P') :
    rowCopyBound P + rowCopyBound P' ≤ rowCopyBound (tensor P P') := by
  refine le_rowCopyBound (isLaw_tensor hP hP') fun Q hQ => ?_
  have hμ := hQ.1
  have l₁ := law_tensor_fst hP' hQ.firstExtension
  have l₂ := law_tensor_fst hP' hQ.secondExtension
  have l₁' := law_tensor_snd hP hQ.firstExtension
  have l₂' := law_tensor_snd hP hQ.secondExtension
  have k := rowCopyBound_le (isCopyCoupling_law hμ (fun z => z.1.1) (fun z => z.2.1.1)
    (fun z => z.2.2.1) l₁ l₂)
  have k' := rowCopyBound_le (isCopyCoupling_law hμ (fun z => z.1.2) (fun z => z.2.1.2)
    (fun z => z.2.2.2) l₁' l₂')
  rw [copyInfo_law hμ.1] at k k'
  have hi : IndepPair Q (fun z => z.1.1) (fun z => z.1.2) :=
    indepPair_comp (indep_tensor hP hP' hQ.firstExtension) Prod.fst Prod.fst
  have hs := entropy_pair_of_indep hμ.1 hi
  let v : Fin 4 → (A × U) × (A × U) × (B × V) → ℕ :=
    ![fun z => code z.1.1, fun z => code z.1.2, fun z => code z.2.1.1, fun z => code z.2.1.2]
  have d0 : Determines v {0} (fun z => z.1.1) := determines_code fun _ => rfl
  have d1 : Determines v {1} (fun z => z.1.2) := determines_code fun _ => rfl
  have d2 : Determines v {2} (fun z => z.2.1.1) := determines_code fun _ => rfl
  have d3 : Determines v {3} (fun z => z.2.1.2) := determines_code fun _ => rfl
  have d01 : Determines v {0, 1} (fun z => z.1) :=
    determines_congr (determines_pair d0 d1) (by decide)
  have d23 : Determines v {2, 3} (fun z => z.2.1) :=
    determines_congr (determines_pair d2 d3) (by decide)
  have d01' : Determines v {0, 1} (fun z => (z.1.1, z.1.2)) :=
    determines_congr (determines_pair d0 d1) (by decide)
  unfold copyInfo
  rw [mi_sets hμ.1 d01 d23 {0, 1, 2, 3}]
  rw [mi_sets hμ.1 d0 d2 {0, 2}] at k
  rw [mi_sets hμ.1 d1 d3 {1, 3}] at k'
  rw [entropy_sets hμ.1 d01', entropy_sets hμ.1 d0, entropy_sets hμ.1 d1] at hs
  have n1 := cmi_sets_nonneg hμ v {0} {1} {2, 3} {0, 2, 3} {1, 2, 3} {0, 1, 2, 3}
  have n2 := cmi_sets_nonneg hμ v {0} {3} {2} {0, 2} {2, 3} {0, 2, 3}
  have n3 := cmi_sets_nonneg hμ v {1} {2} {3} {1, 3} {2, 3} {1, 2, 3}
  linarith

theorem rowCopyBound_tensor_le (hP : IsLaw P) (hP' : IsLaw P') :
    rowCopyBound (tensor P P') ≤ rowCopyBound P + rowCopyBound P' := by
  obtain ⟨Q, hQ, eQ⟩ := exists_copyCoupling_eq hP
  obtain ⟨Q', hQ', eQ'⟩ := exists_copyCoupling_eq hP'
  have hw := isLaw_prodWeight hQ.1 hQ'.1
  have m₁ : law (prodWeight Q Q') (fun ω => ((ω.1.1, ω.2.1), (ω.1.2.2, ω.2.2.2))) =
      tensor P P' := by
    funext z
    rw [law_eq_of_iff (prodWeight Q Q') (g := fun ω => ((ω.1.1, ω.1.2.2), (ω.2.1, ω.2.2.2)))
      (b := ((z.1.1, z.2.1), (z.1.2, z.2.2))) fun ω => by
        simp only [Prod.ext_iff]
        tauto]
    rw [law_prodWeight_pair (fun ω : A × A × B => (ω.1, ω.2.2))
      (fun ω : U × U × V => (ω.1, ω.2.2)), hQ.2.1, hQ'.2.1]
    rfl
  have m₂ : law (prodWeight Q Q') (fun ω => ((ω.1.2.1, ω.2.2.1), (ω.1.2.2, ω.2.2.2))) =
      tensor P P' := by
    funext z
    rw [law_eq_of_iff (prodWeight Q Q') (g := fun ω => ((ω.1.2.1, ω.1.2.2), (ω.2.2.1, ω.2.2.2)))
      (b := ((z.1.1, z.2.1), (z.1.2, z.2.2))) fun ω => by
        simp only [Prod.ext_iff]
        tauto]
    rw [law_prodWeight_pair (fun ω : A × A × B => (ω.2.1, ω.2.2))
      (fun ω : U × U × V => (ω.2.1, ω.2.2)), hQ.2.2, hQ'.2.2]
    rfl
  have hc := isCopyCoupling_law hw (fun ω => (ω.1.1, ω.2.1)) (fun ω => (ω.1.2.1, ω.2.2.1))
    (fun ω => (ω.1.2.2, ω.2.2.2)) m₁ m₂
  refine (rowCopyBound_le hc).trans ?_
  rw [copyInfo_law hw.1, mutualInfo_prodWeight hQ.1 hQ'.1 (fun ω => ω.1) (fun ω => ω.2.1)
    (fun ω => ω.1) (fun ω => ω.2.1), ← eQ, ← eQ']
  exact le_rfl

theorem rowCopyBound_tensor (hP : IsLaw P) (hP' : IsLaw P') :
    rowCopyBound (tensor P P') = rowCopyBound P + rowCopyBound P' :=
  le_antisymm (rowCopyBound_tensor_le hP hP') (rowCopyBound_tensor_ge hP hP')

end Tensor

section Power

variable {A B : Type} [Fintype A] [Fintype B] {P : Table A B}

theorem rowCopyBound_power_zero (hP : IsLaw P) : rowCopyBound (power P 0) = 0 := by
  obtain ⟨Q, hQ, eQ⟩ := exists_copyCoupling_eq (isLaw_power hP 0)
  rw [← eQ]
  have h1 : (fun z : (Fin 0 → A) × (Fin 0 → A) × (Fin 0 → B) => z.1) = fun _ => Fin.elim0 :=
    funext fun _ => funext fun i => i.elim0
  have h2 : (fun z : (Fin 0 → A) × (Fin 0 → A) × (Fin 0 → B) => z.2.1) = fun _ => Fin.elim0 :=
    funext fun _ => funext fun i => i.elim0
  have h3 : (fun z : (Fin 0 → A) × (Fin 0 → A) × (Fin 0 → B) => (z.1, z.2.1)) =
      fun _ => (Fin.elim0, Fin.elim0) :=
    funext fun _ => Prod.ext (funext fun i => i.elim0) (funext fun i => i.elim0)
  simp only [copyInfo, mutualInfo]
  rw [h1, h2, h3, entropy_const hQ.1, entropy_const hQ.1]
  ring

theorem rowCopyBound_power (hP : IsLaw P) : ∀ n : ℕ, rowCopyBound (power P n) = n * rowCopyBound P
  | 0 => by rw [rowCopyBound_power_zero hP, Nat.cast_zero, zero_mul]
  | n + 1 => by
    rw [rowCopyBound_congr (consEquiv n A).symm (consEquiv n B).symm (power_succ P n),
      rowCopyBound_tensor hP (isLaw_power hP n), rowCopyBound_power hP n]
    push_cast
    ring

theorem copy_bound_additive :
  ∀ {A B U V : Type} [Fintype A] [Fintype B] [Fintype U] [Fintype V]
    (P : Table A B) (P' : Table U V), IsLaw P → IsLaw P' →
    rowCopyBound (tensor P P') = rowCopyBound P + rowCopyBound P' ∧
    ∀ n : ℕ, rowCopyBound (power P n) = n * rowCopyBound P := fun _ _ hP hP' =>
  ⟨rowCopyBound_tensor hP hP', rowCopyBound_power hP⟩

end Power

end B0201
