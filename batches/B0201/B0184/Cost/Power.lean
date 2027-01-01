module

public import B0184.Cost.Uncertainty

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

variable {Ω α : Type} [Fintype Ω]

theorem entropy_const {μ : Ω → ℝ} (hμ : IsLaw μ) (c : α) : entropy μ (fun _ => c) = 0 := by
  have h : law μ (fun _ => c) c = 1 := by
    rw [law_def]
    simp [hμ.2]
  rw [entropy_eq hμ.1]
  simp [h]

theorem entropy_subsingleton [Subsingleton Ω] {μ : Ω → ℝ} (hμ : IsLaw μ) (f : Ω → α) :
    entropy μ f = 0 := by
  have hne : Nonempty Ω := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := hμ.2
    simp at this
  obtain ⟨ω₀⟩ := hne
  rw [entropy_congr hμ.1 (g := fun _ => f ω₀) fun ω ω' _ _ => by
    rw [Subsingleton.elim ω ω₀, Subsingleton.elim ω' ω₀]]
  exact entropy_const hμ _

variable {A B A' B' : Type}

instance uniqueFinZeroPair (A B : Type) : Unique ((Fin 0 → A) × (Fin 0 → B)) where
  default := (Fin.elim0, Fin.elim0)
  uniq _ := Prod.ext (funext fun i => i.elim0) (funext fun i => i.elim0)

def consEquiv (n : ℕ) (A : Type) : (Fin (n + 1) → A) ≃ A × (Fin n → A) where
  toFun x := (x 0, Fin.tail x)
  invFun p := Fin.cons p.1 p.2
  left_inv x := Fin.cons_self_tail x
  right_inv p := by simp

def appendEquiv (m n : ℕ) (A : Type) : (Fin m → A) × (Fin n → A) ≃ (Fin (m + n) → A) where
  toFun p := Fin.append p.1 p.2
  invFun x := (fun i => x (Fin.castAdd n i), fun i => x (Fin.natAdd m i))
  left_inv p := by simp
  right_inv x := Fin.append_castAdd_natAdd

theorem power_succ (P : Table A B) (n : ℕ) (z : (Fin (n + 1) → A) × (Fin (n + 1) → B)) :
    power P (n + 1) z = tensor P (power P n)
      (((consEquiv n A).symm.symm z.1), ((consEquiv n B).symm.symm z.2)) := by
  simp only [Equiv.symm_symm, power, tensor, consEquiv, Equiv.coe_fn_mk]
  rw [Fin.prod_univ_succ]
  rfl

theorem power_add (P : Table A B) (m n : ℕ) (z : (Fin (m + n) → A) × (Fin (m + n) → B)) :
    power P (m + n) z = tensor (power P m) (power P n)
      (((appendEquiv m n A).symm z.1), ((appendEquiv m n B).symm z.2)) := by
  simp only [power, tensor, appendEquiv, Equiv.coe_fn_symm_mk]
  rw [Fin.prod_univ_add]

theorem power_one (P : Table A B) (z : (Fin 1 → A) × (Fin 1 → B)) :
    power P 1 z = P (((Equiv.funUnique (Fin 1) A).symm.symm z.1),
      ((Equiv.funUnique (Fin 1) B).symm.symm z.2)) := by
  simp [power]

section Fin

variable [Fintype A] [Fintype B] [Fintype A'] [Fintype B']

theorem isLaw_congr {P : Table A B} {Q : Table A' B'} (e₁ : A ≃ A') (e₂ : B ≃ B')
    (h : ∀ z, Q z = P (e₁.symm z.1, e₂.symm z.2)) (hP : IsLaw P) : IsLaw Q := by
  have : Q = fun z => P ((e₁.prodCongr e₂).symm z) := funext h
  rw [this]
  exact isLaw_equiv hP _

theorem M_congr {P : Table A B} {Q : Table A' B'} (e₁ : A ≃ A') (e₂ : B ≃ B')
    (h : ∀ z, Q z = P (e₁.symm z.1, e₂.symm z.2)) (hP : IsLaw P) : M Q = M P := by
  have : Q = fun z => P ((e₁.prodCongr e₂).symm z) := funext h
  rw [this]
  simp only [M, mutualInfo]
  rw [entropy_equiv hP.1, entropy_equiv hP.1, entropy_equiv hP.1]
  simp only [Equiv.symm_symm, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd]
  rw [entropy_comp_injective hP.1 Prod.fst e₁.injective,
    entropy_comp_injective hP.1 Prod.snd e₂.injective,
    entropy_congr hP.1 (f := fun i : A × B => (e₁ i.1, e₂ i.2)) (g := fun i => (i.1, i.2))
      fun _ _ _ _ => by simp only [Prod.mk.injEq, e₁.injective.eq_iff, e₂.injective.eq_iff]]

theorem isLaw_power {P : Table A B} (hP : IsLaw P) : ∀ n, IsLaw (power P n)
  | 0 => by
    refine ⟨fun z => by simp [power], ?_⟩
    rw [Fintype.sum_unique]
    simp [power]
  | n + 1 => isLaw_congr (consEquiv n A).symm (consEquiv n B).symm (power_succ P n)
      (isLaw_tensor hP (isLaw_power hP n))

theorem E_power_zero {P : Table A B} (hP : IsLaw P) : E (power P 0) = 0 := by
  refine le_antisymm ?_ (E_nonneg _)
  have h := E_le (Extension.base (power P 0) (isLaw_power hP 0))
  rw [Extension.base, Extension.ofRecords_costE] at h
  have hz : costEOf (power P 0) Prod.fst Prod.snd (fun _ => ()) = 0 := by
    simp only [costEOf, condMutualInfo, entropy_subsingleton (isLaw_power hP 0)]
    ring
  linarith

theorem M_power_zero {P : Table A B} (hP : IsLaw P) : M (power P 0) = 0 := by
  simp only [M, mutualInfo, entropy_subsingleton (isLaw_power hP 0)]
  ring

theorem E_power {P : Table A B} (hP : IsLaw P) : ∀ n : ℕ, E (power P n) = n * E P
  | 0 => by rw [E_power_zero hP]; simp
  | n + 1 => by
    rw [E_congr (consEquiv n A).symm (consEquiv n B).symm (power_succ P n),
      E_tensor hP (isLaw_power hP n), E_power hP n]
    push_cast
    ring

theorem M_power {P : Table A B} (hP : IsLaw P) : ∀ n : ℕ, M (power P n) = n * M P
  | 0 => by rw [M_power_zero hP]; simp
  | n + 1 => by
    rw [M_congr (consEquiv n A).symm (consEquiv n B).symm (power_succ P n)
        (isLaw_tensor hP (isLaw_power hP n)),
      M_tensor hP (isLaw_power hP n), M_power hP n]
    push_cast
    ring

theorem T_power_add {P : Table A B} (hP : IsLaw P) (m n : ℕ) :
    T (power P (m + n)) ≤ T (power P m) + T (power P n) := by
  rw [T_congr (appendEquiv m n A) (appendEquiv m n B) (power_add P m n)]
  exact T_tensor_le (isLaw_power hP m) (isLaw_power hP n)

omit [Fintype A] [Fintype B] in
theorem T_power_one (P : Table A B) : T (power P 1) = T P :=
  T_congr (Equiv.funUnique (Fin 1) A).symm (Equiv.funUnique (Fin 1) B).symm (power_one P)

theorem E_add_T_power {P : Table A B} (hP : IsLaw P) (n : ℕ) :
    (n : ℝ) * (M P - E P) ≤ T (power P n) := by
  have h := M_le_E_add_T (isLaw_power hP n)
  rw [M_power hP, E_power hP] at h
  linarith

end Fin

end B0184
