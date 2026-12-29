module

public import B0184.Cost.Extension

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

variable {Ω Ω' α β γ α' β' γ' : Type} [Fintype Ω] [Fintype Ω']

theorem law_equiv (σ : Ω ≃ Ω') (μ : Ω' → ℝ) (f : Ω → α) (x : α) :
    law (fun ω => μ (σ ω)) f x = law μ (fun ω' => f (σ.symm ω')) x := by
  rw [law_def, law_def]
  exact sum_equiv σ (fun ω => by simp) (fun _ _ => rfl)

theorem entropy_equiv {μ : Ω' → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (σ : Ω ≃ Ω') (f : Ω → α) :
    entropy (fun ω => μ (σ ω)) f = entropy μ (fun ω' => f (σ.symm ω')) :=
  entropy_eq_of_law_eq (fun ω => hμ (σ ω)) hμ _ _ (law_equiv σ μ f)

theorem isLaw_equiv {μ : Ω' → ℝ} (hμ : IsLaw μ) (σ : Ω ≃ Ω') : IsLaw (fun ω => μ (σ ω)) :=
  ⟨fun ω => hμ.1 (σ ω), by rw [Equiv.sum_comp σ μ, hμ.2]⟩

theorem condMutualInfo_prodWeight {μ : Ω → ℝ} {ν : Ω' → ℝ} (hμ : IsLaw μ) (hν : IsLaw ν)
    (f₁ : Ω → α) (g₁ : Ω → β) (h₁ : Ω → γ) (f₂ : Ω' → α') (g₂ : Ω' → β') (h₂ : Ω' → γ') :
    condMutualInfo (prodWeight μ ν) (fun ω => (f₁ ω.1, f₂ ω.2)) (fun ω => (g₁ ω.1, g₂ ω.2))
      (fun ω => (h₁ ω.1, h₂ ω.2)) = condMutualInfo μ f₁ g₁ h₁ + condMutualInfo ν f₂ g₂ h₂ := by
  simp only [condMutualInfo]
  rw [entropy_prodWeight_split hμ hν _ (fun ω => (f₁ ω, h₁ ω)) (fun ω => (f₂ ω, h₂ ω))
      fun _ _ => by simp only [Prod.mk.injEq]; tauto,
    entropy_prodWeight_split hμ hν _ (fun ω => (g₁ ω, h₁ ω)) (fun ω => (g₂ ω, h₂ ω))
      fun _ _ => by simp only [Prod.mk.injEq]; tauto,
    entropy_prodWeight_pair hμ hν,
    entropy_prodWeight_split hμ hν _ (fun ω => (f₁ ω, g₁ ω, h₁ ω)) (fun ω => (f₂ ω, g₂ ω, h₂ ω))
      fun _ _ => by simp only [Prod.mk.injEq]; tauto]
  ring

theorem mutualInfo_prodWeight {μ : Ω → ℝ} {ν : Ω' → ℝ} (hμ : IsLaw μ) (hν : IsLaw ν)
    (f₁ : Ω → α) (g₁ : Ω → β) (f₂ : Ω' → α') (g₂ : Ω' → β') :
    mutualInfo (prodWeight μ ν) (fun ω => (f₁ ω.1, f₂ ω.2)) (fun ω => (g₁ ω.1, g₂ ω.2)) =
      mutualInfo μ f₁ g₁ + mutualInfo ν f₂ g₂ := by
  simp only [mutualInfo]
  rw [entropy_prodWeight_pair hμ hν, entropy_prodWeight_pair hμ hν,
    entropy_prodWeight_split hμ hν _ (fun ω => (f₁ ω, g₁ ω)) (fun ω => (f₂ ω, g₂ ω))
      fun _ _ => by simp only [Prod.mk.injEq]; tauto]
  ring

theorem natPair_injective : Function.Injective (fun p : ℕ × ℕ => Nat.pair p.1 p.2) := by
  intro p q h
  have := Nat.pair_eq_pair.1 h
  exact Prod.ext this.1 this.2

variable {A B U V : Type}

def tensorEquiv (A B U V : Type) : (A × U) × (B × V) ≃ (A × B) × (U × V) where
  toFun z := ((z.1.1, z.2.1), (z.1.2, z.2.2))
  invFun w := ((w.1.1, w.2.1), (w.1.2, w.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

theorem tensor_eq (P : Table A B) (Q : Table U V) (z : (A × U) × (B × V)) :
    tensor P Q z = prodWeight P Q (tensorEquiv A B U V z) := rfl

section Fin

variable [Fintype A] [Fintype B] [Fintype U] [Fintype V]

theorem isLaw_tensor {P : Table A B} {Q : Table U V} (hP : IsLaw P) (hQ : IsLaw Q) :
    IsLaw (tensor P Q) :=
  isLaw_equiv (isLaw_prodWeight hP hQ) (tensorEquiv A B U V)

theorem hX_tensor {P : Table A B} {Q : Table U V} (hP : IsLaw P) (hQ : IsLaw Q) :
    hX (tensor P Q) = hX P + hX Q := by
  unfold hX
  rw [show tensor P Q = fun z => prodWeight P Q (tensorEquiv A B U V z) from rfl,
    entropy_equiv (isLaw_prodWeight hP hQ).1]
  exact entropy_prodWeight_pair hP hQ Prod.fst Prod.fst

theorem hY_tensor {P : Table A B} {Q : Table U V} (hP : IsLaw P) (hQ : IsLaw Q) :
    hY (tensor P Q) = hY P + hY Q := by
  unfold hY
  rw [show tensor P Q = fun z => prodWeight P Q (tensorEquiv A B U V z) from rfl,
    entropy_equiv (isLaw_prodWeight hP hQ).1]
  exact entropy_prodWeight_pair hP hQ Prod.snd Prod.snd

theorem M_tensor {P : Table A B} {Q : Table U V} (hP : IsLaw P) (hQ : IsLaw Q) :
    M (tensor P Q) = M P + M Q := by
  unfold M
  rw [show tensor P Q = fun z => prodWeight P Q (tensorEquiv A B U V z) from rfl]
  simp only [mutualInfo]
  rw [entropy_equiv (isLaw_prodWeight hP hQ).1, entropy_equiv (isLaw_prodWeight hP hQ).1,
    entropy_equiv (isLaw_prodWeight hP hQ).1]
  have e1 : entropy (prodWeight P Q) (fun ω => ((tensorEquiv A B U V).symm ω).1) =
      entropy P Prod.fst + entropy Q Prod.fst := entropy_prodWeight_pair hP hQ Prod.fst Prod.fst
  have e2 : entropy (prodWeight P Q) (fun ω => ((tensorEquiv A B U V).symm ω).2) =
      entropy P Prod.snd + entropy Q Prod.snd := entropy_prodWeight_pair hP hQ Prod.snd Prod.snd
  have e3 : entropy (prodWeight P Q)
      (fun ω => (((tensorEquiv A B U V).symm ω).1, ((tensorEquiv A B U V).symm ω).2)) =
      entropy P (fun z => (z.1, z.2)) + entropy Q (fun z => (z.1, z.2)) :=
    entropy_prodWeight_split hP hQ _ _ _ fun _ _ => by
      simp only [tensorEquiv, Equiv.coe_fn_symm_mk, Prod.mk.injEq]
      tauto
  rw [e1, e2, e3]
  ring

end Fin

theorem law_tensor_marginal {P : Table A B} {Q : Table U V} (r : Extension (tensor P Q))
    (z₁ : A × B) (z₂ : U × V) :
    law r.μ (fun i => (((r.X i).1, (r.Y i).1), ((r.X i).2, (r.Y i).2))) (z₁, z₂) =
      P z₁ * Q z₂ := by
  have hm := congrFun r.marginal ((z₁.1, z₂.1), (z₁.2, z₂.2))
  rw [tensor] at hm
  rw [← hm, law_def, law_def]
  refine sum_congr ?_ fun _ _ => rfl
  ext i
  simp only [mem_filter, mem_univ, true_and, Prod.ext_iff]
  tauto

def Extension.prod {P : Table A B} {Q : Table U V} (r : Extension P) (s : Extension Q) :
    Extension (tensor P Q) where
  Ω := r.Ω × s.Ω
  μ := prodWeight r.μ s.μ
  isLaw := isLaw_prodWeight r.isLaw s.isLaw
  X := fun ω => (r.X ω.1, s.X ω.2)
  Y := fun ω => (r.Y ω.1, s.Y ω.2)
  C := fun ω => Nat.pair (r.C ω.1) (s.C ω.2)
  D := fun ω => Nat.pair (r.D ω.1) (s.D ω.2)
  marginal := by
    funext z
    have h := law_prodWeight_pair (μ := r.μ) (ν := s.μ) (fun i => (r.X i, r.Y i))
      (fun i => (s.X i, s.Y i)) (z.1.1, z.2.1) (z.1.2, z.2.2)
    rw [r.marginal, s.marginal] at h
    rw [tensor, ← h, law_def, law_def]
    refine sum_congr ?_ fun _ _ => rfl
    ext i
    simp only [mem_filter, mem_univ, true_and, Prod.ext_iff]
    tauto

theorem Extension.prod_costE {P : Table A B} {Q : Table U V} (r : Extension P)
    (s : Extension Q) : (r.prod s).costE = r.costE + s.costE := by
  have e : (r.prod s).costE = costEOf (prodWeight r.μ s.μ) (fun ω => (r.X ω.1, s.X ω.2))
      (fun ω => (r.Y ω.1, s.Y ω.2))
      (fun ω => (fun p : ℕ × ℕ => Nat.pair p.1 p.2) (r.C ω.1, s.C ω.2)) := rfl
  rw [e, costEOf_comp_aux (isLaw_prodWeight r.isLaw s.isLaw).1 _ _ _ natPair_injective]
  simp only [costEOf]
  rw [condMutualInfo_prodWeight r.isLaw s.isLaw, condMutualInfo_prodWeight r.isLaw s.isLaw,
    condMutualInfo_prodWeight r.isLaw s.isLaw, Extension.costE_eq, Extension.costE_eq,
    costEOf, costEOf]
  ring

theorem Extension.prod_costT {P : Table A B} {Q : Table U V} (r : Extension P)
    (s : Extension Q) : (r.prod s).costT = r.costT + s.costT := by
  have e : (r.prod s).costT = costTOf (prodWeight r.μ s.μ) (fun ω => (r.X ω.1, s.X ω.2))
      (fun ω => (r.Y ω.1, s.Y ω.2))
      (fun ω => (fun p : ℕ × ℕ => Nat.pair p.1 p.2) (r.C ω.1, s.C ω.2))
      (fun ω => (fun p : ℕ × ℕ => Nat.pair p.1 p.2) (r.D ω.1, s.D ω.2)) := rfl
  rw [e, costTOf_comp_aux (isLaw_prodWeight r.isLaw s.isLaw).1 _ _ _ _ natPair_injective
    natPair_injective]
  simp only [costTOf]
  rw [condMutualInfo_prodWeight r.isLaw s.isLaw, condMutualInfo_prodWeight r.isLaw s.isLaw,
    mutualInfo_prodWeight r.isLaw s.isLaw, Extension.costT_eq, Extension.costT_eq,
    costTOf, costTOf]
  ring

section Bounds

variable [Fintype A] [Fintype B] [Fintype U] [Fintype V]

theorem E_tensor_le {P : Table A B} {Q : Table U V} (hP : IsLaw P) (hQ : IsLaw Q) :
    E (tensor P Q) ≤ E P + E Q := by
  have := nonempty_extension hP
  have := nonempty_extension hQ
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨r, hr⟩ := exists_costE_lt (P := P) (half_pos hε)
  obtain ⟨s, hs⟩ := exists_costE_lt (P := Q) (half_pos hε)
  calc E (tensor P Q) ≤ (r.prod s).costE := E_le _
    _ = r.costE + s.costE := r.prod_costE s
    _ < E P + E Q + ε := by linarith

theorem T_tensor_le {P : Table A B} {Q : Table U V} (hP : IsLaw P) (hQ : IsLaw Q) :
    T (tensor P Q) ≤ T P + T Q := by
  have := nonempty_extension hP
  have := nonempty_extension hQ
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨r, hr⟩ := exists_costT_lt (P := P) (half_pos hε)
  obtain ⟨s, hs⟩ := exists_costT_lt (P := Q) (half_pos hε)
  calc T (tensor P Q) ≤ (r.prod s).costT := T_le _
    _ = r.costT + s.costT := r.prod_costT s
    _ < T P + T Q + ε := by linarith

theorem law_tensor_fst {P : Table A B} {Q : Table U V} (hQ : IsLaw Q)
    (r : Extension (tensor P Q)) : law r.μ (fun i => ((r.X i).1, (r.Y i).1)) = P := by
  funext z₁
  rw [law_fst_pair r.μ _ (fun i => ((r.X i).2, (r.Y i).2)) z₁]
  simp_rw [law_tensor_marginal r z₁]
  rw [← mul_sum, hQ.2, mul_one]

theorem law_tensor_snd {P : Table A B} {Q : Table U V} (hP : IsLaw P)
    (r : Extension (tensor P Q)) : law r.μ (fun i => ((r.X i).2, (r.Y i).2)) = Q := by
  funext z₂
  rw [law_snd_pair r.μ (fun i => ((r.X i).1, (r.Y i).1)) _ z₂]
  simp_rw [law_tensor_marginal r _ z₂]
  rw [← sum_mul, hP.2, one_mul]

theorem indep_tensor {P : Table A B} {Q : Table U V} (hP : IsLaw P) (hQ : IsLaw Q)
    (r : Extension (tensor P Q)) :
    IndepPair r.μ (fun i => ((r.X i).1, (r.Y i).1)) (fun i => ((r.X i).2, (r.Y i).2)) := by
  intro z₁ z₂
  rw [law_tensor_marginal, law_tensor_fst hQ, law_tensor_snd hP]

theorem E_tensor_ge {P : Table A B} {Q : Table U V} (hP : IsLaw P) (hQ : IsLaw Q) :
    E P + E Q ≤ E (tensor P Q) := by
  have := nonempty_extension (isLaw_tensor hP hQ)
  refine le_E fun r => ?_
  let μ := r.μ
  have hμ := r.isLaw
  let X₁ : r.Ω → A := fun i => (r.X i).1
  let X₂ : r.Ω → U := fun i => (r.X i).2
  let Y₁ : r.Ω → B := fun i => (r.Y i).1
  let Y₂ : r.Ω → V := fun i => (r.Y i).2
  let W₂ : r.Ω → ℕ := fun i => Nat.pair (r.C i) (code (X₁ i, Y₁ i))
  let r₁ : Extension P := ⟨r.Ω, μ, hμ, X₁, Y₁, r.C, r.C, law_tensor_fst hQ r⟩
  let r₂ : Extension Q := ⟨r.Ω, μ, hμ, X₂, Y₂, W₂, W₂, law_tensor_snd hP r⟩
  have h₁ : E P ≤ r₁.costE := E_le r₁
  have h₂ : E Q ≤ r₂.costE := E_le r₂
  let v : Fin 5 → r.Ω → ℕ := ![fun i => code (X₁ i), fun i => code (X₂ i),
    fun i => code (Y₁ i), fun i => code (Y₂ i), r.C]
  have d0 : Determines v {0} X₁ := determines_code fun _ => rfl
  have d1 : Determines v {1} X₂ := determines_code fun _ => rfl
  have d2 : Determines v {2} Y₁ := determines_code fun _ => rfl
  have d3 : Determines v {3} Y₂ := determines_code fun _ => rfl
  have d4 : Determines v {4} r.C := determines_eq fun _ => rfl
  have dX : Determines v {0, 1} r.X :=
    determines_congr (determines_pair d0 d1) (by decide)
  have dY : Determines v {2, 3} r.Y :=
    determines_congr (determines_pair d2 d3) (by decide)
  have dW : Determines v {0, 2, 4} W₂ := by
    have hp := determines_pair d4 (determines_pair d0 d2)
    intro ω ω'
    have hinj : Function.Injective (fun p : ℕ × A × B => Nat.pair p.1 (code p.2)) := by
      intro p q h
      have := Nat.pair_eq_pair.1 h
      exact Prod.ext this.1 (code_injective this.2)
    rw [show (W₂ ω = W₂ ω') ↔ (r.C ω, X₁ ω, Y₁ ω) = (r.C ω', X₁ ω', Y₁ ω') from
      hinj.eq_iff (a := (r.C ω, X₁ ω, Y₁ ω)) (b := (r.C ω', X₁ ω', Y₁ ω')),
      hp ω ω']
    have hs : ({4} ∪ ({0} ∪ {2}) : Finset (Fin 5)) = {0, 2, 4} := by decide
    rw [hs]
  have eR : r.costE = costEOf μ r.X r.Y r.C := rfl
  have eR₁ : r₁.costE = costEOf μ X₁ Y₁ r.C := rfl
  have eR₂ : r₂.costE = costEOf μ X₂ Y₂ W₂ := rfl
  simp only [costEOf] at eR eR₁ eR₂
  rw [cmi_sets hμ.1 dX dY d4 {0, 1, 4} {2, 3, 4} {0, 1, 2, 3, 4},
    cmi_sets hμ.1 d4 dX dY {2, 3, 4} {0, 1, 2, 3} {0, 1, 2, 3, 4},
    cmi_sets hμ.1 d4 dY dX {0, 1, 4} {0, 1, 2, 3} {0, 1, 2, 3, 4}] at eR
  rw [cmi_sets hμ.1 d0 d2 d4 {0, 4} {2, 4} {0, 2, 4},
    cmi_sets hμ.1 d4 d0 d2 {2, 4} {0, 2} {0, 2, 4},
    cmi_sets hμ.1 d4 d2 d0 {0, 4} {0, 2} {0, 2, 4}] at eR₁
  rw [cmi_sets hμ.1 d1 d3 dW {0, 1, 2, 4} {0, 2, 3, 4} {0, 1, 2, 3, 4},
    cmi_sets hμ.1 dW d1 d3 {0, 2, 3, 4} {1, 3} {0, 1, 2, 3, 4},
    cmi_sets hμ.1 dW d3 d1 {0, 1, 2, 4} {1, 3} {0, 1, 2, 3, 4}] at eR₂
  have hind := indep_tensor hP hQ r
  have i1 : setEntropy μ v {0, 1, 2, 3} = setEntropy μ v {0, 2} + setEntropy μ v {1, 3} := by
    rw [← entropy_sets hμ.1 (determines_congr (t := {0, 1, 2, 3})
      (determines_pair (determines_pair d0 d2)
      (determines_pair d1 d3)) (by decide)), entropy_pair_of_indep hμ.1 hind,
      entropy_sets hμ.1 (determines_congr (t := {0, 2}) (determines_pair d0 d2) (by decide)),
      entropy_sets hμ.1 (determines_congr (t := {1, 3}) (determines_pair d1 d3) (by decide))]
  have i2 : setEntropy μ v {0, 1} = setEntropy μ v {0} + setEntropy μ v {1} := by
    rw [← entropy_sets hμ.1 dX, ← entropy_sets hμ.1 d0, ← entropy_sets hμ.1 d1]
    exact entropy_pair_of_indep hμ.1 (indepPair_comp hind Prod.fst Prod.fst)
  have i3 : setEntropy μ v {2, 3} = setEntropy μ v {2} + setEntropy μ v {3} := by
    rw [← entropy_sets hμ.1 dY, ← entropy_sets hμ.1 d2, ← entropy_sets hμ.1 d3]
    exact entropy_pair_of_indep hμ.1 (indepPair_comp hind Prod.snd Prod.snd)
  have c1 := cmi_sets_nonneg hμ v {1} {2} {0, 4} {0, 1, 4} {0, 2, 4} {0, 1, 2, 4}
  have c2 := cmi_sets_nonneg hμ v {3} {0} {2, 4} {2, 3, 4} {0, 2, 4} {0, 2, 3, 4}
  linarith

theorem E_tensor {P : Table A B} {Q : Table U V} (hP : IsLaw P) (hQ : IsLaw Q) :
    E (tensor P Q) = E P + E Q :=
  le_antisymm (E_tensor_le hP hQ) (E_tensor_ge hP hQ)

end Bounds

end B0184
