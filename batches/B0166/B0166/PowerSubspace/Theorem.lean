module

public import B0166.PowerSubspace.Estimates

@[expose] public section

noncomputable section

namespace B0166

open Finset Module

section Nilpotent

variable {F A : Type} [Field F] [AddCommGroup A] [Module F A] (μ : BilinearProduct F A)
  (hμ : IsCommAssocProduct μ)

theorem mulMap_pow_eq_foldr (u a : A) (m : ℕ) :
    mulMap μ hμ (toUnitization μ hμ u ^ m) a =
      (List.replicate m u).foldr (binaryProduct μ) a := by
  induction m with
  | zero => rw [pow_zero, mulMap_one, List.replicate_zero, List.foldr_nil]
  | succ m ih =>
    rw [pow_succ', mulMap_mul, ih, mulMap_toUnitization, List.replicate_succ, List.foldr_cons]
    rfl

theorem finrank_powerRange_lt [FiniteDimensional F A]
    (hnil : IsNilpotentProduct (binaryProduct μ)) {n : ℕ} (hn : 1 ≤ n)
    (hpos : 0 < finrank F A) (u : A) : finrank F (powerRange μ hμ n u) < finrank F A := by
  by_contra hge
  push Not at hge
  have htop : powerRange μ hμ n u = ⊤ :=
    Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) hge)
  have hk : ∀ k : ℕ, ∀ a : A, ∃ b, mulMap μ hμ (toUnitization μ hμ u ^ (n * k)) b = a := by
    intro k
    induction k with
    | zero => exact fun a => ⟨a, by rw [Nat.mul_zero, pow_zero, mulMap_one]⟩
    | succ k ih =>
      intro a
      obtain ⟨b, hb⟩ := ih a
      have hb' : b ∈ powerRange μ hμ n u := by rw [htop]; exact Submodule.mem_top
      obtain ⟨c, hc⟩ := hb'
      refine ⟨c, ?_⟩
      rw [Nat.mul_succ, pow_add, mulMap_mul, hc, hb]
  obtain ⟨K, hK⟩ := hnil
  have hzero : ∀ a : A, a = 0 := by
    intro a
    obtain ⟨b, hb⟩ := hk K a
    rw [← hb, mulMap_pow_eq_foldr]
    refine foldr_eq_zero_of_productsVanish μ hK _ b ?_
    rw [List.length_replicate]
    nlinarith
  have : Subsingleton A := ⟨fun a b => by rw [hzero a, hzero b]⟩
  rw [Module.finrank_zero_of_subsingleton] at hpos
  exact lt_irrefl 0 hpos

end Nilpotent

variable {F : Type} [Field F] [IsAlgClosed F]

theorem power_subspace_core {n : ℕ} (hn : 2 ≤ n) (hnF : ∀ i : ℕ, 1 ≤ i → i < n → (i : F) ≠ 0) :
    ∀ (N : ℕ) (A : Type) [AddCommGroup A] [Module F A] [FiniteDimensional F A],
      finrank F A = N → ∀ μ : BilinearProduct F A, IsCommAssocProduct μ →
        IsNilpotentProduct (binaryProduct μ) → ∀ V : Submodule F A, NonzeroPowers μ n V →
          n * finrank F V ≤ N := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro A _ _ _ hN μ hμ hnil V hV
  rcases Nat.eq_zero_or_pos N with hN0 | hNpos
  · have := Submodule.finrank_le V
    have h0 : finrank F V = 0 := by omega
    rw [h0, Nat.mul_zero]
    exact Nat.zero_le _
  obtain ⟨u, hu⟩ := genericSet_nonempty μ hμ n
  have hn1 : 1 ≤ n := by omega
  let μQ := quotientMul μ hμ n u
  have hμQ : IsCommAssocProduct μQ := quotientMul_commAssoc μ hμ n u
  have hNc := isCone_powerZero μQ hn1 (⊥ : Submodule F (A ⧸ powerKernel μ hμ n u))
  have hYc := isCone_powerZero μQ hn1 (socleIdeal μ hμ n u)
  obtain ⟨V₁, -, hV₁av, -, hV₁max⟩ := exists_maximum_avoiding hYc (power_mem_zero μQ _) ⊥
    (fun x _ hx => (Submodule.mem_bot F).mp hx)
  obtain ⟨V₀, hV₁₀, hV₀av, -, hV₀max⟩ := exists_maximum_avoiding hNc (power_mem_zero μQ _) V₁
    (fun q hq hqV => hV₁av q (by
      rw [Set.mem_ofPred_eq, (Submodule.mem_bot F).mp hq]
      exact Submodule.zero_mem _) hqV)
  have hKer := finrank_le_layer_kernel μ hμ hnF hn hu V hV V₀
    (fun U hU => hV₀max U (fun q hq hqU => hU q ((Submodule.mem_bot F).mp hq) hqU))
  have hSoc := finrank_le_layer_socle μ hμ hnF hn hu V hV V₁
    (fun U hU => hV₁max U (fun q hq hqU => hU q hq hqU))
  have hLayers := layers_le (powerFamily μ hμ u) (powerFamily_zero μ hμ u)
    (powerFamily_succ_left μ hμ u) (powerFamily_succ_right μ hμ u) hn
  have hd : finrank F (LinearMap.range (powerFamily μ hμ u n)) =
      finrank F (powerRange μ hμ n u) := rfl
  have hQ := finrank_quotient_powerKernel μ hμ n u
  have hlt := finrank_powerRange_lt μ hμ hnil hn1 (by omega) u
  let G : V₀ → A ⧸ powerKernel μ hμ n u := fun v => power μQ n (v : A ⧸ powerKernel μ hμ n u)
  have hG : IsHomogeneousMap F G n := (isHomogeneousMap_power μQ hn1).comp_linear V₀.subtype
  have hCc : IsCone F {v : V₀ | G v ∈ socleIdeal μ hμ n u} := isCone_preimage hG _
  have hC0 : (0 : V₀) ∈ {v : V₀ | G v ∈ socleIdeal μ hμ n u} := by
    simp [G, power_zero_vector]
  have hK0 : ∀ v ∈ {v : V₀ | G v ∈ socleIdeal μ hμ n u},
      G v ∈ (⊥ : Submodule F (A ⧸ powerKernel μ hμ n u)) → v = 0 :=
    fun v _ hv => Subtype.ext (hV₀av _ hv v.2)
  obtain ⟨K', -, hK'J, hK'good, hK'sp⟩ := exists_spanning_good hC0
    (fun v hv c => hCc.smul_mem hv c) G hn1 (fun c v => hG.apply_smul c v)
    (socleIdeal μ hμ n u) ⊥ bot_le hK0
  have hcount := finrank_add_le_of_cone hCc (V₁.comap V₀.subtype) (fun _ : V₀ => (0 : V₀))
    le_rfl (isHomogeneousMap_zero 1) ⊤ (fun v hv hv1 _ => Subtype.ext (hV₁av _ hv hv1)) G hG
    (socleIdeal μ hμ n u) K' hK'J hK'sp
  rw [finrank_top, (Submodule.comapSubtypeEquivOfLe hV₁₀).finrank_eq] at hcount
  have hK'ideal : ∀ q, ∀ k ∈ K', μQ q k ∈ K' := fun q k hk => by
    rw [quotientMul_eq_zero_of_mem μ hμ n u q k (hK'J hk)]
    exact Submodule.zero_mem _
  let μK := quotientProduct μQ K' hK'ideal hμQ.2
  have hμK : IsCommAssocProduct μK := quotient_commAssoc μQ K' hK'ideal hμQ.2 hμQ
  have hnilK : IsNilpotentProduct (binaryProduct μK) := by
    obtain ⟨k, hk⟩ := hnil
    exact ⟨k, quotient_productsVanish μQ K' hK'ideal hμQ.2
      (quotient_productsVanish μ _ (powerKernel_ideal μ hμ n u) hμ.2 hk)⟩
  have hqK := Submodule.finrank_quotient_add_finrank K'
  have hgoodV : ∀ v : V₀, power μQ n (v : A ⧸ powerKernel μ hμ n u) ∈ K' → v = 0 :=
    fun v hv => hK'good v (hK'J hv) hv
  let W := V₀.map K'.mkQ
  have hW : NonzeroPowers μK n W := by
    rintro _ ⟨v, hv, rfl⟩ hne h0
    apply hne
    have : power μQ n v ∈ K' := by
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply,
        quotient_power μQ K' hK'ideal hμQ.2]
      exact h0
    have := hgoodV ⟨v, hv⟩ this
    rw [show v = 0 from congrArg Subtype.val this, map_zero]
  have hWrank : finrank F W = finrank F V₀ := by
    have h1 := finrank_map_add_finrank_inf_ker K'.mkQ V₀
    have h2 : V₀ ⊓ LinearMap.ker K'.mkQ = ⊥ := by
      rw [Submodule.ker_mkQ, eq_bot_iff]
      rintro v ⟨hv0, hvK⟩
      have hp : power μQ n v = 0 := by
        have e := power_succ μQ (show 1 ≤ n - 1 by omega) v
        rw [Nat.sub_add_cancel hn1] at e
        rw [e]
        exact quotientMul_eq_zero_of_mem_left μ hμ n u _ v (hK'J hvK)
      have := hgoodV ⟨v, hv0⟩ (by rw [hp]; exact Submodule.zero_mem _)
      exact congrArg Subtype.val this
    rw [h2, finrank_bot, add_zero] at h1
    exact h1
  have hIH := ih (finrank F ((A ⧸ powerKernel μ hμ n u) ⧸ K')) (by omega)
    ((A ⧸ powerKernel μ hμ n u) ⧸ K') rfl μK hμK hnilK W hW
  rw [hWrank] at hIH
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  simp only [Nat.add_sub_cancel, show m + 2 - 1 = m + 1 by omega] at hLayers hKer hSoc
  have e1 : (m + 1) * finrank F V ≤ (m + 1) * kernelLayer (powerFamily μ hμ u) m +
      (m + 1) * finrank F V₀ := by
    rw [← mul_add]
    exact Nat.mul_le_mul_left _ hKer
  nlinarith

theorem corePowerBound :
    ∀ (F : Type) [Field F] [IsAlgClosed F] (n : ℕ), 0 < n →
      (∀ i : ℕ, 1 ≤ i → i < n → (i : F) ≠ 0) → PowerSubspaceInequality F n := by
  intro F _ _ n hn hnF A _ _ _ μ hμ hnil V hV
  rcases Nat.lt_or_ge n 2 with hlt | hge
  · have h1 : n = 1 := by omega
    subst h1
    rw [one_mul]
    exact Submodule.finrank_le V
  · exact power_subspace_core hge hnF (finrank F A) A rfl μ hμ hnil V hV

end B0166
