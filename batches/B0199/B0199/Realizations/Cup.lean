module

public import B0199.Realizations.Scaling

@[expose] public section

noncomputable section

namespace B0199.Cyclic

open B0198.Arithmetic B0198.Twists NumberField

variable {p : ℕ} [Fact p.Prime]

theorem reductionP_zero (k : ℕ) : reductionP p k 0 = 0 := by
  rw [reductionP_of_norm p (by simp)]
  have : integralOf p 0 (by simp) = 0 := PadicInt.ext (by simp [coe_integralOf])
  rw [this, map_zero]

theorem reductionP_mul {k : ℕ} {a b : ℚ_[p]} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    reductionP p k (a * b) = reductionP p k a * reductionP p k b := by
  rw [reductionP_of_norm p ha, reductionP_of_norm p hb,
    reductionP_of_norm p (norm_mul_le_one p ha hb), ← map_mul]
  congr 1

theorem reductionP_coe (k : ℕ) (z : ℤ_[p]) :
    reductionP p k (z : ℚ_[p]) = PadicInt.toZModPow k z := by
  rw [reductionP_of_norm p (by rw [PadicInt.norm_coe]; exact PadicInt.norm_le_one z)]
  congr 1

theorem isLocallyConstant_reductionP {G : Type} [TopologicalSpace G] (k : ℕ) {f : G → ℚ_[p]}
    (hf : Continuous f) (hf1 : ∀ g, ‖f g‖ ≤ 1) :
    IsLocallyConstant fun g => reductionP p k (f g) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hpos : (0 : ℝ) < ((p : ℝ)⁻¹) ^ k := pow_pos (inv_pos.mpr hp) k
  rw [IsLocallyConstant.iff_isOpen_fiber]
  intro a
  rw [isOpen_iff_forall_mem_open]
  intro g₀ hg₀
  refine ⟨{g | ‖f g - f g₀‖ < ((p : ℝ)⁻¹) ^ k}, fun g hg => ?_,
    isOpen_lt (continuous_norm.comp (hf.sub continuous_const)) continuous_const, by
      change ‖f g₀ - f g₀‖ < _
      rw [sub_self, norm_zero]
      exact hpos⟩
  change reductionP p k (f g) = a
  have hg₀' : reductionP p k (f g₀) = a := hg₀
  have hg' : ‖f g - f g₀‖ < ((p : ℝ)⁻¹) ^ k := hg
  rw [← hg₀']
  have hp0 : (p : ℚ_[p]) ^ k ≠ 0 := pow_ne_zero _ (by exact_mod_cast
    (Fact.out : p.Prime).ne_zero)
  refine reductionP_eq_of_sub p (hf1 g₀) (t := (f g - f g₀) / (p : ℚ_[p]) ^ k) ?_ ?_
  · rw [norm_div, norm_p_pow, div_le_one hpos]
    exact hg'.le
  · field_simp

theorem bilin_expand {n : ℕ} (β : LinearMap.BilinForm ℚ_[p] (SpaceP p n)) (x y : SpaceP p n) :
    β x y = ∑ i, ∑ j, x i * y j * β (Pi.single i 1) (Pi.single j 1) := by
  have hsum : ∀ c : SpaceP p n, c = ∑ i, c i • Pi.single i (1 : ℚ_[p]) := by
    intro c
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hsum x, hsum y]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem continuous_bilin {n : ℕ} (β : LinearMap.BilinForm ℚ_[p] (SpaceP p n)) :
    Continuous fun xy : SpaceP p n × SpaceP p n => β xy.1 xy.2 := by
  have h : (fun xy : SpaceP p n × SpaceP p n => β xy.1 xy.2) = fun xy =>
      ∑ i, ∑ j, xy.1 i * xy.2 j * β (Pi.single i 1) (Pi.single j 1) :=
    funext fun xy => bilin_expand β xy.1 xy.2
  rw [h]
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (((continuous_apply i).comp continuous_fst).mul
      ((continuous_apply j).comp continuous_snd)).mul continuous_const

section Generic

variable {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L] {n : ℕ}

def CupConditionP (ρ : Representation ℚ_[p] Gal(L/F) (SpaceP p n))
    (Z : Module.End ℚ_[p] (SpaceP p n)) (S : Finset (PrimeIdeal F))
    (C : LocalConditionsP p L ρ Z) (β : LinearMap.BilinForm ℚ_[p] (SpaceP p n))
    (T : Set (SpaceP p n)) (c : ℚ_[p]) : Prop :=
  ∀ v : Place F, IsOld S v → ∀ (ψ : decomposition L v →* Multiplicative (ZMod p))
    (u w : cocyclesP p (localTwistP p L ρ Z v ψ)), (∀ d, u.1 d ∈ T) → (∀ d, w.1 d ∈ T) →
    Submodule.Quotient.mk u ∈ C v ψ → Submodule.Quotient.mk w ∈ C v ψ →
    ∀ k : ℕ, 0 < k → ∃ b : decomposition L v → ZMod (p ^ k), IsLocallyConstant b ∧
      ∀ g h, reductionP p k (c * β (u.1 g) (localTwistP p L ρ Z v ψ g (w.1 h))) =
        b g + PadicInt.toZModPow k (cyclotomicP p L g.val) * b h - b (g * h)

variable {ρ : Representation ℚ_[p] Gal(L/F) (SpaceP p n)} {Z : Module.End ℚ_[p] (SpaceP p n)}
  {S : Finset (PrimeIdeal F)} {C : LocalConditionsP p L ρ Z} {T : Set (SpaceP p n)} {c : ℚ_[p]}

theorem isotropicP_of_cup {β : LinearMap.BilinForm ℚ_[p] (SpaceP p n)}
    (hT : IsStableLatticeP p ρ Z T) (hc : c ≠ 0) (hb : ∀ x ∈ T, ∀ y ∈ T, ‖c * β x y‖ ≤ 1)
    (h : CupConditionP ρ Z S C β T c) : IsotropicP p L ρ Z S C β :=
  ⟨T, hT, c, hc, hb, h⟩

theorem bilin_twist {β : LinearMap.BilinForm ℚ_[p] (SpaceP p n)}
    (hZ : ∀ x y, β (Z x) (Z y) = β x y) (hcyc : IsCyclotomicP p L ρ β) (v : Place F)
    (ψ : decomposition L v →* Multiplicative (ZMod p)) (g : decomposition L v) (x y : SpaceP p n) :
    β (localTwistP p L ρ Z v ψ g x) (localTwistP p L ρ Z v ψ g y) =
      (cyclotomicP p L g.1 : ℚ_[p]) * β x y := by
  have hpow : ∀ k (a b : SpaceP p n), β ((Z ^ k) a) ((Z ^ k) b) = β a b := by
    intro k
    induction k with
    | zero => exact fun a b => rfl
    | succ k ih => intro a b; rw [pow_succ, mul_apply_eq_comp, mul_apply_eq_comp, ih, hZ]
  change β ((Z ^ _ * ρ g) x) ((Z ^ _ * ρ g) y) = _
  rw [mul_apply_eq_comp, mul_apply_eq_comp, hpow, hcyc]

theorem twist_mem_of_stable (hT : (∀ g, ∀ x ∈ T, ρ g x ∈ T) ∧ ∀ x ∈ T, Z x ∈ T) (v : Place F)
    (ψ : decomposition L v →* Multiplicative (ZMod p)) (g : decomposition L v) {x : SpaceP p n}
    (hx : x ∈ T) : localTwistP p L ρ Z v ψ g x ∈ T := by
  have hpow : ∀ k, ∀ y ∈ T, (Z ^ k) y ∈ T := by
    intro k
    induction k with
    | zero => exact fun y hy => hy
    | succ k ih => intro y hy; rw [pow_succ, mul_apply_eq_comp]; exact ih _ (hT.2 y hy)
  change (Z ^ _ * ρ g) x ∈ T
  rw [mul_apply_eq_comp]
  exact hpow _ _ (hT.1 g x hx)

theorem cupConditionP_flip {β : LinearMap.BilinForm ℚ_[p] (SpaceP p n)}
    (hZ : ∀ x y, β (Z x) (Z y) = β x y) (hcyc : IsCyclotomicP p L ρ β)
    (hT : (∀ g, ∀ x ∈ T, ρ g x ∈ T) ∧ ∀ x ∈ T, Z x ∈ T)
    (hb : ∀ x ∈ T, ∀ y ∈ T, ‖c * β x y‖ ≤ 1) (h : CupConditionP ρ Z S C β T c) :
    CupConditionP ρ Z S C β.flip T c := by
  intro v hv ψ u w hu hw hcu hcw k hk
  obtain ⟨b₁, hb₁, he₁⟩ := h v hv ψ w u hw hu hcw hcu k hk
  let F' : decomposition L v → ℚ_[p] := fun g => c * β (w.1 g) (u.1 g)
  have hF'1 : ∀ g, ‖F' g‖ ≤ 1 := fun g => hb _ (hw g) _ (hu g)
  have hF'c : Continuous F' :=
    continuous_const.mul ((continuous_bilin β).comp (w.2.1.prodMk u.2.1))
  refine ⟨fun g => -b₁ g - reductionP p k (F' g),
    hb₁.neg.sub (isLocallyConstant_reductionP k hF'c hF'1), fun g h => ?_⟩
  have hgh : F' (g * h) = F' g + c * β (w.1 g) (localTwistP p L ρ Z v ψ g (u.1 h)) +
      c * β (localTwistP p L ρ Z v ψ g (w.1 h)) (u.1 g) +
        (cyclotomicP p L g.1 : ℚ_[p]) * F' h := by
    change c * β (w.1 (g * h)) (u.1 (g * h)) = _
    rw [u.2.2 g h, w.2.2 g h, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
      bilin_twist hZ hcyc]
    ring
  have hkey : c * β.flip (u.1 g) (localTwistP p L ρ Z v ψ g (w.1 h)) =
      -(c * β (w.1 g) (localTwistP p L ρ Z v ψ g (u.1 h))) +
        -(F' g + (cyclotomicP p L g.1 : ℚ_[p]) * F' h + -F' (g * h)) := by
    change c * β (localTwistP p L ρ Z v ψ g (w.1 h)) (u.1 g) = _
    linear_combination (-1 : ℚ_[p]) * hgh
  have hi1 : ‖c * β (w.1 g) (localTwistP p L ρ Z v ψ g (u.1 h))‖ ≤ 1 :=
    hb _ (hw g) _ (twist_mem_of_stable hT v ψ g (hu h))
  have hcyc1 : ‖((cyclotomicP p L g.1 : ℤ_[p]) : ℚ_[p])‖ ≤ 1 := (norm_cyclotomicP p g.1).le
  have h2 : ‖(cyclotomicP p L g.1 : ℚ_[p]) * F' h‖ ≤ 1 := norm_mul_le_one p hcyc1 (hF'1 h)
  have h3 : ‖-F' (g * h)‖ ≤ 1 := by rw [norm_neg]; exact hF'1 (g * h)
  have h4 : ‖F' g + (cyclotomicP p L g.1 : ℚ_[p]) * F' h‖ ≤ 1 := norm_add_le_one p (hF'1 g) h2
  have h5 := norm_add_le_one p h4 h3
  rw [hkey, reductionP_add p (by rw [norm_neg]; exact hi1) (by rw [norm_neg]; exact h5),
    reductionP_neg p hi1, reductionP_neg p h5, reductionP_add p h4 h3,
    reductionP_add p (hF'1 g) h2, reductionP_neg p (hF'1 (g * h)),
    reductionP_mul hcyc1 (hF'1 h), reductionP_coe, he₁ g h]
  ring

theorem cupConditionP_add {β₁ β₂ : LinearMap.BilinForm ℚ_[p] (SpaceP p n)}
    (hT : (∀ g, ∀ x ∈ T, ρ g x ∈ T) ∧ ∀ x ∈ T, Z x ∈ T)
    (hb₁ : ∀ x ∈ T, ∀ y ∈ T, ‖c * β₁ x y‖ ≤ 1) (hb₂ : ∀ x ∈ T, ∀ y ∈ T, ‖c * β₂ x y‖ ≤ 1)
    (h₁ : CupConditionP ρ Z S C β₁ T c) (h₂ : CupConditionP ρ Z S C β₂ T c) (s : ℚ_[p])
    (hs : s = 1 ∨ s = -1) : CupConditionP ρ Z S C (β₁ + s • β₂) T c := by
  intro v hv ψ u w hu hw hcu hcw k hk
  obtain ⟨b₁, hl₁, he₁⟩ := h₁ v hv ψ u w hu hw hcu hcw k hk
  obtain ⟨b₂, hl₂, he₂⟩ := h₂ v hv ψ u w hu hw hcu hcw k hk
  have hx := twist_mem_of_stable hT v ψ
  rcases hs with rfl | rfl
  · refine ⟨fun g => b₁ g + b₂ g, hl₁.add hl₂, fun g h => ?_⟩
    rw [LinearMap.add_apply, LinearMap.add_apply, one_smul, mul_add,
      reductionP_add p (hb₁ _ (hu g) _ (hx g (hw h))) (hb₂ _ (hu g) _ (hx g (hw h))),
      he₁, he₂]
    ring
  · refine ⟨fun g => b₁ g - b₂ g, hl₁.sub hl₂, fun g h => ?_⟩
    have h2 : ‖c * β₂ (u.1 g) (localTwistP p L ρ Z v ψ g (w.1 h))‖ ≤ 1 :=
      hb₂ _ (hu g) _ (hx g (hw h))
    rw [LinearMap.add_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      neg_one_smul, mul_add, mul_neg,
      reductionP_add p (hb₁ _ (hu g) _ (hx g (hw h))) (by rw [norm_neg]; exact h2),
      reductionP_neg p h2, he₁, he₂]
    ring

end Generic

end B0199.Cyclic
