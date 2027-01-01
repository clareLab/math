module

public import B0199.Galois.TensorD
public import B0199.Algebra.Lattices
public import B0199.Cohomology.Conditions
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Topology.Algebra.OpenSubgroup

@[expose] public section

noncomputable section

namespace B0199.Cyclic

open B0198.Arithmetic B0198.Twists NumberField Polynomial

variable (p : ℕ) [Fact p.Prime]

section Reduction

theorem norm_add_le_one {a b : ℚ_[p]} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a + b‖ ≤ 1 :=
  (Padic.nonarchimedean a b).trans (max_le ha hb)

theorem norm_mul_le_one {a b : ℚ_[p]} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a * b‖ ≤ 1 := by
  rw [norm_mul]
  calc ‖a‖ * ‖b‖ ≤ 1 * 1 := mul_le_mul ha hb (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

theorem norm_p_pow_le_one (k : ℕ) : ‖(p : ℚ_[p]) ^ k‖ ≤ 1 := by
  rw [norm_p_pow]
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hp)

def integralOf (a : ℚ_[p]) (ha : ‖a‖ ≤ 1) : ℤ_[p] := ⟨a, (PadicInt.mem_subring_iff p).mpr ha⟩

theorem coe_integralOf (a : ℚ_[p]) (ha : ‖a‖ ≤ 1) : (integralOf p a ha : ℚ_[p]) = a := rfl

theorem reductionP_of_norm {k : ℕ} {a : ℚ_[p]} (ha : ‖a‖ ≤ 1) :
    reductionP p k a = PadicInt.toZModPow k (integralOf p a ha) := by
  unfold reductionP
  simp only [ha, ↓reduceDIte]
  rfl

theorem reductionP_add {k : ℕ} {a b : ℚ_[p]} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    reductionP p k (a + b) = reductionP p k a + reductionP p k b := by
  rw [reductionP_of_norm p ha, reductionP_of_norm p hb, reductionP_of_norm p
    (norm_add_le_one p ha hb), ← map_add]
  congr 1

theorem reductionP_neg {k : ℕ} {a : ℚ_[p]} (ha : ‖a‖ ≤ 1) :
    reductionP p k (-a) = -reductionP p k a := by
  rw [reductionP_of_norm p ha, reductionP_of_norm p (by rwa [norm_neg]), ← map_neg]
  congr 1

theorem reductionP_pow_mul {k : ℕ} {t : ℚ_[p]} (ht : ‖t‖ ≤ 1) :
    reductionP p k ((p : ℚ_[p]) ^ k * t) = 0 := by
  rw [reductionP_of_norm p (norm_mul_le_one p (norm_p_pow_le_one p k) ht)]
  have : integralOf p ((p : ℚ_[p]) ^ k * t) (norm_mul_le_one p (norm_p_pow_le_one p k) ht) =
      (p : ℤ_[p]) ^ k * integralOf p t ht :=
    PadicInt.ext (by simp [coe_integralOf])
  rw [this, map_mul, map_pow, map_natCast, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]

theorem reductionP_eq_of_sub {k : ℕ} {a b t : ℚ_[p]} (hb : ‖b‖ ≤ 1)
    (ht : ‖t‖ ≤ 1) (h : a - b = (p : ℚ_[p]) ^ k * t) : reductionP p k a = reductionP p k b := by
  have hab : a = b + (p : ℚ_[p]) ^ k * t := by rw [← h]; ring
  rw [hab, reductionP_add p hb (norm_mul_le_one p (norm_p_pow_le_one p k) ht),
    reductionP_pow_mul p ht, add_zero]

theorem norm_cyclotomicP {F L : Type} [Field F] [Field L] [Algebra F L] (g : Gal(L/F)) :
    ‖((cyclotomicP p L g : ℤ_[p]) : ℚ_[p])‖ = 1 := by
  rw [PadicInt.norm_coe]
  exact PadicInt.isUnit_iff.mp (Units.isUnit _)

end Reduction

section Vanishing

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {m : ℕ}

omit [IsTopologicalGroup G] in
theorem cocyclesP_one {ρ : G → SpaceP p m →ₗ[ℚ_[p]] SpaceP p m} (hρ : ρ 1 = 1)
    (u : cocyclesP p ρ) : u.1 1 = 0 := by
  have h := u.2.2 1 1
  rw [mul_one, hρ, one_apply_eq_self] at h
  exact add_eq_left.mp h.symm

theorem pow_sub_one_injective {Z : Module.End ℚ_[p] (SpaceP p m)}
    (hZ : aeval Z (cyclotomic p ℚ_[p]) = 0) (a : ZMod p) (ha : a ≠ 0) (x : SpaceP p m)
    (hx : (Z ^ a.val) x = x) : x = 0 := by
  have hp := (Fact.out : p.Prime)
  have hpos : 0 < a.val := by
    rcases Nat.eq_zero_or_pos a.val with h | h
    · exact absurd ((ZMod.val_eq_zero a).mp h) ha
    · exact h
  have hlt : a.val < p := ZMod.val_lt a
  have hcop : IsCoprime ((X : ℚ[X]) ^ a.val - 1) (cyclotomic p ℚ) := by
    rw [isCoprime_comm, (cyclotomic.irreducible_rat hp.pos).coprime_iff_not_dvd]
    intro hdvd
    have hζ := Complex.isPrimitiveRoot_exp p hp.ne_zero
    have hroot : (cyclotomic p ℂ).IsRoot (Complex.exp (2 * Real.pi * Complex.I / p)) :=
      hζ.isRoot_cyclotomic hp.pos
    have hdvd' := Polynomial.map_dvd (algebraMap ℚ ℂ) hdvd
    rw [map_cyclotomic] at hdvd'
    have h0 := Polynomial.IsRoot.dvd hroot hdvd'
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one,
      IsRoot, eval_sub, eval_pow, eval_X, eval_one, sub_eq_zero] at h0
    have := hζ.dvd_of_pow_eq_one _ h0
    exact absurd (Nat.le_of_dvd hpos this) (by omega)
  have hcop' := hcop.map (Polynomial.mapRingHom (algebraMap ℚ ℚ_[p]))
  simp only [coe_mapRingHom, map_cyclotomic, Polynomial.map_sub, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_one] at hcop'
  obtain ⟨r, s, hrs⟩ := hcop'
  have h1 := congrArg (fun q => aeval Z q x) hrs
  simp only [map_add, map_mul, hZ, mul_zero, add_zero, map_one, map_sub, map_pow, aeval_X,
    one_apply_eq_self, mul_apply_eq_comp, LinearMap.sub_apply, hx, sub_self, map_zero] at h1
  exact h1.symm

theorem cocycle_eq_zero_of_not_isLocallyConstant {ρ : G → SpaceP p m →ₗ[ℚ_[p]] SpaceP p m}
    (hρ1 : ρ 1 = 1) (hρ : Continuous fun x : G × SpaceP p m => ρ x.1 x.2)
    {Z : Module.End ℚ_[p] (SpaceP p m)} (hZ : aeval Z (cyclotomic p ℚ_[p]) = 0)
    (ψ : G →* Multiplicative (ZMod p)) (hψ : ¬ IsLocallyConstant ψ)
    (u : cocyclesP p (twistP p ρ Z ψ)) : u = 0 := by
  classical
  by_contra hu
  obtain ⟨k, hk⟩ : ∃ k, u.1 k ≠ 0 := by
    by_contra h
    push Not at h
    exact hu (Subtype.ext (funext h))
  have htw1 : twistP p ρ Z ψ 1 = 1 := by simp [twistP, hρ1]
  have hu1 := cocyclesP_one p htw1 u
  let f : G → SpaceP p m := fun h => u.1 (h * k) - u.1 h
  let g : G → SpaceP p m := fun h => ρ h (u.1 k)
  have hf : Continuous f :=
    (u.2.1.comp (continuous_id.mul continuous_const)).sub u.2.1
  have hg : Continuous g := hρ.comp (continuous_id.prodMk continuous_const)
  have hfg : ∀ h, f h = (Z ^ (Multiplicative.toAdd (ψ h)).val) (g h) := by
    intro h
    simp only [f, g, u.2.2 h k, twistP, mul_apply_eq_comp]
    abel
  let E : ZMod p → Set G := fun a => {h | f h = (Z ^ a.val) (g h)}
  have hE : ∀ a, IsClosed (E a) := fun a =>
    isClosed_eq hf ((continuous_spaceP p _).comp hg)
  have h1E : ∀ a, a ≠ 0 → (1 : G) ∉ E a := by
    intro a ha h1
    have : (Z ^ a.val) (u.1 k) = u.1 k := by
      have h1' : f 1 = (Z ^ a.val) (g 1) := h1
      simp only [f, g, one_mul, hu1, sub_zero] at h1'
      rw [hρ1, one_apply_eq_self] at h1'
      exact h1'.symm
    exact hk (pow_sub_one_injective p hZ a ha _ this)
  let O : Set G := ⋂ a ∈ (Finset.univ.filter fun a : ZMod p => a ≠ 0), (E a)ᶜ
  have hO : IsOpen O := isOpen_biInter_finset fun a _ => (hE a).isOpen_compl
  have h1O : (1 : G) ∈ O := by
    simp only [O, Set.mem_iInter, Set.mem_compl_iff]
    intro a ha
    exact h1E a (Finset.mem_filter.mp ha).2
  have hker : ∀ h ∈ O, ψ h = 1 := by
    intro h hh
    by_contra hne
    have ha : Multiplicative.toAdd (ψ h) ≠ 0 := fun h0 => hne (by
      rw [← ofAdd_toAdd (ψ h), h0, ofAdd_zero])
    simp only [O, Set.mem_iInter, Set.mem_compl_iff] at hh
    exact hh _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩) (hfg h)
  have hopen : IsOpen (ψ.ker : Set G) :=
    Subgroup.isOpen_of_mem_nhds _ (Filter.mem_of_superset (hO.mem_nhds h1O) fun h hh =>
      (MonoidHom.mem_ker).mpr (hker h hh))
  apply hψ
  rw [IsLocallyConstant.iff_isOpen_fiber]
  intro y
  rw [isOpen_iff_forall_mem_open]
  intro g0 hg0
  refine ⟨(fun h => g0 * h) '' (ψ.ker : Set G), ?_, hopen.leftCoset g0, ⟨1, one_mem _, mul_one g0⟩⟩
  rintro _ ⟨h, hh, rfl⟩
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at hg0 ⊢
  rw [map_mul, (MonoidHom.mem_ker).mp hh, mul_one, hg0]

end Vanishing

end B0199.Cyclic
