module

public import B0198.Statements.Main
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Algebra.Module.ZMod

@[expose] public section

noncomputable section

namespace B0198.Criteria

open B0198.Twists

section Span

variable {n : ℕ} {G : Type} (ρ : G → Module.End ℚ_[2] (Space n))
  (Λ : AddSubgroup (Space n)) {T : Type} [AddCommGroup T] (act : G → T →+ T) (π : Λ →+ T)
  (k : ℕ)

structure IsReduction : Prop where
  surjective : Function.Surjective π
  ker : ∀ x, π x = 0 ↔ ∃ y : Λ, x = 2 ^ k • y
  stable : ∀ g, ∀ x ∈ Λ, ρ g x ∈ Λ
  comp : ∀ g (x : Λ) (h : ρ g x.1 ∈ Λ), π ⟨ρ g x.1, h⟩ = act g (π x)
  torsion : ∀ t : T, 2 ^ k • t = 0

variable {ρ Λ act π k}

def restrict (Φ : Module.End ℚ_[2] (Space n)) (hΦ : ∀ x ∈ Λ, Φ x ∈ Λ) : Λ →+ Λ where
  toFun z := ⟨Φ z.1, hΦ z.1 z.2⟩
  map_zero' := Subtype.ext (map_zero Φ)
  map_add' a b := Subtype.ext (map_add Φ a.1 b.1)

theorem eq_of_sub_eq (h : IsReduction ρ Λ act π k) (x y z : Λ)
    (hz : x.1 - y.1 = (2 : ℚ_[2]) ^ k • z.1) : π x = π y := by
  have h0 : π (x - y) = 0 := (h.ker _).mpr ⟨z, Subtype.ext (by
    rw [AddSubgroup.coe_sub, hz, AddSubgroup.coe_nsmul, ← Nat.cast_smul_eq_nsmul ℚ_[2]]
    push_cast
    rfl)⟩
  rwa [map_sub, sub_eq_zero] at h0

def induced (h : IsReduction ρ Λ act π k) (Φ : Module.End ℚ_[2] (Space n))
    (hΦ : ∀ x ∈ Λ, Φ x ∈ Λ) : T →+ T :=
  π.liftOfSurjective h.surjective ⟨π.comp (restrict Φ hΦ), fun z hz => by
    obtain ⟨y, rfl⟩ := (h.ker z).mp hz
    rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, map_nsmul]
    exact (h.ker _).mpr ⟨restrict Φ hΦ y, rfl⟩⟩

theorem induced_apply (h : IsReduction ρ Λ act π k) (Φ : Module.End ℚ_[2] (Space n))
    (hΦ : ∀ x ∈ Λ, Φ x ∈ Λ) (x : Λ) : induced h Φ hΦ (π x) = π ⟨Φ x.1, hΦ x.1 x.2⟩ :=
  AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _ x

def preserving (Λ : AddSubgroup (Space n)) : AddSubgroup (Module.End ℚ_[2] (Space n)) where
  carrier := {s | ∀ x ∈ Λ, s x ∈ Λ}
  add_mem' ha hb x hx := Λ.add_mem (ha x hx) (hb x hx)
  zero_mem' _ _ := Λ.zero_mem
  neg_mem' ha x hx := Λ.neg_mem (ha x hx)

theorem closure_le_preserving (hs : ∀ g, ∀ x ∈ Λ, ρ g x ∈ Λ) :
    AddSubgroup.closure (Set.range ρ) ≤ preserving Λ :=
  (AddSubgroup.closure_le _).mpr (by rintro _ ⟨g, rfl⟩; exact hs g)

theorem exists_closure (h : IsReduction ρ Λ act π k) {s : Module.End ℚ_[2] (Space n)}
    (hs : s ∈ AddSubgroup.closure (Set.range ρ)) :
    ∃ t ∈ AddSubgroup.closure (Set.range act), ∀ (x : Λ) (hx : s x.1 ∈ Λ),
      π ⟨s x.1, hx⟩ = t (π x) := by
  induction hs using AddSubgroup.closure_induction with
  | mem s hs =>
    obtain ⟨g, rfl⟩ := hs
    exact ⟨act g, AddSubgroup.subset_closure ⟨g, rfl⟩, fun x hx => h.comp g x hx⟩
  | zero =>
    refine ⟨0, AddSubgroup.zero_mem _, fun x hx => ?_⟩
    have : (⟨(0 : Module.End ℚ_[2] (Space n)) x.1, hx⟩ : Λ) = 0 := Subtype.ext rfl
    rw [this, map_zero, AddMonoidHom.zero_apply]
  | add a b ha hb iha ihb =>
    obtain ⟨t, ht, et⟩ := iha
    obtain ⟨u, hu, eu⟩ := ihb
    refine ⟨t + u, AddSubgroup.add_mem _ ht hu, fun x hx => ?_⟩
    have h1 := closure_le_preserving h.stable ha x.1 x.2
    have h2 := closure_le_preserving h.stable hb x.1 x.2
    have : (⟨(a + b) x.1, hx⟩ : Λ) = ⟨a x.1, h1⟩ + ⟨b x.1, h2⟩ := Subtype.ext rfl
    rw [this, map_add, et, eu, AddMonoidHom.add_apply]
  | neg a ha iha =>
    obtain ⟨t, ht, et⟩ := iha
    refine ⟨-t, AddSubgroup.neg_mem _ ht, fun x hx => ?_⟩
    have h1 := closure_le_preserving h.stable ha x.1 x.2
    have : (⟨(-a) x.1, hx⟩ : Λ) = -⟨a x.1, h1⟩ := Subtype.ext rfl
    rw [this, map_neg, et, AddMonoidHom.neg_apply]

theorem exists_approximation (q : ℚ_[2]) (hq : ‖q‖ ≤ 1) (k : ℕ) :
    ∃ (m : ℤ) (u : ℚ_[2]), ‖u‖ ≤ 1 ∧ q = m + 2 ^ k * u := by
  let z : ℤ_[2] := ⟨q, hq⟩
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp (PadicInt.appr_spec k z)
  refine ⟨(z.appr k : ℤ), (u : ℚ_[2]), u.2, ?_⟩
  have e := congrArg (fun y : ℤ_[2] => (y : ℚ_[2])) hu
  simp only [PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_sub, PadicInt.coe_natCast] at e
  have hz : (z : ℚ_[2]) = q := rfl
  push_cast
  rw [hz] at e
  norm_num at e
  linear_combination -e

theorem smul_mem_lattice {M : Space n ≃ₗ[ℚ_[2]] Space n}
    (hM : (Λ : Set (Space n)) = M '' integralPoints n) {q : ℚ_[2]} (hq : ‖q‖ ≤ 1)
    {z : Space n} (hz : z ∈ Λ) : q • z ∈ Λ := by
  rw [← SetLike.mem_coe, hM] at hz ⊢
  obtain ⟨w, hw, rfl⟩ := hz
  refine ⟨q • w, fun i => ?_, by rw [map_smul]⟩
  rw [Pi.smul_apply, smul_eq_mul, norm_mul]
  exact (mul_le_mul hq (hw i) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

theorem single_mem_integralPoints (i : Fin n) :
    (Pi.single i 1 : Space n) ∈ integralPoints n := by
  intro j
  by_cases h : j = i
  · subst h
    simp
  · simp [h]

theorem exists_lift (h : IsReduction ρ Λ act π k) {M : Space n ≃ₗ[ℚ_[2]] Space n}
    (hM : (Λ : Set (Space n)) = M '' integralPoints n) (f : T →+ T) :
    ∃ Φ : Module.End ℚ_[2] (Space n), ∃ hΦ : ∀ x ∈ Λ, Φ x ∈ Λ,
      ∀ x : Λ, π ⟨Φ x.1, hΦ x.1 x.2⟩ = f (π x) := by
  have hb : ∀ i : Fin n, M (Pi.single i 1) ∈ Λ := fun i => by
    rw [← SetLike.mem_coe, hM]
    exact ⟨_, single_mem_integralPoints i, rfl⟩
  let b : Fin n → Λ := fun i => ⟨M (Pi.single i 1), hb i⟩
  choose c hc using fun i => h.surjective (f (π (b i)))
  let Φ : Module.End ℚ_[2] (Space n) :=
    ∑ i, (LinearMap.proj i ∘ₗ M.symm.toLinearMap).smulRight (c i : Space n)
  have hΦx : ∀ x, Φ x = ∑ i, M.symm x i • (c i : Space n) := fun x => by
    simp [Φ]
  have hexp : ∀ x, x = ∑ i, M.symm x i • (b i : Space n) := fun x => by
    have e : M.symm x = ∑ i, M.symm x i • (Pi.single i 1 : Space n) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [← M.apply_symm_apply x, e]
    simp [b]
  have hint : ∀ x ∈ Λ, ∀ i, ‖M.symm x i‖ ≤ 1 := by
    intro x hx i
    rw [← SetLike.mem_coe, hM] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    simpa using hy i
  have hΦ : ∀ x ∈ Λ, Φ x ∈ Λ := fun x hx => by
    rw [hΦx]
    exact Λ.sum_mem fun i _ => smul_mem_lattice hM (hint x hx i) (c i).2
  refine ⟨Φ, hΦ, fun x => ?_⟩
  choose m u hu hmu using fun i => exists_approximation (M.symm x.1 i) (hint x.1 x.2 i) k
  have key : ∀ v : Fin n → Λ, ∃ z : Λ,
      (∑ i, M.symm x.1 i • (v i : Space n)) - ((∑ i, m i • v i : Λ) : Space n) =
        (2 : ℚ_[2]) ^ k • z.1 := by
    intro v
    refine ⟨⟨∑ i, u i • (v i : Space n), Λ.sum_mem fun i _ =>
      smul_mem_lattice hM (hu i) (v i).2⟩, ?_⟩
    show _ = (2 : ℚ_[2]) ^ k • ∑ i, u i • (v i : Space n)
    rw [AddSubmonoidClass.coe_finsetSum, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [AddSubgroup.coe_zsmul, hmu i, ← Int.cast_smul_eq_zsmul ℚ_[2], add_smul,
      add_sub_cancel_left, smul_smul]
  obtain ⟨z1, hz1⟩ := key fun i => c i
  obtain ⟨z2, hz2⟩ := key b
  have e1 : π ⟨Φ x.1, hΦ x.1 x.2⟩ = π (∑ i, m i • c i) :=
    eq_of_sub_eq h _ _ z1 (by rw [← hz1]; exact congrArg (· - _) (hΦx x.1))
  have e2 : π x = π (∑ i, m i • b i) :=
    eq_of_sub_eq h _ _ z2 (by rw [← hz2]; exact congrArg (· - _) (hexp x.1))
  rw [e1, e2, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, map_zsmul, hc, map_zsmul]

theorem exists_pow_decomposition (_hs : ∀ g, ∀ x ∈ Λ, ρ g x ∈ Λ)
    (hbase : ∀ Φ : Module.End ℚ_[2] (Space n), (∀ x ∈ Λ, Φ x ∈ Λ) →
      ∃ s ∈ AddSubgroup.closure (Set.range ρ), ∀ x ∈ Λ, ∃ y ∈ Λ, Φ x - s x = (2 : ℚ_[2]) • y)
    (j : ℕ) (Φ : Module.End ℚ_[2] (Space n)) (hΦ : ∀ x ∈ Λ, Φ x ∈ Λ) :
    ∃ s ∈ AddSubgroup.closure (Set.range ρ), ∃ Ψ : Module.End ℚ_[2] (Space n),
      (∀ x ∈ Λ, Ψ x ∈ Λ) ∧ ∀ x, Φ x = s x + (2 : ℚ_[2]) ^ j • Ψ x := by
  induction j generalizing Φ with
  | zero => exact ⟨0, AddSubgroup.zero_mem _, Φ, hΦ, fun x => by simp⟩
  | succ j ih =>
    obtain ⟨s, hs0, Ψ, hΨ, e⟩ := ih Φ hΦ
    obtain ⟨s', hs', hy⟩ := hbase Ψ hΨ
    refine ⟨s + (2 ^ j : ℕ) • s', AddSubgroup.add_mem _ hs0 (AddSubgroup.nsmul_mem _ hs' _),
      (2 : ℚ_[2])⁻¹ • (Ψ - s'), fun x hx => ?_, fun x => ?_⟩
    · obtain ⟨y, hy0, hxy⟩ := hy x hx
      rw [LinearMap.smul_apply, LinearMap.sub_apply, hxy, smul_smul, inv_mul_cancel₀ two_ne_zero,
        one_smul]
      exact hy0
    · have h1 : ((2 ^ j : ℕ) • s') x = (2 : ℚ_[2]) ^ j • s' x := by
        rw [← Nat.cast_smul_eq_nsmul ℚ_[2], LinearMap.smul_apply, Nat.cast_pow, Nat.cast_ofNat]
      have h2 : ((2 : ℚ_[2])⁻¹ • (Ψ - s')) x = (2 : ℚ_[2])⁻¹ • (Ψ x - s' x) := rfl
      rw [e x, LinearMap.add_apply, h1, h2, smul_smul, pow_succ, mul_assoc,
        mul_inv_cancel₀ two_ne_zero, mul_one, smul_sub]
      abel

theorem mem_closure_of_base (h : IsReduction ρ Λ act π k) {M : Space n ≃ₗ[ℚ_[2]] Space n}
    (hM : (Λ : Set (Space n)) = M '' integralPoints n)
    (hbase : ∀ Φ : Module.End ℚ_[2] (Space n), (∀ x ∈ Λ, Φ x ∈ Λ) →
      ∃ s ∈ AddSubgroup.closure (Set.range ρ), ∀ x ∈ Λ, ∃ y ∈ Λ, Φ x - s x = (2 : ℚ_[2]) • y)
    (f : T →+ T) : f ∈ AddSubgroup.closure (Set.range act) := by
  obtain ⟨Φ, hΦ, eΦ⟩ := exists_lift h hM f
  obtain ⟨s, hs, Ψ, hΨ, e⟩ := exists_pow_decomposition h.stable hbase k Φ hΦ
  obtain ⟨t, ht, et⟩ := exists_closure h hs
  convert ht using 1
  refine AddMonoidHom.ext fun z => ?_
  obtain ⟨x, rfl⟩ := h.surjective z
  have h1 := closure_le_preserving h.stable hs x.1 x.2
  have : (⟨Φ x.1, hΦ x.1 x.2⟩ : Λ) = ⟨s x.1, h1⟩ + 2 ^ k • ⟨Ψ x.1, hΨ x.1 x.2⟩ := by
    refine Subtype.ext ?_
    have e2 := e x.1
    rw [AddSubgroup.coe_add, AddSubgroup.coe_nsmul, ← Nat.cast_smul_eq_nsmul ℚ_[2], Nat.cast_pow,
      Nat.cast_ofNat]
    exact e2
  rw [← eΦ, this, map_add, map_nsmul, h.torsion, add_zero, et]

end Span

end B0198.Criteria
