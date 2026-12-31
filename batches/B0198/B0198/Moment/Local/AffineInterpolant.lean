module

public import B0198.Moment.Local.UnramifiedCharacters

public section

namespace B0198.Moment.Local

open B0198.Arithmetic B0198.Twists NumberField B0198.Moment B0198.RamifiedCharacters

theorem end_mul_apply {N : Type} [AddCommGroup N] (f g : AddMonoid.End N) (x : N) :
    (f * g) x = f (g x) := rfl

theorem end_one_apply {N : Type} [AddCommGroup N] (x : N) : (1 : AddMonoid.End N) x = x := rfl

theorem affine_translation {N : Type} [AddCommGroup N] (Lφ : AddMonoid.End N) (T : N) :
    let t : ℕ → N := fun k => Nat.rec 0 (fun _ s => Lφ s + T) k
    t 0 = 0 ∧ t 1 = T ∧ ∀ k l, t (k + l) = t k + (Lφ ^ k) (t l) := by
  intro t
  have tS : ∀ k, t (k + 1) = Lφ (t k) + T := fun k => rfl
  refine ⟨rfl, show Lφ 0 + T = T by rw [map_zero, zero_add], fun k l => ?_⟩
  induction k with
  | zero => rw [zero_add, pow_zero, end_one_apply]; simp [t]
  | succ k ih =>
    rw [Nat.add_right_comm, tS, ih, tS, map_add, pow_succ', end_mul_apply]
    abel

theorem affine_period {N : Type} [AddCommGroup N] (Lφ : AddMonoid.End N) (t : ℕ → N)
    (t0 : t 0 = 0) (tadd : ∀ k l, t (k + l) = t k + (Lφ ^ k) (t l)) {P : ℕ}
    (hP : t P = 0) (k : ℕ) : t (k % P) = t k := by
  have mul : ∀ c, t (P * c) = 0 := by
    intro c
    induction c with
    | zero => rw [mul_zero, t0]
    | succ c ih => rw [mul_add, mul_one, tadd, ih, hP, map_zero, add_zero]
  conv_rhs => rw [← Nat.mod_add_div k P]
  rw [tadd, mul, map_zero, add_zero]

variable {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]

theorem exists_affine_interpolant (p : PrimeIdeal F) {N : Type} [AddCommGroup N] [Finite N]
    (A : decomposition L (.inl p) →* AddMonoid.End N) (hA : IsLocallyConstant A)
    (hI : ∀ g : decomposition L (.inl p), g.1 ∈ (primeAbove L p).inertia Gal(L/F) → A g = 1)
    (φ : decomposition L (.inl p)) (hφ : φ.1 = selPhi L p) (T : N) :
    ∃ C : decomposition L (.inl p) → N, IsLocallyConstant C ∧
      (∀ g h, C (g * h) = C g + A g (C h)) ∧ C φ = T ∧
      ∀ g : decomposition L (.inl p), g.1 ∈ (primeAbove L p).inertia Gal(L/F) → C g = 0 := by
  classical
  have : Finite (AddMonoid.End N) :=
    Finite.of_injective (fun f : AddMonoid.End N => (f : N → N)) DFunLike.coe_injective
  have : Finite (AddMonoid.End N)ˣ := Finite.of_injective _ Units.val_injective
  let A' : decomposition L (.inl p) →* (AddMonoid.End N)ˣ := A.toHomUnits
  have lA' : IsLocallyConstant A' := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro g
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp hA g] with h e
    exact Units.ext e
  have hI' : ∀ g : decomposition L (.inl p), g.1 ∈ (primeAbove L p).inertia Gal(L/F) →
      A' g = 1 := fun g hg => Units.ext (hI g hg)
  obtain ⟨t0, t1, tadd⟩ := affine_translation (A φ) T
  set t : ℕ → N := fun k => Nat.rec 0 (fun _ s => A φ s + T) k
  set m := orderOf (A' φ)
  have hLm : A φ ^ m = 1 := by
    have e := congrArg Units.val (pow_orderOf_eq_one (A' φ))
    rwa [Units.val_pow_eq_pow_val, Units.val_one] at e
  have mul : ∀ c, t (m * c) = c • t m := by
    intro c
    induction c with
    | zero => rw [mul_zero, t0, zero_smul]
    | succ c ih => rw [mul_add, mul_one, tadd, ih, pow_mul, hLm, one_pow, end_one_apply,
        succ_nsmul]
  set o := addOrderOf (t m)
  have o0 : 0 < o := addOrderOf_pos _
  have hP : t (o * m) = 0 := by rw [mul_comm, mul, addOrderOf_nsmul_eq_zero]
  have per := affine_period (A φ) t t0 tadd hP
  obtain ⟨ψ, lψ, ψφ, ψI, ψq⟩ := exists_unramified_character p A' lA' hI' φ hφ o o0
  have : NeZero (o * orderOf (A' φ)) := ⟨Nat.mul_ne_zero o0.ne' (orderOf_pos _).ne'⟩
  have act : ∀ g, A g = A φ ^ (ψ g).toAdd.val := by
    intro g
    have e := congrArg Units.val (ψq g)
    rwa [Units.val_pow_eq_pow_val] at e
  refine ⟨fun g => t (ψ g).toAdd.val, lψ.comp fun x => t (Multiplicative.toAdd x).val,
    fun g h => ?_, ?_, fun g hg => ?_⟩
  · dsimp only
    rw [map_mul, toAdd_mul, ZMod.val_add, per, tadd, act g]
  · dsimp only
    rw [ψφ, toAdd_ofAdd, ZMod.val_one_eq_one_mod, per, t1]
  · dsimp only
    rw [ψI g hg, toAdd_one, ZMod.val_zero, t0]

end B0198.Moment.Local
