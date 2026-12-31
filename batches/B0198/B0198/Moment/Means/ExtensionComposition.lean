module

public import B0198.Moment.Means.RowSeparation

@[expose] public section

noncomputable section

namespace B0198.Moment.Means

open B0198.Arithmetic B0198.Twists B0198.Moment B0198.Moment.Cube NumberField Finset

variable {D : Datum} {T : Set (Space D.n)}

theorem toZMod_cyclotomic (g : Gal(D.L/D.F)) : PadicInt.toZMod (cyclotomic D.L g) = 1 := by
  set u := cyclotomicCharacter D.L 2 g.toRingEquiv
  have h1 : PadicInt.toZMod (u : ℤ_[2]) * PadicInt.toZMod ((u⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  refine zmod_two_eq_one_of_ne_zero fun h0 => ?_
  change PadicInt.toZMod (u : ℤ_[2]) = 0 at h0
  rw [h0, zero_mul] at h1
  exact zero_ne_one h1

theorem betaResidue_residueAction (hT : IsStableLattice D.ρ T) (g : Gal(D.L/D.F))
    (x y : Residue D T 1) :
    betaResidue D T (residueAction D T 1 g x) (residueAction D T 1 g y) = betaResidue D T x y := by
  induction x using QuotientAddGroup.induction_on with
  | H x =>
  induction y using QuotientAddGroup.induction_on with
  | H y =>
  change betaResidue D T (residueAction D T 1 g (toResidue D T 1 x))
      (residueAction D T 1 g (toResidue D T 1 y)) =
    betaResidue D T (toResidue D T 1 x) (toResidue D T 1 y)
  rw [residueAction_mk hT.2, residueAction_mk hT.2, betaResidue_mk hT, betaResidue_mk hT]
  have e : latticePairing hT (latMap hT.2 g x) (latMap hT.2 g y) =
      cyclotomic D.L g * latticePairing hT x y := by
    apply PadicInt.ext
    rw [PadicInt.coe_mul, latticePairing_coe, latticePairing_coe]
    change normalScale D T * D.β (D.ρ g x) (D.ρ g y) = _
    rw [D.cyc g x y]
    ring
  rw [e, map_mul, toZMod_cyclotomic, one_mul]

theorem betaResidue_symm (hT : IsStableLattice D.ρ T) (x y : Residue D T 1) :
    betaResidue D T x y = betaResidue D T y x := by
  induction x using QuotientAddGroup.induction_on with
  | H x =>
  induction y using QuotientAddGroup.induction_on with
  | H y =>
  change betaResidue D T (toResidue D T 1 x) (toResidue D T 1 y) =
    betaResidue D T (toResidue D T 1 y) (toResidue D T 1 x)
  rw [betaResidue_mk hT, betaResidue_mk hT]
  congr 1
  apply PadicInt.ext
  rw [latticePairing_coe, latticePairing_coe, D.symm]

theorem prefixAction_mul (hT : ∀ g, ∀ x ∈ T, D.ρ g x ∈ T) {k : ℕ}
    (η : Fin k → Gal(D.L/D.F) → ZMod 2) (hη : ∀ i g h, η i (g * h) = η i g + η i h)
    (g h : Gal(D.L/D.F)) (t : PrefixRing D T k) :
    prefixAction D T η (g * h) t = prefixAction D T η g (prefixAction D T η h t) := by
  funext e
  have he : (e + fun i => η i (g * h)) = e + (fun i => η i g) + fun i => η i h := by
    funext i
    simp only [Pi.add_apply, hη, add_assoc]
  change residueAction D T 1 (g * h) (t (e + fun i => η i (g * h))) =
    residueAction D T 1 g (residueAction D T 1 h (t (e + (fun i => η i g) + fun i => η i h)))
  rw [he, residueAction_mul hT]

theorem prefixPairing_prefixAction (hT : IsStableLattice D.ρ T) {k : ℕ}
    (η : Fin k → Gal(D.L/D.F) → ZMod 2) (g : Gal(D.L/D.F)) (s u : PrefixRing D T k) :
    prefixPairing D T (prefixAction D T η g s) (prefixAction D T η g u) =
      prefixPairing D T s u := by
  unfold prefixPairing
  simp only [prefixAction, betaResidue_residueAction hT]
  rw [← Equiv.sum_comp (Equiv.addRight fun i => η i g) fun e => betaResidue D T (s e) (u (e + 1))]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [Equiv.coe_addRight]
  rw [add_right_comm]

theorem sum_filter_shift {k : ℕ} {M : Type*} [AddCommMonoid M] (i₀ : Fin k) (c : ZMod 2)
    (a : Fin k → ZMod 2) (q : (Fin k → ZMod 2) → M) :
    ∑ e ∈ univ.filter (fun e : Fin k → ZMod 2 => e i₀ = c), q (e + a) =
      ∑ e ∈ univ.filter (fun e : Fin k → ZMod 2 => e i₀ = c + a i₀), q e := by
  refine Finset.sum_nbij' (fun e => e + a) (fun e => e - a) ?_ ?_ ?_ ?_ ?_
  · intro e he
    simp only [mem_filter, mem_univ, true_and] at he ⊢
    rw [Pi.add_apply, he]
  · intro e he
    simp only [mem_filter, mem_univ, true_and] at he ⊢
    rw [Pi.sub_apply, he, add_sub_cancel_right]
  · intro e _
    exact add_sub_cancel_right e a
  · intro e _
    exact sub_add_cancel e a
  · intro e _
    rfl

theorem one_add_one_fun {k : ℕ} : (1 : Fin k → ZMod 2) + 1 = 0 := by
  funext i
  exact (by decide : (1 + 1 : ZMod 2) = 0)

theorem filter_ne_zero_eq {k : ℕ} (i₀ : Fin k) :
    univ.filter (fun e : Fin k → ZMod 2 => ¬ e i₀ = 0) =
      univ.filter (fun e : Fin k → ZMod 2 => e i₀ = 0 + 1) := by
  refine Finset.filter_congr fun e _ => ?_
  have key : ∀ x : ZMod 2, ¬ x = 0 ↔ x = 0 + 1 := by decide
  exact key (e i₀)

theorem sum_filter_swap (hT : IsStableLattice D.ρ T) {k : ℕ} (i₀ : Fin k)
    (s u : PrefixRing D T k) :
    ∑ e ∈ univ.filter (fun e : Fin k → ZMod 2 => e i₀ = 0 + 1),
        betaResidue D T (s e) (u (e + 1)) =
      ∑ e ∈ univ.filter (fun e : Fin k → ZMod 2 => e i₀ = 0),
        betaResidue D T (u e) (s (e + 1)) :=
  calc ∑ e ∈ univ.filter (fun e : Fin k → ZMod 2 => e i₀ = 0 + 1),
        betaResidue D T (s e) (u (e + 1))
      = ∑ e ∈ univ.filter (fun e : Fin k → ZMod 2 => e i₀ = 0),
          betaResidue D T (s (e + 1)) (u (e + 1 + 1)) :=
        (sum_filter_shift i₀ 0 1 fun e => betaResidue D T (s e) (u (e + 1))).symm
    _ = ∑ e ∈ univ.filter (fun e : Fin k → ZMod 2 => e i₀ = 0),
          betaResidue D T (u e) (s (e + 1)) := by
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [add_assoc, one_add_one_fun, add_zero, betaResidue_symm hT]

theorem prefixQuadratic_prefixAction (hT : IsStableLattice D.ρ T) {k : ℕ}
    (η : Fin k → Gal(D.L/D.F) → ZMod 2) (g : Gal(D.L/D.F)) (s : PrefixRing D T k) :
    prefixQuadratic D T (prefixAction D T η g s) = prefixQuadratic D T s := by
  unfold prefixQuadratic
  split_ifs with hk
  · set i₀ : Fin k := ⟨0, hk⟩
    have hv : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    calc ∑ e ∈ univ.filter (fun e : Fin k → ZMod 2 => e i₀ = 0),
          betaResidue D T (prefixAction D T η g s e) (prefixAction D T η g s (e + 1))
        = ∑ e ∈ univ.filter (fun e : Fin k → ZMod 2 => e i₀ = 0),
            betaResidue D T (s (e + fun i => η i g)) (s (e + (fun i => η i g) + 1)) := by
          refine Finset.sum_congr rfl fun e _ => ?_
          simp only [prefixAction, betaResidue_residueAction hT]
          rw [add_right_comm]
      _ = ∑ e ∈ univ.filter (fun e : Fin k → ZMod 2 => e i₀ = 0 + η i₀ g),
            betaResidue D T (s e) (s (e + 1)) :=
          sum_filter_shift i₀ 0 (fun i => η i g) fun e => betaResidue D T (s e) (s (e + 1))
      _ = ∑ e ∈ univ.filter (fun e : Fin k → ZMod 2 => e i₀ = 0),
            betaResidue D T (s e) (s (e + 1)) := by
          rcases hv (η i₀ g) with h0 | h0
          · rw [h0, add_zero]
          · rw [h0, sum_filter_swap hT]
  · rfl

theorem prefixQuadratic_add (hT : IsStableLattice D.ρ T) {k : ℕ} (hk : 0 < k)
    (s u : PrefixRing D T k) :
    prefixQuadratic D T (s + u) =
      prefixQuadratic D T s + prefixQuadratic D T u + prefixPairing D T s u := by
  set i₀ : Fin k := ⟨0, hk⟩
  have hQ : ∀ w : PrefixRing D T k, prefixQuadratic D T w =
      ∑ e ∈ univ.filter (fun e : Fin k → ZMod 2 => e i₀ = 0),
        betaResidue D T (w e) (w (e + 1)) := by
    intro w
    unfold prefixQuadratic
    rw [dite_eq_left hk]
  have hP : prefixPairing D T s u =
      ∑ e ∈ univ.filter (fun e : Fin k → ZMod 2 => e i₀ = 0),
        (betaResidue D T (s e) (u (e + 1)) + betaResidue D T (u e) (s (e + 1))) := by
    unfold prefixPairing
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun e : Fin k → ZMod 2 => e i₀ = 0),
      filter_ne_zero_eq, sum_filter_swap hT, Finset.sum_add_distrib]
  rw [hQ, hQ, hQ, hP, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [Pi.add_apply, betaResidue_add_left hT, betaResidue_add_right hT]
  ring

theorem extensionAction_one (d : LowDatum D) {k : ℕ} (η : Fin k → Gal(D.L/D.F) → ZMod 2)
    (hη : ∀ i g h, η i (g * h) = η i g + η i h) (f : Gal(D.L/D.F) → PrefixRing D d.lattice k)
    (hf : ∀ g h, f (g * h) = f g + prefixAction D d.lattice η g (f h))
    (x : B0198.RamifiedCharacters.Extension (PrefixRing D d.lattice k)) :
    extensionAction d η f 1 x = x :=
  extensionAction_of_trivial d η f (fun i => homomorphism_one (η i) (hη i)) (one_mem _)
    (prefixCocycle_one d η hη f hf) x

theorem extensionAction_mul (d : LowDatum D) {k : ℕ} (hk : 0 < k)
    (η : Fin k → Gal(D.L/D.F) → ZMod 2) (hη : ∀ i g h, η i (g * h) = η i g + η i h)
    (f : Gal(D.L/D.F) → PrefixRing D d.lattice k)
    (hf : ∀ g h, f (g * h) = f g + prefixAction D d.lattice η g (f h)) (g h : Gal(D.L/D.F))
    (x : B0198.RamifiedCharacters.Extension (PrefixRing D d.lattice k)) :
    extensionAction d η f (g * h) x = extensionAction d η f g (extensionAction d η f h x) := by
  have hs := lowLattice_stable d
  have hT := lowLattice_isStable d
  obtain ⟨c, t, r⟩ := x
  have hv : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have h0 : ∀ w : PrefixRing D d.lattice k, (0 : B0198.RamifiedCharacters.Binary) • w = 0 :=
    fun w => zero_smul B0198.RamifiedCharacters.Binary w
  have h1 : ∀ w : PrefixRing D d.lattice k, (1 : B0198.RamifiedCharacters.Binary) • w = w :=
    fun w => one_smul B0198.RamifiedCharacters.Binary w
  have hA := prefixAction_add hs η
  have hm := prefixAction_mul hs η hη g h
  have hpi := prefixPairing_prefixAction hT η g
  have hqi := prefixQuadratic_prefixAction hT η g
  rcases hv r with hr | hr <;> subst hr
  · refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · simp only [extensionAction, h0, add_zero, zero_mul, hf, hm, prefixPairing_add_left hT, hpi]
      ring
    · simp only [extensionAction, h0, add_zero, hm]
  · refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · simp only [extensionAction, h1, one_mul, hf, hm, hA, prefixPairing_add_left hT,
        prefixPairing_add_right hT, hpi, prefixQuadratic_add hT hk, hqi]
      ring
    · simp only [extensionAction, h1, hf, hm, hA]
      abel

end B0198.Moment.Means
