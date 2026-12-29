module

public import B0182.Range.PolynomialCube

@[expose] public section

namespace B0182

open Finset Function B0057 B0057.Statements B0058

variable {V X : Type} [AddCommGroup V] [TopologicalSpace X] [AddAction V X]
  {P Q : X → UnitAddCircle} {d j k p : ℕ}

variable {T : X → X} {t : UnitAddCircle}

omit [TopologicalSpace X] in
theorem iterate_phase_mod (h : ∀ x, P (T^[p] x) = P x + p • t)
    {n : ℕ} {a : ZMod p} (ha : (n : ZMod p) = a) (x : X) :
    P (T^[n] x) - n • t = P (T^[a.val] x) - a.val • t := by
  subst a
  rw [ZMod.val_natCast]
  have e (b : ℕ) (y : X) : P (T^[p * b] y) = P y + (p * b) • t := by
    induction b with
    | zero => simp
    | succ b ih =>
      rw [Nat.mul_succ, Nat.add_comm, iterate_add_apply, h, ih, add_smul]
      abel
  conv_lhs =>
    rw [← Nat.mod_add_div n p, add_comm, iterate_add_apply, e, add_smul]
  abel

theorem isLocallyConstant_iterate_sub (hT : Continuous T) (hP : IsLocallyConstant P)
    {q : X → ZMod p} (hq : IsLocallyConstant q) (t : UnitAddCircle) :
    IsLocallyConstant fun x => P (T^[(q x).val] x) - (q x).val • t := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
  have h := hP.comp_continuous (hT.iterate (q x).val)
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).1 hq x,
    (IsLocallyConstant.iff_eventually_eq _).1 h x] with y hy hy'
  rw [hy, show P (T^[(q x).val] y) = P (T^[(q x).val] x) from hy']

variable [NeZero p]

theorem isOrbitPolynomial_iterate_sub (hc : ∀ v : V, Continuous fun x : X => v +ᵥ x)
    (hT : Continuous T) (hv : ∀ (v : V) x, T (v +ᵥ x) = v +ᵥ T x)
    (hfix : ∀ e < j, ∀ R, IsOrbitPolynomial V e R → ∀ x, R (T x) = R x)
    (hjk : j ≤ k) (hP : IsOrbitPolynomial V k P)
    (h : ∀ x, P (T^[p] x) = P x + p • t)
    {q : X → ZMod p} (hl : IsLocallyConstant q)
    (hq : ∀ x, IsNonclassicalPoly j fun v : V => q (v +ᵥ x)) :
    IsOrbitPolynomial V k (fun x => P (T^[(q x).val] x) - (q x).val • t) := by
  refine isOrbitPolynomial_of_isDegreeLT (isLocallyConstant_iterate_sub hT hP.1 hl t) ?_
  intro a x
  obtain ⟨b, hb, he⟩ := isDegreeLT_orbitCube hq a x
  dsimp only at he
  let c := fun S => (b S).val
  have hc' : ∀ S, j < S.card → c S = 0 := fun S hs => by simp [c, hb S hs]
  let r := fun v => ∑ S, monomialValue S (c S) v
  have hr (v) : (r v : ZMod p) = q (orbitCube x a v) := by
    rw [he, monomialSum]
    unfold r
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    unfold monomialValue
    split_ifs <;> simp [c]
  have ht : IsDegreeLT (Fin (k + 1)) (k + 1) (fun v => r v • t) := by
    refine ⟨fun S => c S • t, fun S hS => by simp [hc' S (by omega)], fun v => ?_⟩
    dsimp only [r, monomialSum]
    rw [sum_smul]
    refine Finset.sum_congr rfl fun S _ => ?_
    unfold monomialValue
    split_ifs <;> simp
  have hp := isDegreeLT_iterate_monomials hc hT hv hfix a x c hc' univ hP
  convert hp.sub ht using 1
  funext v
  exact (iterate_phase_mod h (hr v) (orbitCube x a v)).symm

omit [TopologicalSpace X] in
theorem iterate_sub_vadd (h : ∀ x, P (T^[p] x) = P x + p • t)
    {q : X → ZMod p} (hq : ∀ x, q (T x) + 1 = q x) (x : X) :
    P (T^[(q (T x)).val] (T x)) - (q (T x)).val • t =
      P (T^[(q x).val] x) - (q x).val • t + t := by
  have e : (((q (T x)).val + 1 : ℕ) : ZMod p) = q x := by simp [hq]
  rw [← iterate_phase_mod h e x, iterate_succ_apply, succ_nsmul]
  abel

end B0182
