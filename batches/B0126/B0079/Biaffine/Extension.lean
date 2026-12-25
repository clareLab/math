module

public import B0079.Biaffine.Interpolation

@[expose] public section

namespace B0079

open Polynomial

noncomputable section

variable {K : Type*} [Field K] {E : Type*} [AddCommGroup E] [Module K E]
variable {ι : Type*} [DecidableEq ι]

theorem basis_eval_mem_polyLE {X : Finset ι} {v : ι → K} (hv : Set.InjOn v X) {a : ι}
    (ha : a ∈ X) : (fun x => (Lagrange.basis X v a).eval x) ∈ polyLE K K (X.card - 1) :=
  eval_mem_polyLE _ (Lagrange.natDegree_basis hv ha).le

omit [DecidableEq ι] in
theorem nodal_eval_mem_polyLE (X : Finset ι) (v : ι → K) :
    (fun x => (Lagrange.nodal X v).eval x) ∈ polyLE K K X.card :=
  eval_mem_polyLE _ Lagrange.natDegree_nodal.le

theorem sum_basis_smul (X : Finset ι) {v : ι → K} (hv : Set.InjOn v X) {b : ι} (hb : b ∈ X)
    (f : ι → E) : ∑ a ∈ X, (Lagrange.basis X v a).eval (v b) • f a = f b := by
  rw [Finset.sum_eq_single b]
  · rw [Lagrange.eval_basis_self hv hb, one_smul]
  · intro a ha hab
    rw [Lagrange.eval_basis_of_ne hab hb, zero_smul]
  · intro h
    exact absurd hb h

theorem exists_extension {X Y X' Y' : Finset ι} {v : ι → K} (hv : Function.Injective v)
    {T : ℕ} (hX : X.card + X'.card ≤ T + 1) (hY : Y.card + Y'.card ≤ T + 1)
    (hX' : 1 ≤ X'.card) (hY' : 1 ≤ Y'.card) (hXX : Disjoint X X') (hYY : Disjoint Y Y')
    (f g : ι → K → E)
    (hf : ∀ a ∈ X, f a ∈ polyLE K E T) (hg : ∀ b ∈ Y, g b ∈ polyLE K E T)
    (hfg : ∀ a ∈ X, ∀ b ∈ Y, f a (v b) = g b (v a)) :
    ∃ F : K → K → E, (∀ a ∈ X, ∀ y, F (v a) y = f a y) ∧ (∀ b ∈ Y, ∀ x, F x (v b) = g b x) ∧
      (∀ a ∈ X', ∀ b ∈ Y', F (v a) (v b) = 0) ∧ (∀ x, (fun y => F x y) ∈ polyLE K E T) ∧
      (∀ y, (fun x => F x y) ∈ polyLE K E T) := by
  have hvi : ∀ Z : Finset ι, Set.InjOn v Z := fun Z => hv.injOn
  set u : ι → K → K := fun a x => (Lagrange.basis X v a).eval x
  set w : ι → K → K := fun b y => (Lagrange.basis Y v b).eval y
  set u' : ι → K → K := fun a x => (Lagrange.basis X' v a).eval x
  set w' : ι → K → K := fun b y => (Lagrange.basis Y' v b).eval y
  set PX : K → K := fun x => (Lagrange.nodal X v).eval x
  set PY : K → K := fun y => (Lagrange.nodal Y v).eval y
  set F0 : K → K → E := fun x y => ∑ a ∈ X, u a x • f a y + ∑ b ∈ Y, w b y • g b x -
    ∑ a ∈ X, ∑ b ∈ Y, (u a x * w b y) • f a (v b)
  set F : K → K → E := fun x y => F0 x y + (PX x * PY y) • ∑ a ∈ X', ∑ b ∈ Y',
    (u' a x * w' b y) • ((PX (v a) * PY (v b))⁻¹ • -F0 (v a) (v b))
  have hPX : ∀ a ∈ X, PX (v a) = 0 := fun a ha => Lagrange.eval_nodal_at_node ha
  have hPY : ∀ b ∈ Y, PY (v b) = 0 := fun b hb => Lagrange.eval_nodal_at_node hb
  have hPX' : ∀ a ∈ X', PX (v a) ≠ 0 := by
    intro a ha
    refine Lagrange.eval_nodal_not_at_node fun b hb h => ?_
    exact Finset.disjoint_left.mp hXX hb (hv h ▸ ha)
  have hPY' : ∀ b ∈ Y', PY (v b) ≠ 0 := by
    intro b hb
    refine Lagrange.eval_nodal_not_at_node fun a ha h => ?_
    exact Finset.disjoint_left.mp hYY ha (hv h ▸ hb)
  have hF0x : ∀ a ∈ X, ∀ y, F0 (v a) y = f a y := by
    intro a ha y
    simp only [F0, u]
    rw [sum_basis_smul X (hvi X) ha]
    have : ∑ a' ∈ X, ∑ b ∈ Y, ((Lagrange.basis X v a').eval (v a) * w b y) • f a' (v b) =
        ∑ b ∈ Y, w b y • g b (v a) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b hb => ?_
      simp_rw [mul_comm _ (w b y), mul_smul]
      rw [← Finset.smul_sum, sum_basis_smul X (hvi X) ha, hfg a ha b hb]
    rw [this]
    abel
  have hF0y : ∀ b ∈ Y, ∀ x, F0 x (v b) = g b x := by
    intro b hb x
    simp only [F0, w]
    rw [sum_basis_smul Y (hvi Y) hb]
    have : ∑ a ∈ X, ∑ b' ∈ Y, (u a x * (Lagrange.basis Y v b').eval (v b)) • f a (v b') =
        ∑ a ∈ X, u a x • f a (v b) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      simp_rw [mul_smul]
      rw [← Finset.smul_sum]
      congr 1
      rw [sum_basis_smul Y (hvi Y) hb]
    rw [this]
    abel
  refine ⟨F, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha y
    simp only [F]
    rw [hPX a ha, zero_mul, zero_smul, add_zero, hF0x a ha]
  · intro b hb x
    simp only [F]
    rw [hPY b hb, mul_zero, zero_smul, add_zero, hF0y b hb]
  · intro a ha b hb
    simp only [F, u', w']
    have hs : ∑ a' ∈ X', ∑ b' ∈ Y', ((Lagrange.basis X' v a').eval (v a) *
        (Lagrange.basis Y' v b').eval (v b)) •
        ((PX (v a') * PY (v b'))⁻¹ • -F0 (v a') (v b')) =
        (PX (v a) * PY (v b))⁻¹ • -F0 (v a) (v b) := by
      simp_rw [mul_smul, ← Finset.smul_sum]
      rw [sum_basis_smul X' (hvi X') ha]
      exact sum_basis_smul Y' (hvi Y') hb _
    rw [hs, smul_smul, mul_inv_cancel₀ (mul_ne_zero (hPX' a ha) (hPY' b hb)), one_smul,
      add_neg_cancel]
  · intro x
    have h1 : (fun y => F0 x y) ∈ polyLE K E T := by
      refine Submodule.sub_mem _ (Submodule.add_mem _ ?_ ?_) ?_
      · exact sum_mem_polyLE X fun a ha => Submodule.smul_mem _ (u a x) (hf a ha)
      · refine sum_mem_polyLE Y fun b hb => ?_
        have h := smul_mem_polyLE (basis_eval_mem_polyLE (hvi Y) hb)
          (const_mem_polyLE (K := K) 0 (g b x))
        exact polyLE_mono (d := Y.card - 1 + 0) (by omega) (by simpa using h)
      · refine sum_mem_polyLE X fun a _ => sum_mem_polyLE Y fun b hb => ?_
        have h := smul_mem_polyLE (basis_eval_mem_polyLE (hvi Y) hb)
          (const_mem_polyLE (K := K) 0 (u a x • f a (v b)))
        refine polyLE_mono (d := Y.card - 1 + 0) (by omega) ?_
        convert h using 1
        ext y
        simp only [w, smul_smul, mul_comm]
    refine Submodule.add_mem _ h1 ?_
    have h2 : (fun y => PY y • ∑ a ∈ X', ∑ b ∈ Y', (u' a x * w' b y) •
        ((PX (v a) * PY (v b))⁻¹ • -F0 (v a) (v b))) ∈ polyLE K E (Y.card + (Y'.card - 1)) := by
      refine smul_mem_polyLE (nodal_eval_mem_polyLE Y v) ?_
      refine sum_mem_polyLE X' fun a _ => sum_mem_polyLE Y' fun b hb => ?_
      have h := smul_mem_polyLE (basis_eval_mem_polyLE (hvi Y') hb)
        (const_mem_polyLE (K := K) 0 (u' a x • ((PX (v a) * PY (v b))⁻¹ • -F0 (v a) (v b))))
      rw [Nat.add_zero] at h
      convert h using 1
      · ext y
        simp only [w', smul_smul]
        congr 1
        ring
    have h3 := polyLE_mono (d' := T) (by omega) (Submodule.smul_mem _ (PX x) h2)
    convert h3 using 1
    ext y
    simp only [Pi.smul_apply, smul_smul]
  · intro y
    have h1 : (fun x => F0 x y) ∈ polyLE K E T := by
      refine Submodule.sub_mem _ (Submodule.add_mem _ ?_ ?_) ?_
      · refine sum_mem_polyLE X fun a ha => ?_
        have h := smul_mem_polyLE (basis_eval_mem_polyLE (hvi X) ha)
          (const_mem_polyLE (K := K) 0 (f a y))
        exact polyLE_mono (d := X.card - 1 + 0) (by omega) (by simpa using h)
      · exact sum_mem_polyLE Y fun b hb => Submodule.smul_mem _ (w b y) (hg b hb)
      · refine sum_mem_polyLE X fun a ha => sum_mem_polyLE Y fun b _ => ?_
        have h := smul_mem_polyLE (basis_eval_mem_polyLE (hvi X) ha)
          (const_mem_polyLE (K := K) 0 (w b y • f a (v b)))
        refine polyLE_mono (d := X.card - 1 + 0) (by omega) ?_
        convert h using 1
        ext x
        simp only [u, smul_smul]
    refine Submodule.add_mem _ h1 ?_
    have h2 : (fun x => PX x • ∑ a ∈ X', ∑ b ∈ Y', (u' a x * w' b y) •
        ((PX (v a) * PY (v b))⁻¹ • -F0 (v a) (v b))) ∈ polyLE K E (X.card + (X'.card - 1)) := by
      refine smul_mem_polyLE (nodal_eval_mem_polyLE X v) ?_
      refine sum_mem_polyLE X' fun a ha => sum_mem_polyLE Y' fun b _ => ?_
      have h := smul_mem_polyLE (basis_eval_mem_polyLE (hvi X') ha)
        (const_mem_polyLE (K := K) 0 (w' b y • ((PX (v a) * PY (v b))⁻¹ • -F0 (v a) (v b))))
      rw [Nat.add_zero] at h
      convert h using 1
      · ext x
        simp only [u', smul_smul]
        congr 1
        ring
    have h3 := polyLE_mono (d' := T) (by omega) (Submodule.smul_mem _ (PY y) h2)
    convert h3 using 1
    ext x
    simp only [Pi.smul_apply, smul_smul]
    congr 1
    ring

end

end B0079
