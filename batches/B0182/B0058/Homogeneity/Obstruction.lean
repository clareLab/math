module

public import B0058.Homogeneity.Tower

@[expose] public section

namespace B0058

open Finset Function

section

variable {A : Type*} [AddCommGroup A] {n : ℕ}

theorem iteratedDiff_add_fun {r : ℕ} (h : Fin r → Fin n → ℤ) (F G : (Fin n → ℤ) → A)
    (x : Fin n → ℤ) :
    iteratedDiff h (fun y => F y + G y) x = iteratedDiff h F x + iteratedDiff h G x := by
  unfold iteratedDiff
  exact mobius_add _ _ _

theorem iteratedDiff_zero_fun {r : ℕ} (h : Fin r → Fin n → ℤ) (x : Fin n → ℤ) :
    iteratedDiff h (fun _ => (0 : A)) x = 0 := by
  simp [iteratedDiff, mobius]

theorem iteratedDiff_comp_affine {n' r : ℕ} (h : Fin r → Fin n' → ℤ) (F : (Fin n → ℤ) → A)
    (L : (Fin n' → ℤ) →+ (Fin n → ℤ)) (c : Fin n → ℤ) (y : Fin n' → ℤ) :
    iteratedDiff h (fun z => F (L z + c)) y = iteratedDiff (fun j => L (h j)) F (L y + c) := by
  unfold iteratedDiff
  congr 1
  funext v
  show F (L (parallelepiped y h v) + c) = F (parallelepiped (L y + c) (fun j => L (h j)) v)
  rw [parallelepiped_map]
  congr 1
  simp only [parallelepiped]
  abel

theorem iteratedDiff_comp_add {r : ℕ} (h : Fin r → Fin n → ℤ) (F : (Fin n → ℤ) → A)
    (c y : Fin n → ℤ) : iteratedDiff h (fun z => F (z + c)) y = iteratedDiff h F (y + c) := by
  simpa using iteratedDiff_comp_affine h F (AddMonoidHom.id _) c y

theorem iteratedDiff_update_add {s : ℕ} {F : (Fin n → ℤ) → A}
    (hF : ∀ (v : Fin s → Fin n → ℤ) x, iteratedDiff v F x = iteratedDiff v F 0)
    (v : Fin s → Fin n → ℤ) (r : Fin s) (a a' : Fin n → ℤ) :
    iteratedDiff (Function.update v r (a + a')) F 0 =
      iteratedDiff (Function.update v r a) F 0 + iteratedDiff (Function.update v r a') F 0 := by
  cases s with
  | zero => exact r.elim0
  | succ t =>
    set W : Fin t → Fin n → ℤ := fun j => v (Equiv.swap r (Fin.last t) (Fin.castSucc j))
    have key : ∀ b, iteratedDiff (Function.update v r b) F 0 =
        iteratedDiff (Fin.snoc W b : Fin (t + 1) → Fin n → ℤ) F 0 := by
      intro b
      rw [← iteratedDiff_comp_perm (Function.update v r b) (Equiv.swap r (Fin.last t))]
      refine congrArg (fun h => iteratedDiff h F 0) ?_
      funext j
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · simp
      · simp only [Function.comp_apply, Fin.snoc_castSucc, W]
        rw [Function.update_of_ne]
        intro h
        have h' := Equiv.swap_apply_eq_iff.1 h
        rw [Equiv.swap_apply_left] at h'
        exact (Fin.castSucc_lt_last j').ne h'
    have h1 := hF (Fin.snoc W a') a
    rw [key, key, key, iteratedDiff_snoc, iteratedDiff_snoc, iteratedDiff_snoc]
    rw [iteratedDiff_snoc, iteratedDiff_snoc] at h1
    simp only [zero_add] at h1 ⊢
    rw [sub_eq_iff_eq_add] at h1
    rw [h1]
    abel

end

namespace Nilspace

variable {X : Type*} {N : Nilspace X} {m : ℕ}

variable (hk : N.IsStep (m + 1)) (p : ℕ) in
noncomputable def periodDifference {n : ℕ} (f : (Fin n → ℤ) → X) (u x : Fin n → ℤ) :
    N.StructureGroup m hk :=
  difference hk (f x) (f (x + (p : ℤ) • u))

variable (hk : N.IsStep (m + 1)) (p : ℕ) in
def PeriodDifferenceDegreeLT (s : ℕ) : Prop :=
  ∀ (n : ℕ) (f : (Fin n → ℤ) → X), N.IsPolynomialMap f →
    IsPeriodic p (fun x => N.factorMap m (f x)) → ∀ u, IsPolynomialLT s (periodDifference hk p f u)

variable (hk : N.IsStep (m + 1)) (p : ℕ) in
noncomputable def periodForm {n s : ℕ} (f : (Fin n → ℤ) → X) (w : Fin (s + 1) → Fin n → ℤ) :
    N.StructureGroup m hk :=
  iteratedDiff (Fin.init w) (periodDifference hk p f (w (Fin.last s))) 0

section

variable {hk : N.IsStep (m + 1)} {p : ℕ}

theorem difference_self (x : X) : difference hk x x = 0 :=
  difference_eq (zero_vadd _ x)

theorem rel_add_prime_smul {n : ℕ} {f : (Fin n → ℤ) → X}
    (hfp : IsPeriodic p (fun x => N.factorMap m (f x))) (x w : Fin n → ℤ) :
    N.Rel m (f x) (f (x + (p : ℤ) • w)) :=
  rel_of_factorMap_eq (hfp.add_smul x w).symm

theorem periodDifference_add {n : ℕ} {f : (Fin n → ℤ) → X}
    (hfp : IsPeriodic p (fun x => N.factorMap m (f x))) (u u' x : Fin n → ℤ) :
    periodDifference hk p f (u + u') x =
      periodDifference hk p f u' (x + (p : ℤ) • u) + periodDifference hk p f u x := by
  unfold periodDifference
  rw [smul_add, ← add_assoc]
  exact (difference_trans (rel_add_prime_smul hfp x u)
    (rel_add_prime_smul hfp (x + (p : ℤ) • u) u')).symm

theorem periodDifference_comp_affine {n l : ℕ} (f : (Fin n → ℤ) → X)
    (L : (Fin l → ℤ) →+ (Fin n → ℤ)) (c : Fin n → ℤ) (w y : Fin l → ℤ) :
    periodDifference hk p (fun z => f (L z + c)) w y = periodDifference hk p f (L w) (L y + c) := by
  show difference hk (f (L y + c)) (f (L (y + (p : ℤ) • w) + c)) = _
  rw [map_add, map_zsmul, add_right_comm]
  rfl

theorem periodDifference_of_isPeriodic {n : ℕ} {f : (Fin n → ℤ) → X} (hf : IsPeriodic p f)
    (u x : Fin n → ℤ) : periodDifference hk p f u x = 0 := by
  unfold periodDifference
  rw [hf.add_smul, difference_self]

theorem isPolynomialLT_periodDifference (hk : N.IsStep (m + 1)) {n : ℕ}
    {f : (Fin n → ℤ) → X} (hf : N.IsPolynomialMap f)
    (hfp : IsPeriodic p (fun x => N.factorMap m (f x))) (u : Fin n → ℤ) :
    IsPolynomialLT (m + 1) (periodDifference hk p f u) := by
  rw [isPolynomialLT_iff]
  intro h x
  have hc := hf.mem_cubeOn x (Fin.snoc h ((p : ℤ) • u) : Fin (m + 2) → Fin n → ℤ)
  have hc' := hf.mem_cubeOn x (Fin.snoc h 0 : Fin (m + 2) → Fin n → ℤ)
  have hrel : ∀ v, N.Rel m (f (parallelepiped x (Fin.snoc h 0 : Fin (m + 2) → Fin n → ℤ) v))
      (f (parallelepiped x (Fin.snoc h ((p : ℤ) • u) : Fin (m + 2) → Fin n → ℤ) v)) := by
    intro v
    rw [parallelepiped_snoc_eq, parallelepiped_snoc_eq, smul_zero, add_zero, smul_comm]
    exact rel_add_prime_smul hfp _ _
  have hd := isDegreeLT_difference (hk := hk) hc' hc hrel
  have h0 := mobius_univ_eq_zero hd (by simp)
  rw [mobius_univ_snoc] at h0
  simp only [parallelepiped_snoc, Fin.val_one, Fin.val_zero, Nat.cast_one, Nat.cast_zero,
    one_smul, zero_smul, smul_zero, add_zero, difference_self] at h0
  have hm0 : mobius (fun _ : Fin (m + 1) → Fin 2 => (0 : N.StructureGroup m hk)) univ = 0 := by
    simp [mobius]
  rw [hm0, sub_zero] at h0
  unfold iteratedDiff periodDifference
  convert h0 using 3 with v
  congr 2
  simp only [parallelepiped]
  abel

end

section Step

variable {hk : N.IsStep (m + 1)} {p : ℕ} {s : ℕ}

theorem iteratedDiff_periodDifference_eq (H : PeriodDifferenceDegreeLT hk p (s + 1)) {n : ℕ}
    {f : (Fin n → ℤ) → X} (hf : N.IsPolynomialMap f)
    (hfp : IsPeriodic p (fun x => N.factorMap m (f x))) (v : Fin s → Fin n → ℤ)
    (u x : Fin n → ℤ) : iteratedDiff v (periodDifference hk p f u) x =
      iteratedDiff v (periodDifference hk p f u) 0 := by
  have h := (H n f hf hfp u).iteratedDiff_eq_zero le_rfl (Fin.snoc v x) 0
  rw [iteratedDiff_snoc, zero_add, sub_eq_zero] at h
  exact h

theorem iteratedDiff_periodDifference_lift (hp : p.Prime)
    (hτ : ∀ τ : N.StructureGroup m hk, p • τ = 0) (hs : m + 2 - p ≤ s) {n : ℕ}
    {f f' : (Fin n → ℤ) → X} (hf : N.IsPolynomialMap f) (hf' : N.IsPolynomialMap f')
    (hff' : ∀ x, N.factorMap m (f x) = N.factorMap m (f' x))
    (hfp : IsPeriodic p (fun x => N.factorMap m (f x))) (v : Fin s → Fin n → ℤ)
    (u x : Fin n → ℤ) : iteratedDiff v (periodDifference hk p f' u) x =
      iteratedDiff v (periodDifference hk p f u) x := by
  have hr : ∀ x, N.Rel m (f x) (f' x) := fun x => rel_of_factorMap_eq (hff' x)
  have hP : IsPolynomialLT (m + 2) (fun x => difference hk (f x) (f' x)) :=
    isPolynomialLTOn_univ.1 (isPolynomialLTOn_difference hf hf' fun x _ => hr x)
  have heq : periodDifference hk p f' u = fun x => periodDifference hk p f u x +
      fwdDiff ((p : ℤ) • u) (fun x => difference hk (f x) (f' x)) x := by
    funext y
    have r1 := hr y
    have r2 := hr (y + (p : ℤ) • u)
    have r3 := rel_add_prime_smul hfp y u
    simp only [periodDifference, fwdDiff]
    have e1 := difference_trans (hk := hk) r1.symm r3
    have e2 := difference_trans (hk := hk) (r1.symm.trans r3) r2
    have e3 := difference_trans (hk := hk) r1 r1.symm
    rw [difference_self] at e3
    rw [← e2, ← e1, eq_neg_of_add_eq_zero_left e3]
    abel
  rw [heq, iteratedDiff_add_fun, (hP.fwdDiff_prime_smul hp hτ u).iteratedDiff_eq_zero hs, add_zero]

theorem iteratedDiff_periodDifference_add (H : PeriodDifferenceDegreeLT hk p (s + 1)) {n : ℕ}
    {f : (Fin n → ℤ) → X} (hf : N.IsPolynomialMap f)
    (hfp : IsPeriodic p (fun x => N.factorMap m (f x))) (v : Fin s → Fin n → ℤ)
    (u u' : Fin n → ℤ) :
    iteratedDiff v (periodDifference hk p f (u + u')) 0 =
      iteratedDiff v (periodDifference hk p f u) 0 +
        iteratedDiff v (periodDifference hk p f u') 0 := by
  have heq : periodDifference hk p f (u + u') = fun x =>
      periodDifference hk p f u' (x + (p : ℤ) • u) + periodDifference hk p f u x :=
    funext fun x => periodDifference_add hfp u u' x
  rw [heq, iteratedDiff_add_fun, iteratedDiff_comp_add,
    iteratedDiff_periodDifference_eq H hf hfp v u' (0 + (p : ℤ) • u), add_comm]

theorem periodForm_comp_affine (H : PeriodDifferenceDegreeLT hk p (s + 1)) {n l : ℕ}
    {f : (Fin n → ℤ) → X} (hf : N.IsPolynomialMap f)
    (hfp : IsPeriodic p (fun x => N.factorMap m (f x))) (L : (Fin l → ℤ) →+ (Fin n → ℤ))
    (c : Fin n → ℤ) (w : Fin (s + 1) → Fin l → ℤ) :
    periodForm hk p (fun z => f (L z + c)) w = periodForm hk p f (fun j => L (w j)) := by
  unfold periodForm
  have heq : periodDifference hk p (fun z => f (L z + c)) (w (Fin.last s)) =
      fun y => periodDifference hk p f (L (w (Fin.last s))) (L y + c) :=
    funext fun y => periodDifference_comp_affine f L c _ y
  rw [heq, iteratedDiff_comp_affine, iteratedDiff_periodDifference_eq H hf hfp _ _ (L 0 + c)]
  rfl

theorem periodForm_update_add (H : PeriodDifferenceDegreeLT hk p (s + 1)) {n : ℕ}
    {f : (Fin n → ℤ) → X} (hf : N.IsPolynomialMap f)
    (hfp : IsPeriodic p (fun x => N.factorMap m (f x))) (w : Fin (s + 1) → Fin n → ℤ)
    (r : Fin (s + 1)) (a a' : Fin n → ℤ) :
    periodForm hk p f (Function.update w r (a + a')) =
      periodForm hk p f (Function.update w r a) + periodForm hk p f (Function.update w r a') := by
  unfold periodForm
  refine Fin.lastCases ?_ (fun r' => ?_) r
  · simp only [Fin.init_update_last, Function.update_self]
    exact iteratedDiff_periodDifference_add H hf hfp _ a a'
  · simp only [Fin.init_update_castSucc,
      Function.update_of_ne (Fin.castSucc_lt_last r').ne']
    exact iteratedDiff_update_add (fun v x => iteratedDiff_periodDifference_eq H hf hfp v _ x)
      _ r' a a'

theorem periodForm_update_zero (H : PeriodDifferenceDegreeLT hk p (s + 1)) {n : ℕ}
    {f : (Fin n → ℤ) → X} (hf : N.IsPolynomialMap f)
    (hfp : IsPeriodic p (fun x => N.factorMap m (f x))) (w : Fin (s + 1) → Fin n → ℤ)
    (r : Fin (s + 1)) : periodForm hk p f (Function.update w r 0) = 0 := by
  have := periodForm_update_add H hf hfp w r 0 0
  rw [add_zero] at this
  simpa using this

theorem periodForm_lift (hp : p.Prime) (hτ : ∀ τ : N.StructureGroup m hk, p • τ = 0)
    (hs : m + 2 - p ≤ s) {n : ℕ} {f f' : (Fin n → ℤ) → X} (hf : N.IsPolynomialMap f)
    (hf' : N.IsPolynomialMap f') (hff' : ∀ x, N.factorMap m (f x) = N.factorMap m (f' x))
    (hfp : IsPeriodic p (fun x => N.factorMap m (f x))) (w : Fin (s + 1) → Fin n → ℤ) :
    periodForm hk p f' w = periodForm hk p f w :=
  iteratedDiff_periodDifference_lift hp hτ hs hf hf' hff' hfp _ _ _

theorem periodForm_of_isPeriodic {n : ℕ} {f : (Fin n → ℤ) → X} (hf : IsPeriodic p f)
    (w : Fin (s + 1) → Fin n → ℤ) : periodForm hk p f w = 0 := by
  unfold periodForm
  have : periodDifference hk p f (w (Fin.last s)) = fun _ => 0 :=
    funext fun x => periodDifference_of_isPeriodic hf _ x
  rw [this, iteratedDiff_zero_fun]

end Step

end Nilspace

end B0058
