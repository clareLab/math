module

public import B0163.Projective.InducedApprox

@[expose] public section

namespace B0163

open Matrix Statements

variable {G : Type*} [Group G] [Fintype G]

omit [Group G] in
theorem sum_comp_eq_of_inverse (φ : G → ℝ) (f g : G → G) (h1 : ∀ x, g (f x) = x)
    (h2 : ∀ x, f (g x) = x) : ∑ x, φ (f x) = ∑ x, φ x :=
  Fintype.sum_equiv ⟨f, g, h1, h2⟩ _ _ (fun _ => rfl)

theorem sum_inv_mul (φ : G → ℝ) (c : G) : ∑ q, φ (q⁻¹ * c) = ∑ x, φ x :=
  sum_comp_eq_of_inverse φ (fun q => q⁻¹ * c) (fun x => c * x⁻¹) (fun x => by group)
    (fun x => by group)

theorem sum_mul_inv_mul (φ : G → ℝ) (a c : G) : ∑ q, φ ((a * q)⁻¹ * c) = ∑ x, φ x := by
  rw [← sum_inv_mul φ (a⁻¹ * c)]
  exact Finset.sum_congr rfl fun q _ => by rw [show (a * q)⁻¹ * c = q⁻¹ * (a⁻¹ * c) by group]

theorem sum_mul_left_inv_mul (φ : G → ℝ) (a c : G) : ∑ p, φ ((p * a)⁻¹ * c) = ∑ x, φ x :=
  sum_comp_eq_of_inverse φ (fun p => (p * a)⁻¹ * c) (fun x => c * x⁻¹ * a⁻¹) (fun x => by group)
    (fun x => by group)

theorem sum_mul_mul (φ : G → ℝ) (a c : G) : ∑ j, φ (a * j * c) = ∑ x, φ x :=
  sum_comp_eq_of_inverse φ (fun j => a * j * c) (fun x => a⁻¹ * x * c⁻¹) (fun x => by group)
    (fun x => by group)

variable {N : Subgroup G} {α : NormalisedCocycle G} {k : ℕ} {d : Fin k → ℕ}
  (A : BlockAction N α d) {F : Type*} [Fintype F] [DecidableEq F] (ι : F → Fin k)
  (act : G → F → F) (hact : ∀ g t, ι (act g t) = A.perm g (ι t)) (hι : Function.Injective ι)
  (b : Fin k) (r : F → G) (hr : ∀ t, A.perm (r t) b = ι t) (tb : F) (htb : ι tb = b)

include hact hr htb in
omit [Fintype G] [Fintype F] [DecidableEq F] in
theorem mem_stabiliser_orbit (j : G) :
    (r (act j tb))⁻¹ * j ∈ A.stabiliser b := by
  change A.perm ((r (act j tb))⁻¹ * j) b = b
  rw [A.perm_mul, ← htb, ← hact, ← hr, ← A.perm_mul, inv_mul_cancel, A.perm_one, htb]

noncomputable def orbitEquiv : G ≃ F × A.stabiliser b where
  toFun j := (act j tb,
    ⟨(r (act j tb))⁻¹ * j, mem_stabiliser_orbit A ι act hact b r hr tb htb j⟩)
  invFun p := r p.1 * p.2
  left_inv j := by
    change r (act j tb) * ((r (act j tb))⁻¹ * j) = j
    group
  right_inv p := by
    have h1 : act (r p.1 * p.2) tb = p.1 := by
      apply hι
      rw [hact, htb, A.perm_mul, show A.perm (p.2 : G) b = b from p.2.2, hr]
    refine Prod.ext h1 (Subtype.ext ?_)
    change (r (act (r p.1 * p.2) tb))⁻¹ * (r p.1 * p.2) = p.2
    rw [h1]
    group

include hact hι hr htb in
omit [DecidableEq F] in
theorem sum_orbit [Fintype (A.stabiliser b)] (f : Fin k → ℝ) :
    ∑ j : G, f (A.perm j b) = Fintype.card (A.stabiliser b) * ∑ t : F, f (ι t) := by
  rw [← Fintype.sum_equiv (orbitEquiv A ι act hact hι b r hr tb htb).symm
    (fun p => f (ι p.1)) _ (fun p => ?_), Fintype.sum_prod_type]
  · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [Finset.mul_sum]
  · change f (ι p.1) = f (A.perm (r p.1 * p.2) b)
    rw [A.perm_mul, show A.perm (p.2 : G) b = b from p.2.2, hr]

open Classical in
include hact hι hr tb in
omit [DecidableEq F] in
theorem card_stabiliser_perm (j : G) :
    Fintype.card (A.stabiliser (A.perm j b)) = Fintype.card (A.stabiliser b) := by
  have hs1 : ∀ t, A.perm (j * (r t)⁻¹) (ι t) = A.perm j b := fun t => by
    rw [← hr t, ← A.perm_mul, mul_assoc, inv_mul_cancel, mul_one]
  have hs2 : ∀ t, A.perm ((r t)⁻¹) (ι t) = b := fun t => by
    rw [← hr t, ← A.perm_mul, inv_mul_cancel, A.perm_one]
  have h1 := card_eq_card_mul_card A ι act (fun t => j * (r t)⁻¹) hact hι hs1 tb
  have h2 := card_eq_card_mul_card A ι act (fun t => (r t)⁻¹) hact hι hs2 tb
  have hF : 0 < Fintype.card F := Fintype.card_pos_iff.2 ⟨tb⟩
  exact Nat.eq_of_mul_eq_mul_left hF (h1.symm.trans h2)

open Classical in
include hact hι hr tb in
omit [DecidableEq F] in
theorem card_eq_card_mul_card_stabiliser :
    Fintype.card G = Fintype.card F * Fintype.card (A.stabiliser b) := by
  have hs2 : ∀ t, A.perm ((r t)⁻¹) (ι t) = b := fun t => by
    rw [← hr t, ← A.perm_mul, inv_mul_cancel, A.perm_one]
  exact card_eq_card_mul_card A ι act (fun t => (r t)⁻¹) hact hι hs2 tb

omit [Fintype G] in
theorem sum_stabiliser_const {S : Subgroup G} [Fintype S] (c : ℝ) :
    ∑ _x : S, c = Fintype.card S * c := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

open Classical in
include hact hι hr htb in
omit [DecidableEq F] in
theorem sum_orbit_stabiliser (φ : G → Fin k → ℝ) (ψ : G → G → G → ℝ)
    (hψ : ∀ j p, ∑ q : G, ψ j p q = φ p (A.perm p⁻¹ (A.perm j b))) :
    ∑ j : G, ∑ p : G, ∑ q : G, ψ j p q =
      Fintype.card (A.stabiliser b) * ∑ t : F, ∑ p : G, φ p (ι t) := by
  simp only [hψ]
  rw [Finset.sum_comm]
  have : ∀ p : G, ∑ j : G, φ p (A.perm p⁻¹ (A.perm j b)) =
      Fintype.card (A.stabiliser b) * ∑ t : F, φ p (ι t) := fun p => by
    rw [← sum_orbit A ι act hact hι b r hr tb htb (φ p)]
    simp only [← A.perm_mul]
    have h := sum_mul_mul (fun y => φ p (A.perm y b)) p⁻¹ 1
    simp only [mul_one] at h
    exact h
  rw [Finset.sum_congr rfl fun p _ => this p, ← Finset.mul_sum, Finset.sum_comm]

section Sums

variable {m : Fin k → ℕ} (u : G → Matrix (BlockIndex d m) (BlockIndex d m) ℂ)

open Classical in
include hact hι hr htb in
omit [DecidableEq F] in
theorem sum_defect_one :
    ∑ j : G, ∑ p : G, ∑ q : G, ∑ x : A.stabiliser (A.perm j b), ∑ _x' : A.stabiliser (A.perm j b),
      (blockDefect (α := α) u ((p * q)⁻¹ * x) p (A.perm p⁻¹ (A.perm j b)) : ℝ) =
    (Fintype.card (A.stabiliser b) : ℝ) ^ 3 *
      ∑ t : F, ∑ g : G, ∑ l : G, (blockDefect (α := α) u g l (ι t) : ℝ) := by
  have hq : ∀ j p, ∑ q : G, ∑ x : A.stabiliser (A.perm j b), ∑ x' : A.stabiliser (A.perm j b),
      (blockDefect (α := α) u ((p * q)⁻¹ * x) p (A.perm p⁻¹ (A.perm j b)) : ℝ) =
      (Fintype.card (A.stabiliser b) : ℝ) ^ 2 * ∑ g : G,
        (blockDefect (α := α) u g p (A.perm p⁻¹ (A.perm j b)) : ℝ) := by
    intro j p
    have hinner : ∀ x : A.stabiliser (A.perm j b), ∑ q : G,
        (blockDefect (α := α) u ((p * q)⁻¹ * x) p (A.perm p⁻¹ (A.perm j b)) : ℝ) =
        ∑ g : G, (blockDefect (α := α) u g p (A.perm p⁻¹ (A.perm j b)) : ℝ) := fun x =>
      sum_mul_inv_mul (fun y => (blockDefect (α := α) u y p (A.perm p⁻¹ (A.perm j b)) : ℝ)) p x
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      card_stabiliser_perm A ι act hact hι b r hr tb j]
    ring
  rw [sum_orbit_stabiliser A ι act hact hι b r hr tb htb
    (fun p T => (Fintype.card (A.stabiliser b) : ℝ) ^ 2 * ∑ g : G,
      (blockDefect (α := α) u g p T : ℝ)) _ hq]
  simp only [← Finset.mul_sum]
  rw [show (∑ t : F, ∑ p : G, ∑ g : G, (blockDefect (α := α) u g p (ι t) : ℝ)) =
    ∑ t : F, ∑ g : G, ∑ l : G, (blockDefect (α := α) u g l (ι t) : ℝ) from
      Finset.sum_congr rfl fun t _ => Finset.sum_comm]
  ring

open Classical in
include hact hι hr htb in
omit [DecidableEq F] in
theorem sum_defect_two :
    ∑ j : G, ∑ p : G, ∑ q : G, ∑ _x : A.stabiliser (A.perm j b), ∑ x' : A.stabiliser (A.perm j b),
      (blockDefect (α := α) u q ((p * q)⁻¹ * x') (A.perm j b) : ℝ) =
    (Fintype.card (A.stabiliser b) : ℝ) ^ 3 *
      ∑ t : F, ∑ g : G, ∑ l : G, (blockDefect (α := α) u g l (ι t) : ℝ) := by
  have hj : ∀ j, ∑ p : G, ∑ q : G, ∑ x : A.stabiliser (A.perm j b),
      ∑ x' : A.stabiliser (A.perm j b),
        (blockDefect (α := α) u q ((p * q)⁻¹ * x') (A.perm j b) : ℝ) =
      ∑ q : G, (Fintype.card (A.stabiliser b) : ℝ) ^ 2 *
        ∑ l : G, (blockDefect (α := α) u q l (A.perm j b) : ℝ) := by
    intro j
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hinner : ∀ x' : A.stabiliser (A.perm j b), ∑ p : G,
        (blockDefect (α := α) u q ((p * q)⁻¹ * x') (A.perm j b) : ℝ) =
        ∑ l : G, (blockDefect (α := α) u q l (A.perm j b) : ℝ) := fun x' =>
      sum_mul_left_inv_mul (fun y => (blockDefect (α := α) u q y (A.perm j b) : ℝ)) q x'
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      card_stabiliser_perm A ι act hact hι b r hr tb j]
    ring
  simp only [hj, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have ho : ∀ q : G, ∑ j : G, ∑ l : G, (blockDefect (α := α) u q l (A.perm j b) : ℝ) =
      (Fintype.card (A.stabiliser b) : ℝ) *
        ∑ t : F, ∑ l : G, (blockDefect (α := α) u q l (ι t) : ℝ) :=
    fun q => sum_orbit A ι act hact hι b r hr tb htb
      (fun T => ∑ l : G, (blockDefect (α := α) u q l T : ℝ))
  simp only [ho, ← Finset.mul_sum]
  rw [show (∑ q : G, ∑ t : F, ∑ l : G, (blockDefect (α := α) u q l (ι t) : ℝ)) =
    ∑ t : F, ∑ g : G, ∑ l : G, (blockDefect (α := α) u g l (ι t) : ℝ) from Finset.sum_comm]
  ring

open Classical in
include hact hι hr htb in
omit [DecidableEq F] in
theorem sum_defect_three :
    ∑ j : G, ∑ p : G, ∑ q : G, ∑ x : A.stabiliser (A.perm j b), ∑ x' : A.stabiliser (A.perm j b),
      (blockDefect (α := α) u ((p * q)⁻¹ * x * p) (p⁻¹ * x') (A.perm j b) : ℝ) =
    (Fintype.card (A.stabiliser b) : ℝ) ^ 3 *
      ∑ t : F, ∑ g : G, ∑ l : G, (blockDefect (α := α) u g l (ι t) : ℝ) := by
  have hj : ∀ j, ∑ p : G, ∑ q : G, ∑ x : A.stabiliser (A.perm j b),
      ∑ x' : A.stabiliser (A.perm j b),
        (blockDefect (α := α) u ((p * q)⁻¹ * x * p) (p⁻¹ * x') (A.perm j b) : ℝ) =
      (Fintype.card (A.stabiliser b) : ℝ) ^ 2 *
        ∑ g : G, ∑ l : G, (blockDefect (α := α) u g l (A.perm j b) : ℝ) := by
    intro j
    have hq : ∀ (p : G) (x x' : A.stabiliser (A.perm j b)), ∑ q : G,
        (blockDefect (α := α) u ((p * q)⁻¹ * x * p) (p⁻¹ * x') (A.perm j b) : ℝ) =
        ∑ g : G, (blockDefect (α := α) u g (p⁻¹ * x') (A.perm j b) : ℝ) := fun p x x' => by
      rw [← sum_mul_inv_mul (fun y => (blockDefect (α := α) u y (p⁻¹ * x') (A.perm j b) : ℝ))
        p (x * p)]
      exact Finset.sum_congr rfl fun q _ => by rw [mul_assoc]
    have hp : ∀ (x' : A.stabiliser (A.perm j b)) (g : G), ∑ p : G,
        (blockDefect (α := α) u g (p⁻¹ * x') (A.perm j b) : ℝ) =
        ∑ l : G, (blockDefect (α := α) u g l (A.perm j b) : ℝ) := fun x' g =>
      sum_inv_mul (fun y => (blockDefect (α := α) u g y (A.perm j b) : ℝ)) x'
    calc _ = ∑ p : G, ∑ x : A.stabiliser (A.perm j b), ∑ x' : A.stabiliser (A.perm j b),
          ∑ q : G, (blockDefect (α := α) u ((p * q)⁻¹ * x * p) (p⁻¹ * x') (A.perm j b) : ℝ) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ p : G, ∑ x : A.stabiliser (A.perm j b), ∑ x' : A.stabiliser (A.perm j b),
          ∑ g : G, (blockDefect (α := α) u g (p⁻¹ * x') (A.perm j b) : ℝ) := by
          simp only [hq]
      _ = (Fintype.card (A.stabiliser b) : ℝ) * ∑ x' : A.stabiliser (A.perm j b), ∑ g : G,
          ∑ p : G, (blockDefect (α := α) u g (p⁻¹ * x') (A.perm j b) : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            card_stabiliser_perm A ι act hact hι b r hr tb j]
          rw [← Finset.mul_sum, Finset.sum_comm]
          refine congrArg _ (Finset.sum_congr rfl fun x' _ => Finset.sum_comm)
      _ = _ := by
          simp only [hp, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            card_stabiliser_perm A ι act hact hι b r hr tb j]
          ring
  simp only [hj, ← Finset.mul_sum]
  rw [sum_orbit A ι act hact hι b r hr tb htb
    (fun T => ∑ g : G, ∑ l : G, (blockDefect (α := α) u g l T : ℝ))]
  ring

open Classical in
include hact hι hr htb in
omit [DecidableEq F] in
theorem sum_nullity_one :
    ∑ j : G, ∑ p : G, ∑ _q : G, ∑ _x : A.stabiliser (A.perm j b),
      (blockNullity A u p (A.perm p⁻¹ (A.perm j b)) : ℝ) =
    Fintype.card G * (Fintype.card (A.stabiliser b) : ℝ) ^ 2 *
      ∑ t : F, ∑ g : G, (blockNullity A u g (ι t) : ℝ) := by
  rw [sum_orbit_stabiliser A ι act hact hι b r hr tb htb
    (fun p T => Fintype.card G * (Fintype.card (A.stabiliser b) : ℝ) * blockNullity A u p T) _
    (fun j p => by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        card_stabiliser_perm A ι act hact hι b r hr tb j]
      ring)]
  simp only [← Finset.mul_sum]
  ring

open Classical in
include hact hι hr htb in
omit [DecidableEq F] in
theorem sum_nullity_two :
    ∑ j : G, ∑ p : G, ∑ q : G, ∑ _x : A.stabiliser (A.perm j b),
      (blockNullity A u q (A.perm (p * q)⁻¹ (A.perm j b)) : ℝ) =
    Fintype.card G * (Fintype.card (A.stabiliser b) : ℝ) ^ 2 *
      ∑ t : F, ∑ g : G, (blockNullity A u g (ι t) : ℝ) := by
  have hp : ∀ p q : G, ∑ j : G, ∑ _x : A.stabiliser (A.perm j b),
      (blockNullity A u q (A.perm (p * q)⁻¹ (A.perm j b)) : ℝ) =
      (Fintype.card (A.stabiliser b) : ℝ) ^ 2 * ∑ t : F, (blockNullity A u q (ι t) : ℝ) := by
    intro p q
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      card_stabiliser_perm A ι act hact hι b r hr tb]
    rw [← Finset.mul_sum]
    have h1 := sum_mul_mul (fun y => (blockNullity A u q (A.perm y b) : ℝ)) (p * q)⁻¹ 1
    simp only [mul_one] at h1
    simp only [← A.perm_mul]
    rw [h1, sum_orbit A ι act hact hι b r hr tb htb (fun T => (blockNullity A u q T : ℝ))]
    ring
  calc _ = ∑ p : G, ∑ q : G, ∑ j : G, ∑ _x : A.stabiliser (A.perm j b),
        (blockNullity A u q (A.perm (p * q)⁻¹ (A.perm j b)) : ℝ) :=
        Finset.sum_comm.trans (Finset.sum_congr rfl fun p _ => Finset.sum_comm)
    _ = ∑ p : G, ∑ q : G, (Fintype.card (A.stabiliser b) : ℝ) ^ 2 *
        ∑ t : F, (blockNullity A u q (ι t) : ℝ) := by simp only [hp]
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
        rw [show (∑ q : G, ∑ t : F, (blockNullity A u q (ι t) : ℝ)) =
          ∑ t : F, ∑ g : G, (blockNullity A u g (ι t) : ℝ) from Finset.sum_comm]
        ring

open Classical in
include hact hι hr htb in
omit [DecidableEq F] in
theorem sum_nullity_three :
    ∑ j : G, ∑ p : G, ∑ q : G, ∑ x : A.stabiliser (A.perm j b),
      (blockNullity A u ((p * q)⁻¹ * x) (A.perm j b) : ℝ) =
    Fintype.card G * (Fintype.card (A.stabiliser b) : ℝ) ^ 2 *
      ∑ t : F, ∑ g : G, (blockNullity A u g (ι t) : ℝ) := by
  have hjp : ∀ j p : G, ∑ q : G, ∑ x : A.stabiliser (A.perm j b),
      (blockNullity A u ((p * q)⁻¹ * x) (A.perm j b) : ℝ) =
      (Fintype.card (A.stabiliser b) : ℝ) * ∑ g : G, (blockNullity A u g (A.perm j b) : ℝ) := by
    intro j p
    rw [Finset.sum_comm]
    have hq : ∀ x : A.stabiliser (A.perm j b), ∑ q : G,
        (blockNullity A u ((p * q)⁻¹ * x) (A.perm j b) : ℝ) =
        ∑ g : G, (blockNullity A u g (A.perm j b) : ℝ) := fun x =>
      sum_mul_inv_mul (fun y => (blockNullity A u y (A.perm j b) : ℝ)) p x
    simp only [hq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      card_stabiliser_perm A ι act hact hι b r hr tb j]
  simp only [hjp, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  have ho := sum_orbit A ι act hact hι b r hr tb htb
  rw [Finset.sum_comm, show (∑ g : G, ∑ j : G, (blockNullity A u g (A.perm j b) : ℝ)) =
    ∑ g : G, (Fintype.card (A.stabiliser b) : ℝ) * ∑ t : F, (blockNullity A u g (ι t) : ℝ) from
      Finset.sum_congr rfl fun g _ => ho (fun T => (blockNullity A u g T : ℝ))]
  rw [← Finset.mul_sum, Finset.sum_comm]
  ring

open Classical in
omit [DecidableEq F] in
theorem sum_nullity_four :
    ∑ j : G, ∑ _p : G, ∑ _q : G, ∑ t : F, (blockNullity A u (j * (r t)⁻¹) (ι t) : ℝ) =
    (Fintype.card G : ℝ) ^ 2 * ∑ t : F, ∑ g : G, (blockNullity A u g (ι t) : ℝ) := by
  have : ∀ t : F, ∑ j : G, (blockNullity A u (j * (r t)⁻¹) (ι t) : ℝ) =
      ∑ g : G, (blockNullity A u g (ι t) : ℝ) := fun t => by
    have h := sum_mul_mul (fun y => (blockNullity A u y (ι t) : ℝ)) 1 (r t)⁻¹
    simp only [one_mul] at h
    exact h
  have h1 : ∀ j : G, ∑ _p : G, ∑ _q : G, ∑ t : F, (blockNullity A u (j * (r t)⁻¹) (ι t) : ℝ) =
      (Fintype.card G : ℝ) ^ 2 * ∑ t : F, (blockNullity A u (j * (r t)⁻¹) (ι t) : ℝ) := fun j => by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  rw [Finset.sum_congr rfl fun j _ => h1 j, ← Finset.mul_sum, Finset.sum_comm]
  simp only [this]

omit [Fintype F] in
omit [Group G] [DecidableEq F] in
theorem sum_comm_five [Fintype F] (f : G → G → G → F → G → ℝ) :
    ∑ j : G, ∑ p : G, ∑ q : G, ∑ t : F, ∑ g : G, f j p q t g =
      ∑ p : G, ∑ q : G, ∑ t : F, ∑ g : G, ∑ j : G, f j p q t g :=
  Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans
    (Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans
      (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)))

omit [Fintype F] in
omit [Group G] [DecidableEq F] in
theorem sum_comm_three_inner [Fintype F] (f : G → F → G → ℝ) :
    ∑ q : G, ∑ t : F, ∑ g : G, f q t g = ∑ t : F, ∑ g : G, ∑ q : G, f q t g :=
  Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)

omit [DecidableEq F] in
theorem sum_product_one :
    ∑ j : G, ∑ p : G, ∑ q : G, ∑ t : F, ∑ g : G,
      (blockDefect (α := α) u ((p * q)⁻¹ * (j * (r (act g t))⁻¹ * g * (j * (r t)⁻¹)⁻¹))
        (j * (r t)⁻¹) (ι t) : ℝ) =
    (Fintype.card G : ℝ) ^ 2 *
      ∑ t : F, ∑ g : G, ∑ l : G, (blockDefect (α := α) u g l (ι t) : ℝ) := by
  have hjp : ∀ j p : G, ∑ q : G, ∑ t : F, ∑ g : G,
      (blockDefect (α := α) u ((p * q)⁻¹ * (j * (r (act g t))⁻¹ * g * (j * (r t)⁻¹)⁻¹))
        (j * (r t)⁻¹) (ι t) : ℝ) =
      Fintype.card G * ∑ t : F, ∑ y : G, (blockDefect (α := α) u y (j * (r t)⁻¹) (ι t) : ℝ) := by
    intro j p
    rw [sum_comm_three_inner]
    simp only [fun t g => sum_mul_inv_mul (fun y => (blockDefect (α := α) u y (j * (r t)⁻¹)
      (ι t) : ℝ)) p (j * (r (act g t))⁻¹ * g * (j * (r t)⁻¹)⁻¹), Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  simp only [hjp, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  have hj : ∀ t : F, ∀ y : G, ∑ j : G, (blockDefect (α := α) u y (j * (r t)⁻¹) (ι t) : ℝ) =
      ∑ l : G, (blockDefect (α := α) u y l (ι t) : ℝ) := fun t y => by
    have h := sum_mul_mul (fun l => (blockDefect (α := α) u y l (ι t) : ℝ)) 1 (r t)⁻¹
    simp only [one_mul] at h
    exact h
  rw [Finset.sum_comm, show (∑ t : F, ∑ j : G, ∑ y : G,
      (blockDefect (α := α) u y (j * (r t)⁻¹) (ι t) : ℝ)) =
      ∑ t : F, ∑ g : G, ∑ l : G, (blockDefect (α := α) u g l (ι t) : ℝ) from
    Finset.sum_congr rfl fun t _ => Finset.sum_comm.trans (Finset.sum_congr rfl fun y _ => hj t y)]
  ring

omit [DecidableEq F] in
theorem sum_product_two :
    ∑ j : G, ∑ p : G, ∑ q : G, ∑ t : F, ∑ g : G,
      (blockDefect (α := α) u q ((p * q)⁻¹ * (j * (r (act g t))⁻¹ * g * (j * (r t)⁻¹)⁻¹) *
        (j * (r t)⁻¹)) (ι t) : ℝ) =
    (Fintype.card G : ℝ) ^ 2 *
      ∑ t : F, ∑ g : G, ∑ l : G, (blockDefect (α := α) u g l (ι t) : ℝ) := by
  have hjq : ∀ j q : G, ∑ p : G, ∑ t : F, ∑ g : G,
      (blockDefect (α := α) u q ((p * q)⁻¹ * (j * (r (act g t))⁻¹ * g * (j * (r t)⁻¹)⁻¹) *
        (j * (r t)⁻¹)) (ι t) : ℝ) =
      Fintype.card G * ∑ t : F, ∑ l : G, (blockDefect (α := α) u q l (ι t) : ℝ) := by
    intro j q
    rw [sum_comm_three_inner]
    have hp : ∀ t g, ∑ p : G, (blockDefect (α := α) u q ((p * q)⁻¹ *
        (j * (r (act g t))⁻¹ * g * (j * (r t)⁻¹)⁻¹) * (j * (r t)⁻¹)) (ι t) : ℝ) =
        ∑ l : G, (blockDefect (α := α) u q l (ι t) : ℝ) := fun t g => by
      rw [← sum_mul_left_inv_mul (fun l => (blockDefect (α := α) u q l (ι t) : ℝ)) q
        ((j * (r (act g t))⁻¹ * g * (j * (r t)⁻¹)⁻¹) * (j * (r t)⁻¹))]
      exact Finset.sum_congr rfl fun p _ => by rw [mul_assoc]
    simp only [hp, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  rw [Finset.sum_congr rfl fun j _ => (Finset.sum_comm).trans
    (Finset.sum_congr rfl fun q _ => hjq j q)]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  rw [show (∑ q : G, ∑ t : F, ∑ l : G, (blockDefect (α := α) u q l (ι t) : ℝ)) =
    ∑ t : F, ∑ g : G, ∑ l : G, (blockDefect (α := α) u g l (ι t) : ℝ) from Finset.sum_comm]
  ring

omit [DecidableEq F] in
theorem sum_product_three :
    ∑ j : G, ∑ p : G, ∑ _q : G, ∑ t : F, ∑ g : G,
      (blockDefect (α := α) u p (p⁻¹ * (j * (r (act g t))⁻¹ * g)) (ι t) : ℝ) =
    (Fintype.card G : ℝ) ^ 2 *
      ∑ t : F, ∑ g : G, ∑ l : G, (blockDefect (α := α) u g l (ι t) : ℝ) := by
  rw [sum_comm_five]
  have hj : ∀ (p : G) (t : F) (g : G), ∑ j : G,
      (blockDefect (α := α) u p (p⁻¹ * (j * (r (act g t))⁻¹ * g)) (ι t) : ℝ) =
      ∑ l : G, (blockDefect (α := α) u p l (ι t) : ℝ) := fun p t g => by
    rw [← sum_mul_mul (fun l => (blockDefect (α := α) u p l (ι t) : ℝ)) p⁻¹
      ((r (act g t))⁻¹ * g)]
    exact Finset.sum_congr rfl fun j _ => by rw [mul_assoc j, mul_assoc]
  simp only [hj, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  rw [show (∑ p : G, ∑ t : F, ∑ l : G, (blockDefect (α := α) u p l (ι t) : ℝ)) =
    ∑ t : F, ∑ g : G, ∑ l : G, (blockDefect (α := α) u g l (ι t) : ℝ) from Finset.sum_comm]
  ring

omit [DecidableEq F] in
theorem sum_product_four :
    ∑ j : G, ∑ _p : G, ∑ _q : G, ∑ t : F, ∑ g : G,
      (blockDefect (α := α) u (j * (r (act g t))⁻¹) g (ι t) : ℝ) =
    (Fintype.card G : ℝ) ^ 2 *
      ∑ t : F, ∑ g : G, ∑ l : G, (blockDefect (α := α) u g l (ι t) : ℝ) := by
  rw [sum_comm_five]
  have hj : ∀ (t : F) (g : G), ∑ j : G, (blockDefect (α := α) u (j * (r (act g t))⁻¹) g (ι t) : ℝ) =
      ∑ l : G, (blockDefect (α := α) u l g (ι t) : ℝ) := fun t g => by
    have h := sum_mul_mul (fun l => (blockDefect (α := α) u l g (ι t) : ℝ)) 1 (r (act g t))⁻¹
    simp only [one_mul] at h
    exact h
  simp only [hj, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [show (∑ t : F, ∑ g : G, ∑ l : G, (blockDefect (α := α) u l g (ι t) : ℝ)) =
    ∑ t : F, ∑ g : G, ∑ l : G, (blockDefect (α := α) u g l (ι t) : ℝ) from
      Finset.sum_congr rfl fun t _ => Finset.sum_comm]
  ring

end Sums

end B0163
