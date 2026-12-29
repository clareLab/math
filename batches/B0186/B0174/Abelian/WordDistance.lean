module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Group.Pi.Lemmas
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.List.OfFn
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace B0174

noncomputable section

structure IsBiInvariantDistance {G : Type*} [Group G] (d : G → G → ℕ) : Prop where
  self : ∀ u, d u u = 0
  symm : ∀ u v, d u v = d v u
  triangle : ∀ u v w, d u w ≤ d u v + d v w
  left : ∀ x u v, d (x * u) (x * v) = d u v
  right : ∀ x u v, d (u * x) (v * x) = d u v

def normalWord {G : Type*} [Group G] {k : ℕ} (a : Fin k → G) (e : Fin k → ℤ) : G :=
  (List.ofFn fun i => a i ^ e i).prod

def l1Norm {k : ℕ} (e : Fin k → ℤ) : ℕ := ∑ i, (e i).natAbs

def letterSum {S : Type*} {k : ℕ} (v : S → Fin k → ℤ) : List (S × Bool) → Fin k → ℤ
  | [] => 0
  | x :: L => (if x.2 then v x.1 else -v x.1) + letterSum v L

def wordConstant {S : Type*} {k : ℕ} (v : S → Fin k → ℤ) : List (S × Bool) → ℕ
  | [] => 0
  | x :: L => wordConstant v L + l1Norm (v x.1) * l1Norm (v x.1) +
      l1Norm (v x.1) * l1Norm (letterSum v L)

variable {G : Type*} [Group G] {d : G → G → ℕ}

namespace IsBiInvariantDistance

variable (hd : IsBiInvariantDistance d)
include hd

theorem comm_mul_le (g₁ g₂ h : G) :
    d (g₁ * g₂ * h) (h * (g₁ * g₂)) ≤ d (g₁ * h) (h * g₁) + d (g₂ * h) (h * g₂) := by
  have e1 : d (g₁ * g₂ * h) (g₁ * h * g₂) = d (g₂ * h) (h * g₂) := by
    rw [mul_assoc g₁ g₂ h, mul_assoc g₁ h g₂, hd.left]
  have e2 : d (g₁ * h * g₂) (h * (g₁ * g₂)) = d (g₁ * h) (h * g₁) := by
    rw [← mul_assoc h g₁ g₂, hd.right]
  have := hd.triangle (g₁ * g₂ * h) (g₁ * h * g₂) (h * (g₁ * g₂))
  omega

theorem comm_inv (g h : G) : d (g⁻¹ * h) (h * g⁻¹) = d (g * h) (h * g) := by
  calc d (g⁻¹ * h) (h * g⁻¹) = d (g * (g⁻¹ * h) * g) (g * (h * g⁻¹) * g) := by
        rw [hd.right, hd.left]
    _ = d (h * g) (g * h) := by congr 1 <;> group
    _ = d (g * h) (h * g) := hd.symm _ _

theorem comm_pow_le (g h : G) (n : ℕ) : d (g ^ n * h) (h * g ^ n) ≤ n * d (g * h) (h * g) := by
  induction n with
  | zero => simp [hd.self]
  | succ n ih =>
    rw [pow_succ]
    have := hd.comm_mul_le (g ^ n) g h
    rw [Nat.succ_mul]
    omega

theorem comm_zpow_le (g h : G) (n : ℤ) :
    d (g ^ n * h) (h * g ^ n) ≤ n.natAbs * d (g * h) (h * g) := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · simpa using hd.comm_pow_le g h m
  · rw [zpow_neg, zpow_natCast, hd.comm_inv]
    simpa using hd.comm_pow_le g h m

theorem comm_zpow_zpow_le (a b : G) (x y : ℤ) :
    d (a ^ x * b ^ y) (b ^ y * a ^ x) ≤ x.natAbs * y.natAbs * d (a * b) (b * a) := by
  have h1 := hd.comm_zpow_le a (b ^ y) x
  have h2 : d (a * b ^ y) (b ^ y * a) ≤ y.natAbs * d (a * b) (b * a) := by
    rw [hd.symm, hd.symm (a * b)]
    exact hd.comm_zpow_le b a y
  calc d (a ^ x * b ^ y) (b ^ y * a ^ x) ≤ x.natAbs * d (a * b ^ y) (b ^ y * a) := h1
    _ ≤ x.natAbs * (y.natAbs * d (a * b) (b * a)) := Nat.mul_le_mul_left _ h2
    _ = x.natAbs * y.natAbs * d (a * b) (b * a) := by ring

theorem comm_prod_le (l : List G) (h : G) :
    d (l.prod * h) (h * l.prod) ≤ (l.map fun x => d (x * h) (h * x)).sum := by
  induction l with
  | nil => simp [hd.self]
  | cons x l ih =>
    rw [List.prod_cons, List.map_cons, List.sum_cons]
    have := hd.comm_mul_le x l.prod h
    omega

omit hd in
theorem normalWord_succ {k : ℕ} (a : Fin (k + 1) → G) (e : Fin (k + 1) → ℤ) :
    normalWord a e = a 0 ^ e 0 * normalWord (fun i => a i.succ) (fun i => e i.succ) := by
  simp [normalWord, List.ofFn_succ]

theorem normalWord_mul_le : ∀ (k : ℕ) (a : Fin k → G) (c : ℕ),
    (∀ i j, d (a i * a j) (a j * a i) ≤ c) → ∀ e f : Fin k → ℤ,
      d (normalWord a e * normalWord a f) (normalWord a (e + f)) ≤ l1Norm e * l1Norm f * c := by
  intro k
  induction k with
  | zero =>
    intro a c _ e f
    simp [normalWord, hd.self]
  | succ k ih =>
    intro a c hc e f
    rw [normalWord_succ, normalWord_succ, normalWord_succ]
    set A := a 0
    set N₁ := normalWord (fun i => a i.succ) (fun i => e i.succ)
    set N₂ := normalWord (fun i => a i.succ) (fun i => f i.succ)
    have hsum : (fun i : Fin k => (e + f) i.succ) = (fun i => e i.succ) + fun i => f i.succ := by
      funext i
      rfl
    have step1 : d (A ^ e 0 * N₁ * (A ^ f 0 * N₂)) (A ^ e 0 * A ^ f 0 * (N₁ * N₂)) =
        d (N₁ * A ^ f 0) (A ^ f 0 * N₁) := by
      rw [show A ^ e 0 * N₁ * (A ^ f 0 * N₂) = A ^ e 0 * (N₁ * A ^ f 0) * N₂ by group,
        show A ^ e 0 * A ^ f 0 * (N₁ * N₂) = A ^ e 0 * (A ^ f 0 * N₁) * N₂ by group,
        hd.right, hd.left]
    have bound1 : d (N₁ * A ^ f 0) (A ^ f 0 * N₁) ≤
        l1Norm (fun i : Fin k => e i.succ) * (f 0).natAbs * c := by
      have hp := hd.comm_prod_le (List.ofFn fun i : Fin k => a i.succ ^ e i.succ) (A ^ f 0)
      rw [List.map_ofFn, List.sum_ofFn] at hp
      refine hp.trans ?_
      rw [l1Norm, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      exact (hd.comm_zpow_zpow_le _ _ _ _).trans (Nat.mul_le_mul_left _ (hc _ _))
    have step2 : d (A ^ e 0 * A ^ f 0 * (N₁ * N₂))
        (A ^ (e + f) 0 * normalWord (fun i => a i.succ) (fun i => (e + f) i.succ)) =
        d (N₁ * N₂) (normalWord (fun i => a i.succ) ((fun i => e i.succ) + fun i => f i.succ)) := by
      rw [← zpow_add, show (e + f) 0 = e 0 + f 0 from rfl, hsum, hd.left]
    have bound2 := ih (fun i => a i.succ) c (fun i j => hc _ _) (fun i => e i.succ)
      (fun i => f i.succ)
    have htri := hd.triangle (A ^ e 0 * N₁ * (A ^ f 0 * N₂)) (A ^ e 0 * A ^ f 0 * (N₁ * N₂))
      (A ^ (e + f) 0 * normalWord (fun i => a i.succ) (fun i => (e + f) i.succ))
    have he : l1Norm e = (e 0).natAbs + l1Norm (fun i : Fin k => e i.succ) := by
      simp [l1Norm, Fin.sum_univ_succ]
    have hf : l1Norm f = (f 0).natAbs + l1Norm (fun i : Fin k => f i.succ) := by
      simp [l1Norm, Fin.sum_univ_succ]
    rw [step1] at htri
    rw [step2] at htri
    change d (N₁ * N₂) _ ≤ _ at bound2
    have key := htri.trans (Nat.add_le_add bound1 bound2)
    rw [he, hf]
    refine key.trans ?_
    rw [show ((e 0).natAbs + l1Norm (fun i : Fin k => e i.succ)) *
        ((f 0).natAbs + l1Norm (fun i : Fin k => f i.succ)) * c =
        (l1Norm (fun i : Fin k => e i.succ) * (f 0).natAbs * c +
          l1Norm (fun i : Fin k => e i.succ) * l1Norm (fun i : Fin k => f i.succ) * c) +
        ((e 0).natAbs * (f 0).natAbs * c +
          (e 0).natAbs * l1Norm (fun i : Fin k => f i.succ) * c) by ring]
    exact Nat.le_add_right _ _

omit hd in
theorem normalWord_zero {k : ℕ} (a : Fin k → G) : normalWord a 0 = 1 := by
  simp [normalWord]

omit hd in
theorem normalWord_single : ∀ {k : ℕ} (a : Fin k → G) (i : Fin k),
    normalWord a (Pi.single i 1) = a i := by
  intro k
  induction k with
  | zero => intro a i; exact i.elim0
  | succ k ih =>
    intro a i
    rw [normalWord_succ]
    cases i using Fin.cases with
    | zero =>
      have h0 : (fun i : Fin k =>
          (Pi.single (0 : Fin (k + 1)) (1 : ℤ) : Fin (k + 1) → ℤ) i.succ) = 0 := by
        funext i
        simp [Fin.succ_ne_zero]
      rw [h0, normalWord_zero]
      simp
    | succ j =>
      have hj : (fun i : Fin k =>
          (Pi.single j.succ (1 : ℤ) : Fin (k + 1) → ℤ) i.succ) = Pi.single j 1 := by
        funext i
        simp [Pi.single_apply, Fin.succ_inj]
      rw [hj, ih]
      simp [(Fin.succ_ne_zero j).symm]

theorem normalWord_inv_le {k : ℕ} (a : Fin k → G) (c : ℕ)
    (hc : ∀ i j, d (a i * a j) (a j * a i) ≤ c) (e : Fin k → ℤ) :
    d (normalWord a e)⁻¹ (normalWord a (-e)) ≤ l1Norm e * l1Norm e * c := by
  have h := hd.normalWord_mul_le k a c hc (-e) e
  rw [neg_add_cancel, normalWord_zero] at h
  have hn : l1Norm (-e) = l1Norm e := by simp [l1Norm]
  rw [hn] at h
  calc d (normalWord a e)⁻¹ (normalWord a (-e))
      = d ((normalWord a e)⁻¹ * normalWord a e) (normalWord a (-e) * normalWord a e) :=
        (hd.right _ _ _).symm
    _ = d 1 (normalWord a (-e) * normalWord a e) := by rw [inv_mul_cancel]
    _ = d (normalWord a (-e) * normalWord a e) 1 := hd.symm _ _
    _ ≤ _ := h

theorem word_le {S : Type*} {k : ℕ} (a : Fin k → G) (c : ℕ)
    (hc : ∀ i j, d (a i * a j) (a j * a i) ≤ c) (v : S → Fin k → ℤ) (L : List (S × Bool)) :
    d (L.map fun x => cond x.2 (normalWord a (v x.1)) (normalWord a (v x.1))⁻¹).prod
      (normalWord a (letterSum v L)) ≤ wordConstant v L * c := by
  induction L with
  | nil => simp [letterSum, wordConstant, normalWord_zero, hd.self]
  | cons x L ih =>
    obtain ⟨s, b⟩ := x
    set P := (L.map fun x => cond x.2 (normalWord a (v x.1)) (normalWord a (v x.1))⁻¹).prod
    set u : Fin k → ℤ := if b then v s else -v s with hu
    have hl : d (cond b (normalWord a (v s)) (normalWord a (v s))⁻¹) (normalWord a u) ≤
        l1Norm (v s) * l1Norm (v s) * c := by
      cases b
      · exact hd.normalWord_inv_le a c hc (v s)
      · simp [hu, hd.self]
    have hnu : l1Norm u = l1Norm (v s) := by
      rw [hu]
      split_ifs
      · rfl
      · simp [l1Norm]
    have h1 : d (cond b (normalWord a (v s)) (normalWord a (v s))⁻¹ * P)
        (cond b (normalWord a (v s)) (normalWord a (v s))⁻¹ * normalWord a (letterSum v L)) =
        d P (normalWord a (letterSum v L)) := hd.left _ _ _
    have h2 : d (cond b (normalWord a (v s)) (normalWord a (v s))⁻¹ *
        normalWord a (letterSum v L)) (normalWord a u * normalWord a (letterSum v L)) =
        d (cond b (normalWord a (v s)) (normalWord a (v s))⁻¹) (normalWord a u) :=
      hd.right _ _ _
    have h3 := hd.normalWord_mul_le k a c hc u (letterSum v L)
    have t1 := hd.triangle (cond b (normalWord a (v s)) (normalWord a (v s))⁻¹ * P)
      (cond b (normalWord a (v s)) (normalWord a (v s))⁻¹ * normalWord a (letterSum v L))
      (normalWord a (u + letterSum v L))
    have t2 := hd.triangle
      (cond b (normalWord a (v s)) (normalWord a (v s))⁻¹ * normalWord a (letterSum v L))
      (normalWord a u * normalWord a (letterSum v L)) (normalWord a (u + letterSum v L))
    simp only [List.map_cons, List.prod_cons, letterSum, wordConstant]
    rw [← hu]
    rw [hnu] at h3
    nlinarith

theorem inv_dist (f g : G) : d f⁻¹ g⁻¹ = d f g := by
  calc d f⁻¹ g⁻¹ = d (f * f⁻¹ * g) (f * g⁻¹ * g) := by
        rw [hd.right, hd.left]
    _ = d g f := by congr 1 <;> group
    _ = d f g := hd.symm _ _

theorem word_dist_le {S : Type*} (f g : S → G) (D : ℕ) (hfg : ∀ s, d (f s) (g s) ≤ D)
    (L : List (S × Bool)) :
    d (L.map fun x => cond x.2 (f x.1) (f x.1)⁻¹).prod
      (L.map fun x => cond x.2 (g x.1) (g x.1)⁻¹).prod ≤ L.length * D := by
  induction L with
  | nil => simp [hd.self]
  | cons x L ih =>
    obtain ⟨s, b⟩ := x
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    have hl : d (cond b (f s) (f s)⁻¹) (cond b (g s) (g s)⁻¹) ≤ D := by
      cases b
      · rw [Bool.cond_false, Bool.cond_false, hd.inv_dist]
        exact hfg s
      · exact hfg s
    have t := hd.triangle (cond b (f s) (f s)⁻¹ * (L.map fun x => cond x.2 (f x.1) (f x.1)⁻¹).prod)
      (cond b (f s) (f s)⁻¹ * (L.map fun x => cond x.2 (g x.1) (g x.1)⁻¹).prod)
      (cond b (g s) (g s)⁻¹ * (L.map fun x => cond x.2 (g x.1) (g x.1)⁻¹).prod)
    rw [hd.left, hd.right] at t
    rw [Nat.succ_mul]
    omega

end IsBiInvariantDistance

end

end B0174
