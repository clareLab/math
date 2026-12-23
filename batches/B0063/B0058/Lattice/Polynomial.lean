module

public import B0058.Lattice.Antidifference
public import Mathlib.RingTheory.Binomial
public import Mathlib.Data.Nat.Choose.Dvd
public import Mathlib.Algebra.BigOperators.NatAntidiagonal

@[expose] public section

namespace B0058

open Finset Function

variable {A : Type*} [AddCommGroup A]

theorem mobius_eq_mobius_univ_faceMap {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Fin 2) → A) (S : Finset ι) :
    mobius f S = mobius (fun w : S → Fin 2 => f (faceMap S 0 w)) univ := by
  unfold mobius
  rw [Finset.powerset_univ]
  symm
  refine Finset.sum_nbij' (fun T' => T'.map (Function.Embedding.subtype _))
    (fun T : Finset ι => T.subtype (fun i => i ∈ S)) ?_ ?_ ?_ ?_ ?_
  · intro T' _
    simp only [mem_powerset]
    intro i hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.1 hi
    exact j.2
  · intro T _
    simp
  · intro T' _
    ext a
    simp [Finset.mem_subtype]
  · intro T hT
    simp only [mem_powerset] at hT
    exact Finset.subtype_map_of_mem fun x hx => hT hx
  · intro T' _
    have hv : faceMap S 0 (indicatorVertex T') =
        indicatorVertex (T'.map (Embedding.subtype _)) := by
      funext i
      by_cases hi : i ∈ S
      · simp [faceMap, indicatorVertex, hi]
      · have : i ∉ T'.map (Embedding.subtype _) := fun h' => by
          obtain ⟨j, _, rfl⟩ := Finset.mem_map.1 h'
          exact hi j.2
        simp [faceMap, indicatorVertex, hi, this]
    simp only [hv, Finset.card_map, Finset.card_univ, Fintype.card_coe]

variable {n : ℕ}

def IsPolynomialLT (r : ℕ) (F : (Fin n → ℤ) → A) : Prop :=
  ∀ (m : ℕ) (x : Fin n → ℤ) (h : Fin m → Fin n → ℤ),
    IsDegreeLT (Fin m) r (fun v => F (parallelepiped x h v))

theorem IsPolynomialLT.iteratedDiff_eq_zero {r : ℕ} {F : (Fin n → ℤ) → A}
    (hF : IsPolynomialLT r F) {r' : ℕ} (hr : r ≤ r') (h : Fin r' → Fin n → ℤ)
    (x : Fin n → ℤ) : iteratedDiff h F x = 0 :=
  mobius_univ_eq_zero (hF r' x h) (by simpa using hr)

theorem iteratedDiff_eq_zero_of_le {r : ℕ} {F : (Fin n → ℤ) → A}
    (hF : ∀ (h : Fin r → Fin n → ℤ) x, iteratedDiff h F x = 0) :
    ∀ r', r ≤ r' → ∀ (h : Fin r' → Fin n → ℤ) x, iteratedDiff h F x = 0 := by
  intro r' hr'
  induction r', hr' using Nat.le_induction with
  | base => exact hF
  | succ r' _ ih =>
    intro h x
    rw [← Fin.snoc_init_self h, iteratedDiff_snoc, ih, ih, sub_zero]

def IsPolynomialLTOn (r : ℕ) (U : Set (Fin n → ℤ)) (F : (Fin n → ℤ) → A) : Prop :=
  ∀ (m : ℕ) (x : Fin n → ℤ) (h : Fin m → Fin n → ℤ), (∀ v, parallelepiped x h v ∈ U) →
    IsDegreeLT (Fin m) r (fun v => F (parallelepiped x h v))

theorem isPolynomialLTOn_univ {r : ℕ} {F : (Fin n → ℤ) → A} :
    IsPolynomialLTOn r Set.univ F ↔ IsPolynomialLT r F :=
  ⟨fun hF m x h => hF m x h fun _ => Set.mem_univ _, fun hF m x h _ => hF m x h⟩

theorem isPolynomialLTOn_iff {r : ℕ} {U : Set (Fin n → ℤ)} {F : (Fin n → ℤ) → A} :
    IsPolynomialLTOn r U F ↔ ∀ r', r ≤ r' → ∀ (h : Fin r' → Fin n → ℤ) x,
      (∀ v, parallelepiped x h v ∈ U) → iteratedDiff h F x = 0 := by
  constructor
  · intro hF r' hr h x hU
    exact mobius_univ_eq_zero (hF r' x h hU) (by simpa using hr)
  · intro hF m x h hU
    rw [isDegreeLT_iff]
    intro S hS
    rw [mobius_eq_mobius_univ_faceMap]
    have hface : (fun w : S → Fin 2 => F (parallelepiped x h (faceMap S 0 w))) =
        fun w => F (parallelepiped x (fun t : S => h t) w) := by
      funext w
      rw [parallelepiped_faceMap]
      simp
    rw [hface]
    set e := (Fintype.equivFin S).symm
    rw [← mobius_univ_comp_equiv e]
    have hmem : ∀ v, parallelepiped x (fun t => h (e t)) v ∈ U := by
      intro v
      have h1 := hU (faceMap S 0 (v ∘ e.symm))
      rw [parallelepiped_faceMap] at h1
      simp only [Pi.zero_apply, Fin.val_zero, Nat.cast_zero, zero_smul, Finset.sum_const_zero,
        add_zero] at h1
      rw [parallelepiped_comp_equiv] at h1
      exact h1
    have := hF (Fintype.card S) (by simpa using hS) (fun t => h (e t)) x hmem
    unfold iteratedDiff at this
    convert this using 2
    funext v
    exact congrArg F (parallelepiped_comp_equiv e x _ v)

theorem isPolynomialLT_iff {r : ℕ} {F : (Fin n → ℤ) → A} :
    IsPolynomialLT r F ↔ ∀ (h : Fin r → Fin n → ℤ) x, iteratedDiff h F x = 0 := by
  rw [← isPolynomialLTOn_univ, isPolynomialLTOn_iff]
  exact ⟨fun hF h x => hF r le_rfl h x fun _ => Set.mem_univ _,
    fun hF r' hr h x _ => iteratedDiff_eq_zero_of_le hF r' hr h x⟩

theorem iteratedDiff_fwdDiff {r : ℕ} (h : Fin r → Fin n → ℤ) (a : Fin n → ℤ)
    (F : (Fin n → ℤ) → A) (x : Fin n → ℤ) :
    iteratedDiff h (fwdDiff a F) x = iteratedDiff (Fin.snoc h a : Fin (r + 1) → Fin n → ℤ) F x := by
  rw [iteratedDiff_snoc]
  unfold iteratedDiff fwdDiff
  have : (fun v : Fin r → Fin 2 => F (parallelepiped x h v + a) - F (parallelepiped x h v)) =
      fun v => F (parallelepiped (x + a) h v) + -F (parallelepiped x h v) := by
    funext v
    rw [sub_eq_add_neg]
    congr 2
    simp only [parallelepiped]
    abel
  rw [this, mobius_add, mobius_neg, sub_eq_add_neg]

theorem isPolynomialLT_succ_iff {r : ℕ} {F : (Fin n → ℤ) → A} :
    IsPolynomialLT (r + 1) F ↔ ∀ a, IsPolynomialLT r (fwdDiff a F) := by
  rw [isPolynomialLT_iff]
  simp_rw [isPolynomialLT_iff, iteratedDiff_fwdDiff]
  constructor
  · intro h a h' x
    exact h _ x
  · intro h h' x
    rw [← Fin.snoc_init_self h']
    exact h _ _ x

namespace IsPolynomialLT

theorem mono {r r' : ℕ} (hr : r ≤ r') {F : (Fin n → ℤ) → A} (hF : IsPolynomialLT r F) :
    IsPolynomialLT r' F :=
  fun m x h => (hF m x h).mono hr

theorem add {r : ℕ} {F G : (Fin n → ℤ) → A} (hF : IsPolynomialLT r F)
    (hG : IsPolynomialLT r G) : IsPolynomialLT r (fun x => F x + G x) :=
  fun m x h => (hF m x h).add (hG m x h)

theorem neg {r : ℕ} {F : (Fin n → ℤ) → A} (hF : IsPolynomialLT r F) :
    IsPolynomialLT r (fun x => -F x) :=
  fun m x h => (hF m x h).neg

theorem sub {r : ℕ} {F G : (Fin n → ℤ) → A} (hF : IsPolynomialLT r F)
    (hG : IsPolynomialLT r G) : IsPolynomialLT r (fun x => F x - G x) :=
  fun m x h => (hF m x h).sub (hG m x h)

theorem zsmul {r : ℕ} {F : (Fin n → ℤ) → A} (hF : IsPolynomialLT r F) (c : ℤ) :
    IsPolynomialLT r (fun x => c • F x) :=
  fun m x h => (hF m x h).zsmul c

theorem sum {α : Type*} (s : Finset α) {r : ℕ} {F : α → (Fin n → ℤ) → A}
    (hF : ∀ a ∈ s, IsPolynomialLT r (F a)) : IsPolynomialLT r (fun x => ∑ a ∈ s, F a x) :=
  fun m x h => IsDegreeLT.sum s fun a ha => hF a ha m x h

theorem const (c : A) : IsPolynomialLT (n := n) 1 (fun _ => c) :=
  fun _ _ _ => IsDegreeLT.const c

theorem zero (r : ℕ) : IsPolynomialLT (n := n) r (fun _ => (0 : A)) :=
  fun _ _ _ => IsDegreeLT.zero r

theorem smul {r r' : ℕ} {f : (Fin n → ℤ) → ℤ} {G : (Fin n → ℤ) → A}
    (hf : IsPolynomialLT r f) (hG : IsPolynomialLT r' G) :
    IsPolynomialLT (r + r' - 1) (fun x => f x • G x) := by
  classical
  exact fun m x h => (hf m x h).smul (hG m x h)

theorem coord (i : Fin n) : IsPolynomialLT 2 (fun x : Fin n → ℤ => x i) :=
  fun _ x h => isDegreeLT_two_parallelepiped_apply x h i

theorem comp_affine {n' : ℕ} {r : ℕ} {F : (Fin n → ℤ) → A} (hF : IsPolynomialLT r F)
    (L : (Fin n' → ℤ) →+ (Fin n → ℤ)) (c : Fin n → ℤ) :
    IsPolynomialLT r (fun y => F (L y + c)) := by
  intro m x h
  have := hF m (L x + c) (fun i => L (h i))
  convert this using 1
  funext v
  show F (L (parallelepiped x h v) + c) = F (parallelepiped (L x + c) (fun i => L (h i)) v)
  rw [parallelepiped_map]
  congr 1
  simp only [parallelepiped]
  abel

theorem fwdDiff {r : ℕ} {F : (Fin n → ℤ) → A} (hF : IsPolynomialLT (r + 1) F) (a : Fin n → ℤ) :
    IsPolynomialLT r (_root_.fwdDiff a F) :=
  isPolynomialLT_succ_iff.1 hF a

end IsPolynomialLT

theorem isPolynomialLT_choose (i : Fin n) :
    ∀ j : ℕ, IsPolynomialLT (j + 1) (fun x : Fin n → ℤ => Ring.choose (x i) j) := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih => ?_
  rcases j with _ | j
  · simpa using IsPolynomialLT.const (n := n) (1 : ℤ)
  · rw [isPolynomialLT_succ_iff]
    intro a
    have hfun : _root_.fwdDiff a (fun x : Fin n → ℤ => Ring.choose (x i) (j + 1)) =
        fun x => ∑ q ∈ Finset.antidiagonal j,
          Ring.choose (a i) (q.1 + 1) • Ring.choose (x i) q.2 := by
      funext x
      simp only [_root_.fwdDiff, Pi.add_apply]
      rw [add_comm (x i) (a i), Ring.add_choose_eq _ (Commute.all _ _),
        Finset.Nat.sum_antidiagonal_succ]
      simp
    rw [hfun]
    refine IsPolynomialLT.sum _ fun q hq => ?_
    have hq2 : q.2 ≤ j := by
      have := Finset.mem_antidiagonal.1 hq
      omega
    have h1 := (IsPolynomialLT.const (n := n) (Ring.choose (a i) (q.1 + 1))).smul
      (ih q.2 (by omega))
    simpa using h1.mono (by omega)

theorem choose_add_prime_smul {p : ℕ} (hp : p.Prime) {z : A} (hz : (p : ℤ) • z = 0) (t : ℤ)
    {j : ℕ} (hj : j < p) : Ring.choose (t + p) j • z = Ring.choose t j • z := by
  rw [Ring.add_choose_eq _ (Commute.all _ _), Finset.sum_smul]
  rw [Finset.sum_eq_single (j, 0)]
  · simp
  · intro q hq hne
    have hq' := Finset.mem_antidiagonal.1 hq
    have h2 : q.2 ≠ 0 := by
      intro h0
      apply hne
      ext
      · simp only
        omega
      · exact h0
    rw [Ring.choose_natCast]
    obtain ⟨c, hc⟩ := hp.dvd_choose_self h2 (by omega)
    rw [hc, Nat.cast_mul, mul_comm (p : ℤ), ← mul_assoc, mul_smul, hz, smul_zero]
  · intro h
    exact absurd (Finset.mem_antidiagonal.2 (by simp)) h

end B0058
