module

public import B0169.ExplicitProducts
public import B0169.LinearRank

@[expose] public section

namespace B0169

open Finset Function B0055 B0055.Statements B0169.FixedLength

open scoped Classical

def rankExponentBase (D : ℕ) : ℕ := 2 * 2 ^ (2 * 4 ^ D)

def rankExponent : ℕ → ℕ
  | 0 => 0
  | D + 1 => rankExponentBase (D + 1) *
      ((rankExponentBase (D + 1) + (D + 1) + 1) * rankExponent D + (D + 1) + 2) + 2

def productBound (D r : ℕ) : ℕ := 2 * (2 ^ (2 * 4 ^ D) * (1 + r) ^ 2 ^ (2 * 4 ^ D))

theorem symmetrisedProductsBound_explicit (D : ℕ) :
    SymmetrisedProductsBound D (productBound D) := by
  intro p _ V _ _ _ T r hTs hT
  obtain ⟨m, M, ℓ, k, S, c, hm, hM, hS, hcl, heq⟩ :=
    explicitSymmetrisedProducts D (ZMod p) V T r hTs hT
  refine ⟨m, M, ℓ, k, S, c, by unfold productBound; omega, hS, fun h => ?_, heq⟩
  rw [ZMod.ringChar_zmod_n] at hcl
  exact hcl (Nat.Prime.ne_zero Fact.out) h

theorem monotone_productBound (D : ℕ) : Monotone (productBound D) :=
  fun _ _ hab => Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))

theorem productBound_le (D N : ℕ) : productBound D N ≤ (2 + N) ^ rankExponentBase D := by
  unfold rankExponentBase productBound
  set k := 2 ^ (2 * 4 ^ D)
  have hk : 2 * k ≤ 2 ^ k := two_mul_le_two_pow Nat.one_le_two_pow
  calc 2 * (k * (1 + N) ^ k) = (2 * k) * (1 + N) ^ k := by ring
    _ ≤ (2 + N) ^ k * (2 + N) ^ k :=
        Nat.mul_le_mul (hk.trans (Nat.pow_le_pow_left (by omega) _))
          (Nat.pow_le_pow_left (by omega) _)
    _ = (2 + N) ^ (2 * k) := by rw [← pow_add, two_mul]

theorem step_bound (f : ℕ → ℕ) (Γ D β β' N : ℕ) (hfΓ : ∀ N, f N ≤ (2 + N) ^ Γ) (hΓ : 1 ≤ Γ)
    (hD : 1 ≤ D) (hβ : β ≤ β') :
    f N + (2 + 2 ^ D * f N) ^ β + f (N + 2 ^ D * (2 + 2 ^ D * f N) ^ β) ≤
      (2 + N) ^ (Γ * ((Γ + D + 1) * β' + D + 2) + 2) ∧
    (2 + 2 ^ D * f N) ^ β + f (N + 2 ^ D * (2 + 2 ^ D * f N) ^ β) ≤
      (2 + N) ^ (Γ * ((Γ + D + 1) * β' + D + 2) + 2) := by
  set u := 2 + N with hu
  have hu2 : 2 ≤ u := by omega
  have hpow1 : ∀ k, 1 ≤ k → u ≤ u ^ k := fun k hk => by
    calc u = u ^ 1 := (pow_one u).symm
      _ ≤ u ^ k := Nat.pow_le_pow_right (by omega) hk
  have h2D : 2 ^ D ≤ u ^ D := Nat.pow_le_pow_left hu2 D
  have hX : 2 + 2 ^ D * f N ≤ u ^ (Γ + D + 1) := by
    have h1 : 2 ^ D * f N ≤ u ^ (D + Γ) := by
      rw [pow_add]; exact Nat.mul_le_mul h2D (hfΓ N)
    have h2 : u ≤ u ^ (D + Γ) := hpow1 _ (by omega)
    have h3 : u ^ (Γ + D + 1) = u ^ (D + Γ) * u := by rw [← pow_succ]; ring_nf
    rw [h3]
    nlinarith
  set Z := (Γ + D + 1) * β'
  have ha : (2 + 2 ^ D * f N) ^ β ≤ u ^ Z := by
    calc (2 + 2 ^ D * f N) ^ β ≤ (u ^ (Γ + D + 1)) ^ β := Nat.pow_le_pow_left hX _
      _ ≤ (u ^ (Γ + D + 1)) ^ β' := Nat.pow_le_pow_right (by positivity) hβ
      _ = u ^ Z := by rw [← pow_mul]
  have hY : 2 + (N + 2 ^ D * (2 + 2 ^ D * f N) ^ β) ≤ u ^ (Z + D + 2) := by
    have h1 : 2 ^ D * (2 + 2 ^ D * f N) ^ β ≤ u ^ (Z + D) := by
      rw [pow_add, mul_comm (u ^ Z)]; exact Nat.mul_le_mul h2D ha
    have h2 : u ≤ u ^ (Z + D) := hpow1 _ (by omega)
    have h3 : u ^ (Z + D + 2) = u ^ (Z + D) * (u * u) := by rw [pow_add, sq]
    have h4 : u ^ (Z + D) * (2 * 2) ≤ u ^ (Z + D) * (u * u) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul hu2 hu2)
    rw [h3]
    linarith
  have hfY : f (N + 2 ^ D * (2 + 2 ^ D * f N) ^ β) ≤ u ^ (Γ * (Z + D + 2)) := by
    calc f (N + 2 ^ D * (2 + 2 ^ D * f N) ^ β)
        ≤ (2 + (N + 2 ^ D * (2 + 2 ^ D * f N) ^ β)) ^ Γ := hfΓ _
      _ ≤ (u ^ (Z + D + 2)) ^ Γ := Nat.pow_le_pow_left hY _
      _ = u ^ (Γ * (Z + D + 2)) := by rw [← pow_mul, mul_comm]
  have hW : 1 ≤ Z + D + 2 := by omega
  have hb1 : u ^ Γ ≤ u ^ (Γ * (Z + D + 2)) :=
    Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right _ hW)
  have hb2 : u ^ Z ≤ u ^ (Γ * (Z + D + 2)) :=
    Nat.pow_le_pow_right (by omega) (by nlinarith)
  have hfN : f N ≤ u ^ Γ := hfΓ N
  have h4 : u ^ (Γ * (Z + D + 2) + 2) = u ^ (Γ * (Z + D + 2)) * (u * u) := by rw [pow_add, sq]
  have h5 : 4 ≤ u * u := by nlinarith
  constructor
  · rw [h4]
    nlinarith
  · rw [h4]
    nlinarith

theorem one_le_rankExponentBase (D : ℕ) : 1 ≤ rankExponentBase D := by
  unfold rankExponentBase
  have := Nat.one_le_two_pow (n := 2 * 4 ^ D)
  omega

theorem rankExponent_le_succ (D : ℕ) : rankExponent D ≤ rankExponent (D + 1) := by
  show rankExponent D ≤ rankExponentBase (D + 1) *
      ((rankExponentBase (D + 1) + (D + 1) + 1) * rankExponent D + (D + 1) + 2) + 2
  have h := one_le_rankExponentBase (D + 1)
  calc rankExponent D ≤ (rankExponentBase (D + 1) + (D + 1) + 1) * rankExponent D :=
        Nat.le_mul_of_pos_left _ (by omega)
    _ ≤ (rankExponentBase (D + 1) + (D + 1) + 1) * rankExponent D + (D + 1) + 2 := by omega
    _ ≤ rankExponentBase (D + 1) *
        ((rankExponentBase (D + 1) + (D + 1) + 1) * rankExponent D + (D + 1) + 2) :=
        Nat.le_mul_of_pos_left _ h
    _ ≤ _ := Nat.le_add_right _ _

theorem rankExponent_mono : Monotone rankExponent :=
  monotone_nat_of_le_succ rankExponent_le_succ

theorem rankExponentBase_le_rankExponent (D : ℕ) :
    rankExponentBase (D + 1) ≤ rankExponent (D + 1) := by
  show rankExponentBase (D + 1) ≤ rankExponentBase (D + 1) *
      ((rankExponentBase (D + 1) + (D + 1) + 1) * rankExponent D + (D + 1) + 2) + 2
  exact le_trans (Nat.le_mul_of_pos_right _ (by omega)) (Nat.le_add_right _ _)

theorem structureBound_explicit : ∀ D, 1 ≤ D →
    StructureBound D (fun N => (2 + N) ^ rankExponent D) (fun N => (2 + N) ^ rankExponent D) := by
  intro D
  induction D using Nat.strong_induction_on with
  | _ D ih =>
    intro hD1
    rcases Nat.lt_or_ge D 2 with hD | hD
    · obtain rfl : D = 1 := by omega
      exact structureBound_one.mono (fun _ => Nat.zero_le _) fun _ => Nat.zero_le _
    obtain ⟨D', rfl⟩ : ∃ D', D = D' + 1 := ⟨D - 1, by omega⟩
    have hfΓ : ∀ N, productBound (D' + 1) N ≤ (2 + N) ^ rankExponentBase (D' + 1) :=
      productBound_le (D' + 1)
    have hΓ := one_le_rankExponentBase (D' + 1)
    have hA₁ : ∀ N, productBound (D' + 1) N ≤ (2 + N) ^ rankExponent (D' + 1) := fun N =>
      (hfΓ N).trans (Nat.pow_le_pow_right (by omega) (rankExponentBase_le_rankExponent D'))
    exact structureBound_step hD (symmetrisedProductsBound_explicit (D' + 1))
      (monotone_productBound (D' + 1)) (a := fun e N => (2 + N) ^ rankExponent e)
      (b := fun e N => (2 + N) ^ rankExponent e) (fun e he1 he => ih e he he1) _ _ hA₁ hA₁
      (fun N e _ he => (step_bound (productBound (D' + 1)) (rankExponentBase (D' + 1)) (D' + 1)
        (rankExponent e) (rankExponent D') N hfΓ hΓ (by omega)
        (rankExponent_mono (by omega : e ≤ D'))).1)
      (fun N e _ he => (step_bound (productBound (D' + 1)) (rankExponentBase (D' + 1)) (D' + 1)
        (rankExponent e) (rankExponent D') N hfΓ hΓ (by omega)
        (rankExponent_mono (by omega : e ≤ D'))).2)

theorem rankExponent_add_one_le (D : ℕ) (hD : 1 ≤ D) :
    rankExponent D + 1 ≤ 2 ^ (6 * 4 ^ D - 8) := by
  induction D with
  | zero => omega
  | succ D ih =>
    rcases Nat.eq_zero_or_pos D with rfl | hD0
    · norm_num [rankExponent, rankExponentBase]
    have ih' := ih hD0
    set Γ := rankExponentBase (D + 1) with hΓdef
    have hx : 4 ≤ 4 ^ D := by
      calc 4 = 4 ^ 1 := by norm_num
        _ ≤ 4 ^ D := Nat.pow_le_pow_right (by norm_num) hD0
    have hDΓ : D + 3 ≤ Γ := by
      have h1 := self_lt_two_pow (D + 3)
      have h2 : 2 ^ (D + 3) ≤ 2 ^ (2 * 4 ^ (D + 1)) := Nat.pow_le_pow_right (by norm_num) (by
        have := self_lt_two_pow D
        have : 2 ^ D ≤ 4 ^ D := Nat.pow_le_pow_left (by norm_num) D
        rw [pow_succ]
        omega)
      rw [hΓdef]
      unfold rankExponentBase
      omega
    have hrec : rankExponent (D + 1) + 1 ≤ 4 * (Γ * Γ) * (rankExponent D + 1) := by
      show Γ * ((Γ + (D + 1) + 1) * rankExponent D + (D + 1) + 2) + 2 + 1 ≤ _
      have h1 : (Γ + (D + 1) + 1) * rankExponent D + (D + 1) + 2 ≤ 2 * Γ * (rankExponent D + 1) :=
        by nlinarith
      have h2 : Γ * ((Γ + (D + 1) + 1) * rankExponent D + (D + 1) + 2) ≤
          Γ * (2 * Γ * (rankExponent D + 1)) := Nat.mul_le_mul_left _ h1
      have h3 : 3 ≤ 2 * (Γ * Γ) * (rankExponent D + 1) := by nlinarith
      nlinarith
    have hΓsq : 4 * (Γ * Γ) = 2 ^ (4 * 4 ^ (D + 1) + 4) := by
      rw [hΓdef]
      unfold rankExponentBase
      rw [show 4 * 4 ^ (D + 1) + 4 = (2 * 4 ^ (D + 1)) + (2 * 4 ^ (D + 1)) + 2 + 2 by ring,
        pow_add, pow_add, pow_add]
      ring
    calc rankExponent (D + 1) + 1 ≤ 4 * (Γ * Γ) * (rankExponent D + 1) := hrec
      _ ≤ 2 ^ (4 * 4 ^ (D + 1) + 4) * 2 ^ (6 * 4 ^ D - 8) := by
          rw [hΓsq]; exact Nat.mul_le_mul_left _ ih'
      _ = 2 ^ (4 * 4 ^ (D + 1) + 4 + (6 * 4 ^ D - 8)) := by rw [← pow_add]
      _ ≤ 2 ^ (6 * 4 ^ (D + 1) - 8) := Nat.pow_le_pow_right (by norm_num) (by
          rw [pow_succ]
          omega)

theorem explicitNonclassicalPolynomialRank : ExplicitNonclassicalPolynomialRank := by
  intro d p n R P T hp hP hT hTP
  have : Fact p.Prime := ⟨hp⟩
  have hC1 : 1 ≤ 2 ^ (24 * 4 ^ d) := Nat.one_le_two_pow
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · obtain ⟨ι, _, t, -, ht, hTe⟩ :=
      decompOn_of_partitionRankLE hT (Set.univ : Set (Fin n → ZMod p))
    have hι : IsEmpty ι := ⟨fun a => by
      have h1 := (ht a).1.part.card_le
      have h2 := (ht a).2
      rw [card_univ, Fintype.card_fin] at h1
      omega⟩
    have hT0 : ∀ h, T h = 0 := fun h => by
      rw [hTe h fun _ => Set.mem_univ _]
      simp
    refine ⟨0, fun i => i.elim0, fun _ => P 0, Nat.zero_le _, fun i => i.elim0, fun x => ?_⟩
    have h1 : cubeDiff P (Fin.cons x Fin.elim0 : Fin (0 + 1) → Fin n → ZMod p) 0 =
        P (0 + x) - P 0 := by
      rw [cubeDiff_cons, cubeDiff_eq_mixedDiff, univ_eq_empty, mixedDiff_empty]
      rfl
    rw [hTP, hT0, toCircle_zero, zero_add] at h1
    exact sub_eq_zero.1 h1.symm
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · obtain ⟨A, a, b, -, hTe⟩ := hT
    have hT0 : ∀ h, T h = 0 := fun h => by
      rw [hTe h]
      simp
    refine ⟨1, fun _ => P, fun w => w 0, by simpa using hC1, fun _ h x => ?_, fun x => rfl⟩
    rw [hTP, hT0, toCircle_zero]
  have hTd := decompOn_of_partitionRankLE hT (Set.univ : Set (Fin n → ZMod p))
  obtain ⟨L, Φ, Lo, hL, hk, hΦ, hLo, hPx⟩ :=
    structureBound_explicit (d + 1) (by omega) p n P T R hP hTP hTd
  obtain ⟨m, F₀, F, hm, hF₀, hF⟩ :=
    exists_function_of_kernel_decomposition (by omega) P hP L Φ Lo hΦ hLo hPx
  refine ⟨m, F₀, F, ?_, fun i => by simpa using hF₀ i, hF⟩
  set β := rankExponent (d + 1)
  set C := 2 ^ (24 * 4 ^ d) with hC
  have hL' : L.card ≤ (2 + R) ^ β := hL
  have hk' : Φ.k ≤ (2 + R) ^ β := hk
  have hsq : 2 + R ≤ (1 + R) ^ 2 := by nlinarith
  have hY : (2 + R) ^ β ≤ (1 + R) ^ (2 * β) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left hsq _
  have hβ := rankExponent_add_one_le (d + 1) (by omega)
  have hexp : 24 * 4 ^ d = 6 * 4 ^ (d + 1) - 8 + 8 := by
    have : 1 ≤ 4 ^ d := Nat.one_le_pow _ _ (by norm_num)
    rw [pow_succ 4 d]
    omega
  have hsplit : C = 2 ^ (6 * 4 ^ (d + 1) - 8) * 2 ^ 8 := by
    rw [hC, ← pow_add, ← hexp]
  have h2β : 2 * β ≤ C := by rw [hsplit]; omega
  have hdC : d + 4 ≤ C := by
    have h1 := self_lt_two_pow (24 * 4 ^ d)
    have h2 := self_lt_two_pow d
    have h3 : 2 ^ d ≤ 4 ^ d := Nat.pow_le_pow_left (by norm_num) d
    omega
  set Y := (1 + R) ^ (2 * β)
  have hY1 : 1 ≤ Y := Nat.one_le_pow _ _ (by omega)
  have hYC : Y ≤ (1 + R) ^ C := Nat.pow_le_pow_right (by omega) h2β
  have hLY : L.card * (d + 1 + 1) ≤ Y * (d + 1 + 1) := Nat.mul_le_mul_right _ (hL'.trans hY)
  have hfin : (d + 4) * Y ≤ C * (1 + R) ^ C := Nat.mul_le_mul hdC hYC
  have hring : (d + 4) * Y = Y * (d + 1 + 1) + Y + Y := by ring
  show m ≤ C * (1 + R) ^ C
  omega

end B0169
