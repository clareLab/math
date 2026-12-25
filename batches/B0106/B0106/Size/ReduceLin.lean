module

public import B0106.Size.Lift
public import B0106.Size.Binary

@[expose] public section

namespace B0106

open B0040 B0064 Statements

theorem primeSystem_two (P : FinPres) (w : Word P.n) : primeSystem 2 P w = binarySystem P w :=
  rfl

theorem primeSystem_of_ne_two {q : ℕ} (hq : q ≠ 2) (P : FinPres) (w : Word P.n) :
    primeSystem q P w = reduce q P w := by
  unfold primeSystem
  split <;> simp_all

theorem reduce_row_length {q : ℕ} (h3 : 3 ≤ q) {P : FinPres} {w : Word P.n} (ρ : GRow q P w) :
    ((reduce q P w).row ρ).length ≤ 2 ^ q * 2 ^ q + 1 := by
  show (normRow ρ.row).length ≤ _
  exact (length_normRow_le _).trans (reduceRow_length h3 ρ)

theorem primeSystem_size {q : ℕ} (hq : 2 ≤ q) (P : FinPres) (w : Word P.n) :
    Fintype.card (primeSystem q P w).V ≤ 2 ^ (4 * q + 6) * presentationSize P w ^ 2 ∧
      Fintype.card (primeSystem q P w).R ≤ 2 ^ (4 * q + 6) * presentationSize P w ^ 2 ∧
      ∀ ρ, ((primeSystem q P w).row ρ).length ≤ 2 ^ q * 2 ^ q + 1 := by
  rcases Nat.eq_or_lt_of_le hq with rfl | h3
  · rw [primeSystem_two]
    have e : 2 ^ 10 * presentationSize P w ^ 2 ≤ 2 ^ (4 * 2 + 6) * presentationSize P w ^ 2 :=
      Nat.mul_le_mul_right _ (by norm_num)
    exact ⟨(card_binaryVar_le (P := P) (w := w)).trans e,
      (card_binaryRow_le (P := P) (w := w)).trans e,
      fun ρ => (binarySystem_row_length ρ).trans (by norm_num)⟩
  · have h3' : 3 ≤ q := h3
    rw [primeSystem_of_ne_two (by omega)]
    exact ⟨reduce_card_V h3' P w, reduce_card_R h3' P w, fun ρ => reduce_row_length h3' ρ⟩

theorem linOf_size_le {q : ℕ} (S : LinSys q) (hq : 0 < q) (m k T : ℕ)
    (hk : ∀ ρ, (S.row ρ).length ≤ k) (hV : Fintype.card S.V ≤ T) (hR : Fintype.card S.R ≤ T) :
    Fintype.card (linOf m S).V ≤ T * (k * k + 2 * (k * q) + 2 * q + 2) + 1 ∧
      (linOf m S).cons.length ≤ T * (k * k + 2 * (k * q) + 2 * q + 2) + 1 := by
  have h1 := linOf_card_V (m := m) S hq k hk
  have h2 := linOf_cons_length (m := m) S hq k hk
  have e1 := Nat.mul_le_mul_right (2 * q + 1) hV
  have e2 := Nat.mul_le_mul_right (k * k + 2 * (k * q)) hR
  have e3 := Nat.mul_le_mul_right (k * k + 2 * (k * q) + 1) hR
  constructor <;> linarith

theorem factor_le_pow_four {x k m T : ℕ} (hx : 4 ≤ x) (hm : m ≤ x) (hk : k ≤ x * x + 2)
    (hT : 1 ≤ T) :
    T * (k * k + 2 * (k * m) + 2 * m + 2) + 1 ≤ 4 * T * (x * x * (x * x)) := by
  have hk2 : k * k ≤ (x * x + 2) * (x * x + 2) := Nat.mul_le_mul hk hk
  have hkm : k * m ≤ (x * x + 2) * x := Nat.mul_le_mul hk hm
  have hx2 : 4 * x ≤ x * x := Nat.mul_le_mul_right x hx
  have hx3 : 4 * (x * x) ≤ x * (x * x) := Nat.mul_le_mul_right (x * x) hx
  have hx4 : 4 * (x * (x * x)) ≤ x * x * (x * x) := by
    calc 4 * (x * (x * x)) = 4 * x * (x * x) := by ring
      _ ≤ x * x * (x * x) := Nat.mul_le_mul_right _ hx2
  have hF : k * k + 2 * (k * m) + 2 * m + 2 ≤ 2 * (x * x * (x * x)) := by linarith
  have h1 : 1 ≤ x * x * (x * x) := by linarith
  have e := Nat.mul_le_mul_left T hF
  have e1 := Nat.mul_le_mul hT h1
  linarith

theorem lift_sizes_le {v c s t B M D VL RL : ℕ} (hv : v ≤ M) (hc : c ≤ M) (hs : s ≤ B) (ht : t ≤ B)
    (hB : 1 ≤ B) (hM : 1 ≤ M) (hD : D = v + 3 * c + 1) (hVL : VL + 1 = (2 + 2 * s) * D)
    (hRL : RL = (2 + 2 * s + t) * D + c) : VL ≤ 30 * B * M ∧ RL ≤ 30 * B * M := by
  have hD5 : D ≤ 5 * M := by omega
  have hsD := Nat.mul_le_mul hs hD5
  have htD := Nat.mul_le_mul ht hD5
  have hBM : M ≤ B * M := Nat.le_mul_of_pos_left M hB
  constructor <;> linarith

theorem le_pow_of_le_base {m N X : ℕ} (hm : 2 ≤ m)
    (hX : X ≤ 4 * (2 ^ (4 * m + 6) * N ^ 2) * (2 ^ m * 2 ^ m * (2 ^ m * 2 ^ m))) :
    X ≤ 2 ^ (28 * m) * N ^ (2 * 1) := by
  refine hX.trans ?_
  have e1 : 4 * (2 ^ (4 * m + 6) * N ^ 2) * (2 ^ m * 2 ^ m * (2 ^ m * 2 ^ m)) =
      2 ^ (8 * m + 8) * N ^ (2 * 1) := by ring
  rw [e1]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))

theorem le_pow_of_le_step {m m' q N k X : ℕ} (hm : 2 ≤ m) (h2m' : 2 * m' ≤ m) (h2q : 2 * q ≤ m)
    (hX : X ≤ 4 * (30 * (2 ^ (4 * q + 6) * N ^ 2) * (2 ^ (28 * m') * N ^ (2 * k))) *
      (2 ^ m * 2 ^ m * (2 ^ m * 2 ^ m))) :
    X ≤ 2 ^ (28 * m) * N ^ (2 * (k + 1)) := by
  refine hX.trans ?_
  have e1 : 4 * (30 * (2 ^ (4 * q + 6) * N ^ 2) * (2 ^ (28 * m') * N ^ (2 * k))) *
      (2 ^ m * 2 ^ m * (2 ^ m * 2 ^ m)) =
      120 * 2 ^ (4 * q + 6 + 28 * m' + 4 * m) * N ^ (2 * (k + 1)) := by ring
  have e2 : 2 ^ (4 * q + 6 + 28 * m' + 4 * m) * 128 = 2 ^ (4 * q + 13 + 28 * m' + 4 * m) := by
    ring
  have e3 : 2 ^ (4 * q + 13 + 28 * m' + 4 * m) ≤ 2 ^ (28 * m) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have e4 : 120 * 2 ^ (4 * q + 6 + 28 * m' + 4 * m) ≤ 2 ^ (28 * m) := by
    refine (Nat.mul_le_mul_right _ (by norm_num : 120 ≤ 128)).trans ?_
    rw [Nat.mul_comm 128, e2]
    exact e3
  rw [e1]
  exact Nat.mul_le_mul_right _ e4

theorem length_primeFactorsList_of_two_le {m : ℕ} (hm : 2 ≤ m) :
    m.primeFactorsList.length = (m / m.minFac).primeFactorsList.length + 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  rw [Nat.primeFactorsList_add_two, List.length_cons]

theorem reduceLin_size (P : FinPres) (w : Word P.n) (m : ℕ) (hm : 2 ≤ m) :
    Fintype.card (reduceLin m P w).V ≤
        2 ^ (28 * m) * presentationSize P w ^ (2 * m.primeFactorsList.length) ∧
      (reduceLin m P w).cons.length ≤
        2 ^ (28 * m) * presentationSize P w ^ (2 * m.primeFactorsList.length) := by
  revert hm
  refine Nat.strong_induction_on m ?_
  intro m ih hm
  have hm1 : m ≠ 1 := by omega
  have hqp := Nat.minFac_prime hm1
  have hq2 := hqp.two_le
  have hmul : m.minFac * (m / m.minFac) = m := Nat.mul_div_cancel' (Nat.minFac_dvd m)
  have hΩ := length_primeFactorsList_of_two_le hm
  have hN : 1 ≤ presentationSize P w := by unfold presentationSize; omega
  have hx : 4 ≤ 2 ^ m :=
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  have hmx : m ≤ 2 ^ m := Nat.lt_two_pow_self.le
  have h2 : (0 : ℕ) < 2 := by norm_num
  by_cases h : 2 ≤ m / m.minFac
  · have hlt : m / m.minFac < m := Nat.div_lt_self (by omega) hqp.one_lt
    have e : reduceLin m P w = linOf m (liftSystem m (reduceLin (m / m.minFac) P w)
        (primeSystem m.minFac P w)) := by
      conv_lhs => rw [reduceLin]
      simp [h]
    rw [e]
    obtain ⟨hV', hC'⟩ := ih _ hlt h
    obtain ⟨hsV, hsR, hsrow⟩ := primeSystem_size hq2 P w
    have hqm : m.minFac ≤ m := Nat.minFac_le (by omega)
    have h2q : 2 * m.minFac ≤ m := by
      have := Nat.mul_le_mul_left m.minFac h
      omega
    have h2m' : 2 * (m / m.minFac) ≤ m := by
      have := Nat.mul_le_mul_right (m / m.minFac) hq2
      omega
    have hB1 : 1 ≤ 2 ^ (4 * m.minFac + 6) * presentationSize P w ^ 2 :=
      Nat.mul_pos (pow_pos h2 _) (pow_pos hN 2)
    have hM1 : 1 ≤ 2 ^ (28 * (m / m.minFac)) *
        presentationSize P w ^ (2 * (m / m.minFac).primeFactorsList.length) :=
      Nat.mul_pos (pow_pos h2 _) (pow_pos hN _)
    obtain ⟨hVl, hRl⟩ := lift_sizes_le hV' hC' hsV hsR hB1 hM1 rfl
      (card_liftSystem_V_add_one _ _ m) (card_liftSystem_R _ _ m)
    have hqq : 2 ^ m.minFac * 2 ^ m.minFac ≤ 2 ^ m * 2 ^ m :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hqm)
        (Nat.pow_le_pow_right (by norm_num) hqm)
    have hxx : 16 ≤ 2 ^ m * 2 ^ m := Nat.mul_le_mul hx hx
    have hrow : ∀ ρ, ((liftSystem m (reduceLin (m / m.minFac) P w)
        (primeSystem m.minFac P w)).row ρ).length ≤ 2 ^ m * 2 ^ m + 2 := fun ρ =>
      (liftSystem_row_length _ _ m _ hsrow ρ).trans (max_le (by omega) (by omega))
    have hT : 1 ≤ 30 * (2 ^ (4 * m.minFac + 6) * presentationSize P w ^ 2) *
        (2 ^ (28 * (m / m.minFac)) *
          presentationSize P w ^ (2 * (m / m.minFac).primeFactorsList.length)) :=
      Nat.mul_pos (Nat.mul_pos (by norm_num) hB1) hM1
    obtain ⟨hA, hC⟩ := linOf_size_le _ (by omega : 0 < m) m _ _ hrow hVl hRl
    have hk := factor_le_pow_four hx hmx le_rfl hT
    rw [hΩ]
    exact ⟨le_pow_of_le_step hm h2m' h2q (hA.trans hk), le_pow_of_le_step hm h2m' h2q (hC.trans hk)⟩
  · have e : reduceLin m P w = linOf m (primeSystem m P w) := by
      conv_lhs => rw [reduceLin]
      simp [h]
    rw [e]
    have hpos : 0 < m / m.minFac := Nat.div_pos (Nat.minFac_le (by omega)) hqp.pos
    have h1 : m / m.minFac = 1 := by omega
    have hΩ1 : m.primeFactorsList.length = 1 := by simp [hΩ, h1]
    obtain ⟨hsV, hsR, hsrow⟩ := primeSystem_size hm P w
    have hrow : ∀ ρ, ((primeSystem m P w).row ρ).length ≤ 2 ^ m * 2 ^ m + 2 := fun ρ =>
      (hsrow ρ).trans (by omega)
    have hT : 1 ≤ 2 ^ (4 * m + 6) * presentationSize P w ^ 2 :=
      Nat.mul_pos (pow_pos h2 _) (pow_pos hN 2)
    obtain ⟨hA, hC⟩ := linOf_size_le _ (by omega : 0 < m) m _ _ hrow hsV hsR
    have hk := factor_le_pow_four hx hmx le_rfl hT
    rw [hΩ1]
    exact ⟨le_pow_of_le_base hm (hA.trans hk), le_pow_of_le_base hm (hC.trans hk)⟩

end B0106
