module

public import B0060.Separation.Conjugation
public import B0060.Separation.NoTrace
public import B0127.Separation.Spectrum

@[expose] public section

namespace B0127

open B0060 B0060.Statements

universe u

inductive KBase
  | a | b | e | a' | b' | t | y₁ | y₂ | w | s | p' | o | c | d | z | h₁ | h₂ | p | q
  deriving DecidableEq

instance : Fintype KBase where
  elems := {.a, .b, .e, .a', .b', .t, .y₁, .y₂, .w, .s, .p', .o, .c, .d, .z, .h₁, .h₂, .p, .q}
  complete x := by cases x <;> simp

inductive KVar
  | base (v : KBase)
  | aux (κ : Fin 11) (l : Fin 7)
  deriving Fintype, DecidableEq

inductive KCon
  | lin (l : Fin 4)
  | conj (κ : Fin 11) (r : Fin 6)
  deriving Fintype

def linScope : Fin 4 → Fin 3 → KBase :=
  ![![.a, .b, .e], ![.o, .s, .d], ![.y₂, .c, .d], ![.c, .y₁, .z]]

def conjI : Fin 11 → KBase := ![.y₂, .y₁, .y₂, .y₁, .t, .s, .o, .h₂, .h₁, .h₂, .h₁]

def conjJ : Fin 11 → KBase := ![.a, .a', .b, .b', .a, .y₁, .p', .y₁, .p, .y₂, .q]

def conjK : Fin 11 → KBase := ![.a', .a, .b', .e, .a, .p', .w, .p, .y₁, .q, .w]

def KCon.scope : KCon → Fin 3 → KVar
  | .lin l => fun i => .base (linScope l i)
  | .conj κ r =>
    (![![.aux κ 0, .aux κ 1, .base (conjI κ)], ![.aux κ 1, .aux κ 2, .base (conjJ κ)],
      ![.aux κ 2, .aux κ 4, .aux κ 3], ![.aux κ 4, .aux κ 5, .base (conjI κ)],
      ![.aux κ 0, .aux κ 3, .aux κ 6], ![.aux κ 6, .aux κ 5, .base (conjK κ)]] :
      Fin 6 → Fin 3 → KVar) r

def KCon.parity : KCon → Bool
  | .lin _ => false
  | .conj κ r => decide (r = 5) && decide (κ = 4)

def KCon.allowed (γ : KCon) : Finset (Fin 3 → Bool) :=
  Finset.univ.filter fun t => (t 0 ^^ t 1 ^^ t 2) = γ.parity

def systemK : ConstraintSystem where
  V := KVar
  D := fun _ => Bool
  Con := KCon
  arity := fun _ => 3
  scope := KCon.scope
  allowed := KCon.allowed

def signedK {R : Type*} [Ring R] (X : KBase → R) (κ : Fin 11) : R :=
  if κ = 4 then -X (conjK κ) else X (conjK κ)

structure KRelations {R : Type*} [Ring R] [StarRing R] (X : KBase → R) : Prop where
  sa : ∀ v, IsSelfAdjoint (X v)
  sq : ∀ v, X v * X v = 1
  lin : ∀ l, CommutingTriple (X (linScope l 0)) (X (linScope l 1)) (X (linScope l 2)) 1
  conj : ∀ κ, X (conjI κ) * X (conjJ κ) * X (conjI κ) = signedK X κ

section Forcing

variable {R : Type*} [Ring R]

theorem conj_of_encoding {i j k ε : R} {y : Fin 7 → R} (hy : ∀ l, y l * y l = 1)
    (hi : i * i = 1) (hj : j * j = 1) (hk : k * k = 1)
    (r1 : y 0 * y 1 * i = 1) (r2 : y 1 * y 2 * j = 1) (r3 : y 2 * y 4 * y 3 = 1)
    (r4 : y 4 * y 5 * i = 1) (r5 : y 0 * y 3 * y 6 = 1) (r6 : y 6 * y 5 * k = ε) :
    i * j * i = ε * k := by
  have e1 := mul_eq_of_mul_mul_eq hi r1
  have e2 := mul_eq_of_mul_mul_eq hj r2
  have e3 := mul_eq_of_mul_mul_eq (hy 3) r3
  have e4 := mul_eq_of_mul_mul_eq hi r4
  have e5 := mul_eq_of_mul_mul_eq (hy 6) r5
  have e6 := mul_eq_of_mul_mul_eq hk r6
  rw [one_mul] at e1 e2 e3 e4 e5
  calc i * j * i = (y 0 * y 1) * (y 1 * y 2) * (y 4 * y 5) := by rw [e1, e2, e4]
    _ = y 0 * (y 1 * y 1) * (y 2 * y 4) * y 5 := by simp only [mul_assoc]
    _ = y 0 * y 3 * y 5 := by rw [hy, mul_one, e3]
    _ = y 6 * y 5 := by rw [e5]
    _ = ε * k := e6

theorem mul_eq_mul_of_conj {i j k : R} (hi : i * i = 1) (h : i * j * i = k) :
    i * j = k * i := by
  rw [← h, mul_assoc (i * j), hi, mul_one]

end Forcing

section Solutions

variable {𝒜 : Type*} [Ring 𝒜] [StarRing 𝒜] {q : (x : systemK.V) → systemK.D x → 𝒜}

def kReflection (q : (x : systemK.V) → systemK.D x → 𝒜) (v : KVar) : 𝒜 := q v false - q v true

theorem systemK_sum (hq : IsSolution systemK q) (x : KVar) : q x false + q x true = 1 := by
  have h := hq.2.1 x
  rw [add_comm]
  exact (Fintype.sum_bool (q x)).symm.trans h

theorem systemK_forbid (hq : IsSolution systemK q) (γ : KCon) (a b d : Bool)
    (hn : (a ^^ b ^^ d) ≠ γ.parity) :
    q (γ.scope 0) a * (q (γ.scope 1) b * q (γ.scope 2) d) = 0 := by
  have h := hq.2.2.2 γ ![a, b, d] fun hm => hn (Finset.mem_filter.mp hm).2
  change (List.ofFn (n := 3) fun i => q (γ.scope i) (![a, b, d] i)).prod = 0 at h
  rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
    List.prod_cons, List.prod_cons, List.prod_nil, mul_one] at h
  exact h

theorem systemK_par (hq : IsSolution systemK q) (γ : KCon) :
    kReflection q (γ.scope 0) * kReflection q (γ.scope 1) * kReflection q (γ.scope 2) =
      if γ.parity then -1 else 1 :=
  prod_sub_of_parity (fun k b => q (γ.scope k) b) (fun _ => systemK_sum hq _) γ.parity
    fun a b d hne => systemK_forbid hq γ a b d hne

theorem kReflection_sq (hq : IsSolution systemK q) (x : KVar) :
    kReflection q x * kReflection q x = 1 :=
  sub_mul_sub_of_add_eq_one (hq.1 x false).isIdempotentElem.eq (systemK_sum hq x)

theorem kReflection_sa (hq : IsSolution systemK q) (x : KVar) :
    IsSelfAdjoint (kReflection q x) := by
  show star (q x false - q x true) = q x false - q x true
  rw [star_sub, (hq.1 x false).isSelfAdjoint.star_eq, (hq.1 x true).isSelfAdjoint.star_eq]

theorem kReflection_commute (hq : IsSolution systemK q) (γ : KCon) (i j : Fin 3) :
    Commute (kReflection q (γ.scope i)) (kReflection q (γ.scope j)) := by
  have h := hq.2.2.1 γ i j
  exact ((h false false).sub_right (h false true)).sub_left
    ((h true false).sub_right (h true true))

theorem krelations_of_isSolution (hq : IsSolution systemK q) :
    KRelations fun v => kReflection q (.base v) := by
  refine ⟨fun v => kReflection_sa hq _, fun v => kReflection_sq hq _, fun l => ?_, fun κ => ?_⟩
  · have hc := kReflection_commute hq (.lin l)
    exact ⟨hc 0 1, hc 0 2, hc 1 2, systemK_par hq (.lin l)⟩
  · have r : ∀ r : Fin 6, kReflection q ((KCon.conj κ r).scope 0) *
        kReflection q ((KCon.conj κ r).scope 1) * kReflection q ((KCon.conj κ r).scope 2) =
          if (KCon.conj κ r).parity then -1 else 1 := fun r => systemK_par hq _
    have h := conj_of_encoding (i := kReflection q (.base (conjI κ)))
      (j := kReflection q (.base (conjJ κ))) (k := kReflection q (.base (conjK κ)))
      (y := fun l => kReflection q (.aux κ l))
      (fun _ => kReflection_sq hq _) (kReflection_sq hq _) (kReflection_sq hq _)
      (kReflection_sq hq _) (r 0) (r 1) (r 2) (r 3) (r 4) (r 5)
    simp only [signedK]
    split_ifs with hκ
    · rw [h]
      simp [KCon.parity, hκ]
    · rw [h]
      simp [KCon.parity, hκ]

end Solutions

section NoFiniteDimensional

variable {𝒜 : Type*} [CStarAlgebra 𝒜] [Nontrivial 𝒜] [FiniteDimensional ℂ 𝒜]

theorem KRelations.false {X : KBase → 𝒜} (h : KRelations X) : False := by
  have sq := h.sq
  have k1 : X .y₂ * X .a * X .y₂ = X .a' := by
    simpa [signedK, conjI, conjJ, conjK] using h.conj 0
  have k2 : X .y₁ * X .a' * X .y₁ = X .a := by
    simpa [signedK, conjI, conjJ, conjK] using h.conj 1
  have k3 : X .y₂ * X .b * X .y₂ = X .b' := by
    simpa [signedK, conjI, conjJ, conjK] using h.conj 2
  have k4 : X .y₁ * X .b' * X .y₁ = X .e := by
    simpa [signedK, conjI, conjJ, conjK] using h.conj 3
  have k5 : X .t * X .a * X .t = -X .a := by
    simpa [signedK, conjI, conjJ, conjK] using h.conj 4
  have k6 : X .s * X .y₁ * X .s = X .p' := by
    simpa [signedK, conjI, conjJ, conjK] using h.conj 5
  have k7 : X .o * X .p' * X .o = X .w := by
    simpa [signedK, conjI, conjJ, conjK] using h.conj 6
  have k8 : X .h₂ * X .y₁ * X .h₂ = X .p := by
    simpa [signedK, conjI, conjJ, conjK] using h.conj 7
  have k9 : X .h₁ * X .p * X .h₁ = X .y₁ := by
    simpa [signedK, conjI, conjJ, conjK] using h.conj 8
  have k10 : X .h₂ * X .y₂ * X .h₂ = X .q := by
    simpa [signedK, conjI, conjJ, conjK] using h.conj 9
  have k11 : X .h₁ * X .q * X .h₁ = X .w := by
    simpa [signedK, conjI, conjJ, conjK] using h.conj 10
  have L1 : CommutingTriple (X .a) (X .b) (X .e) 1 := h.lin 0
  have L3 : CommutingTriple (X .o) (X .s) (X .d) 1 := h.lin 1
  have L4 : CommutingTriple (X .y₂) (X .c) (X .d) 1 := h.lin 2
  have L5 : CommutingTriple (X .c) (X .y₁) (X .z) 1 := h.lin 3
  have ga : X .y₁ * X .y₂ * X .a = X .a * (X .y₁ * X .y₂) := by
    rw [mul_assoc, mul_eq_mul_of_conj (sq _) k1, ← mul_assoc (X .y₁),
      mul_eq_mul_of_conj (sq _) k2, mul_assoc]
  have hab : X .a * X .b = X .e := (mul_eq_of_mul_mul_eq (sq _) L1.prod).trans (one_mul _)
  have gb : X .y₁ * X .y₂ * X .b = X .a * X .b * (X .y₁ * X .y₂) := by
    rw [mul_assoc, mul_eq_mul_of_conj (sq _) k3, ← mul_assoc (X .y₁),
      mul_eq_mul_of_conj (sq _) k4, hab, mul_assoc]
  have hw : X .w = X .y₂ * X .y₁ * X .y₂ := by
    have hos : X .o * X .s = X .d := (mul_eq_of_mul_mul_eq (sq _) L3.prod).trans (one_mul _)
    have hso : X .s * X .o = X .d := L3.ab.eq.symm.trans hos
    have hy₂c : X .y₂ * X .c = X .d := (mul_eq_of_mul_mul_eq (sq _) L4.prod).trans (one_mul _)
    have hcy₂ : X .c * X .y₂ = X .d := L4.ab.eq.symm.trans hy₂c
    calc X .w = X .o * (X .s * X .y₁ * X .s) * X .o := by rw [k6, k7]
      _ = X .o * X .s * X .y₁ * (X .s * X .o) := by simp only [mul_assoc]
      _ = X .y₂ * X .c * X .y₁ * (X .c * X .y₂) := by rw [hos, hso, hy₂c, hcy₂]
      _ = X .y₂ * (X .c * X .y₁) * X .c * X .y₂ := by simp only [mul_assoc]
      _ = X .y₂ * X .y₁ * (X .c * X .c) * X .y₂ := by rw [L5.ab.eq]; simp only [mul_assoc]
      _ = X .y₂ * X .y₁ * X .y₂ := by rw [sq .c, mul_one]
  have hx₁ : X .h₁ * X .h₂ * (X .h₂ * X .h₁) = 1 := by
    rw [mul_assoc, ← mul_assoc (X .h₂), sq, one_mul, sq]
  have hx₂ : X .h₂ * X .h₁ * (X .h₁ * X .h₂) = 1 := by
    rw [mul_assoc, ← mul_assoc (X .h₁), sq, one_mul, sq]
  have xy₁ : X .h₁ * X .h₂ * X .y₁ * (X .h₂ * X .h₁) = X .y₁ :=
    calc X .h₁ * X .h₂ * X .y₁ * (X .h₂ * X .h₁) =
          X .h₁ * (X .h₂ * X .y₁ * X .h₂) * X .h₁ := by simp only [mul_assoc]
      _ = X .y₁ := by rw [k8, k9]
  have xy₂ : X .h₁ * X .h₂ * X .y₂ * (X .h₂ * X .h₁) = X .w :=
    calc X .h₁ * X .h₂ * X .y₂ * (X .h₂ * X .h₁) =
          X .h₁ * (X .h₂ * X .y₂ * X .h₂) * X .h₁ := by simp only [mul_assoc]
      _ = X .w := by rw [k10, k11]
  let xu : 𝒜ˣ := ⟨X .h₁ * X .h₂, X .h₂ * X .h₁, hx₁, hx₂⟩
  have hconj : (xu : 𝒜) * (X .y₁ * X .y₂) * ↑xu⁻¹ = (X .y₁ * X .y₂) ^ 2 := by
    show X .h₁ * X .h₂ * (X .y₁ * X .y₂) * (X .h₂ * X .h₁) = _
    calc X .h₁ * X .h₂ * (X .y₁ * X .y₂) * (X .h₂ * X .h₁) =
          X .h₁ * X .h₂ * X .y₁ * (X .h₂ * X .h₁ * (X .h₁ * X .h₂)) * X .y₂ *
            (X .h₂ * X .h₁) := by rw [hx₂, mul_one]; simp only [mul_assoc]
      _ = (X .h₁ * X .h₂ * X .y₁ * (X .h₂ * X .h₁)) *
            (X .h₁ * X .h₂ * X .y₂ * (X .h₂ * X .h₁)) := by simp only [mul_assoc]
      _ = X .y₁ * (X .y₂ * X .y₁ * X .y₂) := by rw [xy₁, xy₂, hw]
      _ = (X .y₁ * X .y₂) ^ 2 := by rw [pow_two]; simp only [mul_assoc]
  have hs₁ : star (X .y₁ * X .y₂) * (X .y₁ * X .y₂) = 1 := by
    rw [star_mul, (h.sa _).star_eq, (h.sa _).star_eq, mul_assoc, ← mul_assoc (X .y₁), sq,
      one_mul, sq]
  have hs₂ : X .y₁ * X .y₂ * star (X .y₁ * X .y₂) = 1 := by
    rw [star_mul, (h.sa _).star_eq, (h.sa _).star_eq, mul_assoc, ← mul_assoc (X .y₂), sq,
      one_mul, sq]
  obtain ⟨k, hk, hgk⟩ := exists_pow_eq_one_of_conj_sq hs₁ hs₂ xu hconj
  have gan : ∀ n : ℕ, X .y₁ * X .y₂ * X .a ^ n = X .a ^ n * (X .y₁ * X .y₂) :=
    fun n => (Commute.pow_right ga n).eq
  have gpow : ∀ n : ℕ, (X .y₁ * X .y₂) ^ n * X .b = X .a ^ n * X .b * (X .y₁ * X .y₂) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc (X .y₁ * X .y₂) ^ (n + 1) * X .b =
            X .y₁ * X .y₂ * ((X .y₁ * X .y₂) ^ n * X .b) := by rw [pow_succ', mul_assoc]
        _ = X .y₁ * X .y₂ * X .a ^ n * X .b * (X .y₁ * X .y₂) ^ n := by
            rw [ih]; simp only [mul_assoc]
        _ = X .a ^ n * (X .y₁ * X .y₂ * X .b) * (X .y₁ * X .y₂) ^ n := by
            rw [gan]; simp only [mul_assoc]
        _ = X .a ^ (n + 1) * X .b * (X .y₁ * X .y₂) ^ (n + 1) := by
            rw [gb, pow_succ (X .a), pow_succ' (X .y₁ * X .y₂)]; simp only [mul_assoc]
  obtain ⟨j, hj⟩ : ∃ j, 2 ^ k - 1 = 2 * j + 1 := by
    refine ⟨2 ^ (k - 1) - 1, ?_⟩
    have h2 : 2 ^ k = 2 * 2 ^ (k - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    have h3 : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow
    omega
  have hapow : X .a ^ (2 ^ k - 1) = X .a := by
    rw [hj, pow_succ, pow_mul, pow_two, sq, one_pow, one_mul]
  have hb : X .b = X .a * X .b := by
    have h1 := gpow (2 ^ k - 1)
    rwa [hgk, one_mul, mul_one, hapow] at h1
  have ha : X .a = 1 := by
    have h1 := congrArg (· * X .b) hb
    simp only [mul_assoc, sq, mul_one] at h1
    exact h1.symm
  have ht : X .t * X .t = -1 := by
    have h1 := k5
    rwa [ha, mul_one] at h1
  have h1 : (1 : 𝒜) = -1 := (sq .t).symm.trans ht
  have h11 : (1 : 𝒜) + 1 = 0 :=
    calc (1 : 𝒜) + 1 = 1 + -1 := congrArg (1 + ·) h1
      _ = 0 := add_neg_cancel 1
  have h2 : (2 : ℂ) • (1 : 𝒜) = 0 := by rw [two_smul]; exact h11
  have h0 : (1 : 𝒜) = 0 :=
    calc (1 : 𝒜) = (2 : ℂ)⁻¹ • ((2 : ℂ) • (1 : 𝒜)) := by
          rw [smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
      _ = 0 := by rw [h2, smul_zero]
  exact one_ne_zero h0

end NoFiniteDimensional

theorem not_solvable_finDim_systemK : ¬ SolvableIn finDimModel.{u} systemK := by
  rintro ⟨𝒜, _, ⟨hnt, hfd⟩, q, hq⟩
  exact (krelations_of_isSolution hq).false

end B0127
