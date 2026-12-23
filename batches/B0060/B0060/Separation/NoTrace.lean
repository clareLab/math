module

public import B0060.Basic.Defs
public import B0060.Basic.Parity

@[expose] public section

namespace B0060

open Statements

section NoTrace

variable {𝒜 : Type*} [Ring 𝒜] [StarRing 𝒜] {q : I3Var → Bool → 𝒜}

def reflection (q : I3Var → Bool → 𝒜) (w : I3Var) : 𝒜 := q w false - q w true

theorem I3_sum (hq : IsSolution I₃ q) (x : I3Var) : q x false + q x true = 1 := by
  have h := hq.2.1 x
  rw [add_comm]
  exact (Fintype.sum_bool (q x)).symm.trans h

theorem I3_idem (hq : IsSolution I₃ q) (x : I3Var) (b : Bool) : q x b * q x b = q x b :=
  (hq.1 x b).isIdempotentElem.eq

theorem I3_forbid (hq : IsSolution I₃ q) (γ : I3Con) (a b d : Bool)
    (hn : ![a, b, d] ∉ I3.allowed γ) :
    q (I3.scope γ 0) a * (q (I3.scope γ 1) b * q (I3.scope γ 2) d) = 0 := by
  have h := hq.2.2.2 γ ![a, b, d] hn
  change (List.ofFn (n := 3) fun i => q (I3.scope γ i) (![a, b, d] i)).prod = 0 at h
  rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
    List.prod_cons, List.prod_cons, List.prod_nil, mul_one] at h
  exact h

theorem reflection_sq (hq : IsSolution I₃ q) (x : I3Var) :
    reflection q x * reflection q x = 1 :=
  sub_mul_sub_of_add_eq_one (I3_idem hq x false) (I3_sum hq x)

theorem I3_par (hq : IsSolution I₃ q) (m : Fin 3) (l : Fin 6) (c : Bool)
    (hc : (decide (m = 2) && decide (l = 5)) = c) :
    reflection q (I3.scope (.par m l) 0) * reflection q (I3.scope (.par m l) 1) *
      reflection q (I3.scope (.par m l) 2) = if c then -1 else 1 :=
  prod_sub_of_parity (fun k b => q (I3.scope (.par m l) k) b) (fun _ => I3_sum hq _) c
    fun a b d hne => I3_forbid hq (.par m l) a b d fun hm =>
      hne ((Finset.mem_filter.mp hm).2.trans hc)

omit [StarRing 𝒜] in
theorem mul_eq_of_mul_mul_eq {x y z ε : 𝒜} (hz : z * z = 1) (h : x * y * z = ε) :
    x * y = ε * z := by
  calc x * y = x * y * (z * z) := by rw [hz, mul_one]
    _ = ε * z := by rw [← mul_assoc, h]

theorem I3_conj (hq : IsSolution I₃ q) (m : Fin 3) (c : Bool) (hc : decide (m = 2) = c) :
    reflection q (.i m) * reflection q .p * reflection q (.i m) =
      (if c then -1 else 1) * reflection q (I3.k m) := by
  have r1 : reflection q (.y m 0) * reflection q (.y m 1) *
      reflection q (.i m) = 1 :=
    I3_par hq m 0 false (by rw [show decide ((0 : Fin 6) = 5) = false by decide, Bool.and_false])
  have r2 : reflection q (.y m 1) * reflection q (.y m 2) *
      reflection q .p = 1 :=
    I3_par hq m 1 false (by rw [show decide ((1 : Fin 6) = 5) = false by decide, Bool.and_false])
  have r3 : reflection q (.y m 2) * reflection q (.y m 4) *
      reflection q (.y m 3) = 1 :=
    I3_par hq m 2 false (by rw [show decide ((2 : Fin 6) = 5) = false by decide, Bool.and_false])
  have r4 : reflection q (.y m 4) * reflection q (.y m 5) *
      reflection q (.i m) = 1 :=
    I3_par hq m 3 false (by rw [show decide ((3 : Fin 6) = 5) = false by decide, Bool.and_false])
  have r5 : reflection q (.y m 0) * reflection q (.y m 3) *
      reflection q (.y m 6) = 1 :=
    I3_par hq m 4 false (by rw [show decide ((4 : Fin 6) = 5) = false by decide, Bool.and_false])
  have r6 : reflection q (.y m 6) * reflection q (.y m 5) *
      reflection q (I3.k m) = if c then -1 else 1 :=
    I3_par hq m 5 c (by rw [show decide ((5 : Fin 6) = 5) = true by decide, Bool.and_true, hc])
  have sq := reflection_sq hq
  have e1 := mul_eq_of_mul_mul_eq (sq _) r1
  have e2 := mul_eq_of_mul_mul_eq (sq _) r2
  have e3 := mul_eq_of_mul_mul_eq (sq _) r3
  have e4 := mul_eq_of_mul_mul_eq (sq _) r4
  have e5 := mul_eq_of_mul_mul_eq (sq _) r5
  have e6 := mul_eq_of_mul_mul_eq (sq _) r6
  rw [one_mul] at e1 e2 e3 e4 e5
  calc reflection q (.i m) * reflection q .p * reflection q (.i m) =
        (reflection q (.y m 0) * reflection q (.y m 1)) *
          (reflection q (.y m 1) * reflection q (.y m 2)) *
          (reflection q (.y m 4) * reflection q (.y m 5)) := by
        rw [e1, e2, e4]
    _ = reflection q (.y m 0) *
          (reflection q (.y m 1) * reflection q (.y m 1)) *
          (reflection q (.y m 2) * reflection q (.y m 4)) *
          reflection q (.y m 5) := by simp only [mul_assoc]
    _ = reflection q (.y m 0) * reflection q (.y m 3) *
          reflection q (.y m 5) := by rw [sq, mul_one, e3]
    _ = reflection q (.y m 6) * reflection q (.y m 5) := by rw [e5]
    _ = _ := e6

theorem I3_one (hq : IsSolution I₃ q) :
    q .p true + q .q true + q .r true = 1 := by
  have z : ∀ a b d, ![a, b, d] ∉ I3.allowed .one → q .p a * (q .q b * q .r d) = 0 :=
    fun a b d hn => I3_forbid hq .one a b d hn
  have sP := I3_sum hq .p
  have sQ := I3_sum hq .q
  have sR := I3_sum hq .r
  have eP : q .p true = q .p true * (q .q false * q .r false) := by
    calc q .p true = q .p true * ((q .q false + q .q true) * (q .r false + q .r true)) := by
          rw [sQ, sR, mul_one, mul_one]
      _ = q .p true * (q .q false * q .r false) + q .p true * (q .q false * q .r true) +
          q .p true * (q .q true * q .r false) + q .p true * (q .q true * q .r true) := by
          noncomm_ring
      _ = _ := by
          rw [z true false true (by decide), z true true false (by decide),
            z true true true (by decide)]
          simp
  have eQ : q .q true = q .p false * (q .q true * q .r false) := by
    calc q .q true = (q .p false + q .p true) * (q .q true * (q .r false + q .r true)) := by
          rw [sP, sR, one_mul, mul_one]
      _ = q .p false * (q .q true * q .r false) + q .p false * (q .q true * q .r true) +
          q .p true * (q .q true * q .r false) + q .p true * (q .q true * q .r true) := by
          noncomm_ring
      _ = _ := by
          rw [z false true true (by decide), z true true false (by decide),
            z true true true (by decide)]
          simp
  have eR : q .r true = q .p false * (q .q false * q .r true) := by
    calc q .r true = (q .p false + q .p true) * ((q .q false + q .q true) * q .r true) := by
          rw [sP, sQ, one_mul, one_mul]
      _ = q .p false * (q .q false * q .r true) + q .p false * (q .q true * q .r true) +
          q .p true * (q .q false * q .r true) + q .p true * (q .q true * q .r true) := by
          noncomm_ring
      _ = _ := by
          rw [z false true true (by decide), z true false true (by decide),
            z true true true (by decide)]
          simp
  calc q .p true + q .q true + q .r true =
        q .p true * (q .q false * q .r false) + q .p false * (q .q true * q .r false) +
          q .p false * (q .q false * q .r true) := by rw [← eP, ← eQ, ← eR]
    _ = q .p false * (q .q false * q .r false) + q .p false * (q .q false * q .r true) +
          q .p false * (q .q true * q .r false) + q .p false * (q .q true * q .r true) +
          q .p true * (q .q false * q .r false) + q .p true * (q .q false * q .r true) +
          q .p true * (q .q true * q .r false) + q .p true * (q .q true * q .r true) := by
        rw [z false false false (by decide), z false true true (by decide),
          z true false true (by decide), z true true false (by decide),
          z true true true (by decide)]
        abel
    _ = (q .p false + q .p true) * ((q .q false + q .q true) * (q .r false + q .r true)) := by
        noncomm_ring
    _ = 1 := by rw [sP, sQ, sR, one_mul, one_mul]

theorem I3_no_tracial_solution [Algebra ℂ 𝒜] (τ : 𝒜 →ₗ[ℂ] ℂ) (h1 : τ 1 = 1)
    (ht : ∀ a b, τ (a * b) = τ (b * a)) (q : I3Var → Bool → 𝒜) : ¬ IsSolution I₃ q := by
  intro hq
  have tsum : ∀ w, τ (q w false) = 1 - τ (q w true) := fun w => by
    have h := congrArg τ (I3_sum hq w)
    rw [map_add, h1] at h
    linear_combination h
  have tobs : ∀ w, τ (reflection q w) = 1 - 2 * τ (q w true) := fun w => by
    rw [reflection, map_sub, tsum]
    ring
  have htr : ∀ {I J K : 𝒜}, I * I = 1 → I * J * I = K → τ J = τ K := by
    intro I J K hI h
    rw [← h, ht (I * J) I, ← mul_assoc, hI, one_mul]
  have c0 : reflection q (.i 0) * reflection q .p * reflection q (.i 0) =
      1 * reflection q .q := I3_conj hq 0 false (by decide)
  have c1 : reflection q (.i 1) * reflection q .p * reflection q (.i 1) =
      1 * reflection q .r := I3_conj hq 1 false (by decide)
  have c2 : reflection q (.i 2) * reflection q .p * reflection q (.i 2) =
      -1 * reflection q .p := I3_conj hq 2 true (by decide)
  have t0 := htr (reflection_sq hq _) c0
  have t1 := htr (reflection_sq hq _) c1
  have t2 := htr (reflection_sq hq _) c2
  rw [one_mul, tobs, tobs] at t0 t1
  rw [neg_one_mul, map_neg, tobs] at t2
  have hs := congrArg τ (I3_one hq)
  rw [map_add, map_add, h1] at hs
  have h2 : (2 : ℂ) = 0 := by
    linear_combination (-2) * t0 + (-2) * t1 + 3 * t2 + 4 * hs
  norm_num at h2

end NoTrace

end B0060
