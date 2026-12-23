module

public import B0064.Lift.Construction
public import B0064.Spectral.Block
public import B0064.Basic.SolutionList
public import B0064.Binary.Gadget
public import Mathlib.Algebra.BigOperators.Pi

@[expose] public section

namespace B0064

open B0040 TensorProduct

theorem isSol_of_ring {m : ℕ} (T : LinSys m) (hm : 0 < m) {R : Type*} [Ring R] (x : T.V → R)
    (z : R) (hx : ∀ v, x v ^ m = 1) (hz : z ^ m = 1) (hcz : ∀ v, Commute (x v) z)
    (hrow : ∀ ρ, ∀ a ∈ T.row ρ, ∀ b ∈ T.row ρ, Commute (x a.1) (x b.1))
    (hprod : ∀ ρ, ((T.row ρ).map fun a => x a.1 ^ a.2.val).prod = z ^ (T.rhs ρ).val) :
    T.IsSol (fun v => Units.ofPowEqOne (x v) m (hx v) hm.ne')
      (Units.ofPowEqOne z m hz hm.ne') where
  pow_X v := Units.pow_ofPowEqOne _ _
  pow_j := Units.pow_ofPowEqOne _ _
  comm_j v := by
    show _ * _ = _ * _
    exact Units.ext (by
      rw [Units.val_mul, Units.val_mul, Units.val_ofPowEqOne, Units.val_ofPowEqOne]
      exact (hcz v).eq)
  comm_row ρ a ha b hb := by
    show _ * _ = _ * _
    exact Units.ext (by
      rw [Units.val_mul, Units.val_mul, Units.val_ofPowEqOne, Units.val_ofPowEqOne]
      exact (hrow ρ a ha b hb).eq)
  prod_row ρ := by
    apply Units.ext
    show ((((T.row ρ).map fun a => Units.ofPowEqOne (x a.1) m (hx a.1) hm.ne' ^ a.2.val).prod :
      Rˣ) : R) = _
    rw [← Units.coeHom_apply, map_list_prod, List.map_map,
      Units.val_pow_eq_pow_val, Units.val_ofPowEqOne, ← hprod ρ]
    congr 1

section Values

variable {A : Type*} [Ring A] [Algebra ℂ A] {r p m : ℕ}

noncomputable def triValues (m r : ℕ) (ua ub : A) (n : ℕ) : Fin 3 → A :=
  ![spectralRoot m r ua, spectralRoot m r ub,
    algebraMap ℂ A (ω m ^ n) * (spectralRoot m r ua * spectralRoot m r ub) ^ (m - 1)]

theorem tri_values (hp : 0 < p) (hr : 0 < r) (hm : m = p * r) {ua ub ue : A}
    (ha : ua ^ r = 1) (hb : ub ^ r = 1) (he : ue ^ r = 1) (hab : Commute ua ub)
    (hbe : Commute ub ue) (hae : Commute ua ue) (n : ℕ)
    (hprod : ua * ub * ue = algebraMap ℂ A (ω r ^ n)) :
    (∀ k k', Commute (triValues m r ua ub n k) (triValues m r ua ub n k')) ∧
    (∀ k, Commute (triValues m r ua ub n k)
      (![spectralRoot m r ua, spectralRoot m r ub, spectralRoot m r ue] k)) ∧
    (∀ k, triValues m r ua ub n k ^ m = 1) ∧
    (∀ k, (triValues m r ua ub n k *
      (![spectralRoot m r ua, spectralRoot m r ub, spectralRoot m r ue] k) ^ (m - 1)) ^ p = 1) ∧
    triValues m r ua ub n 0 * triValues m r ua ub n 1 * triValues m r ua ub n 2 =
      algebraMap ℂ A (ω m ^ n) := by
  set Ra := spectralRoot m r ua with hRa
  set Rb := spectralRoot m r ub with hRb
  set Re := spectralRoot m r ue with hRe
  set s := algebraMap ℂ A (ω m ^ n) with hs
  have cs : ∀ a : A, Commute s a := fun a => Algebra.commutes _ a
  have cab : Commute Ra Rb := commute_spectralRoot_spectralRoot hab
  have cae : Commute Ra Re := commute_spectralRoot_spectralRoot hae
  have cbe : Commute Rb Re := commute_spectralRoot_spectralRoot hbe
  have m1 : 1 ≤ m := by rw [hm]; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have pa : Ra ^ m = 1 := spectralRoot_pow_self hm hp hr ha
  have pb : Rb ^ m = 1 := spectralRoot_pow_self hm hp hr hb
  have pe : Re ^ m = 1 := spectralRoot_pow_self hm hp hr he
  have qa : Ra ^ p = ua := spectralRoot_pow hm hp hr ha
  have qb : Rb ^ p = ub := spectralRoot_pow hm hp hr hb
  have qe : Re ^ p = ue := spectralRoot_pow hm hp hr he
  have hωr : ω r ^ m = 1 := by rw [hm, mul_comm, pow_mul, (ω_prim hr).pow_eq_one, one_pow]
  have hωm : ω m ^ m = 1 := (ω_prim (by omega)).pow_eq_one
  have hT : (Ra * Rb) ^ m = 1 := by rw [cab.mul_pow, pa, pb, one_mul]
  have hsm : s ^ m = 1 := by
    rw [hs, ← map_pow, ← pow_mul, mul_comm, pow_mul, hωm, one_pow, map_one]
  have c02 : Commute Ra (s * (Ra * Rb) ^ (m - 1)) :=
    (cs Ra).symm.mul_right (((Commute.refl Ra).mul_right cab).pow_right _)
  have c12 : Commute Rb (s * (Ra * Rb) ^ (m - 1)) :=
    (cs Rb).symm.mul_right ((cab.symm.mul_right (Commute.refl Rb)).pow_right _)
  have c2e : Commute (s * (Ra * Rb) ^ (m - 1)) Re :=
    (cs Re).mul_left ((cae.mul_left cbe).pow_left _)
  have hself : ∀ R : A, R ^ m = 1 → (R * R ^ (m - 1)) ^ p = 1 := fun R hR => by
    rw [← pow_succ', Nat.sub_add_cancel m1, hR, one_pow]
  refine ⟨fun k k' => ?_, fun k => ?_, fun k => ?_, fun k => ?_, ?_⟩
  · fin_cases k <;> fin_cases k'
    exacts [Commute.refl _, cab, c02, cab.symm, Commute.refl _, c12, c02.symm, c12.symm,
      Commute.refl _]
  · fin_cases k
    exacts [Commute.refl _, Commute.refl _, c2e]
  · fin_cases k
    · exact pa
    · exact pb
    · show (s * (Ra * Rb) ^ (m - 1)) ^ m = 1
      rw [(cs _).mul_pow, hsm, one_mul, ← pow_mul, mul_comm, pow_mul, hT, one_pow]
  · fin_cases k
    · exact hself Ra pa
    · exact hself Rb pb
    · show (s * (Ra * Rb) ^ (m - 1) * Re ^ (m - 1)) ^ p = 1
      have e1 : ((Ra * Rb) ^ (m - 1)) ^ p = (ua * ub) ^ (m - 1) := by
        rw [← pow_mul, mul_comm, pow_mul, cab.mul_pow, qa, qb]
      have e2 : (Re ^ (m - 1)) ^ p = ue ^ (m - 1) := by
        rw [← pow_mul, mul_comm, pow_mul, qe]
      have e3 : (ua * ub) ^ (m - 1) * ue ^ (m - 1) = algebraMap ℂ A (ω r ^ n) ^ (m - 1) := by
        rw [← (hae.mul_left hbe).mul_pow, hprod]
      have e4 : s ^ p = algebraMap ℂ A (ω r ^ n) := by
        rw [hs, ← map_pow, ← pow_mul, mul_comm, pow_mul, ω_pow_of_eq_mul hm hp hr]
      rw [(c2e.pow_right _).mul_pow, (cs _).mul_pow, e1, e2, e4, mul_assoc, e3, ← pow_succ',
        Nat.sub_add_cancel m1, ← map_pow, ← pow_mul, mul_comm, pow_mul, hωr, one_pow, map_one]
  · show Ra * Rb * (s * (Ra * Rb) ^ (m - 1)) = s
    rw [← mul_assoc, ← (cs (Ra * Rb)).eq, mul_assoc, ← pow_succ', Nat.sub_add_cancel m1, hT,
      mul_one]

variable {L : LinList r}

noncomputable def rootValue (m : ℕ) (x : L.V → Aˣ) (v : L.V) : A := spectralRoot m r (x v : A)

noncomputable def occValue (m : ℕ) (x : L.V → Aˣ) : LinCons L.V r → Fin 3 → A
  | .zero _, _ => 1
  | .tri a b _ c, k => triValues m r (x a : A) (x b : A) c.val k

noncomputable def auxValue (m : ℕ) (x : L.V → Aˣ) : Aux L → A
  | .occ i k => occValue m x L.cons[i] k * rootValue m x (consVar L.cons[i] k) ^ (m - 1)
  | .var v => rootValue m x v ^ r
  | .root => algebraMap ℂ A (ω m ^ r)

variable {x : L.V → Aˣ}

theorem rootValue_pow (hp : 0 < p) (hr : 0 < r) (hm : m = p * r) (hx : LinList.IsSol L x
    (scalarUnit A r)) (v : L.V) : rootValue m x v ^ m = 1 ∧ rootValue m x v ^ p = x v := by
  have h : (x v : A) ^ r = 1 := by rw [← Units.val_pow_eq_pow_val, hx.pow_X v, Units.val_one]
  exact ⟨spectralRoot_pow_self hm hp hr h, spectralRoot_pow hm hp hr h⟩

theorem cons_values (hp : 0 < p) (hr : 0 < r) (hm : m = p * r)
    (hx : LinList.IsSol L x (scalarUnit A r)) {c : LinCons L.V r} (hc : c ∈ L.cons) :
    (∀ k k', Commute (occValue m x c k) (occValue m x c k')) ∧
    (∀ k, Commute (occValue m x c k) (rootValue m x (consVar c k))) ∧
    (∀ k, occValue m x c k ^ m = 1) ∧
    (∀ k, (occValue m x c k * rootValue m x (consVar c k) ^ (m - 1)) ^ p = 1) ∧
    (∀ a b e c', c = .tri a b e c' → occValue m x c 0 * occValue m x c 1 * occValue m x c 2 =
      algebraMap ℂ A (ω m ^ c'.val)) := by
  have hcx := hx.holds c hc
  cases c with
  | zero a =>
    have ha : (x a : A) = 1 := by
      have e : x a = 1 := hcx
      rw [e, Units.val_one]
    refine ⟨fun _ _ => Commute.refl 1, fun _ => Commute.one_left _, fun _ => one_pow _,
      fun k => ?_, fun _ _ _ _ h => nomatch h⟩
    show (1 * rootValue m x a ^ (m - 1)) ^ p = 1
    rw [one_mul, ← pow_mul, mul_comm, pow_mul, (rootValue_pow hp hr hm hx a).2, ha, one_pow]
  | tri a b e c =>
    obtain ⟨h1, h2, h3, h4⟩ := (LinCons.holds_tri _ _ _ _ _ _).mp hcx
    have hpow : ∀ v, (x v : A) ^ r = 1 := fun v => by
      rw [← Units.val_pow_eq_pow_val, hx.pow_X v, Units.val_one]
    have hprod : (x a : A) * (x b : A) * (x e : A) = algebraMap ℂ A (ω r ^ c.val) := by
      rw [← Units.val_mul, ← Units.val_mul, h4, coe_scalarUnit_pow]
    obtain ⟨t1, t2, t3, t4, t5⟩ := tri_values hp hr hm (hpow a) (hpow b) (hpow e) h1.units_val
      h2.units_val h3.units_val c.val hprod
    have hR : ∀ k, rootValue m x (consVar (.tri a b e c) k) =
        ![spectralRoot m r (x a : A), spectralRoot m r (x b : A), spectralRoot m r (x e : A)] k :=
      fun k => by fin_cases k <;> rfl
    refine ⟨t1, fun k => ?_, t3, fun k => ?_, ?_⟩
    · rw [hR]
      exact t2 k
    · rw [hR]
      exact t4 k
    · rintro _ _ _ _ ⟨⟩
      exact t5

theorem auxValue_pow (hp : 0 < p) (hr : 0 < r) (hm : m = p * r)
    (hx : LinList.IsSol L x (scalarUnit A r)) (d : Aux L) : auxValue m x d ^ p = 1 := by
  cases d with
  | occ i k => exact (cons_values hp hr hm hx (getElem_fin_mem L.cons i)).2.2.2.1 k
  | var v =>
    show (rootValue m x v ^ r) ^ p = 1
    rw [← pow_mul, mul_comm, ← hm, (rootValue_pow hp hr hm hx v).1]
  | root =>
    show algebraMap ℂ A (ω m ^ r) ^ p = 1
    rw [← map_pow, ← pow_mul, mul_comm, ← hm, (ω_prim (by rw [hm]; positivity)).pow_eq_one,
      map_one]

end Values

theorem mul_pow_pred_mul {R : Type*} [Monoid R] {m : ℕ} (hm : 1 ≤ m) {Y X : R}
    (h : (Y * X ^ (m - 1)) ^ m = 1) : Y * (X ^ (m - 1) * (Y * X ^ (m - 1)) ^ (m - 1)) = 1 := by
  rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hm, h]

section Lift

variable {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B] {r p m : ℕ}
  {L : LinList r} {S : LinSys p}

noncomputable def liftValue (m p : ℕ) (x : L.V → Aˣ) (y : S.V → Bˣ) :
    LiftVar L S → A ⊗[ℂ] B
  | .var v => Algebra.TensorProduct.includeLeft (S := ℂ) (rootValue m x v)
  | .occ i k => Algebra.TensorProduct.includeLeft (S := ℂ) (occValue m x L.cons[i] k)
  | .aux d => Algebra.TensorProduct.includeLeft (S := ℂ) (auxValue m x d)
  | .copy d u => blockElement p (auxValue m x d) fun k => (y u : B) ^ k
  | .link d u => blockElement p (auxValue m x d) (fun k => (y u : B) ^ k) *
      Algebra.TensorProduct.includeLeft (S := ℂ) (auxValue m x d)

variable {x : L.V → Aˣ} {y : S.V → Bˣ}

theorem copy_pow_eq_one (hp : 2 ≤ p) (hr : 2 ≤ r) (hm : m = p * r)
    (hx : LinList.IsSol L x (scalarUnit A r)) (hy : S.IsSol y (scalarUnit B p)) (d : Aux L)
    (u : S.V) {N : ℕ} (hN : p ∣ N) :
    (blockElement p (auxValue m x d) fun k => (y u : B) ^ k) ^ N = 1 := by
  have hE := auxValue_pow (by omega) (by omega) hm hx d
  have hyN : (y u : B) ^ N = 1 := by
    rw [← Units.val_pow_eq_pow_val, pow_eq_one_of_dvd hN (hy.pow_X u), Units.val_one]
  rw [blockElement_pow (by omega) hE, ← blockElement_one (D := auxValue m x d) (B := B)
    (show 0 < p by omega)]
  exact blockElement_congr fun k _ => by
    rw [Pi.pow_apply, ← pow_mul, mul_comm, pow_mul, hyN, one_pow, Pi.one_apply]

theorem liftValue_pow (hp : 2 ≤ p) (hr : 2 ≤ r) (hm : m = p * r)
    (hx : LinList.IsSol L x (scalarUnit A r)) (hy : S.IsSol y (scalarUnit B p))
    (v : LiftVar L S) : liftValue m p x y v ^ m = 1 := by
  have hpm : p ∣ m := hm ▸ dvd_mul_right p r
  have hE : ∀ d, auxValue m x d ^ m = 1 := fun d =>
    pow_eq_one_of_dvd hpm (auxValue_pow (by omega) (by omega) hm hx d)
  cases v with
  | var v =>
    show Algebra.TensorProduct.includeLeft (S := ℂ) (rootValue m x v) ^ m = 1
    rw [← map_pow, (rootValue_pow (by omega) (by omega) hm hx v).1, map_one]
  | occ i k =>
    show Algebra.TensorProduct.includeLeft (S := ℂ) (occValue m x L.cons[i] k) ^ m = 1
    rw [← map_pow, (cons_values (by omega) (by omega) hm hx (getElem_fin_mem L.cons i)).2.2.1 k,
      map_one]
  | aux d =>
    show Algebra.TensorProduct.includeLeft (S := ℂ) (auxValue m x d) ^ m = 1
    rw [← map_pow, hE d, map_one]
  | copy d u => exact copy_pow_eq_one hp hr hm hx hy d u hpm
  | link d u =>
    show (blockElement p (auxValue m x d) (fun k => (y u : B) ^ k) *
      Algebra.TensorProduct.includeLeft (S := ℂ) (auxValue m x d)) ^ m = 1
    rw [(commute_includeLeft_blockElement (Commute.refl _) _).symm.mul_pow,
      copy_pow_eq_one hp hr hm hx hy d u hpm, ← map_pow, hE d, map_one, one_mul]

theorem copyRow_prod (hp : 2 ≤ p) (hr : 2 ≤ r) (hm : m = p * r)
    (hx : LinList.IsSol L x (scalarUnit A r)) (hy : S.IsSol y (scalarUnit B p)) (d : Aux L)
    (ρ : S.R) :
    ((S.row ρ).map fun a => blockElement p (auxValue m x d)
      ((fun k => (y a.1 : B) ^ k) ^ a.2.val)).prod =
      Algebra.TensorProduct.includeLeft (S := ℂ) (auxValue m x d ^ (S.rhs ρ).val) := by
  have hp0 : 0 < p := by omega
  have hE := auxValue_pow hp0 (by omega) hm hx d
  have hpair : ((S.row ρ).map fun a => (y a.1 : B) ^ a.2.val).Pairwise Commute := by
    refine List.pairwise_of_forall_mem_list fun a ha b hb => ?_
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb
    exact (hy.comm_row ρ u hu v hv).units_val.pow_pow _ _
  have hrow : ((S.row ρ).map fun a => (y a.1 : B) ^ a.2.val).prod =
      algebraMap ℂ B (ω p ^ (S.rhs ρ).val) := by
    have e := congrArg (fun g : Bˣ => (g : B)) (hy.prod_row ρ)
    simp only [LinSys.rowProd] at e
    rw [← Units.coeHom_apply, map_list_prod, List.map_map] at e
    rw [← coe_scalarUnit_pow, ← e]
    congr 1
  have hfun : ((S.row ρ).map fun a => (fun k => (y a.1 : B) ^ k) ^ a.2.val).prod =
      fun k => algebraMap ℂ B (ω p ^ (k * (S.rhs ρ).val)) := by
    funext k
    rw [Pi.list_prod_apply, List.map_map]
    have e1 : ((S.row ρ).map ((fun f : ℕ → B => f k) ∘
        fun a => (fun k => (y a.1 : B) ^ k) ^ a.2.val)) =
        ((S.row ρ).map fun a => (y a.1 : B) ^ a.2.val).map (· ^ k) := by
      rw [List.map_map]
      refine List.map_congr_left fun a _ => ?_
      simp only [Function.comp_apply, Pi.pow_apply]
      rw [← pow_mul, ← pow_mul, mul_comm]
    rw [e1, ← list_prod_pow_comm k _ hpair, hrow, ← map_pow, ← pow_mul, mul_comm]
  have e2 : ((S.row ρ).map fun a => blockElement p (auxValue m x d)
      ((fun k => (y a.1 : B) ^ k) ^ a.2.val)) =
      ((S.row ρ).map fun a => (fun k => (y a.1 : B) ^ k) ^ a.2.val).map (blockHom hp0 hE) := by
    rw [List.map_map]
    rfl
  rw [e2, ← map_list_prod, blockHom_apply, hfun, blockElement_algebraMap,
    spectralSum_pow_eq hp0 (ω_prim hp0) hE]

theorem liftValue_rows (hp : 2 ≤ p) (hr : 2 ≤ r) (hm : m = p * r)
    (hx : LinList.IsSol L x (scalarUnit A r)) (hy : S.IsSol y (scalarUnit B p))
    (ρ : LiftRow L S) :
    (∀ a ∈ liftRow m ρ, ∀ b ∈ liftRow m ρ,
      Commute (liftValue m p x y a.1) (liftValue m p x y b.1)) ∧
    ((liftRow m ρ).map fun a => liftValue m p x y a.1 ^ a.2.val).prod =
      algebraMap ℂ (A ⊗[ℂ] B) (ω m) ^ (liftRhs m ρ).val := by
  have hp0 : 0 < p := by omega
  have hr0 : 0 < r := by omega
  have hpm : p < m := by rw [hm]; nlinarith
  have hrm : r < m := by rw [hm]; nlinarith
  have m1 : 1 ≤ m := by omega
  have hpd : p ∣ m := hm ▸ dvd_mul_right p r
  have h1 : (1 : ZMod m).val = 1 := val_one_of (by omega)
  have hn1 : (-1 : ZMod m).val = m - 1 := val_neg_one_of (by omega)
  have hrv : ((r : ℕ) : ZMod m).val = r := ZMod.val_natCast_of_lt hrm
  have hpv : ((p : ℕ) : ZMod m).val = p := ZMod.val_natCast_of_lt hpm
  have hEm : ∀ d, auxValue m x d ^ m = 1 := fun d =>
    pow_eq_one_of_dvd hpd (auxValue_pow hp0 hr0 hm hx d)
  cases ρ with
  | cons i =>
    have hc := cons_values hp0 hr0 hm hx (getElem_fin_mem L.cons i)
    rw [liftRhs_cons_val hr hrm i]
    simp only [liftRow]
    refine ⟨fun a ha b hb => ?_, ?_⟩
    · obtain ⟨k, -, rfl⟩ := List.mem_map.mp ha
      obtain ⟨k', -, rfl⟩ := List.mem_map.mp hb
      exact (hc.1 k k').map _
    · rw [List.map_map]
      have hmem := getElem_fin_mem L.cons i
      have e : ((consPositions L.cons[i]).map ((fun a => liftValue m p x y a.1 ^ a.2.val) ∘
          fun k => (LiftVar.occ (S := S) i k, (1 : ZMod m)))) =
          (consPositions L.cons[i]).map fun k =>
            Algebra.TensorProduct.includeLeft (S := ℂ) (B := B) (occValue m x L.cons[i] k) := by
        refine List.map_congr_left fun k _ => ?_
        simp only [Function.comp_apply, h1, pow_one]
        rfl
      rw [e]
      generalize L.cons[i] = c at hmem ⊢
      cases c with
      | zero a =>
        simp [consPositions, occValue, LinCons.rhs]
        exact Algebra.TensorProduct.one_def.symm
      | tri a b e c =>
        simp only [consPositions, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
          mul_one, LinCons.rhs, Int.toNat_natCast]
        rw [← map_mul, ← map_mul, ← mul_assoc,
          (cons_values hp0 hr0 hm hx hmem).2.2.2.2 a b e c rfl, AlgHom.commutes, map_pow]
  | occ i k =>
    have hc := cons_values hp0 hr0 hm hx (getElem_fin_mem L.cons i)
    have hYX := hc.2.1 k
    have hE : (occValue m x L.cons[i] k * rootValue m x (consVar L.cons[i] k) ^ (m - 1)) ^ m =
        1 := pow_eq_one_of_dvd hpd (hc.2.2.2.1 k)
    refine ⟨commute_of_pairwise _ (List.pairwise_cons.2 ⟨List.forall_mem_cons.2 ⟨hYX.map _,
      List.forall_mem_singleton.2 (((Commute.refl _).mul_right (hYX.pow_right _)).map _)⟩,
      List.pairwise_pair.2 ((hYX.symm.mul_right ((Commute.refl _).pow_right _)).map _)⟩), ?_⟩
    simp only [liftRow, liftRhs, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, h1, hn1, pow_one, ZMod.val_zero, pow_zero]
    show Algebra.TensorProduct.includeLeft (S := ℂ) (occValue m x L.cons[i] k) *
      (Algebra.TensorProduct.includeLeft (S := ℂ) (rootValue m x (consVar L.cons[i] k)) ^ (m - 1) *
        Algebra.TensorProduct.includeLeft (S := ℂ) (occValue m x L.cons[i] k *
          rootValue m x (consVar L.cons[i] k) ^ (m - 1)) ^ (m - 1)) = 1
    rw [← map_pow, ← map_pow, ← map_mul, ← map_mul, mul_pow_pred_mul m1 hE, map_one]
  | var v =>
    have hX := (rootValue_pow hp0 hr0 hm hx v).1
    refine ⟨commute_of_pairwise _ (List.pairwise_pair.2 (((Commute.refl _).pow_right _).map _)), ?_⟩
    simp only [liftRow, liftRhs, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, hrv, hn1, ZMod.val_zero, pow_zero]
    show Algebra.TensorProduct.includeLeft (S := ℂ) (rootValue m x v) ^ r *
      Algebra.TensorProduct.includeLeft (S := ℂ) (B := B) (rootValue m x v ^ r) ^ (m - 1) = 1
    rw [← map_pow, ← map_pow, ← map_mul, ← pow_succ', Nat.sub_add_cancel m1, ← pow_mul,
      pow_mul', hX, one_pow, map_one]
  | root =>
    refine ⟨commute_of_pairwise _ (List.pairwise_singleton _ _), ?_⟩
    simp only [liftRow, liftRhs, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, h1, hrv, pow_one]
    show Algebra.TensorProduct.includeLeft (S := ℂ) (B := B) (algebraMap ℂ A (ω m ^ r)) = _
    rw [AlgHom.commutes, map_pow]
  | copyPow d u =>
    refine ⟨commute_of_pairwise _ (List.pairwise_singleton _ _), ?_⟩
    simp only [liftRow, liftRhs, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, hpv, ZMod.val_zero, pow_zero]
    exact copy_pow_eq_one hp hr hm hx hy d u dvd_rfl
  | auxPow d =>
    refine ⟨commute_of_pairwise _ (List.pairwise_singleton _ _), ?_⟩
    simp only [liftRow, liftRhs, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, hpv, ZMod.val_zero, pow_zero]
    show Algebra.TensorProduct.includeLeft (S := ℂ) (B := B) (auxValue m x d) ^ p = 1
    rw [← map_pow, auxValue_pow hp0 hr0 hm hx d, map_one]
  | link d u =>
    have hCE : Commute (blockElement p (auxValue m x d) fun k => (y u : B) ^ k)
        (Algebra.TensorProduct.includeLeft (S := ℂ) (auxValue m x d)) :=
      (commute_includeLeft_blockElement (Commute.refl _) _).symm
    refine ⟨commute_of_pairwise _ (List.pairwise_cons.2 ⟨List.forall_mem_cons.2 ⟨hCE,
      List.forall_mem_singleton.2 ((Commute.refl _).mul_right hCE)⟩,
      List.pairwise_pair.2 (hCE.symm.mul_right (Commute.refl _))⟩), ?_⟩
    simp only [liftRow, liftRhs, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, h1, hn1, pow_one, ZMod.val_zero, pow_zero]
    show (blockElement p (auxValue m x d) fun k => (y u : B) ^ k) *
      (Algebra.TensorProduct.includeLeft (S := ℂ) (auxValue m x d) *
        ((blockElement p (auxValue m x d) fun k => (y u : B) ^ k) *
          Algebra.TensorProduct.includeLeft (S := ℂ) (auxValue m x d)) ^ (m - 1)) = 1
    rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel m1, hCE.mul_pow,
      copy_pow_eq_one hp hr hm hx hy d u hpd, ← map_pow, hEm d, map_one, one_mul]
  | copyRow d ρ =>
    have hE := auxValue_pow hp0 hr0 hm hx d
    have : NeZero p := ⟨by omega⟩
    have key : ∀ a ∈ liftRow (L := L) (S := S) m (.copyRow d ρ),
        (∃ z ∈ S.row ρ, a.1 = .copy d z.1) ∨ a.1 = .aux d := by
      intro a ha
      rcases List.mem_append.mp ha with h | h
      · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp h
        exact Or.inl ⟨z, hz, rfl⟩
      · split_ifs at h with hb
        · simp at h
        · rw [List.mem_singleton] at h
          exact Or.inr (by rw [h])
    refine ⟨fun a ha b hb => ?_, ?_⟩
    · rcases key a ha with ⟨z1, hz1, e1⟩ | e1 <;> rcases key b hb with ⟨z2, hz2, e2⟩ | e2 <;>
        rw [e1, e2]
      · exact commute_blockElement hp0 hE fun k _ =>
          (hy.comm_row ρ z1 hz1 z2 hz2).units_val.pow_pow k k
      · exact (commute_includeLeft_blockElement (Commute.refl _) _).symm
      · exact commute_includeLeft_blockElement (Commute.refl _) _
    · have hterm : (((S.row ρ).map fun z => (LiftVar.copy (L := L) d z.1,
          ((z.2.val : ℕ) : ZMod m))).map fun a => liftValue m p x y a.1 ^ a.2.val) =
          (S.row ρ).map fun a => blockElement p (auxValue m x d)
            ((fun k => (y a.1 : B) ^ k) ^ a.2.val) := by
        rw [List.map_map]
        refine List.map_congr_left fun z _ => ?_
        simp only [Function.comp_apply]
        rw [ZMod.val_natCast_of_lt ((ZMod.val_lt _).trans hpm)]
        exact blockElement_pow hp0 hE _ _
      have hrhs : (liftRhs (L := L) (S := S) m (.copyRow d ρ)).val = 0 := by simp [liftRhs]
      rw [hrhs, pow_zero]
      have hprod := copyRow_prod hp hr hm hx hy d ρ
      by_cases hb : S.rhs ρ = 0
      · simp only [liftRow, hb, ite_true, List.append_nil]
        rw [hterm, hprod, hb, ZMod.val_zero, pow_zero, map_one]
      · simp only [liftRow, hb, ite_false, List.map_append, List.prod_append]
        rw [hterm, hprod]
        have hb0 : 0 < (S.rhs ρ).val :=
          Nat.pos_of_ne_zero fun e => hb ((ZMod.val_eq_zero _).mp e)
        have hbm : (S.rhs ρ).val < m := (ZMod.val_lt _).trans hpm
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
        rw [val_neg_natCast hb0 hbm]
        show Algebra.TensorProduct.includeLeft (S := ℂ) (auxValue m x d ^ (S.rhs ρ).val) *
          Algebra.TensorProduct.includeLeft (S := ℂ) (B := B) (auxValue m x d) ^
            (m - (S.rhs ρ).val) = 1
        rw [← map_pow, ← map_mul, ← pow_add, Nat.add_sub_cancel' hbm.le, hEm d, map_one]

theorem liftSystem_algebra_isSol (hp : 2 ≤ p) (hr : 2 ≤ r) (hm : m = p * r)
    (hx : LinList.IsSol L x (scalarUnit A r)) (hy : S.IsSol y (scalarUnit B p)) :
    ∃ X : LiftVar L S → (A ⊗[ℂ] B)ˣ, (liftSystem m L S).IsSol X (scalarUnit (A ⊗[ℂ] B) m) := by
  have hm0 : 0 < m := by rw [hm]; positivity
  have hz : algebraMap ℂ (A ⊗[ℂ] B) (ω m) ^ m = 1 := by
    rw [← map_pow, (ω_prim hm0).pow_eq_one, map_one]
  have h := isSol_of_ring (liftSystem m L S) hm0 (liftValue m p x y) _
    (liftValue_pow hp hr hm hx hy) hz (fun v => (Algebra.commutes _ _).symm)
    (fun ρ a ha b hb => by
      rw [liftSystem_row (L := L) (S := S) hp hr hm ρ] at ha hb
      exact (liftValue_rows hp hr hm hx hy ρ).1 a ha b hb)
    (fun ρ => by
      rw [liftSystem_row (L := L) (S := S) hp hr hm ρ]
      exact (liftValue_rows hp hr hm hx hy ρ).2)
  have e : Units.ofPowEqOne (algebraMap ℂ (A ⊗[ℂ] B) (ω m)) m hz hm0.ne' =
      scalarUnit (A ⊗[ℂ] B) m := Units.ext rfl
  rw [e] at h
  exact ⟨_, h⟩

end Lift

end B0064
