module

public import B0180.Algorithm.StripScan
import Mathlib.Tactic.Linarith

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

variable {d Q base : ℕ} {G : State → Prop}

def flagTerm : Term := .get 48 (.var 132 * inputDim + .var 70)

def tileCoord : Command :=
  .seq (.cond flagTerm (.assign 136 0)
      (.assign 136 ((.get 9 (.var 70) - .get 44 (.var 70)) / .var 144)))
    (.seq (.put 42 (.var 70) (.get 44 (.var 70) + .var 136 * .var 144))
      (.seq (.assign 137 (.get 44 (.var 70) + .var 136 * .var 144 + .var 144 - 1))
        (.cond (.lt (.get 45 (.var 70) - 1) (.var 137)) (.put 43 (.var 70) (.get 45 (.var 70) - 1))
          (.put 43 (.var 70) (.var 137)))))

def tileStep : Command :=
  .seq (.loop 70 inputDim tileCoord) (.seq (.put 42 (.var 146) 0) (.put 43 (.var 146) (.var 145)))

def PivFlags (i : ℕ) (Pv : Finset (Fin d)) (σ : State) : Prop :=
  ∀ t : Fin d, σ.arrays 50 (i * d + t.1) = if t ∈ Pv then 1 else 0

def tileShift (Pv : Finset (Fin d)) (cl : ℕ) (lo z : Fin d → ℤ) (t : Fin d) : ℤ :=
  if t ∈ Pv then 0 else (z t - lo t) / cl

def tileLo (Pv : Finset (Fin d)) (cl : ℕ) (lo z : Fin d → ℤ) : Fin d → ℤ :=
  fun t => lo t + tileShift Pv cl lo z t * cl

def tileHi (Pv : Finset (Fin d)) (cl : ℕ) (lo up z : Fin d → ℤ) : Fin d → ℤ :=
  fun t => min (up t - 1) (lo t + tileShift Pv cl lo z t * cl + cl - 1)

structure TileInput (G : State → Prop) (i : ℕ) (Pv : Finset (Fin d)) (cl : ℕ) (p : Fin d)
    (tc : ℤ) (lo up z : Fin d → ℤ) (Q base : ℕ) : Prop where
  dim : ∀ σ, G σ → inputDim.val Q base σ = d
  level : ∀ σ, G σ → σ.arrays 1 132 = i
  flags : ∀ σ, G σ → PivFlags i Pv σ
  length : ∀ σ, G σ → σ.arrays 1 144 = cl
  pivot : ∀ σ, G σ → σ.arrays 1 146 = p.1
  top : ∀ σ, G σ → σ.arrays 1 145 = tc
  lower : ∀ σ, G σ → Slot d 44 lo σ
  upper : ∀ σ, G σ → Slot d 45 up σ
  point : ∀ σ, G σ → Slot d 9 z σ
  vars : ∀ k, k = 70 ∨ k = 136 ∨ k = 137 → VarStable G k
  arrays : ∀ a, a = 42 ∨ a = 43 → ArrayStable G a

theorem abs_tileShift_le {Pv : Finset (Fin d)} {cl : ℕ} {lo z : Fin d → ℤ} {V : ℤ} (t : Fin d)
    (hl : |lo t| ≤ V) (hz : |z t| ≤ V) : |tileShift Pv cl lo z t| ≤ 2 * V := by
  unfold tileShift
  split_ifs
  · simp only [abs_zero]
    have := abs_nonneg (lo t)
    linarith
  · refine (Int.abs_ediv_le_abs _ _).trans ?_
    refine (abs_sub _ _).trans ?_
    linarith

theorem Triple.cond_prop {P R : State → Prop} {e : Term} {a b : Command} {C : Prop} [Decidable C]
    {T : ℕ} (he : ∀ σ, P σ → e.val Q base σ = if C then 1 else 0)
    (h₁ : C → Triple Q base a P R T) (h₂ : ¬ C → Triple Q base b P R T) :
    Triple Q base (.cond e a b) P R (e.toExpression.length + 2 + T) := by
  refine (Triple.cond (T₁ := T) (T₂ := T) (fun σ h => ?_) (fun σ h => ?_)).mono (fun _ h => h)
    (fun _ h => h) (by rw [max_self])
  · have hv := h.2
    rw [he σ h.1] at hv
    by_cases hc : C
    · exact h₁ hc σ h.1
    · rw [ite_eq_right hc] at hv
      exact absurd rfl hv
  · have hv := h.2
    rw [he σ h.1] at hv
    by_cases hc : C
    · rw [ite_eq_left hc] at hv
      exact absurd hv one_ne_zero
    · exact h₂ hc σ h.1

theorem triple_tileStep {i cl : ℕ} {Pv : Finset (Fin d)} {p : Fin d} {tc : ℤ}
    {lo up z : Fin d → ℤ} {V : ℕ} (hg : TileInput G i Pv cl p tc lo up z Q base)
    (hdQ : d < Q) (hiQ : i * d + d ≤ Q) (hcl : 1 ≤ cl) (hclV : cl ≤ V)
    (hb : ∀ t, |lo t| ≤ V ∧ |up t| ≤ V ∧ |z t| ≤ V) (hV : 8 * V * V ≤ Q) (hV1 : 1 ≤ V) :
    Triple Q base tileStep G (fun σ => G σ ∧
      Slot d 42 (Function.update (tileLo Pv cl lo z) p 0) σ ∧
      Slot d 43 (Function.update (tileHi Pv cl lo up z) p tc) σ) (200 + d * 900) := by
  have hQ8 : (8 : ℤ) * V * V ≤ Q := by exact_mod_cast hV
  have hV0 : (1 : ℤ) ≤ V := by exact_mod_cast hV1
  have hc1 : (1 : ℤ) ≤ cl := by exact_mod_cast hcl
  have hcV : (cl : ℤ) ≤ V := by exact_mod_cast hclV
  let I := fun m σ => G σ ∧ ∀ t : Fin d, t.1 < m →
    σ.arrays 44 t.1 = tileLo Pv cl lo z t ∧ σ.arrays 45 t.1 = tileHi Pv cl lo up z t
  have stI : ∀ m k, (k = 70 ∨ k = 136 ∨ k = 137) → VarStable (I m) k := by
    intro m k hk σ v h
    refine ⟨hg.vars k hk σ v h.1, fun t ht => ?_⟩
    rw [State.write_arrays, ite_eq_right (by omega), State.write_arrays, ite_eq_right (by omega)]
    exact h.2 t ht
  have step : ∀ m < d, Triple Q base tileCoord (fun σ => ∃ τ, I m τ ∧ σ = τ.write 1 70 m)
      (I (m + 1)) 800 := by
    intro m hm
    let t : Fin d := ⟨m, hm⟩
    obtain ⟨hlt, hut, hzt⟩ := hb t
    obtain ⟨k, hkdef⟩ : ∃ k, tileShift Pv cl lo z t = k := ⟨_, rfl⟩
    have hk := abs_tileShift_le (Pv := Pv) (cl := cl) t hlt hzt
    rw [hkdef] at hk
    obtain ⟨l1, l2⟩ := abs_le.1 hlt
    obtain ⟨u1, u2⟩ := abs_le.1 hut
    obtain ⟨z1, z2⟩ := abs_le.1 hzt
    obtain ⟨k1, k2⟩ := abs_le.1 hk
    have c0 : (0 : ℤ) ≤ cl := by omega
    have p1 : k * cl ≤ 2 * V * cl := mul_le_mul_of_nonneg_right k2 c0
    have p2 : -(2 * V) * cl ≤ k * cl := mul_le_mul_of_nonneg_right k1 c0
    have p3 : 2 * (V : ℤ) * cl ≤ 2 * V * V :=
      mul_le_mul_of_nonneg_left hcV (by positivity)
    have p4 : (V : ℤ) ≤ V * V := le_mul_of_one_le_right (by positivity) hV0
    have p5 : -(2 * (V : ℤ)) * cl = -(2 * V * cl) := by ring
    have m1 : |k * cl| ≤ Q := abs_le.2 ⟨by linarith, by linarith⟩
    have m2 : |lo t + k * cl| ≤ Q := abs_le.2 ⟨by linarith, by linarith⟩
    have m3 : |lo t + k * cl + cl| ≤ Q := abs_le.2 ⟨by linarith, by linarith⟩
    have m4 : |lo t + k * cl + cl - 1| ≤ Q := abs_le.2 ⟨by linarith, by linarith⟩
    have m5 : |up t - 1| ≤ Q := abs_le.2 ⟨by linarith, by linarith⟩
    have m6 : |z t - lo t| ≤ Q := abs_le.2 ⟨by linarith, by linarith⟩
    let J := fun σ => I m σ ∧ σ.arrays 1 70 = (m : ℤ)
    have rd : ∀ {a : ℕ} {w : Fin d → ℤ}, (∀ σ, G σ → Slot d a w σ) → ∀ σ, J σ →
        (Term.get a (.var 70)).val Q base σ = w t :=
      fun hs σ h => val_get_slot (hs σ h.1.1) h.2 hdQ
    have hlen : ∀ σ, J σ → (Term.var 144).val Q base σ = (cl : ℤ) :=
      fun σ h => hg.length σ h.1.1
    have idx : ∀ σ, J σ → ((Term.var 70).val Q base σ % Q).toNat = m := by
      intro σ h
      rw [Term.val_var, h.2]
      exact emod_nat (hm.trans hdQ)
    have hflag : ∀ σ, J σ → flagTerm.val Q base σ = if t ∈ Pv then 1 else 0 := by
      intro σ h
      have e1 := Term.val_mul_nat (Term.val_var_nat (hg.level σ h.1.1)) (hg.dim σ h.1.1)
        (show i * d ≤ Q by omega)
      have e2 := Term.val_add_nat e1 (Term.val_var_nat (x := m) h.2) (show i * d + m ≤ Q by omega)
      exact (Term.val_get_nat 48 e2 (by omega)).trans (hg.flags σ h.1.1 t)
    let J1 := fun σ => J σ ∧ σ.arrays 1 136 = k
    have a : Triple Q base (.cond flagTerm (.assign 136 0)
        (.assign 136 ((.get 9 (.var 70) - .get 44 (.var 70)) / .var 144))) J J1 300 := by
      refine (Triple.cond_prop (T := 100) hflag (fun hc => ?_) (fun hc => ?_)).mono
        (fun _ h => h) (fun _ h => h) (by decide)
      · refine (Triple.assign fun σ h => ⟨⟨stI m 136 (by omega) σ _ h.1,
          (write_var_ne (by decide) _).trans h.2⟩, ?_⟩).mono (fun _ h => h) (fun _ h => h)
          (by decide)
        rw [write_var_self]
        change ((0 : ℕ) : ℤ) = k
        rw [← hkdef]
        unfold tileShift
        rw [ite_eq_left hc]
        rfl
      · refine (Triple.assign fun σ h => ⟨⟨stI m 136 (by omega) σ _ h.1,
          (write_var_ne (by decide) _).trans h.2⟩, ?_⟩).mono (fun _ h => h) (fun _ h => h)
          (by decide)
        rw [write_var_self, Term.val_div, val_sub_int (rd hg.point σ h) (rd hg.lower σ h) m6,
          hlen σ h, Term.divisor_of_ne (by omega)]
        rw [← hkdef]
        unfold tileShift
        rw [ite_eq_right hc]
    have rk : ∀ σ, J1 σ → (Term.var 136).val Q base σ = k := fun σ h => h.2
    have v1 : ∀ σ, J1 σ →
        (Term.get 44 (.var 70) + .var 136 * .var 144).val Q base σ = lo t + k * cl :=
      fun σ h => val_add_int (rd hg.lower σ h.1) (val_mul_int (rk σ h) (hlen σ h.1) m1) m2
    let J2 := fun σ => J1 σ ∧ σ.arrays 44 m = tileLo Pv cl lo z t
    have b : Triple Q base (.put 42 (.var 70) (.get 44 (.var 70) + .var 136 * .var 144)) J1 J2
        150 := by
      refine (Triple.put fun σ h => ?_).mono (fun _ h => h) (fun _ h => h) (by decide)
      rw [idx σ h.1, v1 σ h]
      refine ⟨⟨⟨⟨hg.arrays 42 (Or.inl rfl) σ _ _ h.1.1.1, fun t' ht' => ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · rw [State.write_arrays, ite_eq_right (by omega)]
        exact h.1.1.2 t' ht'
      · exact (arrayStable_var _ _ 42 σ _ _ h.1.2)
      · exact (arrayStable_var _ _ 42 σ _ _ h.2)
      · rw [State.write_arrays, ite_eq_left ⟨rfl, rfl⟩]
        unfold tileLo
        rw [hkdef]
    have stJ2 : VarStable J2 137 := by
      intro σ v h
      exact ⟨⟨⟨stI m 137 (by omega) σ v h.1.1.1, (write_var_ne (by decide) _).trans h.1.1.2⟩,
        (write_var_ne (by decide) _).trans h.1.2⟩, by
          rw [State.write_arrays, ite_eq_right (by omega)]
          exact h.2⟩
    let J3 := fun σ => J2 σ ∧ σ.arrays 1 137 = lo t + k * cl + cl - 1
    have c : Triple Q base (.assign 137 (.get 44 (.var 70) + .var 136 * .var 144 + .var 144 - 1))
        J2 J3 150 := by
      refine (Triple.assign fun σ h => ⟨stJ2 σ _ h, ?_⟩).mono (fun _ h => h) (fun _ h => h)
        (by decide)
      rw [write_var_self, val_sub_int (val_add_int (v1 σ h.1) (hlen σ h.1.1) m3)
        (Term.val_ofNat 1) (by rw [Nat.cast_one]; exact m4), Nat.cast_one]
    have fin : ∀ σ (v : ℤ), J2 σ → v = min (up t - 1) (lo t + k * cl + cl - 1) →
        I (m + 1) (σ.write (43 + 2) m v) := by
      intro σ v h hv
      refine ⟨hg.arrays 43 (Or.inr rfl) σ _ _ h.1.1.1.1, fun t' ht' => ?_⟩
      rw [State.write_arrays, State.write_arrays]
      rcases Nat.lt_succ_iff_lt_or_eq.1 ht' with h' | h'
      · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        exact h.1.1.1.2 t' h'
      · have et : t' = t := Fin.ext h'
        subst et
        rw [ite_eq_right (by omega), ite_eq_left ⟨rfl, rfl⟩]
        refine ⟨h.2, ?_⟩
        rw [hv]
        unfold tileHi
        rw [hkdef]
    have rup : ∀ σ, J3 σ → (Term.get 45 (.var 70) - 1).val Q base σ = up t - 1 := by
      intro σ h
      rw [val_sub_int (rd hg.upper σ h.1.1.1) (Term.val_ofNat 1) (by rw [Nat.cast_one]; exact m5),
        Nat.cast_one]
    have d' : Triple Q base (.cond (.lt (.get 45 (.var 70) - 1) (.var 137))
        (.put 43 (.var 70) (.get 45 (.var 70) - 1)) (.put 43 (.var 70) (.var 137))) J3 (I (m + 1))
        150 := by
      have r137 : ∀ σ, J3 σ → (Term.var 137).val Q base σ = lo t + k * cl + cl - 1 :=
        fun σ h => h.2
      refine (Triple.cond_lt (T := 80) rup r137 (fun h1 => ?_) (fun h1 => ?_)).mono
        (fun _ h => h) (fun _ h => h) (by decide)
      · refine (Triple.put fun σ h => ?_).mono (fun _ h => h) (fun _ h => h) (by decide)
        rw [idx σ h.1.1.1, rup σ h]
        exact fin σ _ h.1 (min_eq_left h1.le).symm
      · refine (Triple.put fun σ h => ?_).mono (fun _ h => h) (fun _ h => h) (by decide)
        rw [idx σ h.1.1.1, r137 σ h]
        exact fin σ _ h.1 (min_eq_right (not_lt.1 h1)).symm
    refine ((a.seq (b.seq (c.seq d'))).mono (fun σ h => ?_) (fun _ h => h) (by decide))
    obtain ⟨τ, hτ, rfl⟩ := h
    exact ⟨stI m 70 (by omega) τ _ hτ, write_var_self _ _ _⟩
  have loop := Triple.loop (Q := Q) (base := base) (k := 70) (e := inputDim) (N := d)
    (P := G) (I := I) (T := 800) (b := tileCoord)
    (fun σ h => by rw [hg.dim σ h, Int.toNat_natCast])
    (fun σ h => ⟨h, fun _ h' => absurd h' (Nat.not_lt_zero _)⟩) step
  have hp : ∀ σ, G σ → ((Term.var 146).val Q base σ % Q).toNat = p.1 := by
    intro σ h
    rw [Term.val_var, hg.pivot σ h]
    exact emod_nat (p.2.trans hdQ)
  let L := fun σ => G σ ∧ Slot d 42 (Function.update (tileLo Pv cl lo z) p 0) σ ∧
    Slot d 43 (tileHi Pv cl lo up z) σ
  have p1 : Triple Q base (.put 42 (.var 146) 0) (I d) L 40 := by
    refine (Triple.put fun σ h => ?_).mono (fun _ h => h) (fun _ h => h) (by decide)
    rw [hp σ h.1, Term.val_ofNat, Nat.cast_zero]
    exact ⟨hg.arrays 42 (Or.inl rfl) σ _ _ h.1, slot_update (fun t => (h.2 t t.2).1) p 0,
      arrayStable_slot (by decide) _ σ _ _ (fun t => (h.2 t t.2).2)⟩
  have p2 : Triple Q base (.put 43 (.var 146) (.var 145)) L (fun σ => G σ ∧
      Slot d 42 (Function.update (tileLo Pv cl lo z) p 0) σ ∧
      Slot d 43 (Function.update (tileHi Pv cl lo up z) p tc) σ) 40 := by
    refine (Triple.put fun σ h => ?_).mono (fun _ h => h) (fun _ h => h) (by decide)
    rw [hp σ h.1, Term.val_var, hg.top σ h.1]
    exact ⟨hg.arrays 43 (Or.inr rfl) σ _ _ h.1, arrayStable_slot (by decide) _ σ _ _ h.2.1,
      slot_update h.2.2 p tc⟩
  refine (loop.seq (p1.seq p2)).mono (fun _ h => h) (fun _ h => h) ?_
  simp only [inputDim, Term.toExpression_input, Term.toExpression_ofNat, Expression.length,
    length_systemCell]
  omega

end B0180.Ram
