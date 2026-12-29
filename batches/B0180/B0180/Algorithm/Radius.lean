module

public import B0180.Algorithm.ChainLoop
public import B0180.Center.Coords
import Mathlib.Tactic.Linarith

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

variable {d n Q base : ℕ} {s : Fin d → Equiv.Perm (Fin n)}

theorem mem_latC_box {r R : ℕ} {x : Fin n} (hx : DefectFree s x (aB d * r))
    (hR : R ≤ kRho d * r) : ∀ w ∈ box R, (w ∈ latC s x r ↔ orbitMap s x w = x) :=
  fun _ hw => mem_lat_iff s (defectFree_C hx) ((mem_box.1 hw).trans hR)

theorem twice_le_orbitMap (d r : ℕ) : 2 * r ≤ kRho d * r :=
  Nat.mul_le_mul_right _ (by unfold kRho; have := one_le_c0B d; omega)

theorem lt_lev_iff {Λ : AddSubgroup (Fin d → ℤ)} {i r : ℕ} (ho : Out Λ (Wc Λ i)) :
    i < lev Λ r ↔ cl Λ i ≤ r := by
  refine ⟨fun h => (out_of_lt_lev Λ h).2, fun h => ?_⟩
  by_contra! hle
  exact cv_notMem ho (mem_Wc_of_lev_le Λ hle (cv_mem ho) h)

def loadRow (j a k : ℕ) : Command :=
  .loop 70 inputDim (.put a (.var 70) (.get j (.var k * inputDim + .var 70)))

theorem triple_loadRow {F : State → Prop} {j a k i : ℕ} {w : Fin d → ℤ}
    (h70 : VarStable F 70) (ha : ArrayStable F a) (hd : ∀ σ, F σ → inputDim.val Q base σ = d)
    (hi : ∀ σ, F σ → σ.arrays 1 k = i)
    (hw : ∀ σ, F σ → ∀ t : Fin d, σ.arrays (j + 2) (i * d + t.1) = w t)
    (hid : i < d) (hdQ : d * d + d < Q) :
    Triple Q base (loadRow j a k) F (fun σ => F σ ∧ Slot d a w σ) (100 + d * 200) := by
  refine (Triple.loop (N := d) (T := 150) (I := fun u σ => F σ ∧
      ∀ t : Fin d, t.1 < u → σ.arrays (a + 2) t.1 = w t)
    (fun σ h => by rw [hd σ h, Int.toNat_natCast])
    (fun σ h => ⟨h, fun _ h' => absurd h' (Nat.not_lt_zero _)⟩) fun u hu => ?_).mono
    (fun _ h => h) (fun σ h => ⟨h.1, fun t => h.2 t t.2⟩)
    (by simp only [inputDim, Term.toExpression_input, Term.toExpression_ofNat,
      Expression.length, length_systemCell]; omega)
  refine (Triple.put fun σ hσ => ?_).mono (fun _ h => h) (fun _ h => h)
    (by simp [inputDim, Expression.length])
  obtain ⟨τ, ⟨hF, hpart⟩, rfl⟩ := hσ
  have hF' := h70 τ (u : ℤ) hF
  have e70 : (τ.write 1 70 u).arrays 1 70 = u := write_var_self _ _ _
  have := Nat.mul_le_mul_right d hid.le
  have hidx : (Term.var k * inputDim + Term.var 70).val Q base (τ.write 1 70 u) =
      ((i * d + u : ℕ) : ℤ) :=
    Term.val_add_nat (Term.val_mul_nat (Term.val_var_nat (hi _ hF')) (hd _ hF')
      (by omega)) (Term.val_var_nat e70) (by omega)
  rw [Term.val_get_nat j hidx (by omega), Term.val_var, e70, emod_nat (show u < Q by omega)]
  refine ⟨ha _ _ _ hF', fun t ht => ?_⟩
  rw [State.write_arrays]
  rcases Nat.lt_succ_iff_lt_or_eq.1 ht with h | h
  · rw [ite_eq_right (by omega), State.write_arrays, ite_eq_right (by omega)]
    exact hpart t h
  · rw [ite_eq_left ⟨rfl, h⟩, ← h]
    exact hw _ hF' t

def radiusStep : Command :=
  .seq (.seq (loadRow 12 10 86) (normCommand 10))
    (.cond (.lt (.var 87) (.var 72)) .skip (.assign 88 (.var 86 + 1)))

def radiusCommand : Command :=
  .seq (.assign 88 0) (.loop 86 (.var 80) radiusStep)

theorem triple_radius {F : State → Prop} {Λ : AddSubgroup (Fin d → ℤ)} {r R : ℕ}
    (h70 : VarStable F 70) (h72 : VarStable F 72) (h73 : VarStable F 73)
    (h86 : VarStable F 86) (h88 : VarStable F 88) (ha : ArrayStable F 10)
    (hd : ∀ σ, F σ → inputDim.val Q base σ = d) (hl : ∀ σ, F σ → σ.arrays 1 80 = lev Λ R)
    (hr : ∀ σ, F σ → σ.arrays 1 87 = r) (ht : ∀ σ, F σ → RowsTable d 12 (cv Λ) (lev Λ R) σ)
    (hrR : r ≤ R) (hRQ : R ≤ Q) (hdQ : d * d + d < Q) :
    Triple Q base radiusCommand F (fun σ => F σ ∧ σ.arrays 1 88 = lev Λ r)
      (60 + lev Λ R * (350 + d * 450)) := by
  let I := fun i σ => F σ ∧ σ.arrays 1 88 = (min i (lev Λ r) : ℕ)
  have init : Triple Q base (.assign 88 0) F (I 0) 8 := by
    exact Triple.assign fun σ h => ⟨h88 σ _ h, by simp [write_var_self]⟩
  have step : ∀ i < lev Λ R, Triple Q base radiusStep
      (fun σ => ∃ τ, I i τ ∧ σ = τ.write 1 86 i) (I (i + 1)) (300 + d * 450) := by
    intro i hi
    have hi' := hi.trans_le (lev_le_d Λ R)
    obtain ⟨ho, hc⟩ := out_of_lt_lev Λ hi
    let G := fun σ => I i σ ∧ σ.arrays 1 86 = i
    have gv : ∀ k, VarStable F k → k ≠ 88 → k ≠ 86 → VarStable G k :=
      fun k hk h1 h2 => (hk.and (varStable_var h1 _)).and (varStable_var h2 _)
    have ga : ArrayStable G 10 :=
      (ha.and (arrayStable_var _ _ _)).and (arrayStable_var _ _ _)
    have load := triple_loadRow (j := 12) (w := cv Λ i)
      (gv 70 h70 (by decide) (by decide)) ga (fun σ h => hd σ h.1.1)
      (fun _ h => h.2) (fun σ h => ht σ h.1.1 i hi) hi' hdQ
    have norm := triple_norm (w := cv Λ i)
      ((gv 70 h70 (by decide) (by decide)).and (varStable_slot 10 (cv Λ i) 70))
      ((gv 72 h72 (by decide) (by decide)).and (varStable_slot 10 _ 72))
      ((gv 73 h73 (by decide) (by decide)).and (varStable_slot 10 _ 73))
      (fun σ h => hd σ h.1.1.1) (fun _ h => h.2)
      (fun t => by
        rw [Int.abs_eq_natAbs]
        exact_mod_cast (natAbs_le_nrm (cv Λ i) t).trans (hc.trans hRQ)) (by omega)
    have test : Triple Q base
        (.cond (.lt (.var 87) (.var 72)) .skip (.assign 88 (.var 86 + 1)))
        (fun σ => (G σ ∧ Slot d 10 (cv Λ i) σ) ∧ σ.arrays 1 72 = (nrm (cv Λ i) : ℤ))
        (I (i + 1)) 100 := by
      refine (Triple.cond (Triple.skip.mono (fun σ h => ?_) (fun _ h => h) le_rfl)
        (Triple.assign fun σ h => ?_)).mono
        (fun _ h => h) (fun _ h => h) (by simp [Expression.length])
      · obtain ⟨⟨⟨⟨⟨hf, he⟩, -⟩, -⟩, hn⟩, hlt⟩ := h
        rw [Term.val_lt, Term.val_var, Term.val_var, hr σ hf, hn] at hlt
        have hle : lev Λ r ≤ i := le_of_not_gt fun h' => by
          have hcl : nrm (cv Λ i) ≤ r := (lt_lev_iff ho).1 h'
          have := lt_of_ite_ne hlt
          omega
        exact ⟨hf, by rw [he, min_eq_right hle, min_eq_right (by omega)]⟩
      · obtain ⟨⟨⟨⟨⟨hf, -⟩, he⟩, -⟩, hn⟩, hlt⟩ := h
        rw [Term.val_lt, Term.val_var, Term.val_var, hr σ hf, hn] at hlt
        have hle : i + 1 ≤ lev Λ r := (lt_lev_iff ho).2 (by
          change nrm (cv Λ i) ≤ r
          have := not_lt_of_ite_eq hlt
          omega)
        refine ⟨h88 σ _ hf, ?_⟩
        rw [write_var_self, min_eq_left hle]
        exact Term.val_add_nat (Term.val_var_nat he) (Term.val_ofNat 1) (by omega)
    refine ((load.seq norm).seq test).mono (fun σ h => ?_) (fun _ h => h) (by omega)
    obtain ⟨τ, ⟨hf, he⟩, rfl⟩ := h
    exact ⟨⟨h86 τ _ hf, (write_var_ne (by decide) _).trans he⟩, write_var_self _ _ _⟩
  have loop := Triple.loop (k := 86) (e := .var 80) (P := I 0) (I := I)
    (fun σ h => by rw [Term.val_var, hl σ h.1, Int.toNat_natCast]) (fun _ h => h) step
  refine (init.seq loop).mono (fun _ h => h) (fun σ h => ⟨h.1, ?_⟩) ?_
  · rw [h.2, min_eq_right (lev_mono Λ hrR)]
  · simp only [Term.toExpression_var, Expression.length]
    have := Nat.mul_le_mul_left (lev Λ R) (show 47 + (300 + d * 450) ≤ 350 + d * 450 by omega)
    omega

end B0180.Ram
