module

public import B0180.Algorithm.HeightTest

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

variable {d n Q base R : ℕ} {s : Fin d → Equiv.Perm (Fin n)} {F : State → Prop}

theorem ScanFrame.withVar (hf : ScanFrame F) {k : ℕ} (hk : 94 < k) (v : ℤ) :
    ScanFrame (fun σ => F σ ∧ σ.arrays 1 k = v) :=
  ⟨hf.v70.and (varStable_var (by omega) v), hf.v71.and (varStable_var (by omega) v),
    hf.v72.and (varStable_var (by omega) v), hf.v73.and (varStable_var (by omega) v),
    hf.v74.and (varStable_var (by omega) v), hf.v75.and (varStable_var (by omega) v),
    hf.v91.and (varStable_var (by omega) v), hf.v92.and (varStable_var (by omega) v),
    hf.v93.and (varStable_var (by omega) v), hf.v94.and (varStable_var (by omega) v),
    hf.a9.and (arrayStable_var _ _ _), hf.a11.and (arrayStable_var _ _ _)⟩

def selectCommand (test : Command) :=
  Command.seq (scanCommand test) (decodeCommand 9 (.var 90) (.var 92))

def selectCost (d R T : ℕ) :=
  200 + (2 * R + 1) ^ d * (T + 800 + d * 1400) + d * 400

theorem triple_select {P : (Fin d → ℤ) → Prop} {T : ℕ} {test : Command}
    (hf : ScanFrame F) (hd : ∀ σ, F σ → inputDim.val Q base σ = d)
    (hR : ∀ σ, F σ → σ.arrays 1 90 = R)
    (hN : ∀ σ, F σ → σ.arrays 1 95 = ((2 * R + 1) ^ d : ℕ))
    (htest : ∀ w ∈ box R, Triple Q base test (fun σ => F σ ∧ Slot d 9 w σ)
      (fun σ => F σ ∧ Slot d 9 w σ ∧ IsFlag (σ.arrays 1 96) (P w)) T)
    (hs : TestSafe test) (hRQ : 2 * R + 1 ≤ Q) (hdQ : d < Q) (hex : ∃ w ∈ box R, P w) :
    Triple Q base (selectCommand test) F
      (fun σ => F σ ∧ Slot d 9 (minNormLex P) σ) (selectCost d R T) := by
  have scan := triple_scan hf hd hR hN htest hs hRQ hdQ
  have dec : Triple Q base (decodeCommand 9 (.var 90) (.var 92))
      (fun σ => F σ ∧ ScanResult P R (σ.arrays 1 91) (σ.arrays 1 92) (σ.arrays 1 93))
      (fun σ => F σ ∧ Slot d 9 (minNormLex P) σ) (100 + d * 400) := by
    intro σ h
    rcases h.2 with ⟨-, hn⟩ | ⟨-, j, -, hj, -, -, he⟩
    · obtain ⟨w, hw, hp⟩ := hex
      exact absurd hp (hn w hw)
    · let G := fun τ => F τ ∧ τ.arrays 1 92 = j
      have decode := triple_decode (F := G) (a := 9) (idx := .var 92) (R := .var 90)
        (hf.v70.and (varStable_var (by decide) _))
        (hf.v71.and (varStable_var (by decide) _)) (hf.a9.and (arrayStable_var _ _ _))
        (fun τ ht => hd τ ht.1) (fun τ ht => Term.val_var_nat (hR τ ht.1))
        (fun τ ht => Term.val_var_nat ht.2) hRQ hdQ
      obtain ⟨⟨hf', hsl⟩, hc⟩ := decode σ ⟨h.1, hj⟩
      rw [he]
      exact ⟨⟨hf'.1, hsl⟩, hc.trans (by
        simp only [Term.toExpression_var, Expression.length]
        omega)⟩
  exact (scan.seq dec).mono (fun _ h => h) (fun _ h => h) (by unfold selectCost; omega)

def heightEquality : Command :=
  .seq heightTest (.assign 96 (.eq (.var 96) (.var 97)))

def heightSearch : Command :=
  .seq (minimumCommand heightTest) (selectCommand heightEquality)

def heightSearchCost (d R : ℕ) :=
  100 + (2 * R + 1) ^ d * (heightTestCost d R + 300 + d * 400) +
    selectCost d R (heightTestCost d R + 30)

variable [NeZero d] {Λ : AddSubgroup (Fin d → ℤ)} {x : Fin n} {i : ℕ}

theorem triple_heightSearch (hf : ScanFrame F) (h97 : VarStable F 97)
    (hg : HeightFrame s Λ x i F) (hb : Sizes d n Q base)
    (ho : Out Λ (Wc Λ i)) (hR : R = heightRadius Λ i) (h4 : 4 ≤ Q)
    (h90 : ∀ σ, F σ → σ.arrays 1 90 = R)
    (h95 : ∀ σ, F σ → σ.arrays 1 95 = ((2 * R + 1) ^ d : ℕ))
    (hm : ∀ w ∈ box R, (w ∈ Λ ↔ orbitMap s x w = x))
    (hRQ : 2 * R + 1 ≤ Q) (hdQ : d * d + d < Q)
    (hQ : 2 * (elimBound R i * elimBound R i) ≤ Q) :
    Triple Q base heightSearch F
      (fun σ => (F σ ∧ σ.arrays 1 97 = heightNum Λ i) ∧ Slot d 9 (hv Λ i) σ)
      (heightSearchCost d R) := by
  have hcl : cl Λ i ≤ R := by
    rw [hR]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have hp := (one_le_cl Λ ho).trans hcl
  have rows : ∀ m < i + 1, nrm (cv Λ m) ≤ R :=
    fun m h => (cl_mono Λ (show m ≤ i by omega) ho).trans hcl
  have test := fun w hw => triple_heightTest hg hb ho h4 hp (by omega) rows hdQ hQ
    (mem_box.1 hw) (hm w hw)
  have hd := fun σ h => val_inputDim (hg.base σ h).1 hb
  have safe : heightTest.writesVar 97 = false := by decide
  let G := fun σ => F σ ∧ σ.arrays 1 97 = heightNum Λ i
  have first := (triple_minimum (g := heightValue Λ i) (test := heightTest)
    (T := heightTestCost d R) hf h97 hd h90 h95
    (fun w hw => (test w hw).mono (fun _ h => h) (fun _ h => ⟨h.1, h.2.2⟩) le_rfl)
    safe hRQ (by omega)).mono (R' := G) (fun _ h => h) (fun σ h =>
      ⟨h.1, heightNum_eq_of_minimum ho (by rw [← hR]; exact h.2)⟩) le_rfl
  let P := fun w => heightValue Λ i w = heightNum Λ i ∧ nrm w ≤ heightRadius Λ i
  have eqtest : ∀ w ∈ box R, Triple Q base heightEquality (fun σ => G σ ∧ Slot d 9 w σ)
      (fun σ => G σ ∧ Slot d 9 w σ ∧ IsFlag (σ.arrays 1 96) (P w))
      (heightTestCost d R + 30) := by
    intro w hw
    have h1 : Triple Q base heightTest (fun σ => G σ ∧ Slot d 9 w σ)
        (fun σ => G σ ∧ Slot d 9 w σ ∧ σ.arrays 1 96 = heightValue Λ i w)
        (heightTestCost d R) := by
      intro σ h
      obtain ⟨⟨hf', hw', he⟩, hc⟩ := test w hw σ ⟨h.1.1, h.2⟩
      exact ⟨⟨⟨hf', (Command.exec_var_eq heightTest 97 safe σ).trans h.1.2⟩, hw', he⟩, hc⟩
    refine (h1.seq (Triple.assign fun σ h => ?_)).mono
      (fun _ h => h) (fun _ h => h) (by simp [Expression.length])
    refine ⟨⟨hg.v96 σ _ h.1.1, (write_var_ne (by decide) _).trans h.1.2⟩,
      varStable_slot 9 w 96 σ _ h.2.1, ?_⟩
    rw [write_var_self, Term.val_eq, Term.val_var, Term.val_var, h.2.2, h.1.2]
    exact (isFlag_ite _).congr ⟨fun e => ⟨e, (mem_box.1 hw).trans hR.le⟩, And.left⟩
  have hex : ∃ w ∈ box R, P w :=
    ⟨hv Λ i, mem_box.2 ((hv_spec ho).2.2.trans hR.ge), heightValue_hv ho, (hv_spec ho).2.2⟩
  have hs : TestSafe heightEquality := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide
  have second := triple_select (hf.withVar (k := 97) (by decide) (heightNum Λ i))
    (fun σ h => hd σ h.1) (fun σ h => h90 σ h.1) (fun σ h => h95 σ h.1)
    eqtest hs hRQ (by omega) hex
  refine (first.seq second).mono (fun _ h => h) (fun σ h => ⟨h.1, ?_⟩) le_rfl
  rw [hv_eq_min_heightValue ho]
  exact h.2

end B0180.Ram
