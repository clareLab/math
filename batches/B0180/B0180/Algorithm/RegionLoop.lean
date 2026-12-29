module

public import B0180.Algorithm.RegionTest

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

variable {d n Q base r B : ℕ} [NeZero d] {s : Fin d → Equiv.Perm (Fin n)}
variable {x : Fin n} {F : State → Prop}

def regionCompare := Command.seq (decodeCommand 27 (.var 118) (oldEntry - 1))
  (compareProjection 27 9)

def regionCompareCost (d : ℕ) := 150 + d * 400 + comparisonCost d

def regionCommand := fiberCommand regionTest regionCompare

def regionCost (d n r : ℕ) :=
  fiberCost n ((2 * (c0B d * r) + 1) ^ d) (regionTestCost d r) (regionCompareCost d)

theorem triple_regionCompare (hf : RegionFrame s x r B F)
    (hp : ProjectionInput (cv (latC s x r)) (levC s x r) Q base F)
    (hr : 1 ≤ r) (hq : LatticeBounds d r Q) {j m : ℕ}
    (hm : m < (2 * (c0B d * r) + 1) ^ d) (hj : j < m) :
    Triple Q base regionCompare
      (fun σ => F σ ∧ Slot d 9 (regionVec d r m) σ ∧
        oldEntry.val Q base σ = ((j + 1 : ℕ) : ℤ))
      (fun σ => F σ ∧ IsFlag (σ.arrays 1 74) (regionKey s x r j < regionKey s x r m))
      (regionCompareCost d) := by
  let R := c0B d * r
  let K := kRho d * r
  let l := levC s x r
  have hR : R ≤ K := Nat.mul_le_mul_right _ (by unfold kRho; omega)
  have hKr : r ≤ K := by have := twice_le_orbitMap d r; unfold K; omega
  have hN := (Nat.pow_le_pow_left (show 2 * R + 1 ≤ 2 * K + 1 by omega) d).trans hq.count
  have hrad : 2 * K + 1 ≤ Q := hq.radius
  have hdQ := hq.dim
  let z := regionVec d r m
  let w := regionVec d r j
  let G := fun σ => F σ ∧ Slot d 9 z σ ∧ oldEntry.val Q base σ = ((j + 1 : ℕ) : ℤ)
  have gv : ∀ k, k = 70 ∨ k = 71 → VarStable G k := by
    rintro k hk σ v ⟨h, hs, he⟩
    refine ⟨hf.vars k (by omega) σ v h, varStable_slot _ _ _ σ v hs, ?_⟩
    unfold oldEntry
    rw [Term.val_get, Term.val_var, write_var_ne (by omega), State.write_arrays,
      ite_eq_right (by omega)]
    exact he
  have ga : ArrayStable G 27 := by
    rintro σ i v ⟨h, hs, he⟩
    refine ⟨hf.arrays 27 (by decide) σ i v h, arrayStable_slot (by decide) _ _ _ _ hs, ?_⟩
    unfold oldEntry
    rw [Term.val_get, Term.val_var, State.write_arrays, ite_eq_right (by omega),
      State.write_arrays, ite_eq_right (by omega)]
    exact he
  have dec := triple_decode (R := .var 118) (idx := oldEntry - 1) (ix := j)
    (gv 70 (by decide)) (gv 71 (by decide)) ga (fun σ h => hp.dim σ h.1)
    (fun σ h => Term.val_var_nat (hf.radius σ h.1))
    (fun σ h => by
      have hmq : m < Q := hm.trans_le hN
      rw [Term.val_sub_nat h.2.2 (Term.val_ofNat 1) (by omega) (by omega), Nat.add_sub_cancel])
    (show 2 * R + 1 ≤ Q by omega) (by omega)
  let H := fun σ => (F σ ∧ Slot d 9 z σ) ∧ Slot d 27 w σ
  have ph : ProjectionInput (cv (latC s x r)) l Q base H :=
    ⟨fun σ h => hp.dim σ h.1.1, fun σ h => hp.index σ h.1.1, fun σ h => hp.ys σ h.1.1,
      fun σ h => hp.ps σ h.1.1, fun σ h => hp.den σ h.1.1,
      fun k hk => ((hp.vars k hk).and (varStable_slot _ _ _)).and (varStable_slot _ _ _),
      fun a ha => ((hp.arrays a ha).and (arrayStable_slot (by omega) _)).and
        (arrayStable_slot (by omega) _)⟩
  have hl : l ≤ d := lev_le_d _ _
  have he := elimBound_mono K hl
  have cmp := triple_compareProjection (a := 27) (b := 9) (w := w) (z := z) ph
    (fun _ h => h.2) (fun _ h => h.1.2) ((mem_box.1 (boxVec_mem R j)).trans hR)
    ((mem_box.1 (boxVec_mem R m)).trans hR) (hr.trans hKr)
    (fun i hi => (cl_le_C hi).trans hKr) hl hdQ
    ((Nat.mul_le_mul_left _ (Nat.mul_le_mul he he)).trans hq.elim)
  have load := dec.mono (R' := H) (fun _ h => h)
    (fun _ h => ⟨⟨h.1.1, h.1.2.1⟩, h.2⟩) le_rfl
  refine (load.seq cmp).mono (fun _ h => h) (fun _ h => ⟨h.1.1.1,
    h.2.congr (centerProjection_lt_iff (s := s) (x := x) (r := r))⟩) ?_
  simp only [regionCompareCost, oldEntry, Term.toExpression_sub, Term.toExpression_get,
    Term.toExpression_var, Term.toExpression_ofNat, Expression.length, length_systemCell,
    length_wrapExpression]
  omega

theorem triple_region (hf : RegionFrame s x r B F)
    (hp : ProjectionInput (cv (latC s x r)) (levC s x r) Q base F)
    (hb : Sizes d n Q base) (hr : 1 ≤ r) (hB : c0B d * r ≤ B)
    (hq : LatticeBounds d r Q) (hs : ReductionSizes d B Q) :
    Triple Q base regionCommand F (fun σ => F σ ∧ RegionTable s x r σ) (regionCost d n r) := by
  have he : c0B d * r ≤ kRho d * r := Nat.mul_le_mul_right _ (by unfold kRho; omega)
  have hv : regionCompare.writesVar 120 = false := by decide
  have h51 : regionCompare.writesVar 51 = false := by decide
  have ha : regionCompare.writesArray 24 = false := by decide
  exact triple_fibers (ok := RegionHit s x r) (point := regionPoint s x r)
    (key := regionKey s x r) (S := regionTestCost d r) (T := regionCompareCost d)
    (Z := fun m => Slot d 9 (regionVec d r m)) (test := regionTest)
    (hf.arrays 24 (by decide)) (hf.vars 120 (by decide))
    (fun σ h => val_inputSize (hf.base σ h).1 hb) (by have := hb.q; omega)
    hf.size ((Nat.pow_le_pow_left (by omega) _).trans hq.count) (by decide) (by decide)
    hv h51 ha (fun m _ => triple_regionTest hf hb hB hs hq.four m)
    (fun _ hm _ hj => triple_regionCompare hf hp hr hq hm hj)

end B0180.Ram
