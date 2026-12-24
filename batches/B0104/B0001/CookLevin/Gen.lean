module

public import B0001.CookLevin.Tableau
public import B0001.TM2.RegisterProg
public import B0001.CookLevin.SatNP

@[expose] public section

noncomputable section

namespace B0001.CL

open Turing Computability B0001.Statements.PNP B0001.Statements.Logic Classical

attribute [local instance] Turing.FinTM2.kFin Turing.FinTM2.ΛFin Turing.FinTM2.σFin
  Turing.FinTM2.Γk₀Fin

section Layout

variable (tm : FinTM2)

def NC : ℕ := Fintype.card (Option tm.Λ × tm.σ)

def idxC (lv : Option tm.Λ × tm.σ) : ℕ := (Fintype.equivFin (Option tm.Λ × tm.σ) lv : ℕ)

def nK : ℕ := Fintype.card tm.K

def kpos (k : tm.K) : ℕ := (Fintype.equivFin tm.K k : ℕ)

def vlist (k : tm.K) : List (Option (tm.Γ k)) := (vset tm k).toList

def NV : ℕ := Finset.univ.sup fun k => (vset tm k).card

def idxV (k : tm.K) (a : Option (tm.Γ k)) : ℕ := (vlist tm k).idxOf a

def cK : ℕ := nK tm * NV tm

def cOff (k : tm.K) (a : Option (tm.Γ k)) : ℕ := NC tm + kpos tm k * NV tm + idxV tm k a

def Wd (H : ℕ) : ℕ := NC tm + H * cK tm

def ν (H : ℕ) : D tm → ℕ
  | .ctrl r lv => r * Wd tm H + idxC tm lv
  | .cell r k i a => r * Wd tm H + i * cK tm + cOff tm k a

theorem idxC_lt (lv : Option tm.Λ × tm.σ) : idxC tm lv < NC tm := (Fintype.equivFin _ lv).isLt

theorem idxC_inj {lv lv' : Option tm.Λ × tm.σ} (h : idxC tm lv = idxC tm lv') : lv = lv' :=
  (Fintype.equivFin _).injective (Fin.ext h)

theorem kpos_lt (k : tm.K) : kpos tm k < nK tm := (Fintype.equivFin _ k).isLt

theorem kpos_inj {k k' : tm.K} (h : kpos tm k = kpos tm k') : k = k' :=
  (Fintype.equivFin _).injective (Fin.ext h)

theorem idxV_lt {k : tm.K} {a : Option (tm.Γ k)} (ha : a ∈ vset tm k) : idxV tm k a < NV tm := by
  have h1 : idxV tm k a < (vlist tm k).length :=
    List.idxOf_lt_length_iff.2 (by simpa [vlist] using ha)
  have h2 : (vlist tm k).length ≤ NV tm := by
    simp only [vlist, Finset.length_toList, NV]
    exact Finset.le_sup (f := fun k => (vset tm k).card) (Finset.mem_univ k)
  omega

theorem idxV_inj {k : tm.K} {a a' : Option (tm.Γ k)} (ha : a ∈ vset tm k) (ha' : a' ∈ vset tm k)
    (h : idxV tm k a = idxV tm k a') : a = a' := by
  have h1 : a ∈ vlist tm k := by simpa [vlist] using ha
  have h2 : a' ∈ vlist tm k := by simpa [vlist] using ha'
  have := congrArg (fun j => (vlist tm k)[j]?) h
  simp only [idxV] at this
  simp_all

def okD (H : ℕ) : D tm → Prop
  | .ctrl _ _ => True
  | .cell _ k i a => i < H ∧ a ∈ vset tm k

theorem in_row (H : ℕ) : ∀ d, okD tm H d →
    (match d with | .ctrl _ lv => idxC tm lv | .cell _ k i a => i * cK tm + cOff tm k a) < Wd tm H
  | .ctrl _ lv, _ => by have := idxC_lt tm lv; simp only [Wd]; omega
  | .cell _ k i a, ⟨hi, ha⟩ => by
      have h1 := idxV_lt tm ha
      have h2 := kpos_lt tm k
      have h3 : kpos tm k * NV tm + idxV tm k a < cK tm := by
        simp only [cK]
        calc kpos tm k * NV tm + idxV tm k a < kpos tm k * NV tm + NV tm := by omega
          _ = (kpos tm k + 1) * NV tm := by ring
          _ ≤ nK tm * NV tm := Nat.mul_le_mul_right _ h2
      have h4 : i * cK tm + cK tm ≤ H * cK tm := by
        calc i * cK tm + cK tm = (i + 1) * cK tm := by ring
          _ ≤ H * cK tm := Nat.mul_le_mul_right _ hi
      simp only [cOff, Wd]; omega

theorem div_mod_row {W r r' a a' : ℕ} (ha : a < W) (ha' : a' < W) (h : r * W + a = r' * W + a') :
    r = r' ∧ a = a' := by
  have hW : 0 < W := by omega
  have e1 : (r * W + a) / W = r := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hW, Nat.div_eq_of_lt ha, Nat.zero_add]
  have e2 : (r' * W + a') / W = r' := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hW, Nat.div_eq_of_lt ha', Nat.zero_add]
  simp_all

theorem ν_inj (H : ℕ) {d d' : D tm} (hd : okD tm H d) (hd' : okD tm H d')
    (h : ν tm H d = ν tm H d') : d = d' := by
  cases d with
  | ctrl r lv =>
      cases d' with
      | ctrl r' lv' =>
          have := div_mod_row (in_row tm H _ hd) (in_row tm H _ hd') h
          simp only at this
          rw [this.1, idxC_inj tm this.2]
      | cell r' k' i' a' =>
          have := div_mod_row (in_row tm H _ hd) (in_row tm H _ hd')
            (by simpa [ν, Nat.add_assoc] using h)
          have h1 := idxC_lt tm lv
          simp only [cOff] at this
          omega
  | cell r k i a =>
      cases d' with
      | ctrl r' lv' =>
          have := div_mod_row (in_row tm H _ hd) (in_row tm H _ hd')
            (by simpa [ν, Nat.add_assoc] using h)
          have h1 := idxC_lt tm lv'
          simp only [cOff] at this
          omega
      | cell r' k' i' a' =>
          have := div_mod_row (in_row tm H _ hd) (in_row tm H _ hd')
            (by simpa [ν, Nat.add_assoc] using h)
          obtain ⟨hi, ha⟩ := hd
          obtain ⟨hi', ha'⟩ := hd'
          obtain ⟨hr, ho⟩ := this
          simp only [cOff] at ho
          have hv := idxV_lt tm ha
          have hv' := idxV_lt tm ha'
          have hk := kpos_lt tm k
          have hk' := kpos_lt tm k'
          have hNV : 0 < NV tm := by omega
          have hb : kpos tm k * NV tm + idxV tm k a < cK tm := by
            simp only [cK]
            calc kpos tm k * NV tm + idxV tm k a < (kpos tm k + 1) * NV tm := by nlinarith
              _ ≤ nK tm * NV tm := Nat.mul_le_mul_right _ hk
          have hb' : kpos tm k' * NV tm + idxV tm k' a' < cK tm := by
            simp only [cK]
            calc kpos tm k' * NV tm + idxV tm k' a' < (kpos tm k' + 1) * NV tm := by nlinarith
              _ ≤ nK tm * NV tm := Nat.mul_le_mul_right _ hk'
          have hii := div_mod_row hb hb' (by omega : i * cK tm + (kpos tm k * NV tm + idxV tm k a) =
            i' * cK tm + (kpos tm k' * NV tm + idxV tm k' a'))
          obtain ⟨hii, hkv⟩ := hii
          have hkk := div_mod_row hv hv' hkv
          obtain ⟨hkp, hvv⟩ := hkk
          have hkeq : k = k' := kpos_inj tm hkp
          subst hr hii hkeq
          rw [idxV_inj tm ha ha' hvv]

end Layout

section Range

variable (tm : FinTM2)

theorem wtop_len (θ : Win tm) (k : tm.K) : (wtop tm θ k).length ≤ dep tm := by
  have := List.length_filterMap_le id (List.ofFn fun i : Fin (dep tm) => (θ.2 k i).val)
  simpa [wtop, List.reduceOption] using this

theorem wtop_vals (θ : Win tm) (k : tm.K) : ∀ a ∈ wtop tm θ k, a ∈ vals tm k := by
  intro a ha
  simp only [wtop, List.reduceOption, List.mem_filterMap, id_eq, List.mem_ofFn] at ha
  obtain ⟨o, ⟨i, rfl⟩, ho⟩ := ha
  have hm := (θ.2 k i).prop
  rw [ho] at hm
  simpa [vset] using hm

theorem pushes_le (l : tm.Λ) : TMComp.pushes (tm.m l) ≤ TMComp.maxPush tm :=
  @Finset.le_sup ℕ tm.Λ _ _ (@Finset.univ tm.Λ tm.ΛFin) (fun l => TMComp.pushes (tm.m l)) l
    (@Finset.mem_univ tm.Λ tm.ΛFin l)

theorem eff_len (θ : Win tm) (k : tm.K) : ((eff tm θ).stk k).length ≤ slack tm := by
  obtain ⟨⟨l, v⟩, f⟩ := θ
  cases l with
  | none =>
      have := wtop_len tm ((none, v), f) k
      simp only [eff, slack]; omega
  | some l =>
      have h1 := TMComp.stepAux_len (tm.m l) v (wtop tm ((some l, v), f)) k
      have h2 := wtop_len tm ((some l, v), f) k
      have h3 := pushes_le tm l
      simp only [eff, slack]; omega

theorem eff_vals (θ : Win tm) (k : tm.K) : ∀ a ∈ (eff tm θ).stk k, a ∈ vals tm k := by
  obtain ⟨⟨l, v⟩, f⟩ := θ
  cases l with
  | none => exact wtop_vals tm _ k
  | some l =>
      exact stepAux_good tm l (tm.m l) TM2.stmts₁_self v _ (fun k a ha => wtop_vals tm _ k a ha) k

theorem eff_cell_mem (θ : Win tm) (k : tm.K) (i : ℕ) : ((eff tm θ).stk k)[i]? ∈ vset tm k := by
  cases h : ((eff tm θ).stk k)[i]? with
  | none => simp [vset]
  | some a => simp [vset, eff_vals tm θ k a (List.mem_of_getElem? h)]

end Range

section RangeV

variable {V : List Bool × List Bool → Bool}
  (M : TM2ComputableInPolyTime (encodingProd (encodingList Bool) (encodingList Bool)).encode
    encodingBoolBool.encode V) (q : Polynomial ℕ)

theorem none_mem (k : M.tm.K) : (none : Option (M.tm.Γ k)) ∈ vset M.tm k := by simp [vset]

theorem inA_mem (b : Bool ⊕ Bool) : some (inA M b) ∈ vset M.tm M.tm.k₀ := by
  simp [vset, mem_vals_input]

theorem theTab_ok (x : List Bool) :
    ∀ c ∈ theTab M q x, ∀ l ∈ c, okD M.tm (HH M q x) l.1 := by
  have hsl := slack_le M q x
  have hdl := dep_le M q x
  intro c hc l hl
  simp only [theTab, tab, List.mem_append] at hc
  rcases hc with ((hI | hD) | hT) | hF
  · simp only [initCl, List.mem_append, List.mem_singleton, List.mem_flatMap, List.mem_range] at hI
    rcases hI with (rfl | ⟨i, hi, hc⟩) | ⟨k, -, hc⟩
    · simp at hl; subst hl; trivial
    · split_ifs at hc with h1 h2
      · simp only [List.mem_singleton] at hc; subst hc
        simp only [List.mem_singleton] at hl; subst hl
        exact ⟨hi, inA_mem M _⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl | rfl
          · exact ⟨hi, none_mem M _⟩
          · exact ⟨hi, inA_mem M _⟩
          · exact ⟨hi, inA_mem M _⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl
          · exact ⟨hi, none_mem M _⟩
          · refine ⟨?_, none_mem M _⟩
            simp only [HH]; omega
      · simp only [List.mem_singleton] at hc; subst hc
        simp only [List.mem_singleton] at hl; subst hl
        exact ⟨hi, none_mem M _⟩
    · split_ifs at hc with hk
      · simp at hc
      · simp only [List.mem_map, List.mem_range] at hc
        obtain ⟨i, hi, rfl⟩ := hc
        simp only [List.mem_singleton] at hl; subst hl
        exact ⟨hi, none_mem M _⟩
  · simp only [boundaryCl, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
      decide_eq_true_eq] at hD
    obtain ⟨r, -, k, -, i, ⟨hi, -⟩, rfl⟩ := hD
    simp only [List.mem_singleton] at hl; subst hl
    exact ⟨hi, none_mem M _⟩
  · simp only [List.mem_flatMap, List.mem_range] at hT
    obtain ⟨r, -, θ, -, hc⟩ := hT
    obtain ⟨tl, rfl, htl⟩ := trans_mem M.tm hc
    rcases List.mem_append.1 hl with hl | hl
    · simp only [hyps, List.mem_cons, List.mem_flatMap, List.mem_map, List.mem_finRange,
        true_and] at hl
      rcases hl with rfl | ⟨k, -, i, rfl⟩
      · trivial
      · exact ⟨by have := i.isLt; omega, (θ.2 k i).prop⟩
    · have hR := fun k => eff_len M.tm θ k
      rcases htl with rfl | ⟨k, i, hi, rfl⟩ | ⟨k, i, a, hle, hiH, ha, rfl⟩
      · simp at hl; subst hl; trivial
      · simp only [List.mem_singleton] at hl; subst hl
        exact ⟨by have := hR k; omega, eff_cell_mem M.tm θ k i⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl
        · refine ⟨?_, ha⟩
          simp only [slack] at hiH hsl ⊢; omega
        · exact ⟨by omega, ha⟩
  · simp only [finalCl, List.mem_append, List.mem_map, List.mem_filter, Finset.mem_toList,
      Finset.mem_univ, true_and, decide_eq_true_eq, List.mem_flatMap, List.mem_range] at hF
    rcases hF with ⟨lv, -, rfl⟩ | ⟨k, -, i, hi, a, ⟨ha, -⟩, rfl⟩
    · simp only [List.mem_singleton] at hl; subst hl; trivial
    · simp only [List.mem_singleton] at hl; subst hl
      exact ⟨hi, ha⟩

theorem sat_tab (x : List Bool) :
    Sat (rename (ν M.tm (HH M q x)) (theTab M q x)) ↔ ∃ α, GHolds α (theTab M q x) :=
  sat_rename _ _ fun c hc l hl c' hc' l' hl' h =>
    ν_inj M.tm _ (theTab_ok M q x c hc l hl) (theTab_ok M q x c' hc' l' hl') h

theorem satLang_enc (φ : CNF) : SATLang (encCNF φ) ↔ Sat φ := by
  constructor
  · intro h
    obtain ⟨w, -, hw⟩ := (SatNP.sat_iff_chk _).1 h
    rw [SatNP.chk_encCNF] at hw
    exact ⟨_, (SatNP.cnfB_iff w φ).1 hw⟩
  · intro h
    exact ⟨φ, rfl, h⟩

theorem reduction_iff (x : List Bool) :
    (∃ w : List Bool, w.length ≤ q.eval x.length ∧ V (x, w) = true) ↔
      SATLang (encCNF (rename (ν M.tm (HH M q x)) (theTab M q x))) := by
  rw [satLang_enc, sat_tab, tab_iff]
  rfl

end RangeV

end B0001.CL
