module

public import B0055.ClassicalCase
public import B0055.Contraction

@[expose] public section

namespace B0055

open Finset Function Statements Labelling

open scoped Classical

def StructureStatement (E C : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (P : (Fin n → ZMod p) → UnitAddCircle)
    (T : (Fin E → Fin n → ZMod p) → ZMod p) (N : ℕ),
    IsNonclassicalPoly E P → (∀ h x, cubeDiff P h x = toCircle p (T h)) →
    DecompOn (Set.univ : Set (Fin n → ZMod p)) univ T N →
    ∃ (L : Finset (Module.Dual (ZMod p) (Fin n → ZMod p))) (m : ℕ)
      (Q : Fin m → BinomialTerm (Fin n → ZMod p)) (z : Fin m → ℤ)
      (Lo : (Fin n → ZMod p) → UnitAddCircle),
      L.card ≤ polyBound C N ∧ m ≤ polyBound C N ∧
      (∀ j, (Q j).IsValid p ∧ (Q j).degreeBound p = E) ∧ IsNonclassicalPoly (E - 1) Lo ∧
      ∀ x ∈ kernel L, P x = Lo x + ∑ j, z j • (Q j).toFun p x

theorem StructureStatement.mono {E C C' : ℕ} (h : StructureStatement E C) (hC : C ≤ C') :
    StructureStatement E C' := by
  intro p _ n P T N hP hT hTd
  obtain ⟨L, m, Q, z, Lo, hL, hm, hQ, hLo, hPx⟩ := h p n P T N hP hT hTd
  exact ⟨L, m, Q, z, Lo, hL.trans (polyBound_mono hC le_rfl), hm.trans (polyBound_mono hC le_rfl),
    hQ, hLo, hPx⟩

theorem Statements.IsNonclassicalPoly.comp_hom {V V' G : Type} [AddCommGroup V]
    [AddCommGroup V'] [AddCommGroup G] {D : ℕ} {P : V' → G} (hP : IsNonclassicalPoly D P)
    (L : V →+ V') : IsNonclassicalPoly D (fun x => P (L x)) := fun h x => by
  rw [cubeDiff_comp_hom]
  exact hP _ _

theorem sum_mem_kernel {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    {L : Finset (Module.Dual K V)} {k : ℕ} {h : Fin k → V} (hh : ∀ i, h i ∈ kernel L)
    (x : V) (hx : x ∈ kernel L) (S : Finset (Fin k)) : x + ∑ i ∈ S, h i ∈ kernel L := by
  intro ℓ hℓ
  rw [map_add, map_sum, hx ℓ hℓ, zero_add]
  exact sum_eq_zero fun i _ => hh i ℓ hℓ

theorem card_filter_val_lt (r p : ℕ) :
    (univ.filter fun i : Fin (r + p) => (i : ℕ) < p).card = p := by
  have : (univ.filter fun i : Fin (r + p) => (i : ℕ) < p) =
      univ.map (Fin.castLEEmb (by omega : p ≤ r + p)) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_map, Fin.castLEEmb_apply]
    constructor
    · intro hi
      exact ⟨⟨i, hi⟩, Fin.ext rfl⟩
    · rintro ⟨j, -, rfl⟩
      exact j.isLt
  rw [this, card_map, card_univ, Fintype.card_fin]

theorem exists_structure (D : ℕ) : ∃ C : ℕ, ∀ E, 1 ≤ E → E ≤ D → StructureStatement E C := by
  induction D with
  | zero => exact ⟨0, fun E h1 h2 => absurd h2 (by omega)⟩
  | succ D ih =>
    obtain ⟨C, hC⟩ := ih
    obtain ⟨Ccl, hCcl⟩ := exists_classical_terms D
    obtain ⟨Cct, hCct⟩ := exists_contraction (D + 1)
    let CA := C * (1 + Cct) ^ C + Cct * C
    let K := (D + 2) ^ (2 ^ (D + 1))
    let CN := 1 + (CA * K + CA + K)
    let CB := Ccl * (1 + CN) ^ Ccl + CN * Ccl
    refine ⟨C + Cct + CA + CB + Ccl, fun E h1 h2 => ?_⟩
    rcases Nat.lt_or_ge E (D + 1) with hlt | hge
    · exact (hC E h1 (by omega)).mono (by omega)
    have hE : E = D + 1 := by omega
    intro p hpf n P T N hP hT hTd
    have hp2 := hpf.out.two_le
    rcases Nat.lt_or_ge E p with hsmall | hlarge
    · obtain ⟨L, m, Q, z, Lo, -, hL, hm, hQ, hLo, hPx⟩ := hCcl p n E hE P T ∅ N hP hT
        (hTd.anti (Set.subset_univ _)) fun h _ A hA _ => by
          have := card_le_univ A
          rw [Fintype.card_fin] at this
          omega
      rw [card_empty, zero_add] at hL
      exact ⟨L, m, Q, z, Lo, hL.trans (polyBound_mono (by omega) le_rfl),
        hm.trans (polyBound_mono (by omega) le_rfl), hQ, hLo, hPx⟩
    obtain ⟨r, rfl⟩ : ∃ r, E = r + p := ⟨E - p, by omega⟩
    have hrD : r + 1 ≤ D := by omega
    have hTm := isMultilinearOn_of_toCircle hT
    have hTs := isSymmetricOn_of_toCircle hT
    obtain ⟨L₁, -, hL₁, hT'd⟩ := hCct p r (by omega) (Fin n → ZMod p) T ∅ N hTm hTs
      (hTd.anti (Set.subset_univ _))
    rw [card_empty, zero_add] at hL₁
    obtain ⟨π₁, -, hπ₁0, hπ₁id, -⟩ := exists_projection (K := ZMod p) L₁
    have hπ₁W : ∀ x, π₁ x ∈ kernel L₁ := fun x ℓ hℓ => hπ₁0 ℓ hℓ x
    let P₁ : (Fin n → ZMod p) → UnitAddCircle := fun x => p • P (π₁ x)
    let T₁ : (Fin (r + 1) → Fin n → ZMod p) → ZMod p :=
      fun h => -T ((fun i => π₁ (h i)) ∘ contractionIndex p r)
    have hP₁ : IsNonclassicalPoly (r + 1) P₁ := by
      have := (hP.nsmul_prime (p := p)).comp_hom π₁.toAddMonoidHom
      rwa [show r + p - (p - 1) = r + 1 by omega] at this
    have hT₁ : ∀ h x, cubeDiff P₁ h x = toCircle p (T₁ h) := by
      intro h x
      have hc : cubeDiff P₁ h x = cubeDiff (fun y => p • P y) (fun i => π₁ (h i)) (π₁ x) :=
        cubeDiff_comp_hom π₁.toAddMonoidHom (fun y => p • P y) h x
      rw [hc, ← Fin.cons_self_tail (q := fun i => π₁ (h i)), cubeDiff_nsmul_cons hP,
        ← cubeDiff_comp_equiv P _ (finCongr (Nat.add_comm r p)),
        ← comp_contractionIndex (p := p) (fun i => π₁ (h i)), hT,
        show T₁ h = -T ((fun i => π₁ (h i)) ∘ contractionIndex p r) from rfl, toCircle_neg]
    have hT₁d : DecompOn (Set.univ : Set (Fin n → ZMod p)) univ T₁ (polyBound Cct N) :=
      ((hT'd.comp_linear π₁ fun x _ => hπ₁W x).const_mul (-1)).congr fun h _ => by
        simp [T₁, Function.comp_def]
    obtain ⟨L₂, m₂, Q₂, z₂, Lo₂, hL₂, hm₂, hQ₂, hLo₂, hP₁x⟩ :=
      hC (r + 1) (by omega) hrD p n P₁ T₁ (polyBound Cct N) hP₁ hT₁ hT₁d
    simp only [Nat.add_sub_cancel] at hLo₂
    have hbud : ∀ j, (Q₂ j).divPrime.degreeBound p = r + p := by
      intro j
      rw [BinomialTerm.degreeBound_divPrime _ (hQ₂ j).1, (hQ₂ j).2]
      omega
    let P₂ : (Fin n → ZMod p) → UnitAddCircle :=
      fun x => P x - ∑ j, z₂ j • (Q₂ j).divPrime.toFun p x
    let T₂ : (Fin (r + p) → Fin n → ZMod p) → ZMod p := fun h =>
      T h - ∑ j, (z₂ j : ZMod p) * binomialTopForm p (Q₂ j).R (Q₂ j).s (Q₂ j).m h
    have hP₂ : IsNonclassicalPoly (r + p) P₂ := hP.sub (IsNonclassicalPoly.sum univ fun j _ => by
      have := (hQ₂ j).1.divPrime.isNonclassicalPoly
      rw [hbud j] at this
      exact this.zsmul (z₂ j))
    have hT₂ : ∀ h x, cubeDiff P₂ h x = toCircle p (T₂ h) := by
      intro h x
      show cubeDiff (fun x => P x - ∑ j, z₂ j • (Q₂ j).divPrime.toFun p x) h x = _
      rw [cubeDiff_eq_mixedDiff, mixedDiff_sub, mixedDiff_sum, ← cubeDiff_eq_mixedDiff, hT]
      have hj : ∀ j ∈ univ, mixedDiff (fun x => z₂ j • (Q₂ j).divPrime.toFun p x) h univ x =
          toCircle p ((z₂ j : ZMod p) * binomialTopForm p (Q₂ j).R (Q₂ j).s (Q₂ j).m h) := by
        intro j _
        rw [mixedDiff_zsmul, ← cubeDiff_eq_mixedDiff,
          (hQ₂ j).1.divPrime.cubeDiff_eq (hbud j) h x, toCircle_intCast_mul]
        rfl
      rw [sum_congr rfl hj, ← toCircle_sum, ← toCircle_sub]
    have hK : (r + p + 1) ^ (2 ^ (r + p)) = K := by
      simp only [K]
      rw [hE]
    have hT₂d : DecompOn (Set.univ : Set (Fin n → ZMod p)) univ T₂ (N + m₂ * K) := by
      have hs := DecompOn.sum (univ : Finset (Fin m₂)) fun j _ =>
        ((hQ₂ j).1.divPrime.decompOn (hbud j)).const_mul (-(z₂ j : ZMod p))
      rw [card_univ, Fintype.card_fin, hK] at hs
      refine (hTd.add hs).congr fun h _ => ?_
      simp [T₂, sub_eq_add_neg, neg_mul, BinomialTerm.divPrime]
    have hcl₂ : ∀ h : Fin (r + p) → Fin n → ZMod p, (∀ i, h i ∈ kernel (L₁ ∪ L₂)) →
        ∀ A : Finset (Fin (r + p)), A.card = p → (∀ i ∈ A, ∀ j ∈ A, h i = h j) → T₂ h = 0 := by
      intro h hh A hA hconst
      have hT₂s := isSymmetricOn_of_toCircle hT₂
      let P₀ := univ.filter fun i : Fin (r + p) => (i : ℕ) < p
      have hP₀ : P₀.card = p := card_filter_val_lt r p
      have e₁ : {i // i ∈ P₀} ≃ {i // i ∈ A} := Fintype.equivOfCardEq (by
        rw [Fintype.card_coe, Fintype.card_coe, hP₀, hA])
      have e₂ : {i // i ∉ P₀} ≃ {i // i ∉ A} := Fintype.equivOfCardEq (by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, Fintype.card_coe,
          Fintype.card_coe, hP₀, hA])
      let σ : Equiv.Perm (Fin (r + p)) := Equiv.subtypeCongr e₁ e₂
      have hσ : ∀ i ∈ P₀, σ i ∈ A := by
        intro i hi
        have : σ i = e₁ ⟨i, hi⟩ := by simp [σ, Equiv.subtypeCongr, hi]
        rw [this]
        exact (e₁ ⟨i, hi⟩).2
      have hsym : T₂ (h ∘ σ) = T₂ h := hT₂s σ (fun i hi => absurd (mem_univ i) hi) h
      choose c hc using fun j : Fin (r + 1) => contractionIndex_surjective (p := p) (r := r) j
      let h'' : Fin (r + 1) → Fin n → ZMod p := fun j => h (σ (c j))
      have hcomp : h ∘ σ = h'' ∘ contractionIndex p r := by
        funext i
        simp only [comp_apply, h'']
        by_cases hi : (i : ℕ) < p
        · have hci : ((c (contractionIndex p r i)) : ℕ) < p := by
            rw [← contractionIndex_eq_zero_iff, hc, contractionIndex_eq_zero_iff]
            exact hi
          exact hconst _ (hσ _ (by simp [P₀, hi])) _ (hσ _ (by simp [P₀, hci]))
        · exact congrArg (fun j => h (σ j)) (contractionIndex_injOn hi (hc _).symm)
      have hh'' : ∀ j, h'' j ∈ kernel (L₁ ∪ L₂) := fun j => hh _
      have hz : ∀ y ∈ kernel (L₁ ∪ L₂), p • P₂ y = Lo₂ y := by
        intro y hy
        have hy1 : y ∈ kernel L₁ := kernel_anti subset_union_left hy
        have hy2 : y ∈ kernel L₂ := kernel_anti subset_union_right hy
        have h1 : p • P y = P₁ y := by
          show p • P y = p • P (π₁ y)
          rw [hπ₁id y hy1]
        have h2 := hP₁x y hy2
        simp only [P₂, smul_sub, smul_sum]
        rw [h1, h2]
        have h3 : ∀ j, p • z₂ j • (Q₂ j).divPrime.toFun p y = z₂ j • (Q₂ j).toFun p y := by
          intro j
          rw [smul_comm, BinomialTerm.nsmul_toFun_divPrime]
        simp only [h3]
        abel
      have hzero : cubeDiff (fun y => p • P₂ y) h'' 0 = 0 := by
        rw [cubeDiff_congr h'' 0 fun S => hz _ (sum_mem_kernel hh'' 0 (fun ℓ _ => map_zero ℓ) S)]
        exact hLo₂ h'' 0
      have htc : toCircle p (T₂ (h'' ∘ contractionIndex p r)) =
          -cubeDiff (fun y => p • P₂ y) h'' 0 := by
        rw [← hT₂ _ 0, comp_contractionIndex, cubeDiff_comp_equiv]
        conv_rhs => rw [← Fin.cons_self_tail (q := h''), cubeDiff_nsmul_cons hP₂]
        rw [neg_neg]
      rw [← hsym, hcomp, ← toCircle_eq_zero_iff, htc, hzero, neg_zero]
    obtain ⟨L₃, m₃, Q₃, z₃, Lo₃, hL₀₃, hL₃, hm₃, hQ₃, hLo₃, hP₂x⟩ :=
      hCcl p n (r + p) hE P₂ T₂ (L₁ ∪ L₂) (N + m₂ * K) hP₂ hT₂ (hT₂d.anti (Set.subset_univ _))
        hcl₂
    have hA : polyBound C (polyBound Cct N) ≤ polyBound CA N := polyBound_comp le_rfl
    have hN₂ : N + m₂ * K ≤ polyBound CN N :=
      polyBound_add (by unfold polyBound; rw [pow_one, one_mul]; omega : N ≤ polyBound 1 N)
        (polyBound_mul (hm₂.trans hA) (le_polyBound_const K N))
    have hB : polyBound Ccl (N + m₂ * K) ≤ polyBound CB N :=
      (polyBound_mono le_rfl hN₂).trans (polyBound_comp le_rfl)
    refine ⟨L₃, m₂ + m₃, Fin.append (fun j => (Q₂ j).divPrime) Q₃, Fin.append z₂ z₃, Lo₃,
      ?_, ?_, fun j => ?_, hLo₃, fun x hx => ?_⟩
    · have h3 : L₃.card ≤ polyBound (Cct + CA + CB) N := by
        have hu := card_union_le L₁ L₂
        have h4 : L₁.card + L₂.card + polyBound CB N ≤ polyBound (Cct + CA + CB) N :=
          polyBound_add (polyBound_add hL₁ (hL₂.trans hA)) le_rfl
        omega
      exact h3.trans (polyBound_mono (by omega) le_rfl)
    · have := polyBound_add (hm₂.trans hA) (hm₃.trans hB)
      exact this.trans (polyBound_mono (by omega) le_rfl)
    · induction j using Fin.addCases with
      | left j =>
        rw [Fin.append_left]
        exact ⟨(hQ₂ j).1.divPrime, hbud j⟩
      | right j =>
        rw [Fin.append_right]
        exact hQ₃ j
    · rw [Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right]
      have hx3 := hP₂x x hx
      simp only [P₂] at hx3
      calc P x = (P x - ∑ j, z₂ j • (Q₂ j).divPrime.toFun p x) +
            ∑ j, z₂ j • (Q₂ j).divPrime.toFun p x := by abel
        _ = _ := by rw [hx3]; abel

end B0055
