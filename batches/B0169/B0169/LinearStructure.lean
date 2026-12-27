module

public import B0055.StructureTheorem
public import B0169.BinomialSumTopForm
public import B0169.LinearClassicalCase
public import B0169.LinearContraction

@[expose] public section

namespace B0169

open Finset Function B0055 B0055.Statements B0169.FixedLength Labelling

open scoped Classical

def StructureBound (D : ℕ) (A B : ℕ → ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (P : (Fin n → ZMod p) → UnitAddCircle)
    (T : (Fin D → Fin n → ZMod p) → ZMod p) (N : ℕ),
    IsNonclassicalPoly D P → (∀ h x, cubeDiff P h x = toCircle p (T h)) →
    DecompOn (Set.univ : Set (Fin n → ZMod p)) univ T N →
    ∃ (L : Finset (Module.Dual (ZMod p) (Fin n → ZMod p))) (Φ : BinomialSum (Fin n → ZMod p))
      (Lo : (Fin n → ZMod p) → UnitAddCircle),
      L.card ≤ A N ∧ Φ.k ≤ B N ∧ Φ.IsValid p D ∧ IsNonclassicalPoly (D - 1) Lo ∧
      ∀ x ∈ kernel L, P x = Lo x + Φ.toFun p x

theorem StructureBound.mono {D : ℕ} {A B A' B' : ℕ → ℕ} (h : StructureBound D A B)
    (hA : ∀ N, A N ≤ A' N) (hB : ∀ N, B N ≤ B' N) : StructureBound D A' B' := by
  intro p _ n P T N hP hT hTd
  obtain ⟨L, Φ, Lo, hL, hΦ, hv, hLo, hPx⟩ := h p n P T N hP hT hTd
  exact ⟨L, Φ, Lo, hL.trans (hA N), hΦ.trans (hB N), hv, hLo, hPx⟩

def BinomialSum.empty (V : Type) : BinomialSum V :=
  ⟨0, fun i => i.elim0, fun i => i.elim0, 0, fun j => j.elim0, fun j => j.elim0,
    fun j => j.elim0⟩

theorem BinomialSum.toFun_empty {p : ℕ} {V : Type} [AddCommGroup V] (x : V) :
    (BinomialSum.empty V).toFun p x = 0 :=
  Finset.sum_eq_zero fun j _ => j.elim0

theorem BinomialSum.isValid_empty {p : ℕ} {V : Type} [AddCommGroup V] (D : ℕ) :
    (BinomialSum.empty V).IsValid p D :=
  ⟨fun i => i.elim0, fun i => i.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0⟩

theorem structureBound_one : StructureBound 1 (fun _ => 0) (fun _ => 0) := by
  intro p _ n P T N hP hT hTd
  obtain ⟨ι, _, t, -, ht, hTe⟩ := hTd
  have hι : IsEmpty ι := ⟨fun a => by
    have h1 := (ht a).1.part.card_le
    have h2 := (ht a).2
    rw [card_univ, Fintype.card_fin] at h1
    omega⟩
  have hT0 : ∀ h, T h = 0 := fun h => by
    rw [hTe h fun _ => Set.mem_univ _]
    simp
  refine ⟨∅, BinomialSum.empty _, P, le_rfl, le_rfl, BinomialSum.isValid_empty 1, fun h x => ?_,
    fun x _ => by rw [BinomialSum.toFun_empty, add_zero]⟩
  rw [hT, hT0, toCircle_zero]

theorem structureBound_step {D : ℕ} (hD : 2 ≤ D) {f : ℕ → ℕ}
    (hH : SymmetrisedProductsBound D f) (hf : Monotone f) {a b : ℕ → ℕ → ℕ}
    (hlow : ∀ e, 1 ≤ e → e < D → StructureBound e (a e) (b e)) (A B : ℕ → ℕ)
    (hA₁ : ∀ N, f N ≤ A N) (hB₁ : ∀ N, f N ≤ B N)
    (hA₂ : ∀ N e, 1 ≤ e → e < D →
      f N + a e (2 ^ D * f N) + f (N + 2 ^ D * b e (2 ^ D * f N)) ≤ A N)
    (hB₂ : ∀ N e, 1 ≤ e → e < D →
      b e (2 ^ D * f N) + f (N + 2 ^ D * b e (2 ^ D * f N)) ≤ B N) :
    StructureBound D A B := by
  intro p hpf n P T N hP hT hTd
  have hp2 := hpf.out.two_le
  rcases Nat.lt_or_ge D p with hsmall | hlarge
  · obtain ⟨L, Φ, Lo, -, hc, hv, hLo, hPx⟩ := exists_classical_binomialSum hH hf (by omega) P T
      ∅ N hP hT (hTd.anti (Set.subset_univ _)) fun h _ A hA _ => by
        have := card_le_univ A
        rw [Fintype.card_fin] at this
        omega
    rw [card_empty, zero_add] at hc
    exact ⟨L, Φ, Lo, (by omega : L.card ≤ f N).trans (hA₁ N),
      (by omega : Φ.k ≤ f N).trans (hB₁ N), hv, hLo, hPx⟩
  obtain ⟨r, rfl⟩ : ∃ r, D = r + p := ⟨D - p, by omega⟩
  have hTm := isMultilinearOn_of_toCircle hT
  have hTs := isSymmetricOn_of_toCircle hT
  obtain ⟨L₁, Λ, hΛf, g, c, -, hc₁, hg, hTeq⟩ := exists_decomposition_of_bound hH hf none
    (fun _ h => absurd h (by simp)) T ∅ N hTm hTs (fun _ h => absurd h (by simp))
    (hTd.anti (Set.subset_univ _))
  rw [card_empty, zero_add] at hc₁
  have hT'd := decompOn_contraction T L₁ g c
    (fun x => ⟨(hg x).1, (hg x).2.1, (hg x).2.2.1, (hg x).2.2.2.1⟩) hTeq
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
  have hT₁d : DecompOn (Set.univ : Set (Fin n → ZMod p)) univ T₁ (2 ^ (r + p) * f N) :=
    (((hT'd.comp_linear π₁ fun x _ => hπ₁W x).const_mul (-1)).congr fun h _ => by
      simp [T₁, Function.comp_def]).mono (Nat.mul_le_mul_left _ (by omega))
  obtain ⟨L₂, Φ₂, Lo₂, hL₂, hk₂, hv₂, hLo₂, hP₁x⟩ :=
    hlow (r + 1) (by omega) (by omega) p n P₁ T₁ (2 ^ (r + p) * f N) hP₁ hT₁ hT₁d
  simp only [Nat.add_sub_cancel] at hLo₂
  have hv₂' : Φ₂.divPrime.IsValid p (r + p) := by
    have := hv₂.divPrime
    rwa [show r + 1 + (p - 1) = r + p by omega] at this
  obtain ⟨TΦ, hTΦ, hTΦd⟩ := hv₂'.exists_topForm (by omega)
  let P₂ : (Fin n → ZMod p) → UnitAddCircle := fun x => P x - Φ₂.divPrime.toFun p x
  let T₂ : (Fin (r + p) → Fin n → ZMod p) → ZMod p := fun h => T h - TΦ h
  have hP₂ : IsNonclassicalPoly (r + p) P₂ := hP.sub hv₂'.isNonclassicalPoly
  have hT₂ : ∀ h x, cubeDiff P₂ h x = toCircle p (T₂ h) := by
    intro h x
    show cubeDiff (fun x => P x - Φ₂.divPrime.toFun p x) h x = _
    rw [cubeDiff_eq_mixedDiff, mixedDiff_sub, ← cubeDiff_eq_mixedDiff, ← cubeDiff_eq_mixedDiff,
      hT, hTΦ, ← toCircle_sub]
  have hT₂d : DecompOn (Set.univ : Set (Fin n → ZMod p)) univ T₂
      (N + 2 ^ (r + p) * b (r + 1) (2 ^ (r + p) * f N)) := by
    refine ((hTd.add (hTΦd.const_mul (-1))).congr fun h _ => ?_).mono ?_
    · simp [T₂, sub_eq_add_neg]
    · exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hk₂) _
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
    choose c' hc' using fun j : Fin (r + 1) => contractionIndex_surjective (p := p) (r := r) j
    let h'' : Fin (r + 1) → Fin n → ZMod p := fun j => h (σ (c' j))
    have hcomp : h ∘ σ = h'' ∘ contractionIndex p r := by
      funext i
      simp only [comp_apply, h'']
      by_cases hi : (i : ℕ) < p
      · have hci : ((c' (contractionIndex p r i)) : ℕ) < p := by
          rw [← contractionIndex_eq_zero_iff, hc', contractionIndex_eq_zero_iff]
          exact hi
        exact hconst _ (hσ _ (by simp [P₀, hi])) _ (hσ _ (by simp [P₀, hci]))
      · exact congrArg (fun j => h (σ j)) (contractionIndex_injOn hi (hc' _).symm)
    have hh'' : ∀ j, h'' j ∈ kernel (L₁ ∪ L₂) := fun j => hh _
    have hz : ∀ y ∈ kernel (L₁ ∪ L₂), p • P₂ y = Lo₂ y := by
      intro y hy
      have hy1 : y ∈ kernel L₁ := kernel_anti subset_union_left hy
      have hy2 : y ∈ kernel L₂ := kernel_anti subset_union_right hy
      have h1 : p • P y = P₁ y := by
        show p • P y = p • P (π₁ y)
        rw [hπ₁id y hy1]
      have h2 := hP₁x y hy2
      simp only [P₂, smul_sub]
      rw [h1, h2, BinomialSum.nsmul_toFun_divPrime]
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
  obtain ⟨L₃, Φ₃, Lo₃, hL₀₃, hc₃, hv₃, hLo₃, hP₂x⟩ := exists_classical_binomialSum hH hf
    (by omega) P₂ T₂ (L₁ ∪ L₂) (N + 2 ^ (r + p) * b (r + 1) (2 ^ (r + p) * f N)) hP₂ hT₂
    (hT₂d.anti (Set.subset_univ _)) hcl₂
  have hu := card_union_le L₁ L₂
  have hA := hA₂ N (r + 1) (by omega) (by omega)
  have hB := hB₂ N (r + 1) (by omega) (by omega)
  refine ⟨L₃, Φ₂.divPrime.append Φ₃, Lo₃, ?_, ?_, hv₂'.append hv₃, hLo₃, fun x hx => ?_⟩
  · show L₃.card ≤ A N
    have : L₁.card ≤ f N := by omega
    have := card_le_card hL₀₃
    omega
  · show Φ₂.k + Φ₃.k ≤ B N
    have := card_le_card hL₀₃
    omega
  · have h : P x - Φ₂.divPrime.toFun p x = Lo₃ x + Φ₃.toFun p x := hP₂x x hx
    rw [sub_eq_iff_eq_add] at h
    rw [BinomialSum.toFun_append, h]
    abel

end B0169
