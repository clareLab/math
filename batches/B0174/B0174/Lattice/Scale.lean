module

public import B0041.Basic.Vec
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Data.Finset.Sort
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card

@[expose] public section

namespace B0174

open Finset Module B0041

noncomputable section

variable {r : ℕ}

def toReal (z : Fin r → ℤ) : Fin r → ℝ := fun i => (z i : ℝ)

theorem toReal_apply (z : Fin r → ℤ) (i : Fin r) : toReal z i = z i := rfl

theorem toReal_add (z w : Fin r → ℤ) : toReal (z + w) = toReal z + toReal w := by
  ext i
  simp [toReal]

theorem toReal_sub (z w : Fin r → ℤ) : toReal (z - w) = toReal z - toReal w := by
  ext i
  simp [toReal]

theorem toReal_zero : toReal (0 : Fin r → ℤ) = 0 := by
  ext i
  simp [toReal]

theorem toReal_zsmul (n : ℤ) (z : Fin r → ℤ) : toReal (n • z) = (n : ℝ) • toReal z := by
  ext i
  simp [toReal]

theorem toReal_sum {ι : Type*} (s : Finset ι) (f : ι → Fin r → ℤ) :
    toReal (∑ k ∈ s, f k) = ∑ k ∈ s, toReal (f k) := by
  ext i
  simp [toReal]

theorem toReal_single (i : Fin r) : toReal (Pi.single i (1 : ℤ)) = Pi.single i (1 : ℝ) := by
  ext k
  simp only [toReal, Pi.single_apply]
  split_ifs <;> simp

theorem toReal_injective : Function.Injective (toReal : (Fin r → ℤ) → Fin r → ℝ) := by
  intro z w h
  ext i
  have := congrFun h i
  simp only [toReal] at this
  exact_mod_cast this

def toRealHom : (Fin r → ℤ) →+ (Fin r → ℝ) where
  toFun := toReal
  map_zero' := toReal_zero
  map_add' := toReal_add

def shortSpan (Λ : AddSubgroup (Fin r → ℤ)) (R : ℕ) : Submodule ℝ (Fin r → ℝ) :=
  Submodule.span ℝ (toReal '' {z | z ∈ Λ ∧ nrm z ≤ R})

theorem shortSpan_mono (Λ : AddSubgroup (Fin r → ℤ)) {R R' : ℕ} (h : R ≤ R') :
    shortSpan Λ R ≤ shortSpan Λ R' :=
  Submodule.span_mono (Set.image_mono fun _ hz => ⟨hz.1, hz.2.trans h⟩)

theorem toReal_mem_shortSpan (Λ : AddSubgroup (Fin r → ℤ)) {R : ℕ} {z : Fin r → ℤ}
    (hz : z ∈ Λ) (hR : nrm z ≤ R) : toReal z ∈ shortSpan Λ R :=
  Submodule.subset_span ⟨z, ⟨hz, hR⟩, rfl⟩

theorem exists_stable_scale (Λ : AddSubgroup (Fin r → ℤ)) (R : ℕ → ℕ) (hR : Monotone R) :
    ∃ t ≤ r, shortSpan Λ (R (t + 1)) = shortSpan Λ (R t) := by
  by_contra hcon
  have hlt : ∀ t ≤ r, finrank ℝ (shortSpan Λ (R t)) < finrank ℝ (shortSpan Λ (R (t + 1))) := by
    intro t ht
    apply Submodule.finrank_lt_finrank_of_lt
    exact lt_of_le_of_ne (shortSpan_mono Λ (hR (Nat.le_succ t))) fun h => hcon ⟨t, ht, h.symm⟩
  have hge : ∀ t, t ≤ r + 1 → t ≤ finrank ℝ (shortSpan Λ (R t)) := by
    intro t
    induction t with
    | zero => exact fun _ => Nat.zero_le _
    | succ t ih =>
      intro ht
      have h1 := hlt t (by omega)
      have h2 := ih (by omega)
      omega
  have h1 := hge (r + 1) le_rfl
  have h2 := Submodule.finrank_le (shortSpan Λ (R (r + 1)))
  rw [Module.finrank_fin_fun] at h2
  omega

theorem exists_family_of_shortSpan (Λ : AddSubgroup (Fin r → ℤ)) (R : ℕ) :
    ∃ (q : ℕ) (v : Fin q → Fin r → ℤ), (∀ k, v k ∈ Λ ∧ nrm (v k) ≤ R) ∧
      LinearIndependent ℝ (fun k => toReal (v k)) ∧
      Submodule.span ℝ (Set.range fun k => toReal (v k)) = shortSpan Λ R := by
  classical
  set S : Set (Fin r → ℤ) := {z | z ∈ Λ ∧ nrm z ≤ R} with hS
  obtain ⟨b, hbt, hspan, hli⟩ := exists_linearIndependent ℝ (toReal '' S)
  have hSfin : S.Finite := (box R : Finset (Fin r → ℤ)).finite_toSet.subset fun z hz =>
    mem_coe.mpr (mem_box.mpr hz.2)
  have hbfin : b.Finite := (hSfin.image toReal).subset hbt
  let : Fintype b := hbfin.fintype
  have hpre : ∀ y : b, ∃ z, z ∈ S ∧ toReal z = y := fun y => hbt y.2
  choose pre hpreS hpreEq using hpre
  let e := Fintype.equivFin b
  refine ⟨Fintype.card b, fun k => pre (e.symm k), fun k => hpreS _, ?_, ?_⟩
  · have h : (fun k => toReal (pre (e.symm k))) = (fun y : b => (y : Fin r → ℝ)) ∘ e.symm := by
      ext k i
      simp [hpreEq]
    rw [h]
    exact hli.comp _ e.symm.injective
  · have h : (Set.range fun k => toReal (pre (e.symm k))) = b := by
      ext y
      constructor
      · rintro ⟨k, rfl⟩
        show toReal (pre (e.symm k)) ∈ b
        rw [hpreEq]
        exact (e.symm k).2
      · intro hy
        refine ⟨e ⟨y, hy⟩, ?_⟩
        simp [hpreEq]
    rw [h, hspan]
    rfl

theorem span_single_eq_top :
    Submodule.span ℝ (Set.range fun i : Fin r => (Pi.single i (1 : ℝ) : Fin r → ℝ)) = ⊤ := by
  have h := (Pi.basisFun ℝ (Fin r)).span_eq
  have e : (⇑(Pi.basisFun ℝ (Fin r))) = fun i => (Pi.single i (1 : ℝ) : Fin r → ℝ) :=
    funext fun i => Pi.basisFun_apply ℝ (Fin r) i
  rw [e] at h
  exact h

theorem exists_completion {q : ℕ} (v : Fin q → Fin r → ℝ) (hv : LinearIndependent ℝ v) :
    ∃ (a : ℕ) (j : Fin a → Fin r), q + a = r ∧
      LinearIndependent ℝ (Sum.elim v fun m => (Pi.single (j m) (1 : ℝ) : Fin r → ℝ)) ∧
      Submodule.span ℝ (Set.range (Sum.elim v fun m => (Pi.single (j m) (1 : ℝ) : Fin r → ℝ))) =
        ⊤ := by
  classical
  let w : Fin q ⊕ Fin r → Fin r → ℝ := Sum.elim v fun i => Pi.single i 1
  have hs : LinearIndepOn ℝ w (Set.range Sum.inl) :=
    (linearIndepOn_range_iff Sum.inl_injective w).mpr hv
  obtain ⟨b, -, hsb, hspanb, hli⟩ := exists_linearIndepOn_extension hs (Set.subset_univ _)
  set Jf : Finset (Fin r) := univ.filter fun i => Sum.inr i ∈ b with hJf
  let j : Fin Jf.card → Fin r := fun m => Jf.orderEmbOfFin rfl m
  have hjmem : ∀ m, Sum.inr (j m) ∈ b := fun m => by
    have := Jf.orderEmbOfFin_mem rfl m
    exact (mem_filter.mp this).2
  let τ : Fin q ⊕ Fin Jf.card → b := fun x => match x with
    | Sum.inl k => ⟨Sum.inl k, hsb ⟨k, rfl⟩⟩
    | Sum.inr m => ⟨Sum.inr (j m), hjmem m⟩
  have hτinj : Function.Injective τ := by
    intro x y h
    rcases x with k | m <;> rcases y with k' | m' <;> simp only [τ, Subtype.mk.injEq,
      Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h
    · rw [h]
    · rw [(Jf.orderEmbOfFin rfl).injective h]
  have hfam : (Sum.elim v fun m => (Pi.single (j m) (1 : ℝ) : Fin r → ℝ)) =
      (fun x : b => w x) ∘ τ := by
    ext x i
    rcases x with k | m <;> rfl
  have hli' : LinearIndependent ℝ (Sum.elim v fun m => (Pi.single (j m) (1 : ℝ) : Fin r → ℝ)) := by
    rw [hfam]
    exact hli.comp τ hτinj
  have hrange : Set.range (Sum.elim v fun m => (Pi.single (j m) (1 : ℝ) : Fin r → ℝ)) = w '' b := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      rw [hfam]
      exact ⟨(τ x).1, (τ x).2, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      rcases x with k | i
      · exact ⟨Sum.inl k, rfl⟩
      · have hi : i ∈ Jf := by rw [hJf, mem_filter]; exact ⟨mem_univ _, hx⟩
        have : i ∈ Set.range (Jf.orderEmbOfFin rfl) := by
          rw [Finset.range_orderEmbOfFin]
          exact hi
        obtain ⟨m, hm⟩ := this
        exact ⟨Sum.inr m, by simp [w, j, hm]⟩
  have htop : Submodule.span ℝ
      (Set.range (Sum.elim v fun m => (Pi.single (j m) (1 : ℝ) : Fin r → ℝ))) = ⊤ := by
    rw [hrange, eq_top_iff, ← span_single_eq_top, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact hspanb ⟨Sum.inr i, Set.mem_univ _, rfl⟩
  refine ⟨Jf.card, j, ?_, hli', htop⟩
  have hB := Basis.mk hli' htop.ge
  have h := Module.finrank_eq_card_basis hB
  rw [Module.finrank_fin_fun, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at h
  omega

end

end B0174
