module

public import B0196.Wreath.ResiduallyFinite
public import Mathlib.Data.ZMod.ValMinAbs

@[expose] public section

namespace B0196

open Statements B0190.Statements

noncomputable section

namespace restrictedWreath

variable {A : Type*} [Group A]

def centredRep (N : ℕ) (j : Multiplicative (ZMod N)) : Multiplicative ℤ :=
  Multiplicative.ofAdd (Multiplicative.toAdd j).valMinAbs

theorem centredRep_bounds (N : ℕ) [NeZero N] (j : Multiplicative (ZMod N)) :
    -(N : ℤ) < Multiplicative.toAdd (centredRep N j) * 2 ∧
      Multiplicative.toAdd (centredRep N j) * 2 ≤ N :=
  (Multiplicative.toAdd j).valMinAbs_mem_Ioc

theorem cast_centredRep (N : ℕ) (j : Multiplicative (ZMod N)) :
    ((Multiplicative.toAdd (centredRep N j) : ℤ) : ZMod N) = Multiplicative.toAdd j :=
  ZMod.coe_valMinAbs _

theorem centredRep_zmodHom (N : ℕ) [NeZero N] (k : ℤ) (h1 : -(N : ℤ) < k * 2)
    (h2 : k * 2 ≤ N) : centredRep N (zmodHom N (Multiplicative.ofAdd k)) =
      Multiplicative.ofAdd k := by
  simp only [centredRep, zmodHom_apply, toAdd_ofAdd]
  rw [(ZMod.valMinAbs_spec _ _).mpr ⟨rfl, h1, h2⟩]

theorem eq_of_intCast_eq {N : ℕ} {a b : ℤ} (h : (a : ZMod N) = (b : ZMod N))
    (hab : a - b < N ∧ b - a < N) : a = b := by
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub a b N).mp h
  rcases lt_trichotomy k 0 with hk0 | hk0 | hk0
  · have : (N : ℤ) * k ≤ -N := by nlinarith
    omega
  · subst hk0
    omega
  · have : (N : ℤ) ≤ N * k := by nlinarith
    omega

def truncation {Q : Type*} [Group Q] (ψ : A → Q) (N : ℕ) (g : restrictedWreath A) :
    Q ≀ᵣ Multiplicative (ZMod N) :=
  ⟨fun j => ψ ((g : A ≀ᵣ Multiplicative ℤ).left (centredRep N j)),
    zmodHom N (g : A ≀ᵣ Multiplicative ℤ).right⟩

theorem isLocallyEmbeddable_of_isLocallyEmbeddable
    (hA : IsLocallyEmbeddableInFiniteGroups A) :
    IsLocallyEmbeddableInFiniteGroups (restrictedWreath A) := by
  classical
  intro F
  obtain ⟨L, hL⟩ : ∃ L : ℕ, L = F.sup fun g =>
      (support g).sup (fun i => (Multiplicative.toAdd i).natAbs) ⊔
        (Multiplicative.toAdd (g : A ≀ᵣ Multiplicative ℤ).right).natAbs := ⟨_, rfl⟩
  have hbound (g) (hg : g ∈ F) : (support g).sup (fun i => (Multiplicative.toAdd i).natAbs) ⊔
      (Multiplicative.toAdd (g : A ≀ᵣ Multiplicative ℤ).right).natAbs ≤ L := by
    rw [hL]
    exact Finset.le_sup (f := fun g => (support g).sup
      (fun i => (Multiplicative.toAdd i).natAbs) ⊔
      (Multiplicative.toAdd (g : A ≀ᵣ Multiplicative ℤ).right).natAbs) hg
  have hsupp : ∀ g ∈ F, ∀ i : ℤ, L < i.natAbs →
      (g : A ≀ᵣ Multiplicative ℤ).left (Multiplicative.ofAdd i) = 1 := by
    intro g hg i hi
    by_contra hne
    have h1 : (Multiplicative.toAdd (Multiplicative.ofAdd i)).natAbs ≤
        (support g).sup (fun i => (Multiplicative.toAdd i).natAbs) :=
      Finset.le_sup (f := fun i => (Multiplicative.toAdd i).natAbs) ((mem_support g _).mpr hne)
    have h3 := le_sup_left.trans (hbound g hg)
    simp only [toAdd_ofAdd] at h1
    omega
  have hright : ∀ g ∈ F, (Multiplicative.toAdd (g : A ≀ᵣ Multiplicative ℤ).right).natAbs ≤ L :=
    fun g hg => le_sup_right.trans (hbound g hg)
  obtain ⟨V, hVdef⟩ : ∃ V : Finset A, V = insert 1 (F.biUnion fun g =>
      (Finset.Icc (-(L : ℤ)) L).image
        fun i => (g : A ≀ᵣ Multiplicative ℤ).left (Multiplicative.ofAdd i)) := ⟨_, rfl⟩
  have hV : ∀ g ∈ F, ∀ i : ℤ, (g : A ≀ᵣ Multiplicative ℤ).left (Multiplicative.ofAdd i) ∈ V := by
    intro g hg i
    rw [hVdef]
    by_cases hi : L < i.natAbs
    · rw [hsupp g hg i hi]
      exact Finset.mem_insert_self _ _
    · refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨g, hg, ?_⟩)
      exact Finset.mem_image.mpr ⟨i, Finset.mem_Icc.mpr (by omega), rfl⟩
  obtain ⟨Q, hQ, hQf, ψ, hψ1, hψm, hψi⟩ := hA V
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = 4 * L + 2 := ⟨_, rfl⟩
  have hNz : NeZero N := ⟨by omega⟩
  have hfin : Finite (Multiplicative (ZMod N)) := inferInstanceAs (Finite (ZMod N))
  refine ⟨Q ≀ᵣ Multiplicative (ZMod N), inferInstance, inferInstance, truncation ψ N, ?_, ?_, ?_⟩
  · refine RegularWreathProduct.ext ?_ ?_
    · funext j
      exact hψ1
    · exact map_one (zmodHom N)
  · intro x hx y hy
    refine RegularWreathProduct.ext ?_ (map_mul (zmodHom N) _ _)
    funext j
    obtain ⟨q, hq⟩ : ∃ q, (x : A ≀ᵣ Multiplicative ℤ).right = q := ⟨_, rfl⟩
    have hqL := hright x hx
    rw [hq] at hqL
    obtain ⟨c, hc⟩ : ∃ c, centredRep N j = c := ⟨_, rfl⟩
    obtain ⟨d, hd⟩ : ∃ d, centredRep N ((zmodHom N q)⁻¹ * j) = d := ⟨_, rfl⟩
    have hcb := centredRep_bounds N j
    have hdb := centredRep_bounds N ((zmodHom N q)⁻¹ * j)
    rw [hc] at hcb
    rw [hd] at hdb
    have hcd : ((Multiplicative.toAdd d : ℤ) : ZMod N) =
        ((Multiplicative.toAdd c - Multiplicative.toAdd q : ℤ) : ZMod N) := by
      rw [← hd, ← hc, cast_centredRep, Int.cast_sub, cast_centredRep]
      simp only [toAdd_mul, toAdd_inv, zmodHom_apply, toAdd_ofAdd]
      ring
    have hshift :
        q⁻¹ * c = Multiplicative.ofAdd (Multiplicative.toAdd c - Multiplicative.toAdd q) := by
      apply Multiplicative.toAdd.injective
      simp only [toAdd_mul, toAdd_inv, toAdd_ofAdd]
      ring
    change ψ ((x : A ≀ᵣ Multiplicative ℤ).left (centredRep N j) *
        (y : A ≀ᵣ Multiplicative ℤ).left ((x : A ≀ᵣ Multiplicative ℤ).right⁻¹ *
          centredRep N j)) =
      ψ ((x : A ≀ᵣ Multiplicative ℤ).left (centredRep N j)) *
        ψ ((y : A ≀ᵣ Multiplicative ℤ).left (centredRep N
          ((zmodHom N (x : A ≀ᵣ Multiplicative ℤ).right)⁻¹ * j)))
    rw [hq, hc, hd, hshift]
    by_cases hdc : d = Multiplicative.ofAdd (Multiplicative.toAdd c - Multiplicative.toAdd q)
    · rw [hdc]
      exact hψm _ (hV x hx _) _ (hV y hy _)
    · have hne : Multiplicative.toAdd d ≠ Multiplicative.toAdd c - Multiplicative.toAdd q :=
        fun h => hdc (Multiplicative.toAdd.injective (by rw [h, toAdd_ofAdd]))
      obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ N).mp hcd
      have hk0 : k ≠ 0 := by
        rintro rfl
        apply hne
        omega
      have hNk : (N : ℤ) * k ≤ -N ∨ (N : ℤ) ≤ N * k := by
        rcases lt_or_gt_of_ne hk0 with hk1 | hk1
        · left
          nlinarith
        · right
          nlinarith
      have h1 : L < (Multiplicative.toAdd c - Multiplicative.toAdd q).natAbs := by omega
      have h2 : L < (Multiplicative.toAdd d).natAbs := by omega
      have hy0 : (y : A ≀ᵣ Multiplicative ℤ).left d = 1 := hsupp y hy _ h2
      rw [hsupp y hy _ h1, hy0, mul_one, hψ1, mul_one]
  · intro x hx y hy hxy
    have hl := congrArg RegularWreathProduct.left hxy
    have hr := congrArg RegularWreathProduct.right hxy
    have hx' := hright x hx
    have hy' := hright y hy
    refine restrictedWreath.ext ?_ ?_
    · funext i
      by_cases hi : L < (Multiplicative.toAdd i).natAbs
      · rw [← ofAdd_toAdd i, hsupp x hx _ hi, hsupp y hy _ hi]
      · have hv : ψ ((x : A ≀ᵣ Multiplicative ℤ).left (centredRep N (zmodHom N i))) =
            ψ ((y : A ≀ᵣ Multiplicative ℤ).left (centredRep N (zmodHom N i))) :=
          congrFun hl (zmodHom N i)
        have hri : centredRep N (zmodHom N i) = i := by
          rw [← ofAdd_toAdd i]
          exact centredRep_zmodHom N _ (by omega) (by omega)
        rw [hri] at hv
        exact hψi (Finset.mem_coe.mpr (hV x hx (Multiplicative.toAdd i)))
          (Finset.mem_coe.mpr (hV y hy (Multiplicative.toAdd i))) hv
    · change zmodHom N _ = zmodHom N _ at hr
      rw [zmodHom_apply, zmodHom_apply] at hr
      apply Multiplicative.toAdd.injective
      exact eq_of_intCast_eq (Multiplicative.ofAdd.injective hr) (by omega)

theorem isLocallyEmbeddable_iff :
    IsLocallyEmbeddableInFiniteGroups (restrictedWreath A) ↔
      IsLocallyEmbeddableInFiniteGroups A := by
  refine ⟨fun h F => ?_, isLocallyEmbeddable_of_isLocallyEmbeddable⟩
  classical
  obtain ⟨K, hK, hKf, f, h1, hm, hi⟩ := h (F.image (single 1))
  refine ⟨K, hK, hKf, f ∘ single 1, by simpa using h1, ?_, ?_⟩
  · intro x hx y hy
    simp only [Function.comp_apply, map_mul]
    exact hm _ (Finset.mem_image_of_mem _ hx) _ (Finset.mem_image_of_mem _ hy)
  · intro x hx y hy hxy
    exact single_injective 1 (hi (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx))
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hy)) hxy)

end restrictedWreath

end

end B0196
