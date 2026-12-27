module

public import Mathlib.Algebra.Order.PUnit
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.TotallySplit
public import B0078.Bundles.Chi

@[expose] public section

open Module Function

namespace B0078

noncomputable section

structure LPair (M : Type) [AddCommGroup M] [Module ℂ M] where
  P : Submodule ℂ M
  Λ : Submodule ℂ M
  [fin₀ : FiniteDimensional ℂ ↥(P ⊓ Λ)]
  [fin₁ : FiniteDimensional ℂ (M ⧸ (P ⊔ Λ))]

attribute [instance] LPair.fin₀ LPair.fin₁

namespace LPair

variable {M M' M'' : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup M'] [Module ℂ M']
  [AddCommGroup M''] [Module ℂ M'']

def χ (B : LPair M) : ℤ := finrank ℂ ↥(B.P ⊓ B.Λ) - finrank ℂ (M ⧸ (B.P ⊔ B.Λ))

def dmap (B : LPair M) : B.P × B.Λ →ₗ[ℂ] M := B.P.subtype.coprod (-B.Λ.subtype)

lemma dmap_apply (B : LPair M) (x : B.P × B.Λ) : B.dmap x = (x.1 : M) - x.2 := by
  simp [dmap, sub_eq_add_neg]

lemma range_dmap (B : LPair M) : LinearMap.range B.dmap = B.P ⊔ B.Λ := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    rw [dmap_apply]
    exact Submodule.sub_mem _ (Submodule.mem_sup_left x.1.2) (Submodule.mem_sup_right x.2.2)
  · intro m hm
    obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hm
    exact ⟨(⟨u, hu⟩, ⟨-w, B.Λ.neg_mem hw⟩), by rw [dmap_apply]; simp⟩

def kerEquiv (B : LPair M) : LinearMap.ker B.dmap ≃ₗ[ℂ] ↥(B.P ⊓ B.Λ) where
  toFun x := ⟨x.1.1, Submodule.mem_inf.mpr ⟨x.1.1.2, by
    have h : (x.1.1 : M) - x.1.2 = 0 := by rw [← dmap_apply]; exact x.2
    rw [sub_eq_zero.mp h]; exact x.1.2.2⟩⟩
  invFun y := ⟨(⟨y, (Submodule.mem_inf.mp y.2).1⟩, ⟨y, (Submodule.mem_inf.mp y.2).2⟩), by
    rw [LinearMap.mem_ker, dmap_apply, sub_self]⟩
  map_add' x y := rfl
  map_smul' c x := rfl
  left_inv x := by
    have h : (x.1.1 : M) - x.1.2 = 0 := by rw [← dmap_apply]; exact x.2
    ext
    · rfl
    · exact (sub_eq_zero.mp h)
  right_inv y := rfl

instance (B : LPair M) : FiniteDimensional ℂ (LinearMap.ker B.dmap) :=
  LinearEquiv.finiteDimensional B.kerEquiv.symm

instance (B : LPair M) : FiniteDimensional ℂ (M ⧸ LinearMap.range B.dmap) := by
  rw [range_dmap]; infer_instance

abbrev toTwoTerm (B : LPair M) : TwoTerm where
  X := B.P × B.Λ
  Y := M
  d := B.dmap

lemma χ_eq (B : LPair M) : B.χ = B.toTwoTerm.χ := by
  unfold χ TwoTerm.χ
  change _ = (finrank ℂ (LinearMap.ker B.dmap) : ℤ) - finrank ℂ (M ⧸ LinearMap.range B.dmap)
  rw [B.kerEquiv.finrank_eq, (Submodule.quotEquivOfEq _ _ B.range_dmap).finrank_eq]

theorem χ_add (i : M' →ₗ[ℂ] M) (π : M →ₗ[ℂ] M'') (hi : Injective i) (hπ : Surjective π)
    (hex : Exact i π) (B' : LPair M') (B : LPair M) (B'' : LPair M'')
    (hP' : B.P.comap i = B'.P) (hΛ' : B.Λ.comap i = B'.Λ) (hP'' : B.P.map π = B''.P)
    (hΛ'' : B.Λ.map π = B''.Λ) : B.χ = B'.χ + B''.χ := by
  have iP (u : B'.P) : i u ∈ B.P := (SetLike.ext_iff.mp hP' (u : M')).mpr u.2
  have iΛ (u : B'.Λ) : i u ∈ B.Λ := (SetLike.ext_iff.mp hΛ' (u : M')).mpr u.2
  have πP (u : B.P) : π u ∈ B''.P := (SetLike.ext_iff.mp hP'' (π u)).mp (Submodule.mem_map_of_mem
      u.2)
  have πΛ (u : B.Λ) : π u ∈ B''.Λ := (SetLike.ext_iff.mp hΛ'' (π u)).mp (Submodule.mem_map_of_mem
      u.2)
  let f₁ : B'.P × B'.Λ →ₗ[ℂ] B.P × B.Λ :=
    LinearMap.prodMap ((i.comp B'.P.subtype).codRestrict _ iP)
      ((i.comp B'.Λ.subtype).codRestrict _ iΛ)
  let f₂ : B.P × B.Λ →ₗ[ℂ] B''.P × B''.Λ :=
    LinearMap.prodMap ((π.comp B.P.subtype).codRestrict _ πP)
      ((π.comp B.Λ.subtype).codRestrict _ πΛ)
  let s : TwoTerm.SES B'.toTwoTerm B.toTwoTerm B''.toTwoTerm :=
    { f₁ := f₁
      f₂ := f₂
      g₁ := i
      g₂ := π
      hf₁ := by
        intro a b hab
        have h1 := congrArg (fun x => ((x.1 : B.P) : M)) hab
        have h2 := congrArg (fun x => ((x.2 : B.Λ) : M)) hab
        exact Prod.ext (Subtype.ext (hi h1)) (Subtype.ext (hi h2))
      hf := by
        intro x
        constructor
        · intro hx
          have h1 : π x.1 = 0 := congrArg (fun y => ((y.1 : B''.P) : M'')) hx
          have h2 : π x.2 = 0 := congrArg (fun y => ((y.2 : B''.Λ) : M'')) hx
          obtain ⟨u, hu⟩ := (hex x.1).mp h1
          obtain ⟨w, hw⟩ := (hex x.2).mp h2
          have hu' : u ∈ B'.P := by rw [← hP', Submodule.mem_comap, hu]; exact x.1.2
          have hw' : w ∈ B'.Λ := by rw [← hΛ', Submodule.mem_comap, hw]; exact x.2.2
          exact ⟨(⟨u, hu'⟩, ⟨w, hw'⟩), Prod.ext (Subtype.ext hu) (Subtype.ext hw)⟩
        · rintro ⟨y, rfl⟩
          exact Prod.ext (Subtype.ext ((hex _).mpr ⟨_, rfl⟩))
            (Subtype.ext ((hex _).mpr ⟨_, rfl⟩))
      hf₂ := by
        rintro ⟨u, w⟩
        have hu := (SetLike.ext_iff.mp hP'' (u : M'')).mpr u.2
        have hw := (SetLike.ext_iff.mp hΛ'' (w : M'')).mpr w.2
        obtain ⟨u', hu', hu'e⟩ := hu
        obtain ⟨w', hw', hw'e⟩ := hw
        exact ⟨(⟨u', hu'⟩, ⟨w', hw'⟩), Prod.ext (Subtype.ext hu'e) (Subtype.ext hw'e)⟩
      hg₁ := hi
      hg := hex
      hg₂ := hπ
      comm₁ := LinearMap.ext fun x => by
        change B.dmap (f₁ x) = i (B'.dmap x)
        rw [dmap_apply, dmap_apply, map_sub]; rfl
      comm₂ := LinearMap.ext fun x => by
        change B''.dmap (f₂ x) = π (B.dmap x)
        rw [dmap_apply, dmap_apply, map_sub]; rfl }
  rw [χ_eq, χ_eq, χ_eq]
  exact TwoTerm.χ_add s

abbrev quot (P P' : Submodule ℂ M) : Type := P ⧸ P'.comap P.subtype

theorem χ_le (B' B : LPair M) (hP : B'.P ≤ B.P) (hΛ : B'.Λ ≤ B.Λ)
    [FiniteDimensional ℂ (quot B.P B'.P)] [FiniteDimensional ℂ (quot B.Λ B'.Λ)] :
    B.χ = B'.χ + finrank ℂ (quot B.P B'.P) + finrank ℂ (quot B.Λ B'.Λ) := by
  let C'' : TwoTerm :=
    { X := quot B.P B'.P × quot B.Λ B'.Λ
      Y := PUnit
      d := 0 }
  have hC'' : C''.χ = finrank ℂ (quot B.P B'.P) + finrank ℂ (quot B.Λ B'.Λ) := by
    change (finrank ℂ (LinearMap.ker (0 : quot B.P B'.P × quot B.Λ B'.Λ →ₗ[ℂ] PUnit)) : ℤ) -
      finrank ℂ (PUnit ⧸ LinearMap.range (0 : quot B.P B'.P × quot B.Λ B'.Λ →ₗ[ℂ] PUnit)) = _
    have h0 : finrank ℂ (PUnit.{1} ⧸ LinearMap.range
        (0 : quot B.P B'.P × quot B.Λ B'.Λ →ₗ[ℂ] PUnit.{1})) = 0 :=
      Nat.eq_zero_of_le_zero ((Submodule.finrank_quotient_le _).trans
        (finrank_zero_of_subsingleton (R := ℂ) (M := PUnit.{1})).le)
    rw [LinearMap.ker_zero, finrank_top, finrank_prod, h0]
    push_cast; ring
  let s : TwoTerm.SES B'.toTwoTerm B.toTwoTerm C'' :=
    { f₁ := LinearMap.prodMap (Submodule.inclusion hP) (Submodule.inclusion hΛ)
      f₂ := LinearMap.prodMap (B'.P.comap B.P.subtype).mkQ (B'.Λ.comap B.Λ.subtype).mkQ
      g₁ := LinearMap.id
      g₂ := 0
      hf₁ := by
        intro a b hab
        have h1 := congrArg (fun x => ((x.1 : B.P) : M)) hab
        have h2 := congrArg (fun x => ((x.2 : B.Λ) : M)) hab
        exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
      hf := by
        intro x
        constructor
        · intro hx
          have h1 := (Submodule.Quotient.mk_eq_zero _).mp (congrArg Prod.fst hx)
          have h2 := (Submodule.Quotient.mk_eq_zero _).mp (congrArg Prod.snd hx)
          exact ⟨(⟨x.1, h1⟩, ⟨x.2, h2⟩), rfl⟩
        · rintro ⟨y, rfl⟩
          exact Prod.ext ((Submodule.Quotient.mk_eq_zero _).mpr y.1.2)
            ((Submodule.Quotient.mk_eq_zero _).mpr y.2.2)
      hf₂ := by
        rintro ⟨a, b⟩
        obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ a
        obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ b
        exact ⟨(u, w), rfl⟩
      hg₁ := fun a b h => h
      hg := fun y => ⟨fun _ => ⟨y, rfl⟩, fun _ => rfl⟩
      hg₂ := fun _ => ⟨0, rfl⟩
      comm₁ := LinearMap.ext fun x => by
        change B.dmap _ = B'.dmap x
        rw [dmap_apply, dmap_apply]; rfl
      comm₂ := LinearMap.ext fun x => rfl }
  rw [χ_eq, χ_eq, TwoTerm.χ_add s, hC'']
  ring

theorem χ_congr (B : LPair M) (B' : LPair M') (φ : M ≃ₗ[ℂ] M')
    (hP : B.P.map (φ : M →ₗ[ℂ] M') = B'.P) (hΛ : B.Λ.map (φ : M →ₗ[ℂ] M') = B'.Λ) :
    B.χ = B'.χ := by
  unfold χ
  have h1 : (B.P ⊓ B.Λ).map (φ : M →ₗ[ℂ] M') = B'.P ⊓ B'.Λ := by
    rw [Submodule.map_inf _ φ.injective, hP, hΛ]
  have h2 : (B.P ⊔ B.Λ).map (φ : M →ₗ[ℂ] M') = B'.P ⊔ B'.Λ := by
    rw [Submodule.map_sup, hP, hΛ]
  have e1 : ↥(B.P ⊓ B.Λ) ≃ₗ[ℂ] ↥(B'.P ⊓ B'.Λ) :=
    (Submodule.equivMapOfInjective _ φ.injective _).trans (LinearEquiv.ofEq _ _ h1)
  have e2 : (M ⧸ (B.P ⊔ B.Λ)) ≃ₗ[ℂ] (M' ⧸ (B'.P ⊔ B'.Λ)) :=
    Submodule.Quotient.equiv _ _ φ h2
  rw [e1.finrank_eq, e2.finrank_eq]

theorem fin_quot_P (B' B : LPair M) (hP : B'.P ≤ B.P) (hΛ : B'.Λ ≤ B.Λ) :
    FiniteDimensional ℂ (quot B.P B'.P) := by
  set C : Submodule ℂ B.P := (B'.P ⊔ B'.Λ).comap B.P.subtype
  obtain ⟨F, hF⟩ := Submodule.exists_isCompl C
  have hinj : Injective ((B'.P ⊔ B'.Λ).mkQ ∘ₗ B.P.subtype ∘ₗ F.subtype) := by
    intro x y hxy
    have h1 : ((x : B.P) : M) - (y : B.P) ∈ B'.P ⊔ B'.Λ := by
      rw [← Submodule.Quotient.eq]; exact hxy
    have h2 : (x : B.P) - y ∈ C := h1
    have h3 : (x : B.P) - y ∈ F := Submodule.sub_mem _ x.2 y.2
    have h4 : (x : B.P) - y = 0 := by
      have := Submodule.mem_inf.mpr ⟨h2, h3⟩
      rwa [hF.inf_eq_bot, Submodule.mem_bot] at this
    exact Subtype.ext (sub_eq_zero.mp h4)
  have hFfin : FiniteDimensional ℂ F := FiniteDimensional.of_injective _ hinj
  let G : Submodule ℂ B.P := F ⊔ (B.P ⊓ B.Λ).comap B.P.subtype
  have hfin2 : FiniteDimensional ℂ ((B.P ⊓ B.Λ).comap B.P.subtype) := by
    let φ : ((B.P ⊓ B.Λ).comap B.P.subtype) →ₗ[ℂ] ↥(B.P ⊓ B.Λ) :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact FiniteDimensional.of_injective φ
      (fun x y h => by
        have h' := congrArg (fun z : ↥(B.P ⊓ B.Λ) => (z : M)) h
        exact Subtype.ext (Subtype.ext h'))
  have hGfin : FiniteDimensional ℂ G := inferInstance
  refine Module.Finite.of_surjective ((B'.P.comap B.P.subtype).mkQ ∘ₗ G.subtype) fun z => ?_
  obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  have hp : p ∈ C ⊔ F := by rw [hF.sup_eq_top]; exact Submodule.mem_top
  obtain ⟨c, hc, f, hf, rfl⟩ := Submodule.mem_sup.mp hp
  obtain ⟨p', hp', l, hl, hpl⟩ := Submodule.mem_sup.mp (show (c : M) ∈ B'.P ⊔ B'.Λ from hc)
  have hlP : l ∈ B.P := by
    have : l = (c : M) - p' := by rw [← hpl]; abel
    rw [this]; exact Submodule.sub_mem _ c.2 (hP hp')
  let lB : B.P := ⟨l, hlP⟩
  have hlG : lB ∈ G :=
    Submodule.mem_sup_right (show (lB : M) ∈ B.P ⊓ B.Λ from Submodule.mem_inf.mpr ⟨hlP, hΛ hl⟩)
  refine ⟨⟨f + lB, Submodule.add_mem _ (Submodule.mem_sup_left hf) hlG⟩, ?_⟩
  change Submodule.Quotient.mk (f + lB) = Submodule.Quotient.mk (c + f)
  rw [Submodule.Quotient.eq]
  change ((f + lB - (c + f) : B.P) : M) ∈ B'.P
  have : ((f + lB - (c + f) : B.P) : M) = -p' := by
    simp only [Submodule.coe_sub, Submodule.coe_add, lB]
    rw [← hpl]; abel
  rw [this]; exact Submodule.neg_mem _ hp'

def swap (B : LPair M) : LPair M where
  P := B.Λ
  Λ := B.P
  fin₀ := by rw [inf_comm]; exact B.fin₀
  fin₁ := by rw [sup_comm]; exact B.fin₁

theorem fin_quot_Λ (B' B : LPair M) (hP : B'.P ≤ B.P) (hΛ : B'.Λ ≤ B.Λ) :
    FiniteDimensional ℂ (quot B.Λ B'.Λ) :=
  fin_quot_P B'.swap B.swap hΛ hP

theorem eq_of_le_of_χ_eq (B' B : LPair M) (hP : B'.P ≤ B.P) (hΛ : B'.Λ ≤ B.Λ)
    (hχ : B'.χ = B.χ) : B'.P = B.P ∧ B'.Λ = B.Λ := by
  have := fin_quot_P B' B hP hΛ
  have := fin_quot_Λ B' B hP hΛ
  have h := χ_le B' B hP hΛ
  have h1 : finrank ℂ (quot B.P B'.P) = 0 := by omega
  have h2 : finrank ℂ (quot B.Λ B'.Λ) = 0 := by omega
  have key : ∀ (A A' : Submodule ℂ M), A' ≤ A → [FiniteDimensional ℂ (quot A A')] →
      finrank ℂ (quot A A') = 0 → A' = A := by
    intro A A' hAA' _ h0
    apply le_antisymm hAA'
    intro x hx
    have hs : Subsingleton (quot A A') := Module.finrank_zero_iff.mp h0
    have : (Submodule.Quotient.mk (⟨x, hx⟩ : A) : quot A A') = 0 := @Subsingleton.elim _ hs _ _
    have h2 := (Submodule.Quotient.mk_eq_zero _).mp this
    exact h2
  exact ⟨key _ _ hP h1, key _ _ hΛ h2⟩

theorem map_eq_of_χ (i : M' →ₗ[ℂ] M) (π : M →ₗ[ℂ] M'') (hi : Injective i) (hπ : Surjective π)
    (hex : Exact i π) (B' : LPair M') (B : LPair M) (B'' : LPair M'')
    (hP' : B.P.comap i = B'.P) (hΛ' : B.Λ.comap i = B'.Λ) (hPle : B.P.map π ≤ B''.P)
    (hΛle : B.Λ.map π ≤ B''.Λ) (hχ : B.χ = B'.χ + B''.χ) :
    B.P.map π = B''.P ∧ B.Λ.map π = B''.Λ := by
  have hfin₀ : FiniteDimensional ℂ ↥(B.P.map π ⊓ B.Λ.map π) :=
    Submodule.finiteDimensional_of_le (inf_le_inf hPle hΛle)
  have hle : B.P ⊔ B.Λ ≤ (B.P.map π ⊔ B.Λ.map π).comap π :=
    sup_le ((Submodule.le_comap_map π _).trans (Submodule.comap_mono le_sup_left))
      ((Submodule.le_comap_map π _).trans (Submodule.comap_mono le_sup_right))
  have hfin₁ : FiniteDimensional ℂ (M'' ⧸ (B.P.map π ⊔ B.Λ.map π)) := by
    refine Module.Finite.of_surjective ((B.P ⊔ B.Λ).mapQ _ π hle) fun x => ?_
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨v, rfl⟩ := hπ u
    exact ⟨Submodule.Quotient.mk v, rfl⟩
  let I : LPair M'' :=
    { P := B.P.map π
      Λ := B.Λ.map π
      fin₀ := hfin₀
      fin₁ := hfin₁ }
  have hI : B.χ = B'.χ + I.χ := χ_add i π hi hπ hex B' B I hP' hΛ' rfl rfl
  exact eq_of_le_of_χ_eq I B'' hPle hΛle (by linarith)

end LPair

end

end B0078
