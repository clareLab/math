module

public import B0193.Algebra.AbelianRelationKernel
public import B0193.Algebra.CompactImageSpan
public import B0193.Arithmetic.AbsoluteInertia
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import Mathlib.Topology.Separation.Connected

public section

namespace B0193

open Submodule

theorem relative_inertia_image : Statements.RelativeInertiaImage := by
  intro p d hp K Ω _ _ _ _ _ π cπ J hJ W w μ cμ P hP I H L
  let G := Ω ≃ₐ[K] Ω
  let V := Fin d → PadicInt p
  let S := relativeRelations π J
  let N := abelianProPKernel p S
  let : CompactSpace J := isCompact_iff_compactSpace.mp hJ.isCompact
  obtain ⟨_, hs, _, ht, _⟩ := abelian_pro_p_quotient p J S
  let : TotallySeparatedSpace (J ⧸ N) := ht
  let : T2Space W := inferInstanceAs (T2Space (J ⧸ N))
  let : Module (PadicInt p) W := μ
  let : ContinuousSMul (PadicInt p) W := cμ
  have ci : IsClosed (I : Set G) := (absolute_inertia K Ω P).1
  have ch : IsClosed (H : Set J) := ci.preimage continuous_subtype_val
  have hl : (L : Set W) = w '' (H : Set J) :=
    compact_image_span p J W (QuotientGroup.mk' N) QuotientGroup.continuous_mk H ch
  let b := π.comp J.subtype
  obtain ⟨a, ⟨ca, ha⟩, _⟩ :=
    (abelian_pro_p_lift p J S V b (cπ.comp continuous_subtype_val)).mp (fun _ hx => hx.1)
  obtain ⟨f, _, hf⟩ := linear_of_continuous p (M := W) (W := V) a ca
  have hw (x : J) : f (w x) = (π x.val).toAdd :=
    (hf _).trans (congrArg Multiplicative.toAdd (DFunLike.congr_fun ha x))
  let A := latticeImage π (I ⊓ J)
  have he (x : L) : ∃ t ∈ H, w t = x.val := by
    change x.val ∈ w '' (H : Set J)
    rw [← hl]
    exact x.property
  have hmem (x : L) : f x.val ∈ A := by
    obtain ⟨t, ht, et⟩ := he x
    rw [← et, hw]
    exact subset_span ⟨t.val, ⟨ht, t.property⟩, rfl⟩
  let u := (f.comp L.subtype).codRestrict A hmem
  have hu : Function.Injective u := by
    intro x y h
    obtain ⟨t, ht, et⟩ := he x
    obtain ⟨r, hr, er⟩ := he y
    have e : f x.val = f y.val := congrArg Subtype.val h
    rw [← et, ← er, hw, hw] at e
    have htr : t⁻¹ * r ∈ S := by
      refine ⟨?_, Or.inl ((absolute_inertia K Ω P).2.2.2 (H.mul_mem (H.inv_mem ht) hr))⟩
      change π (t.val⁻¹ * r.val) = 1
      rw [map_mul, map_inv, Multiplicative.toAdd.injective e, inv_mul_cancel]
    apply Subtype.ext
    rw [← et, ← er]
    exact congrArg Additive.ofMul (QuotientGroup.eq.mpr (hs htr))
  have su : Function.Surjective u := by
    intro x
    have hx : x.val ∈ (latticeImage π (I ⊓ J) : Set V) := x.property
    rw [latticeImage, compact_image_span p G V π cπ _ (ci.inter hJ)] at hx
    obtain ⟨g, ⟨hg, hj⟩, eg⟩ := hx
    let t : J := ⟨g, hj⟩
    exact ⟨⟨w t, subset_span ⟨t, hg, rfl⟩⟩, Subtype.ext ((hw t).trans eg)⟩
  exact ⟨hl, LinearEquiv.ofBijective u ⟨hu, su⟩, fun x _ => hw x⟩

end B0193
