module

public import B0190.Pictures.EmptyWord
public import B0190.Pictures.LinearSoficity
public import B0190.Pictures.LocalActions
public import B0190.Pictures.ResidualFiniteness
public import B0190.Statements.Main
public import Mathlib.Algebra.Group.Pi.Hom

public section

namespace B0190

open Statements
open B0062.Statements (IsLinearSofic)

universe u v w

theorem uniformSeparation {k H : Type*} [Field k] [Group H] (h : IsLinearSofic k H) :
    HasUniformSeparation k H := by
  intro c hc F ε hε
  obtain ⟨n, θ, hn, h1, hm, hs⟩ :=
    B0187.uniformRankSeparation k H h F (min ε (1 / 3 - c)) (lt_min hε (sub_pos.mpr hc))
  refine ⟨n, θ, hn, h1, fun g hg x hx => ?_, fun g hg hne => ?_⟩
  · exact (hm g hg x hx).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
  · apply le_trans _ (hs g hg hne)
    exact mul_le_mul_of_nonneg_right (by linarith [min_le_right ε (1 / 3 - c)]) (by positivity)

theorem pictureProductCriterion : PictureProductCriterion.{u,v,w} := by
  refine ⟨?_, fun _ _ _ _ => uniformSeparation⟩
  intro α P G _ g a hn
  obtain ⟨hs, hl, _⟩ := pictureProducts.{u,v,w} α P G g a hn
  obtain ⟨_, hls, ht⟩ := soficityOfPictureProducts.{u,v,w} α P G g a hn
  refine ⟨hs, hl, hls, ht, ?_, fun _ => reachableWord_iff_exists_readable G, ?_⟩
  · have : Subsingleton (DiagramGroup P G []) := subsingleton_diagramGroup_empty hn
    exact ⟨fun _ _ => Subtype.ext (Subsingleton.elim _ _)⟩
  · intro b hb
    obtain ⟨he, _, _⟩ := pictureBaseChange.{u,v,w} α P G g a b hn hb
    exact he

theorem finite_separation {A : Type u} [Group A] (K : Subgroup A)
    (h : ∀ x y : K, x ≠ y →
      ∃ (H : Type v) (_ : Group H) (_ : Finite H) (f : A →* H), f x.val ≠ f y.val)
    (F : Finset K) :
    ∃ (H : Type (max u v)) (_ : Group H) (_ : Finite H) (f : A →* H),
      Set.InjOn (fun x : K => f x.val) F := by
  classical
  let I := {p : ↥F × ↥F // p.1.val ≠ p.2.val}
  choose H hH hfin f hf using fun i : I => h _ _ i.property
  refine ⟨∀ i, H i, inferInstance, inferInstance, MonoidHom.pi f, ?_⟩
  intro x hx y hy he
  by_contra hne
  let i : I := ⟨(⟨x, hx⟩, ⟨y, hy⟩), hne⟩
  exact hf i (congrFun he i)

theorem finiteApproximation : FiniteApproximation.{u,v,w} := by
  intro α P G _ g a hn
  refine ⟨?_, ?_, ?_⟩
  · intro c x hc hx
    obtain ⟨f, hf⟩ := (pictureBaseChange.{u,v,w} α P G g a c hn hc).2.1
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hx
    have hi := hf.comp (labelAt_injective G c i)
    exact ⟨residuallyFinite_of_injective (f.comp (labelAt G c i)) hi,
      locallyEmbeddable_of_injective (f.comp (labelAt G c i)) hi⟩
  · intro h
    have hs := h.elim isSofic_of_residuallyFinite sofic_of_locallyEmbeddable
    exact ⟨hs, fun k _ => isLinearSofic_of_isSofic k hs⟩
  intro hl
  obtain ⟨hr, _⟩ := residuallyFinitePictureProducts.{u,v,w} α P G g a hn hl
  obtain ⟨he, _⟩ := localEmbeddingsOfPictureProducts.{u,v,w} α P G g a hn hl
  refine ⟨hr, ?_, he, ?degree⟩
  case degree =>
    intro h L hL
    obtain ⟨V, hV, hI, M, hM, U, hU, hcard⟩ :=
      Diagram.exists_finite_action hn hL hl (hr.mp h)
    exact ⟨U, Fin a.length → V, inferInstance, M.diagramAction a, hU, hcard, hM⟩
  intro h
  refine finite_separation.{_,v} (pictureProduct P G g a) ?_
  intro x y hxy
  obtain ⟨L, hs, hL, hd⟩ := Diagram.exists_minimal hn (x * y⁻¹)
  have hred : IsReducedLoop g L :=
    ⟨hs, fun hh => hxy (mul_inv_eq_one.mp (Subtype.ext (hL.trans hh))), hd⟩
  obtain ⟨V, hV, hI, M, hM, _⟩ := Diagram.exists_finite_action hn hred hl (hr.mp h)
  refine ⟨Equiv.Perm (Fin a.length → V), inferInstance, inferInstance, M.diagramAction a, ?_⟩
  intro hEq
  apply hM
  rw [← hL]
  change M.diagramAction a (x.val * y.val⁻¹) = 1
  rw [map_mul, map_inv, hEq, mul_inv_cancel]

end B0190
