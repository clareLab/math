module

public import B0191.Groups.Elementary

public section

namespace B0191

open B0187 B0187.Statements
open B0191.Statements

universe u v w

theorem lift_embedding {L B D : Type*} [Group L] [Group B] [Group D]
    (i : B →* D) (hi : Function.Injective i) (f : L →* D) (hf : Function.Injective f)
    (h : ∀ x, ∃ a, i a = f x) :
    ∃ g : L →* B, Function.Injective g ∧ i.comp g = f := by
  choose a ha using h
  let g : L →* B :=
    { toFun := a
      map_one' := hi (by rw [ha, map_one, map_one])
      map_mul' := fun x y => hi (by rw [ha, map_mul, map_mul, ha, ha]) }
  exact ⟨g, fun x y he => hf ((ha x).symm.trans ((congrArg i he).trans (ha y))),
    MonoidHom.ext ha⟩

set_option maxHeartbeats 1600000 in
theorem nonhyperlinear_embeddings : CommonEmbedding.{u,w} HasNonhyperlinearEmbeddings := by
  apply commonEmbedding_of_rankMetric
  intro k _ G _ hc d hd
  obtain ⟨H, _, hH, hl, hn⟩ := exists_nonhyperlinear_of_thompsonObstruction
    (thompsonObstruction_of_normalCentralizer normalCentralizer) k
  obtain ⟨e, he, _⟩ := exists_rankMetric_of_isLinearSofic hH hl
  obtain ⟨A, _, a, f, ha, hr, hf⟩ := exists_countable_joint_embedding G d hc hd
  obtain ⟨L, _, t, l, j, hL, hm, hi, hj, hri, _⟩ := exists_joint_embedding ha hH hr he
  obtain ⟨D, _, r, F, B, _, i, b, S, _, s, ι, hD, hI, hS, hg, hu, hfaith, hreal, hreg, hz,
    hdy, hE, hInf, hss, hfg, ht, hgen, hq, hmet, hns, hnd, hnb, hdlin, hblin, h⟩ :=
    (B0190.commonEmbeddings k (fun _ => L) (fun _ => hL)).1 (fun _ => t) (fun _ => hm)
  obtain ⟨hF, hFr, hFc, hι, hιr⟩ := h 0
  let φ : Bˣ →* Dˣ := Units.map i.toMonoidHom
  have hφ : Function.Injective φ := fun _ _ he => Units.ext (hreg.1 (congrArg Units.val he))
  obtain ⟨g, hg', heq⟩ := lift_embedding φ hφ (F 0) hF (fun x => by
    obtain ⟨z, he⟩ := hFc x
    exact ⟨_, he⟩)
  let ψ := fun m => l.comp (f m)
  have hψ (m) : Function.Injective (ψ m) := hi.comp (hf m).1
  have hψt (m) (x y : G m) : t (ψ m x) (ψ m y) = d m x y :=
    (hri _ _).trans ((hf m).2 x y)
  refine ⟨D, inferInstance, r, fun m => (F 0).comp (ψ m), B, inferInstance, i, b, S,
    inferInstance, s, fun m => (ι 0).comp (ψ m), hD, hI, hS, hg, hu, hfaith, hreal, hreg, hz,
    hdy, hE, hInf, hss, hfg, ht, hgen, hq, hmet, hns, hnd, hnb,
    fun hh => hn (isHyperlinear_of_injective ((ι 0).comp j) (hι.comp hj) hh),
    fun hh => hn (isHyperlinear_of_injective ((F 0).comp j) (hF.comp hj) hh),
    fun hh => hn (isHyperlinear_of_injective (g.comp j) (hg'.comp hj) hh),
    hdlin, hblin, fun m => ⟨⟨g.comp (ψ m), hg'.comp (hψ m), ?_⟩, hF.comp (hψ m),
      fun x y => (hFr _ _).trans (hψt m x y), fun x => hFc _, hι.comp (hψ m), ?_⟩⟩
  · exact congrArg (fun u : L →* Dˣ => u.comp (ψ m)) heq
  · intro x y
    simpa only [MonoidHom.comp_apply, hψt] using hιr (ψ m x) (ψ m y)

theorem commonNonhyperlinearGroups : CommonNonhyperlinearGroups.{u,v,w} := by
  refine ⟨nonhyperlinear_embeddings, ?_⟩
  intro k _ α P G _ g a hn H hc
  constructor
  · rintro ⟨d, hd, _⟩ j
    have hl := isLinearSofic_of_isRankMetric (hd j).1
    exact ((B0190.pictureProducts.{u,v,w} (α j) (P j) (G j) (g j) (a j) (hn j)).2.1 k).mp hl
  · intro hs
    apply (nonhyperlinear_embeddings k H hc).2
    exact fun j =>
      ((B0190.pictureProducts.{u,v,w} (α j) (P j) (G j) (g j) (a j) (hn j)).2.1 k).mpr (hs j)

end B0191
