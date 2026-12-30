module

public import B0194.Rank.RelativeExtension

@[expose] public noncomputable section

namespace B0194.GroupDouble

open SemidirectProduct

universe u

variable {F G Q : Type u} [Group F] [Group G] [Group Q] {K : Subgroup G}
  {p : G →* Q} {i : F →* G} (hk : K ≤ i.range)

theorem fold_false (i : F →* G) (x : G) : fold i (doubleMap i false x) = x := by
  change (inclusion i (doubleMap i false x)).right = x
  rw [inclusion_apply]
  rfl

theorem eq_false (y : GroupDouble i) (hy : (inclusion i y).left = 1) :
    doubleMap i false (fold i y) = y := by
  have he := evaluate_inclusion i y 1
  rw [hy, map_one, map_one, map_one, one_mul, one_mul] at he
  exact (mul_inv_eq_one.mp he.symm).symm

include hk

theorem action_trivial (g : G) (hg : g ∈ K) (hn : K.Normal) : action i g = 1 := by
  have he : (g • ·) = (id : G ⧸ i.range → G ⧸ i.range) := by
    funext x
    induction x using Quotient.inductionOn with
    | _ y =>
      change (↑(g * y) : G ⧸ i.range) = ↑y
      symm
      apply QuotientGroup.eq.mpr
      apply hk
      simpa only [inv_inv, mul_assoc] using hn.conj_mem g hg y⁻¹
  apply MulEquiv.ext
  intro x
  change FreeGroup.map (g • ·) x = x
  rw [he]
  simp

theorem normal_map (hn : K.Normal) : (K.map (doubleMap i false)).Normal := by
  have he (y : GroupDouble i) (x : G) (hx : x ∈ K) :
      y * doubleMap i false x * y⁻¹ ∈ K.map (doubleMap i false) := by
    induction y using Monoid.PushoutI.induction_on generalizing x with
    | of b g =>
      have hh (t : G) (ht : t ∈ K) : doubleMap i false t = doubleMap i b t := by
        cases b
        · rfl
        obtain ⟨z, rfl⟩ := hk ht
        exact DFunLike.congr_fun (doubleMap_agree i) z
      refine ⟨_, hn.conj_mem x hx g, ?_⟩
      rw [hh _ (hn.conj_mem x hx g), hh x hx, map_mul, map_mul, map_inv]
      rfl
    | base f =>
      rw [← Monoid.PushoutI.of_apply_eq_base _ false]
      refine ⟨_, hn.conj_mem x hx (i f), ?_⟩
      rw [map_mul, map_mul, map_inv]
      rfl
    | mul a b ha hb =>
      obtain ⟨z, hz, he⟩ := hb x hx
      rw [show a * b * doubleMap i false x * (a * b)⁻¹ =
        a * (b * doubleMap i false x * b⁻¹) * a⁻¹ by group, ← he]
      exact ha z hz
  constructor
  rintro _ ⟨x, hx, rfl⟩ y
  exact he y x hx

theorem relativeExtension (h : RelativeExtension p K) :
    RelativeExtension (p.comp (fold i)) (K.map (doubleMap i false)) := by
  apply h.lift (fold i) (normal_map hk h.normal)
  · rintro _ ⟨x, hx, rfl⟩
    change fold i (doubleMap i false x) ∈ K
    rwa [fold_false]
  intro L _ s hs
  let q : L →* FreeGroup (G ⧸ i.range) :=
    { toFun := fun x => (inclusion i (s x)).left
      map_one' := by simp
      map_mul' := fun x y => by
        rw [map_mul, map_mul, SemidirectProduct.mul_left]
        change _ * action i (fold i (s x)) _ = _
        rw [action_trivial hk _ (hs x) h.normal]
        rfl }
  have he : (K.map (doubleMap i false)).comap s = q.ker := by
    ext x
    constructor
    · intro hx
      obtain ⟨z, _, hz⟩ := hx
      change (inclusion i (s x)).left = 1
      rw [← hz, inclusion_apply]
      rfl
    · exact fun hx => ⟨_, hs x, eq_false (s x) hx⟩
  rw [he]
  exact RankTransfer.free q

end B0194.GroupDouble
