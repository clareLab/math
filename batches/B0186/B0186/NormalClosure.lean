module

public import B0186.Statements.Main

public section

namespace B0186

open Statements

universe u

variable {S T : Type} {R : Set (FreeGroup S)} {U : Set (FreeGroup T)}

theorem areaLE_mono {x : FreeGroup S} {k l : ℕ} (h : areaLE R k x) (hkl : k ≤ l) :
    areaLE R l x := by
  obtain ⟨w, hw, hr, e⟩ := h
  exact ⟨w, hw.trans hkl, hr, e⟩

theorem areaLE_mul {x y : FreeGroup S} (hx : ∃ k, areaLE R k x)
    (hy : ∃ k, areaLE R k y) : ∃ k, areaLE R k (x * y) := by
  obtain ⟨_, a, -, ha, rfl⟩ := hx
  obtain ⟨_, b, -, hb, rfl⟩ := hy
  refine ⟨_, a ++ b, le_rfl, ?_, by rw [List.map_append, List.prod_append]⟩
  intro z hz
  exact (List.mem_append.mp hz).elim (ha z) (hb z)

theorem areaLE_of_mem {x : FreeGroup S} (hx : x ∈ Subgroup.normalClosure R) :
    ∃ k, areaLE R k x := by
  have h : (∃ k, areaLE R k x) ∧ (∃ k, areaLE R k x⁻¹) := by
    refine Subgroup.closure_induction (fun z hz => ?_) ?_
      (fun a b _ _ ha hb => ?_) (fun a _ ha => ?_) hx
    · obtain ⟨r, hr, hc⟩ := Group.mem_conjugatesOfSet_iff.mp hz
      obtain ⟨g, rfl⟩ := isConj_iff.mp hc
      constructor
      · exact ⟨1, [(g, r, true)], le_rfl, by simpa, by simp⟩
      · exact ⟨1, [(g, r, false)], le_rfl, by simpa, by simp [mul_assoc]⟩
    · simp only [inv_one, and_self]
      exact ⟨0, [], le_rfl, by simp, rfl⟩
    · rw [mul_inv_rev]
      exact ⟨areaLE_mul ha.1 hb.1, areaLE_mul hb.2 ha.2⟩
    · rw [inv_inv]
      exact ha.symm
  exact h.1

theorem lift_presentation (p : PresentedGroup U →* PresentedGroup R) :
    ∃ a : FreeGroup T →* FreeGroup S,
      ∀ z, PresentedGroup.mk R (a z) = p (PresentedGroup.mk U z) := by
  choose f hf using fun t : T =>
    PresentedGroup.mk_surjective R (p (PresentedGroup.mk U (FreeGroup.of t)))
  have e : (PresentedGroup.mk R).comp (FreeGroup.lift f) = p.comp (PresentedGroup.mk U) :=
    FreeGroup.ext_hom _ _ fun t => by simpa using hf t
  exact ⟨FreeGroup.lift f, DFunLike.congr_fun e⟩

theorem bounded_areaLE {I : Type} [Finite I] (w : I → FreeGroup S)
    (hw : ∀ i, w i ∈ Subgroup.normalClosure R) :
    ∃ K : ℕ, ∀ i, areaLE R K (w i) := by
  classical
  let := Fintype.ofFinite I
  choose k hk using fun i => areaLE_of_mem (hw i)
  exact ⟨Finset.univ.sup k, fun i =>
    areaLE_mono (hk i) (Finset.le_sup (f := k) (Finset.mem_univ i))⟩

theorem liftBounds_of_lifts [Fintype S] (hU : U.Finite)
    {i : PresentedGroup R →* PresentedGroup U} {p : PresentedGroup U →* PresentedGroup R}
    (hi : ∀ x, p (i x) = x)
    {a : FreeGroup T →* FreeGroup S} {b : FreeGroup S →* FreeGroup T}
    (ha : ∀ z, PresentedGroup.mk R (a z) = p (PresentedGroup.mk U z))
    (hb : ∀ z, PresentedGroup.mk U (b z) = i (PresentedGroup.mk R z)) :
    ∃ K L, liftBounds R U a b K L := by
  classical
  let := hU.fintype
  obtain ⟨k, hk⟩ := bounded_areaLE (R := R) (fun u : U => a u.val) fun u => by
    rw [← PresentedGroup.mk_eq_one_iff, ha, PresentedGroup.one_of_mem u.property, map_one]
  obtain ⟨j, hj⟩ := bounded_areaLE (R := R)
    (fun s => a (b (FreeGroup.of s)) * (FreeGroup.of s)⁻¹) fun s => by
      rw [← PresentedGroup.mk_eq_one_iff, map_mul, ha, hb, hi, map_inv, mul_inv_cancel]
  let w := fun s => (b (FreeGroup.of s)).toWord
  let d := fun s => (w s).length
  refine ⟨k + j + 1, Finset.univ.sup d + 1, by omega, by omega, ?_, ?_, ?_, ?_⟩
  · exact fun t ht => areaLE_mono (hk ⟨t, ht⟩) (by omega)
  · exact fun s => areaLE_mono (hj s) (by omega)
  · intro s
    exact ⟨w s, (Finset.le_sup (f := d) (Finset.mem_univ s)).trans (Nat.le_succ _),
      FreeGroup.mk_toWord⟩
  · intro r hr
    rw [← PresentedGroup.mk_eq_one_iff, hb, PresentedGroup.one_of_mem hr, map_one]

theorem liftBounds_mono {a : FreeGroup T →* FreeGroup S} {b : FreeGroup S →* FreeGroup T}
    {K K' L : ℕ} (h : liftBounds R U a b K L) (hk : K ≤ K') : liftBounds R U a b K' L := by
  obtain ⟨k, l, u, v, w, t⟩ := h
  exact ⟨k.trans_le hk, l, fun z hz => areaLE_mono (u z hz) hk,
    fun s => areaLE_mono (v s) hk, w, t⟩

theorem substitutions [Fintype S] [Fintype T] (hR : R.Finite) (hU : U.Finite)
    (e : PresentedGroup R ≃* PresentedGroup U) :
    ∃ a b K H L, liftBounds R U b a K H ∧ liftBounds U R a b K L := by
  obtain ⟨a, ha⟩ := lift_presentation e.toMonoidHom
  obtain ⟨b, hb⟩ := lift_presentation e.symm.toMonoidHom
  obtain ⟨k, H, hk⟩ := liftBounds_of_lifts hU (i := e.toMonoidHom)
    (p := e.symm.toMonoidHom) e.symm_apply_apply hb ha
  obtain ⟨j, L, hj⟩ := liftBounds_of_lifts hR (i := e.symm.toMonoidHom)
    (p := e.toMonoidHom) e.apply_symm_apply ha hb
  exact ⟨a, b, max k j, H, L, liftBounds_mono hk (le_max_left _ _),
    liftBounds_mono hj (le_max_right _ _)⟩

end B0186
