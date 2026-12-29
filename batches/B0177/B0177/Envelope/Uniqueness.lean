module

public import B0177.Envelope.Epimorphism
public import B0177.Amalgamation.Amalgam

@[expose] public noncomputable section

namespace B0177

universe u

variable {R U V W : Type u} [Ring R] [Ring U] [Ring V] [Ring W]

theorem IsRingEpi.lift {i : R →+* V} (hi : IsRingEpi i) (f : R →+* U)
    (j : V →+* W) (k : U →+* W) (h : j.comp i = k.comp f)
    (hk : Function.Injective k) (hU : IsVonNeumannRegular U) :
    ∃ g : V →+* U, g.comp i = f ∧ k.comp g = j := by
  obtain ⟨G, _, a, b, hb, he, ht⟩ := hU.exists_retraction k hk
  have H (r : R) (x : W) : b (j (i r) * x) = a (j (i r)) * b x := by
    rw [← RingHom.comp_apply, h]
    exact he _ _
  choose g hg using fun v => ht _ (hi.commutes_of_comp j a b hb H v)
  let φ : V →+* U :=
    { toFun := g
      map_one' := hk (by rw [hg, map_one, map_one])
      map_zero' := hk (by rw [hg, map_zero, map_zero])
      map_add' := fun x y => hk (by rw [hg, map_add, map_add, hg, hg])
      map_mul' := fun x y => hk (by rw [hg, map_mul, map_mul, hg, hg]) }
  refine ⟨φ, RingHom.ext fun x => hk ?_, RingHom.ext hg⟩
  exact (hg _).trans (RingHom.congr_fun h x)

theorem SylvesterRank.InducedBy.injective {r : SylvesterRank R} {s : SylvesterRank U}
    {f : R →+* U} (h : r.InducedBy f s) (hr : r.IsFaithful) : Function.Injective f := by
  intro x y he
  let A : RM R 1 1 := Matrix.of fun _ _ => x - y
  have ha : A.map f = 0 := by ext; simp [A, he]
  have h0 : r.rank A = 0 := by rw [← h, ha, s.rank_zero]
  exact sub_eq_zero.mp (congrArg (fun M : RM R 1 1 => M 0 0) (hr A h0))

theorem epicRegularEnvelope : Criteria.EpicRegularEnvelope.{u} := by
  intro R U V _ _ _ r s t f g hU hV hs ht hf hg he
  obtain ⟨W, _, w, j, k, hjk, _, hj, hk⟩ :=
    exists_amalgam f g s t (fun m n A => (hf A).trans (hg A).symm)
  obtain ⟨a, ha, hka⟩ := he.lift g j k hjk (hk.injective ht) hV
  have hu (b : U →+* V) (hb : b.comp f = g) : b = a := he _ b a (hb.trans ha.symm)
  refine ⟨⟨a, ha, hu⟩, fun b hb => ?_⟩
  rw [hu b hb]
  have hi : s.InducedBy a t := by
    intro m n A
    rw [← hk, ← hj A, ← hka, Matrix.map_map]
    rfl
  refine ⟨hi.injective hs, hi, fun he' => ⟨hi.injective hs, ?_⟩⟩
  obtain ⟨c, hc, _⟩ := he'.lift f k j hjk.symm (hj.injective hs) hU
  have heq : a.comp c = RingHom.id V := by
    apply he'
    rw [RingHom.comp_assoc, hc, ha, RingHom.id_comp]
  exact fun v => ⟨c v, RingHom.congr_fun heq v⟩

end B0177
