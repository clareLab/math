module

public import B0194.Rank.DivisionGraph

@[expose] public noncomputable section

namespace B0194

variable {R U S : Type*} [Ring R] [Ring U] [Ring S]
  (φ : R →+* U) (ψ : R →+* S) (p : SylvesterRank U) (q : SylvesterRank S)

theorem rank_eq_on_divisionClosure_prod
    (he : ∀ m n (A : Mat R m n), p.rank (A.map φ) = q.rank (A.map ψ))
    {m n : ℕ} (X : Mat U m n) (Y : Mat S m n)
    (h : ∀ i j, (X i j, Y i j) ∈ divisionClosure (φ.prod ψ).range) :
    p.rank X = q.rank Y := by
  let r := p.comap (RingHom.fst U S)
  let s := q.comap (RingHom.snd U S)
  let A := Matrix.of fun i j => (X i j, Y i j)
  obtain ⟨a, b, k, B, hb, hr⟩ :=
    SylvesterRank.divisionClosure_linearization (φ.prod ψ).range m n A h
  choose C hc using fun i j => show ∃ z, (φ.prod ψ) z = B i j from hb i j
  have hB : B = (Matrix.of C).map (φ.prod ψ) := Matrix.ext fun i j => (hc i j).symm
  have hh : r.rank B = s.rank B := by
    rw [hB]
    exact he a b (Matrix.of C)
  rw [hr r, hr s, add_left_inj] at hh
  exact hh

theorem exists_pair_of_mem_divisionClosure
    (hu : ∀ y, q.scalarRank y = 1 → IsUnit y)
    (he : ∀ m n (A : Mat R m n), p.rank (A.map φ) = q.rank (A.map ψ))
    {x : U} (hx : x ∈ divisionClosure φ.range) :
    ∃ y : S, (x, y) ∈ divisionClosure (φ.prod ψ).range := by
  let T := divisionClosure (φ.prod ψ).range
  let L : Subring U :=
    { carrier := {a | ∃ b : S, (a, b) ∈ T}
      zero_mem' := ⟨0, T.zero_mem⟩
      one_mem' := ⟨1, T.one_mem⟩
      add_mem' := by
        rintro a b ⟨y, hy⟩ ⟨z, hz⟩
        exact ⟨y + z, T.add_mem hy hz⟩
      mul_mem' := by
        rintro a b ⟨y, hy⟩ ⟨z, hz⟩
        exact ⟨y * z, T.mul_mem hy hz⟩
      neg_mem' := by
        rintro a ⟨y, hy⟩
        exact ⟨-y, T.neg_mem hy⟩ }
  suffices divisionClosure φ.range ≤ L from this hx
  refine sInf_le ⟨?_, ?_⟩
  · rintro _ ⟨a, rfl⟩
    exact ⟨ψ a, le_divisionClosure (φ.prod ψ).range ⟨a, rfl⟩⟩
  · rintro a b ⟨y, hy⟩ hab hba
    have hh : p.scalarRank a = q.scalarRank y :=
      rank_eq_on_divisionClosure_prod φ ψ p q he
        (Matrix.of fun (_ _ : Fin 1) => a) (Matrix.of fun _ _ => y) fun _ _ => hy
    have ha : IsUnit a := isUnit_iff_exists.mpr ⟨b, hab, hba⟩
    obtain ⟨z, hyz, hzy⟩ := isUnit_iff_exists.mp (hu y (hh.symm.trans
      (SylvesterRank.scalarRank_eq_one ha)))
    exact ⟨z, inv_mem_divisionClosure _ hy (Prod.ext hab hyz) (Prod.ext hba hzy)⟩

theorem divisionClosure_ext {f g : divisionClosure φ.range →+* S}
    (h : ∀ a (x : divisionClosure φ.range), x.val = φ a → g x = f x) : g = f := by
  let T := divisionClosure φ.range
  let L := (g.eqLocus f).map T.subtype
  have hl : T ≤ L := by
    refine sInf_le ⟨?_, ?_⟩
    · rintro _ ⟨a, rfl⟩
      let x : T := ⟨φ a, le_divisionClosure φ.range ⟨a, rfl⟩⟩
      exact ⟨x, h a x rfl, rfl⟩
    · rintro a b ⟨x, hx, rfl⟩ hab hba
      let y : T := ⟨b, inv_mem_divisionClosure _ x.property hab hba⟩
      have hxy : x * y = 1 := Subtype.ext hab
      have hyx : y * x = 1 := Subtype.ext hba
      refine ⟨y, ?_, rfl⟩
      change g x = f x at hx
      change g y = f y
      have ho : f x * f y = 1 := by rw [← map_mul, hxy, map_one]
      rw [← mul_one (g y), ← ho, ← mul_assoc, ← hx, ← map_mul, hyx, map_one, one_mul]
  refine RingHom.ext fun x => ?_
  obtain ⟨y, hy, he⟩ := hl x.property
  have hyx : y = x := Subtype.ext he
  subst y
  exact hy

theorem divisionClosure_extension
    (hz : ∀ y, q.scalarRank y = 0 → y = 0)
    (hu : ∀ y, q.scalarRank y = 1 → IsUnit y)
    (he : ∀ m n (A : Mat R m n), p.rank (A.map φ) = q.rank (A.map ψ)) :
    ∃ f : divisionClosure φ.range →+* S,
      (∀ a (x : divisionClosure φ.range), x.val = φ a → f x = ψ a) ∧
      (∀ m n (A : Mat (divisionClosure φ.range) m n),
        p.rank (A.map Subtype.val) = q.rank (A.map f)) ∧
      ∀ g : divisionClosure φ.range →+* S,
        (∀ a (x : divisionClosure φ.range), x.val = φ a → g x = ψ a) → g = f := by
  let T := divisionClosure (φ.prod ψ).range
  have unique (x : U) (y z : S) (hy : (x, y) ∈ T) (hz' : (x, z) ∈ T) : y = z := by
    have hh : (x - x, y - z) ∈ T := T.sub_mem hy hz'
    have hq : p.scalarRank (x - x) = q.scalarRank (y - z) :=
      rank_eq_on_divisionClosure_prod φ ψ p q he
        (Matrix.of fun (_ _ : Fin 1) => x - x) (Matrix.of fun _ _ => y - z) fun _ _ => hh
    rw [sub_self, SylvesterRank.scalarRank_zero] at hq
    exact sub_eq_zero.mp (hz _ hq.symm)
  choose g hg using fun x : divisionClosure φ.range =>
    exists_pair_of_mem_divisionClosure φ ψ p q hu he x.property
  let f : divisionClosure φ.range →+* S :=
    { toFun := g
      map_zero' := unique 0 _ _ (hg 0) T.zero_mem
      map_one' := unique 1 _ _ (hg 1) T.one_mem
      map_add' := fun a b => unique _ _ _ (hg (a + b)) (T.add_mem (hg a) (hg b))
      map_mul' := fun a b => unique _ _ _ (hg (a * b)) (T.mul_mem (hg a) (hg b)) }
  have hf (a) (x : divisionClosure φ.range) (hx : x.val = φ a) : f x = ψ a := by
    refine unique _ _ _ (hg x) ?_
    rw [hx]
    exact le_divisionClosure (φ.prod ψ).range ⟨a, rfl⟩
  exact ⟨f, hf, fun _ _ A => rank_eq_on_divisionClosure_prod φ ψ p q he _ _
    fun i j => hg (A i j), fun _ h => divisionClosure_ext φ fun a x hx =>
      (h a x hx).trans (hf a x hx).symm⟩

end B0194
