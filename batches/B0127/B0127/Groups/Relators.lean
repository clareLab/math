module

public import B0127.Groups.RelationSystem
public import B0127.Groups.WordPerm
public import Mathlib.GroupTheory.PresentedGroup

@[expose] public section

namespace B0127.Groups

open B0060 B0060.Statements

def squareWord {V : Type} (v : V) : List (V × Bool) := [(v, true), (v, true)]

def commutatorWord {V : Type} (u v : V) : List (V × Bool) :=
  [(u, true), (v, true), (u, false), (v, false)]

def tripleWord {V : Type} (t : V × V × V × Bool) : List (V × Bool) :=
  [(t.1, true), (t.2.1, true), (t.2.2.1, true)]

def conjugacyWord {V : Type} (t : V × V × V × Bool) : List (V × Bool) :=
  [(t.1, true), (t.2.1, true), (t.1, true), (t.2.2.1, false)]

namespace RelSystem

variable {V : Type} (𝓡 : RelSystem V)

def relWords (L : List V) : List (List (V × Bool)) :=
  L.map squareWord ++
    𝓡.par.flatMap (fun t => [commutatorWord t.1 t.2.1, commutatorWord t.1 t.2.2.1,
      commutatorWord t.2.1 t.2.2.1, tripleWord t]) ++
    𝓡.conj.map conjugacyWord

def Unsigned : Prop := (∀ t ∈ 𝓡.par, t.2.2.2 = false) ∧ ∀ t ∈ 𝓡.conj, t.2.2.2 = false

section Group

variable {M : Type*} [Group M] (f : V → M)

theorem wordVal_squareWord (v : V) : wordVal f (squareWord v) = f v * f v := by
  simp [squareWord, wordVal_cons, wordVal_nil]

theorem wordVal_commutatorWord (u v : V) :
    wordVal f (commutatorWord u v) = f u * f v * (f u)⁻¹ * (f v)⁻¹ := by
  simp [commutatorWord, wordVal_cons, wordVal_nil, mul_assoc]

theorem wordVal_tripleWord (t : V × V × V × Bool) :
    wordVal f (tripleWord t) = f t.1 * f t.2.1 * f t.2.2.1 := by
  simp [tripleWord, wordVal_cons, wordVal_nil, mul_assoc]

theorem wordVal_conjugacyWord (t : V × V × V × Bool) :
    wordVal f (conjugacyWord t) = f t.1 * f t.2.1 * f t.1 * (f t.2.2.1)⁻¹ := by
  simp [conjugacyWord, wordVal_cons, wordVal_nil, mul_assoc]

theorem commute_of_wordVal {u v : V} (h : wordVal f (commutatorWord u v) = 1) :
    f u * f v = f v * f u := by
  rw [wordVal_commutatorWord] at h
  have h2 := congrArg (· * f v * f u) h
  simpa [mul_assoc] using h2

theorem eq_of_wordVal_conjugacyWord {t : V × V × V × Bool}
    (h : wordVal f (conjugacyWord t) = 1) : f t.1 * f t.2.1 * f t.1 = f t.2.2.1 := by
  rw [wordVal_conjugacyWord] at h
  exact mul_inv_eq_one.mp h

end Group

section Unitary

variable {𝒜 : Type*} [Ring 𝒜] [StarRing 𝒜] (v : V → unitary 𝒜)

theorem holds_of_wordVal {L : List V} (hL : ∀ x, x ∈ L) (hu : 𝓡.Unsigned)
    (h : ∀ r ∈ 𝓡.relWords L, wordVal v r = 1) : 𝓡.Holds fun x => (v x : 𝒜) := by
  have hsq : ∀ x, v x * v x = 1 := fun x => by
    rw [← wordVal_squareWord]
    exact h _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem (hL x))))
  have hpar : ∀ t ∈ 𝓡.par, ∀ r ∈ [commutatorWord t.1 t.2.1, commutatorWord t.1 t.2.2.1,
      commutatorWord t.2.1 t.2.2.1, tripleWord t], wordVal v r = 1 := fun t ht r hr =>
    h r (List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨t, ht, hr⟩)))
  have hcomm : ∀ x y : V, v x * v y = v y * v x → Commute (v x : 𝒜) (v y : 𝒜) :=
    fun x y hxy => congrArg Subtype.val hxy
  have hsq' : ∀ x, (v x : 𝒜) * v x = 1 := fun x => congrArg Subtype.val (hsq x)
  refine ⟨fun x => ?_, hsq', fun t ht => ?_, fun t ht => ?_⟩
  · show star (v x : 𝒜) = v x
    calc star (v x : 𝒜) = star (v x : 𝒜) * ((v x : 𝒜) * v x) := by rw [hsq', mul_one]
      _ = star (v x : 𝒜) * v x * v x := by rw [mul_assoc]
      _ = v x := by rw [Unitary.coe_star_mul_self, one_mul]
  · have h1 := hpar t ht
    refine ⟨hcomm _ _ (commute_of_wordVal v (h1 _ (by simp))),
      hcomm _ _ (commute_of_wordVal v (h1 _ (by simp))),
      hcomm _ _ (commute_of_wordVal v (h1 _ (by simp))), ?_⟩
    have h2 := h1 (tripleWord t) (by simp)
    rw [wordVal_tripleWord] at h2
    rw [hu.1 t ht]
    exact congrArg Subtype.val h2
  · have h2 := eq_of_wordVal_conjugacyWord v
      (h _ (List.mem_append_right _ (List.mem_map_of_mem ht)))
    rw [hu.2 t ht]
    show (v t.1 : 𝒜) * v t.2.1 * v t.1 = 1 * v t.2.2.1
    rw [one_mul]
    exact congrArg Subtype.val h2

end Unitary

section Presented

def relSet (L : List V) : Set (FreeGroup V) := {w | ∃ r ∈ 𝓡.relWords L, w = FreeGroup.mk r}

abbrev Γ (L : List V) : Type := PresentedGroup (𝓡.relSet L)

variable {R : Type*} [Ring R] [StarRing R] {X : V → R}

def unitOf (X : V → R) (h : ∀ v, X v * X v = 1) (v : V) : Rˣ := ⟨X v, X v, h v, h v⟩

theorem Holds.wordVal_eq_one (h : 𝓡.Holds X) (hu : 𝓡.Unsigned) {L : List V} {r : List (V × Bool)}
    (hr : r ∈ 𝓡.relWords L) : wordVal (unitOf X h.sq) r = 1 := by
  have hc : ∀ x y : V, Commute (X x) (X y) → unitOf X h.sq x * unitOf X h.sq y =
      unitOf X h.sq y * unitOf X h.sq x := fun x y hxy => Units.ext hxy.eq
  rcases List.mem_append.mp hr with hr | hr
  · rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨x, -, rfl⟩ := List.mem_map.mp hr
      rw [wordVal_squareWord]
      exact Units.ext (h.sq x)
    · obtain ⟨t, ht, hr⟩ := List.mem_flatMap.mp hr
      have ho := h.par t ht
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · rw [wordVal_commutatorWord, hc _ _ ho.ab, mul_inv_cancel_right, mul_inv_cancel]
      · rw [wordVal_commutatorWord, hc _ _ ho.ac, mul_inv_cancel_right, mul_inv_cancel]
      · rw [wordVal_commutatorWord, hc _ _ ho.bc, mul_inv_cancel_right, mul_inv_cancel]
      · rw [wordVal_tripleWord]
        refine Units.ext ?_
        have hp := ho.prod
        rw [hu.1 t ht] at hp
        exact hp
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    rw [wordVal_conjugacyWord, mul_inv_eq_one]
    refine Units.ext ?_
    have hp := h.conj t ht
    rw [hu.2 t ht] at hp
    exact hp.trans (one_mul _)

noncomputable def Holds.toUnits (h : 𝓡.Holds X) (hu : 𝓡.Unsigned) (L : List V) :
    𝓡.Γ L →* Rˣ :=
  PresentedGroup.toGroup (f := unitOf X h.sq) (by
    rintro w ⟨r, hr, rfl⟩
    rw [FreeGroup.lift_mk]
    exact h.wordVal_eq_one 𝓡 hu hr)

theorem Holds.eq_one_of_of_eq_one (h : 𝓡.Holds X) (hu : 𝓡.Unsigned) {L : List V} {a : V}
    (ha : (PresentedGroup.of a : 𝓡.Γ L) = 1) : X a = 1 := by
  have e := congrArg (fun g => ((h.toUnits 𝓡 hu L g : Rˣ) : R)) ha
  simpa [Holds.toUnits, PresentedGroup.toGroup.of, unitOf] using e

end Presented

end RelSystem

end B0127.Groups
