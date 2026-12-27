module

public import B0145.Fano.Coordinates

@[expose] public section

namespace B0145.Fano

open B0017.Statements B0017.Z4Cube Finset

noncomputable section

def phi (x : Label) (u : V) : Fin 2 := if x = 2 then u.1 + u.2.2 else 0

theorem two_mem_line : (2 : Label) ∈ line 6 := by decide

theorem phi_outside {x : Label} (hx : x ∉ line 6) (u : V) : phi x u = 0 := by
  have h : x ≠ 2 := fun e => hx (e ▸ two_mem_line)
  rw [phi, ite_eq_right h]

theorem phi_zero : ∀ x : Label, phi x 0 = 0 := by decide

theorem bit_double : ∀ a : Fin 2, a + a = 0 := by decide

theorem mem_line_iff {x a : Label} : x ∈ line a ↔ ortho x (normal a) := by
  simp only [line, mem_filter, mem_univ, true_and]

theorem low_zero : low (0 : W) = 0 := rfl

variable {E : Type} [AddCommGroup E]

structure DigitCondition (H : Label → AddSubgroup (Ambient E)) : Prop where
  aligned : Aligned H
  double : ∀ x, x ∉ line 6 → ((0 : W), (2 : Fin 4), (0 : E)) ∈ H x
  digit : ∀ x ∈ line 6, ∀ g ∈ H x, lo g.2.1 = phi x (low g.1)

variable (exp : ∀ t : E, t + t = 0) {H : Label → AddSubgroup (Ambient E)} (dc : DigitCondition H)

include dc in
theorem ortho_of_mem {x : Label} {p : V × Digits E} (h : (digitsEquiv E).symm p ∈ H x) :
    ortho x p.1 := by
  have m : proj ((digitsEquiv E).symm p) ∈ (projImage (H x) : Set V) :=
    AddSubgroup.mem_map_of_mem proj h
  rw [dc.aligned x, proj_symm] at m
  exact m

include dc in
theorem exists_over {x : Label} {u : V} (hu : ortho x u) : ∃ g ∈ H x, low g.1 = u := by
  have m : u ∈ (projImage (H x) : Set V) := by rw [dc.aligned x]; exact hu
  obtain ⟨g, hg, e⟩ := AddSubgroup.mem_map.mp m
  exact ⟨g, hg, e⟩

include dc in
theorem delta_mem {x : Label} (hx : x ∉ line 6) : digitVec 0 1 ∈ U exp H x := by
  rw [mem_U, ← digitsEquiv_delta, Equiv.symm_apply_apply]
  exact dc.double x hx

theorem double_mem_U {x : Label} {g : Ambient E} (hg : g ∈ H x) :
    digitVec (low g.1) (lo g.2.1) ∈ U exp H x := by
  rw [mem_U, ← digitsEquiv_double exp, Equiv.symm_apply_apply]
  exact (H x).add_mem hg hg

include dc in
theorem plane_mem {x : Label} {u : V} (hu : ortho x u) : digitVec u (phi x u) ∈ U exp H x := by
  obtain ⟨g, hg, rfl⟩ := exists_over dc hu
  by_cases hx : x ∈ line 6
  · rw [← dc.digit x hx g hg]
    exact double_mem_U exp hg
  · rw [phi_outside hx]
    have h1 := double_mem_U exp hg
    rcases bit_cases (lo g.2.1) with c | c
    · rwa [c] at h1
    · rw [c] at h1
      have h2 := (U exp H x).add_mem h1 (delta_mem exp dc hx)
      rwa [← digitVec_add, add_zero, bit_double] at h2

include dc in
theorem min_mem {x : Label} {m : V} {c : Fin 2} (hm : ortho x m)
    (hc : x ∈ line 6 → c = phi x m) : digitVec m c ∈ U exp H x := by
  by_cases hx : x ∈ line 6
  · rw [hc hx]
    exact plane_mem exp dc hm
  · have h1 := plane_mem exp dc hm
    rw [phi_outside hx] at h1
    rcases bit_cases c with rfl | rfl
    · exact h1
    · have h2 := (U exp H x).add_mem h1 (delta_mem exp dc hx)
      rwa [← digitVec_add, add_zero, zero_add] at h2

include dc in
theorem add_delta {x : Label} (hx : x ∉ line 6) {u : V} {κ : Digits E}
    (h : (digitsEquiv E).symm (u, κ) ∈ H x) :
    (digitsEquiv E).symm (u, κ + digitVec 0 1) ∈ H x := by
  have e := digitsEquiv_add ((digitsEquiv E).symm (u, κ)) ((0 : W), (2 : Fin 4), (0 : E))
  rw [Equiv.apply_symm_apply, digitsEquiv_delta] at e
  simp only [low_zero, carry_zero, lo_two, mul_zero, digitVec_zero, Prod.mk_zero_zero,
    add_zero] at e
  have target : ((u, κ + digitVec 0 1) : V × Digits E) = (u, κ) + (0, digitVec 0 1) :=
    Prod.ext (add_zero _).symm rfl
  rw [target, ← e, Equiv.symm_apply_apply]
  exact (H x).add_mem h (dc.double x hx)

include dc in
theorem shift_mem {x : Label} {u : V} {κ m : Digits E}
    (h : (digitsEquiv E).symm (u, κ) ∈ H x) (hm : m ∈ U exp H x) :
    (digitsEquiv E).symm (u, κ + m) ∈ H x := by
  rw [mem_U] at hm
  have e := digitsEquiv_add ((digitsEquiv E).symm (u, κ)) ((digitsEquiv E).symm (0, m))
  simp only [Equiv.apply_symm_apply, low_symm, lo_symm, carry_zero] at e
  have base : ∀ d : Fin 2, ((u, κ + m + digitVec 0 d) : V × Digits E) =
      (u, κ) + (0, m) + (0, digitVec 0 d) := fun d =>
    Prod.ext (by simp only [Prod.fst_add, add_zero]) rfl
  have hs : (digitsEquiv E).symm (u, κ + m + digitVec 0 (κ.1.2.1 * m.1.2.1)) ∈ H x := by
    rw [base, ← e, Equiv.symm_apply_apply]
    exact (H x).add_mem h hm
  by_cases hx : x ∈ line 6
  · have hz : m.1.2.1 = 0 := by
      have d := dc.digit x hx _ hm
      rwa [lo_symm, low_symm, phi_zero] at d
    rwa [hz, mul_zero, digitVec_zero, add_zero] at hs
  · rcases bit_cases (κ.1.2.1 * m.1.2.1) with c | c
    · rwa [c, digitVec_zero, add_zero] at hs
    · rw [c] at hs
      have h2 := add_delta dc hx hs
      rwa [add_assoc (κ + m), digits_two exp, add_zero] at h2

include dc in
theorem shift_iff {x : Label} {u : V} {κ m : Digits E} (hm : m ∈ U exp H x) :
    (digitsEquiv E).symm (u, κ + m) ∈ H x ↔ (digitsEquiv E).symm (u, κ) ∈ H x := by
  constructor
  · intro h
    have h2 := shift_mem exp dc h hm
    rwa [add_assoc, digits_two exp, add_zero] at h2
  · intro h
    exact shift_mem exp dc h hm

include exp dc in
theorem digits_add_mem {x : Label} {u v : V} {κ μ : Digits E}
    (hp : (digitsEquiv E).symm (u, κ) ∈ H x) (hq : (digitsEquiv E).symm (v, μ) ∈ H x) :
    (digitsEquiv E).symm (u + v, κ + μ + digitVec (carry u v) (phi x u * phi x v)) ∈ H x := by
  have e := digitsEquiv_add ((digitsEquiv E).symm (u, κ)) ((digitsEquiv E).symm (v, μ))
  simp only [Equiv.apply_symm_apply, low_symm, lo_symm] at e
  have base : ∀ d : Fin 2, ((u + v, κ + μ + digitVec (carry u v) d) : V × Digits E) =
      (u, κ) + (v, μ) + (0, digitVec (carry u v) d) := fun d => Prod.ext (add_zero _).symm rfl
  have hs : (digitsEquiv E).symm (u + v, κ + μ + digitVec (carry u v) (κ.1.2.1 * μ.1.2.1)) ∈
      H x := by
    rw [base, ← e, Equiv.symm_apply_apply]
    exact (H x).add_mem hp hq
  by_cases hx : x ∈ line 6
  · have hp' := dc.digit x hx _ hp
    have hq' := dc.digit x hx _ hq
    rw [lo_symm, low_symm] at hp' hq'
    rwa [hp', hq'] at hs
  · rw [phi_outside hx, phi_outside hx, mul_zero]
    have hd : digitVec 0 (κ.1.2.1 * μ.1.2.1) ∈ U exp H x := by
      rcases bit_cases (κ.1.2.1 * μ.1.2.1) with c | c
      · rw [c]
        exact (U exp H x).zero_mem
      · rw [c]
        exact delta_mem exp dc hx
    have h2 := shift_mem exp dc hs hd
    rwa [add_assoc (κ + μ), ← digitVec_add, add_zero, bit_double] at h2

end

end B0145.Fano
