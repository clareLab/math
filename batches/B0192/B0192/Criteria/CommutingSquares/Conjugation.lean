module

public import B0192.Tree.PushoutCoordinates
public import B0192.Hughes.CharacterGroup
public import B0192.LocallyIndicable.Basic

@[expose] public section

namespace B0192.CommutingSquares

universe u

variable {G Q : Type u} [Group G] [Group Q] {p : G →* Q}
  (s : Q → G) (hs : ∀ q, p (s q) = q)

include hs in
theorem fg_kernel [Finite Q] [IsMulFG G] : IsMulFG p.ker := by
  classical
  obtain ⟨S, hS⟩ := Group.isMulFG_iff.mp (inferInstance : IsMulFG G)
  let f (z : Q × S) := sectionCocycle s hs z.1 z.2.val
  let H := Subgroup.closure (Set.range f)
  have he (x : G) : ∀ q, sectionCocycle s hs q x ∈ H := by
    have hx : x ∈ Subgroup.closure (S : Set G) := by rw [hS]; exact Subgroup.mem_top _
    induction hx using Subgroup.closure_induction with
    | mem a ha => exact fun q => Subgroup.subset_closure ⟨(q, ⟨a, ha⟩), rfl⟩
    | one =>
      intro q
      have h : sectionCocycle s hs q 1 = 1 := Subtype.ext (by simp [sectionCocycle])
      rw [h]
      exact H.one_mem
    | mul a b _ _ ha hb =>
      intro q
      rw [sectionCocycle_mul]
      exact H.mul_mem (ha _) (hb _)
    | inv a _ ha =>
      intro q
      have h : sectionCocycle s hs q a⁻¹ = (sectionCocycle s hs (q * p a⁻¹) a)⁻¹ := by
        apply eq_inv_of_mul_eq_one_left
        rw [← sectionCocycle_mul, inv_mul_cancel]
        exact Subtype.ext (by simp [sectionCocycle])
      rw [h]
      exact H.inv_mem (ha _)
  have hh : H = ⊤ := by
    apply top_unique
    intro x _
    rw [← sectionCocycle_conjugate s hs 1 x]
    exact he _ _
  exact Subgroup.isMulFG_top_iff.mp
    (show (⊤ : Subgroup p.ker).FG from (Subgroup.fg_iff _).mpr
      ⟨Set.range f, hh, Set.finite_range f⟩)

def conjugation (p : G →* Q) (g : G) : p.ker →* p.ker :=
  ((MulAut.conj g).toMonoidHom.comp p.ker.subtype).codRestrict p.ker fun x =>
    Subgroup.Normal.conj_mem _ x.2 g

theorem conjugation_eq (hc : ∀ a b : p.ker, a * b = b * a)
    {g h : G} (he : p g = p h) (x : p.ker) :
    conjugation p g x = conjugation p h x := by
  let k : p.ker := ⟨h⁻¹ * g, by rw [MonoidHom.mem_ker, map_mul, map_inv, he, inv_mul_cancel]⟩
  have hk : k.val * x.val = x.val * k.val := congrArg Subtype.val (hc k x)
  have hg : g = h * k.val := (mul_inv_cancel_left _ _).symm
  apply Subtype.ext
  change g * x.val * g⁻¹ = h * x.val * h⁻¹
  rw [hg, mul_inv_rev, mul_assoc h k.val, hk]
  simp [mul_assoc]

theorem conjugation_mul (g h : G) (x : p.ker) :
    conjugation p (g * h) x = conjugation p g (conjugation p h x) := by
  apply Subtype.ext
  change g * h * x.val * (g * h)⁻¹ = g * (h * x.val * h⁻¹) * g⁻¹
  simp [mul_assoc]

abbrev Character (H : Type u) [Group H] := H →* Multiplicative ℤ

def Eigen (p : G →* Q) (s : Q → G) (χ : Character p.ker) (q : Q) : Prop :=
  ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ ∀ x : p.ker,
    (χ (conjugation p (s q) x)).toAdd = e * (χ x).toAdd

include hs in
theorem exists_eigen_character (hc : ∀ a b : p.ker, a * b = b * a)
    (hi : ∀ q : Q, q * q = 1) (hm : ∀ q r : Q, q * r = r * q)
    (x : p.ker) (χ : Character p.ker) (hx : (χ x).toAdd ≠ 0) (F : Finset Q) :
    ∃ ψ : Character p.ker, (ψ x).toAdd ≠ 0 ∧ ∀ q ∈ F, Eigen p s ψ q := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨χ, hx, by simp⟩
  | @insert q F _ ih =>
    obtain ⟨φ, hn, hφ⟩ := ih
    let C := conjugation p (s q)
    have hC (a : p.ker) : C (C a) = a := by
      unfold C
      rw [← conjugation_mul, conjugation_eq hc (g := s q * s q) (h := 1)
        (by rw [map_mul, hs, hi, map_one])]
      exact Subtype.ext (show 1 * a.val * (1 : G)⁻¹ = a.val by simp)
    have hcomm (r : Q) (a : p.ker) :
        C (conjugation p (s r) a) = conjugation p (s r) (C a) := by
      unfold C
      rw [← conjugation_mul, ← conjugation_mul]
      exact conjugation_eq hc (by rw [map_mul, map_mul, hs, hs, hm]) _
    obtain ⟨e, he, he'⟩ : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧
        (φ x).toAdd + e * (φ (C x)).toAdd ≠ 0 := by
      by_cases h : (φ x).toAdd + (φ (C x)).toAdd = 0
      · exact ⟨-1, .inr rfl, by omega⟩
      exact ⟨1, .inl rfl, by rwa [one_mul]⟩
    let ψ : Character p.ker := MonoidHom.mk'
      (fun a => Multiplicative.ofAdd ((φ a).toAdd + e * (φ (C a)).toAdd))
      (fun a b => by simp only [map_mul, toAdd_mul, ← ofAdd_add]; congr 1; ring)
    have heq (a : p.ker) : (ψ a).toAdd = (φ a).toAdd + e * (φ (C a)).toAdd := rfl
    refine ⟨ψ, he', fun r hr => ?_⟩
    rcases Finset.mem_insert.mp hr with hr' | hr
    · subst r
      refine ⟨e, he, fun a => ?_⟩
      change (ψ (C a)).toAdd = _
      rw [heq, heq, hC]
      rcases he with h | h <;> rw [h] <;> ring
    obtain ⟨d, hd, hd'⟩ := hφ r hr
    refine ⟨d, hd, fun a => ?_⟩
    rw [heq, heq, hcomm, hd', hd']
    ring

end B0192.CommutingSquares
