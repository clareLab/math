module

public import B0194.Rank.MoorePenrose
public import B0194.Rank.DivisionClosure

@[expose] public noncomputable section

namespace B0194

open Matrix

universe u

variable {R : Type*} [Ring R] [StarRing R]

theorem le_starRegularClosure (T : Subring R) : T ≤ starRegularClosure T :=
  le_sInf fun _ h => h.1

theorem star_mem_starRegularClosure (T : Subring R) {x : R} (h : x ∈ starRegularClosure T) :
    star x ∈ starRegularClosure T :=
  Subring.mem_sInf.mpr fun S hs => hs.2.1 x (Subring.mem_sInf.mp h S hs)

theorem divisionClosure_le_starRegularClosure (T : Subring R) :
    divisionClosure T ≤ starRegularClosure T := by
  apply le_sInf
  intro S hs
  apply sInf_le
  refine ⟨hs.1, ?_⟩
  intro x y hx hxy hyx
  obtain ⟨b, hb, he⟩ := hs.2.2 x hx
  have hh := congrArg (fun z => y * z * y) he
  change y * (x * b * x) * y = y * x * y at hh
  rw [← mul_assoc y, ← mul_assoc y, hyx, one_mul, mul_assoc b, hxy, mul_one, one_mul] at hh
  rwa [← hh]

theorem star_mem_divisionClosure (T : Subring R) (h : ∀ x ∈ T, star x ∈ T)
    {x : R} (hx : x ∈ divisionClosure T) : star x ∈ divisionClosure T := by
  let S : Subring R :=
    { carrier := {a | star a ∈ divisionClosure T}
      zero_mem' := by simp
      one_mem' := by simp
      add_mem' := by
        intro a b ha hb
        change star (a + b) ∈ divisionClosure T
        rw [star_add]
        exact Subring.add_mem _ ha hb
      mul_mem' := by
        intro a b ha hb
        change star (a * b) ∈ divisionClosure T
        rw [star_mul]
        exact Subring.mul_mem _ hb ha
      neg_mem' := by
        intro a ha
        change star (-a) ∈ divisionClosure T
        rw [star_neg]
        exact Subring.neg_mem _ ha }
  have hs : divisionClosure T ≤ S := by
    refine sInf_le ⟨fun a ha => le_divisionClosure T (h a ha), ?_⟩
    intro a b ha hab hba
    exact inv_mem_divisionClosure T ha (by rw [← star_mul, hba, star_one])
      (by rw [← star_mul, hab, star_one])
  exact hs hx

variable (hr : ∀ a : R, ∃ b : R, a * b * a = a)
  (hp : ∀ (k : ℕ) (x : Fin k → R), ∑ i, x i * star (x i) = 0 → ∀ i, x i = 0)

include hp in
theorem moorePenrose_of_subring (S : Subring R) (hs : ∀ x ∈ S, star x ∈ S)
    (hreg : ∀ x ∈ S, ∃ y ∈ S, x * y * x = x) {m n : ℕ} (A : Mat R m n)
    (ha : ∀ i j, A i j ∈ S) :
    ∃ B, IsMoorePenroseInverse A B ∧ ∀ i j, B i j ∈ S := by
  let : StarRing S :=
    { star := fun x => ⟨star x.val, hs _ x.property⟩
      star_involutive := fun x => Subtype.ext (star_star x.val)
      star_mul := fun x y => Subtype.ext (star_mul x.val y.val)
      star_add := fun x y => Subtype.ext (star_add x.val y.val) }
  have hr' (x : S) : ∃ y : S, x * y * x = x := by
    obtain ⟨y, hy, he⟩ := hreg _ x.property
    exact ⟨⟨y, hy⟩, Subtype.ext he⟩
  have hp' (k : ℕ) (x : Fin k → S) (hx : ∑ i, x i * star (x i) = 0) (i : Fin k) :
      x i = 0 := by
    have hh := congrArg S.subtype hx
    rw [map_sum, map_zero] at hh
    exact Subtype.ext (hp k (fun j => (x j).val) hh i)
  let M : Mat S m n := Matrix.of fun i j => ⟨A i j, ha i j⟩
  obtain ⟨B, ⟨h1, h2, h3, h4⟩, _⟩ := moorePenroseInverses S hr' hp' m n M
  refine ⟨B.map S.subtype, ?_, fun i j => (B i j).property⟩
  have hc {a b : ℕ} (C : Mat S a b) :
      (C.map S.subtype)ᴴ = Cᴴ.map S.subtype := rfl
  change IsMoorePenroseInverse (M.map S.subtype) (B.map S.subtype)
  unfold IsMoorePenroseInverse
  rw [← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_mul,
    ← Matrix.map_mul, hc, hc, h1, h2, h3, h4]
  exact ⟨rfl, rfl, rfl, rfl⟩

include hr hp in
theorem moorePenrose_mem_starRegularClosure (T : Subring R) {m n : ℕ} (A : Mat R m n)
    (ha : ∀ i j, A i j ∈ starRegularClosure T) :
    ∃ B, IsMoorePenroseInverse A B ∧ ∀ i j, B i j ∈ starRegularClosure T := by
  obtain ⟨B, hb, hu⟩ := moorePenroseInverses R hr hp m n A
  refine ⟨B, hb, fun i j => Subring.mem_sInf.mpr fun S hs => ?_⟩
  obtain ⟨C, hc, he⟩ := moorePenrose_of_subring hp S hs.2.1 hs.2.2 A
    (fun a b => Subring.mem_sInf.mp (ha a b) S hs)
  rw [← hu C hc]
  exact he i j

theorem starRegularMatrixClosure : Statements.StarRegularMatrixClosure.{u} := by
  intro R _ _ hr hp T
  refine ⟨fun _ => star_mem_starRegularClosure T, divisionClosure_le_starRegularClosure T,
    fun _ _ => moorePenrose_mem_starRegularClosure hr hp T, ?_⟩
  intro n A B ha hab hba
  obtain ⟨C, hc, he⟩ := moorePenrose_mem_starRegularClosure hr hp T A ha
  have hb : IsMoorePenroseInverse A B := by
    unfold IsMoorePenroseInverse
    rw [hab, hba, Matrix.one_mul, Matrix.one_mul, conjTranspose_one]
    exact ⟨rfl, rfl, rfl, rfl⟩
  rw [hb.unique hc]
  exact he

end B0194
