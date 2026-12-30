module

public import B0192.Propositions

@[expose] public section

namespace B0192

universe u

namespace CrossedProduct

variable {K G : Type u} [DivisionRing K] [Group G] (X : CrossedProduct K G)

def basisMap (f : G →₀ K) : X.R := f.sum fun g a => X.coeff a * (X.unit g : X.R)

theorem basisMap_bijective : Function.Bijective X.basisMap := X.bijective

theorem nontrivial : Nontrivial X.R := by
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  have h1 : X.basisMap (Finsupp.single 1 1) = X.basisMap 0 := Subsingleton.elim _ _
  exact one_ne_zero (Finsupp.single_eq_zero.1 (X.basisMap_bijective.1 h1))

theorem exists_unit_one : ∃ c : K, c ≠ 0 ∧ (X.unit 1 : X.R) = X.coeff c := by
  obtain ⟨c, hc⟩ := X.mul 1 1
  rw [mul_one, Units.mul_left_inj] at hc
  refine ⟨c, fun h0 => ?_, hc⟩
  have := X.nontrivial
  exact (X.unit 1).ne_zero (by rw [hc, h0, map_zero])

def termSet (L : Subgroup G) : AddSubmonoid X.R where
  carrier := Set.range fun f : L →₀ K => f.sum fun g a => X.coeff a * (X.unit g : X.R)
  zero_mem' := ⟨0, Finsupp.sum_zero_index⟩
  add_mem' := by
    rintro _ _ ⟨f, rfl⟩ ⟨f', rfl⟩
    exact ⟨f + f', Finsupp.sum_add_index' (fun _ => by simp)
      (fun _ _ _ => by rw [map_add, add_mul])⟩

theorem term_mem {L : Subgroup G} (a : K) {g : G} (hg : g ∈ L) :
    X.coeff a * (X.unit g : X.R) ∈ X.termSet L :=
  ⟨Finsupp.single ⟨g, hg⟩ a, Finsupp.sum_single_index (by simp)⟩

theorem term_mul_term {L : Subgroup G} (a b : K) {g h : G} (hg : g ∈ L) (hh : h ∈ L) :
    X.coeff a * (X.unit g : X.R) * (X.coeff b * X.unit h) ∈ X.termSet L := by
  obtain ⟨b', hb'⟩ := X.conj g b
  obtain ⟨c, hc⟩ := X.mul g h
  have key : X.coeff a * (X.unit g : X.R) * (X.coeff b * X.unit h) =
      X.coeff (a * b' * c) * X.unit (g * h) :=
    calc X.coeff a * (X.unit g : X.R) * (X.coeff b * X.unit h)
        = X.coeff a * ((X.unit g : X.R) * X.coeff b) * X.unit h := by simp only [mul_assoc]
      _ = X.coeff a * X.coeff b' * ((X.unit g : X.R) * X.unit h) := by
          rw [hb']; simp only [mul_assoc]
      _ = X.coeff (a * b' * c) * X.unit (g * h) := by rw [hc]; simp only [map_mul, mul_assoc]
  rw [key]
  exact X.term_mem _ (mul_mem hg hh)

theorem sub_subset_termSet (L : Subgroup G) : (X.sub L : Set X.R) ⊆ X.termSet L := by
  obtain ⟨c, hc0, hc⟩ := X.exists_unit_one
  have hcoeff : ∀ a : K, X.coeff a ∈ X.termSet L := fun a => by
    have := X.term_mem (a * c⁻¹) L.one_mem
    rwa [hc, ← map_mul, inv_mul_cancel_right₀ hc0] at this
  have hmul : ∀ x y, x ∈ X.termSet L → y ∈ X.termSet L → x * y ∈ X.termSet L := by
    rintro _ _ ⟨f, rfl⟩ ⟨f', rfl⟩
    dsimp only
    rw [Finsupp.sum_mul]
    refine sum_mem fun g _ => ?_
    dsimp only
    rw [Finsupp.mul_sum]
    exact sum_mem fun h _ => X.term_mul_term _ _ g.2 h.2
  intro x hx
  induction hx using Subring.closure_induction with
  | mem x hx =>
    rcases hx with ⟨a, rfl⟩ | ⟨g, hg, rfl⟩
    · exact hcoeff a
    · simpa using X.term_mem 1 hg
  | zero => exact zero_mem _
  | one => simpa using hcoeff 1
  | add x y _ _ hx hy => exact add_mem hx hy
  | neg x _ hx =>
    have := hmul _ _ (hcoeff (-1)) hx
    rwa [map_neg, map_one, neg_one_mul] at this
  | mul x y _ _ hx hy => exact hmul x y hx hy

theorem coeff_mem_sub (L : Subgroup G) (a : K) : X.coeff a ∈ X.sub L :=
  Subring.subset_closure (Or.inl ⟨a, rfl⟩)

theorem unit_mem_sub {L : Subgroup G} {g : G} (hg : g ∈ L) : (X.unit g : X.R) ∈ X.sub L :=
  Subring.subset_closure (Or.inr ⟨g, hg, rfl⟩)

theorem unit_inv_mem_sub {L : Subgroup G} {g : G} (hg : g ∈ L) :
    ((X.unit g)⁻¹ : X.Rˣ).val ∈ X.sub L := by
  have := X.nontrivial
  obtain ⟨c, hc⟩ := X.mul g⁻¹ g
  obtain ⟨c1, -, hc1⟩ := X.exists_unit_one
  rw [inv_mul_cancel, hc1, ← map_mul] at hc
  have hne : c * c1 ≠ 0 := fun h0 =>
    (X.unit g⁻¹ * X.unit g).ne_zero (by rw [Units.val_mul, hc, h0, map_zero])
  have key : ((X.unit g)⁻¹ : X.Rˣ).val = X.coeff (c * c1)⁻¹ * X.unit g⁻¹ := by
    refine Units.inv_eq_of_mul_eq_one_left ?_
    rw [mul_assoc, hc, ← map_mul, inv_mul_cancel₀ hne, map_one]
  rw [key]
  exact mul_mem (X.coeff_mem_sub L _) (X.unit_mem_sub (inv_mem hg))

def restrictUnit (L : Subgroup G) (g : L) : (X.sub L)ˣ where
  val := ⟨X.unit g, X.unit_mem_sub g.2⟩
  inv := ⟨((X.unit g)⁻¹ : X.Rˣ).val, X.unit_inv_mem_sub g.2⟩
  val_inv := Subtype.ext (X.unit g).mul_inv
  inv_val := Subtype.ext (X.unit g).inv_mul

def restrictCoeff (L : Subgroup G) : K →+* X.sub L :=
  X.coeff.codRestrict (X.sub L) (X.coeff_mem_sub L)

theorem restrict_coe_sum (L : Subgroup G) (f : L →₀ K) :
    ((f.sum fun g a => X.restrictCoeff L a * (X.restrictUnit L g : X.sub L) : X.sub L) : X.R) =
      f.sum fun g a => X.coeff a * (X.unit g : X.R) :=
  map_finsuppSum (X.sub L).subtype f _

theorem restrict_bijective (L : Subgroup G) :
    Function.Bijective fun f : L →₀ K =>
      f.sum fun g a => X.restrictCoeff L a * (X.restrictUnit L g : X.sub L) := by
  constructor
  · intro f f' h
    have h1 := congrArg Subtype.val h
    simp only [restrict_coe_sum] at h1
    have h2 : X.basisMap (f.embDomain (Function.Embedding.subtype _)) =
        X.basisMap (f'.embDomain (Function.Embedding.subtype _)) := by
      simp only [basisMap, Finsupp.sum_embDomain]
      exact h1
    exact Finsupp.embDomain_injective _ (X.basisMap_bijective.1 h2)
  · rintro ⟨x, hx⟩
    obtain ⟨f, hf⟩ := X.sub_subset_termSet L hx
    exact ⟨f, Subtype.ext ((X.restrict_coe_sum L f).trans hf)⟩

def restrict (L : Subgroup G) : CrossedProduct K L where
  R := X.sub L
  coeff := X.restrictCoeff L
  unit := X.restrictUnit L
  bijective := X.restrict_bijective L
  conj g a := by
    obtain ⟨b, hb⟩ := X.conj g a
    exact ⟨b, Subtype.ext hb⟩
  mul g h := by
    obtain ⟨c, hc⟩ := X.mul g h
    exact ⟨c, Subtype.ext hc⟩

theorem mem_restrict_sub_iff (L : Subgroup G) (M : Subgroup L) (y : X.sub L) :
    y ∈ (X.restrict L).sub M ↔ (y : X.R) ∈ X.sub (M.map L.subtype) := by
  constructor
  · intro hy
    have hle : (X.restrict L).sub M ≤ (X.sub (M.map L.subtype)).comap (X.sub L).subtype := by
      refine Subring.closure_le.2 ?_
      rintro _ (⟨a, rfl⟩ | ⟨g, hg, rfl⟩)
      · exact X.coeff_mem_sub _ a
      · exact X.unit_mem_sub ⟨g, hg, rfl⟩
    exact hle hy
  · intro hy
    have hle : X.sub (M.map L.subtype) ≤ ((X.restrict L).sub M).map (X.sub L).subtype := by
      refine Subring.closure_le.2 ?_
      rintro _ (⟨a, rfl⟩ | ⟨_, ⟨g, hg, rfl⟩, rfl⟩)
      · exact ⟨X.restrictCoeff L a, Subring.subset_closure (Or.inl ⟨a, rfl⟩), rfl⟩
      · exact ⟨X.restrictUnit L g, Subring.subset_closure (Or.inr ⟨g, hg, rfl⟩), rfl⟩
    obtain ⟨z, hz, hzy⟩ := hle hy
    rwa [show z = y from Subtype.ext hzy] at hz

end CrossedProduct

end B0192
