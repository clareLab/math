module

public import B0193.Arithmetic.LatticeInertia
public import B0193.Arithmetic.LatticeRamification
public import B0193.Arithmetic.FiniteRamification
public import B0193.Arithmetic.ContractionConjugacy
public import B0193.Algebra.CompactImageSpan
import all B0193.Arithmetic.PlaneValuations

public section

open NumberField
open scoped Pointwise

namespace B0193

theorem line_coordinate_ker {p : ℕ} [Fact p.Prime] {G : Type} [Group G]
    (π : G →* Multiplicative (Fin 1 → PadicInt p)) :
    (lineCoordinate π).ker = π.ker := by
  ext g
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker]
  constructor
  · intro h
    apply Multiplicative.toAdd.injective
    funext i
    rw [Subsingleton.elim i (0 : Fin 1)]
    exact congrArg (fun z : Multiplicative (PadicInt p) × Multiplicative (ZMod 1) =>
      z.1.toAdd) h
  · intro h
    simp [lineCoordinate, h]

theorem line_ramification : Statements.LineRamification := by
  intro p hp K Ω _ _ _ _ _ π cπ sπ q
  let G := Ω ≃ₐ[K] Ω
  let A := integralClosure ℤ Ω
  let D := Multiplicative (ZMod 1)
  have he (g : G) : q g = 1 ↔ π g = 1 := by
    rw [← MonoidHom.mem_ker, ← MonoidHom.mem_ker, line_coordinate_ker]
  obtain ⟨w, hw, hn⟩ := lattice_inertia p 1 K Ω π cπ sπ Nat.zero_lt_one
  refine ⟨⟨w, hw, mt (he w).mp hn⟩, ?_⟩
  let : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  let V := {v : Ideal (𝓞 K) | ∃ P : Ideal A, P.IsMaximal ∧ (p : A) ∈ P ∧
    P.comap (integerEmbedding K Ω) = v ∧ (P.inertia G).map q ≠ ⊥}
  have hv : V.Finite := by
    refine (finite_contractions K (p : A) (Nat.cast_ne_zero.mpr hp.out.ne_zero)).subset ?_
    rintro v ⟨P, _, h, e, _⟩
    exact ⟨P, e, h⟩
  let : Fintype V := hv.fintype
  choose P hm _ hc hi using fun i : V => i.property
  let I := fun i => (P i).inertia G
  let f := (MonoidHom.fst (Multiplicative (PadicInt p)) D).comp q
  have cf : Continuous f := (continuous_apply 0).comp (continuous_toAdd.comp cπ)
  have hx (i : V) : ∃ g ∈ I i, (f g).toAdd ≠ 0 := by
    by_contra! h
    apply hi i
    apply bot_unique
    rintro _ ⟨g, hg, rfl⟩
    exact Prod.ext (congrArg Multiplicative.ofAdd (h g hg)) rfl
  choose g hg hn using hx
  let a := fun i => (f (g i)).toAdd
  let b := fun i => (a i).valuation
  refine ⟨Finset.univ.sup b, ?_⟩
  intro n hn' Q hQ hne
  let : Q.IsMaximal := hQ
  have hpQ : (p : A) ∈ Q := by
    by_contra h
    have hz := lattice_ramification p 1 K Ω π cπ Q h
    apply hne
    apply bot_unique
    rintro _ ⟨u, hu, rfl⟩
    exact (he u).mpr (hz.le (show π u ∈ (Q.inertia G).map π from ⟨u, hu, rfl⟩))
  let i : V := ⟨_, Q, hQ, hpQ, rfl, hne⟩
  let : (P i).IsMaximal := hm i
  obtain ⟨σ, _, hσ⟩ := (contraction_conjugacy K Ω (P i) Q).mp (hc i)
  have incl : (I i).map q ≤ (Q.inertia G).map q := by
    rw [hσ]
    rintro _ ⟨u, hu, rfl⟩
    refine ⟨_, ⟨u, hu, rfl⟩, ?_⟩
    change q (σ * u * σ⁻¹) = q u
    rw [map_mul, map_mul, map_inv, mul_comm (q σ), mul_inv_cancel_right]
  refine le_trans ?_ incl
  rintro _ ⟨x, rfl⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le
    ((Finset.le_sup (f := b) (Finset.mem_univ i)).trans hn')
  obtain ⟨t, ht⟩ := scale_valuation (hn i) ((p : PadicInt p) ^ j * x.toAdd)
  let S := (fun u => (f u).toAdd) '' (I i : Set G)
  have hs : t * a i ∈ S := by
    have hspan : (Submodule.span (PadicInt p) S : Set (PadicInt p)) = S :=
      compact_image_span p G (PadicInt p) f cf (I i) (absolute_inertia K Ω (P i)).1
    rw [← hspan]
    exact Submodule.smul_mem _ t (Submodule.subset_span ⟨g i, hg i, rfl⟩)
  obtain ⟨u, hu, eu⟩ := hs
  refine ⟨u, hu, Prod.ext (congrArg Multiplicative.ofAdd ?_) rfl⟩
  change (f u).toAdd = (p : PadicInt p) ^ (b i + j) * x.toAdd
  rw [pow_add, mul_assoc]
  exact eu.trans ht

end B0193
