module

public import B0193.Arithmetic.InertiaGeneration
public import B0193.Arithmetic.LatticeRamification
public import B0193.Arithmetic.FiniteRamification
public import B0193.Arithmetic.ContractionConjugacy
public import B0193.Arithmetic.AbelianExponent
public import B0193.Algebra.PadicScalars
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.NumberTheory.Padics.RingHoms

public section

open NumberField Submodule

namespace B0193

private theorem finite_image_span {p d : ℕ} [Fact p.Prime] {G A : Type}
    [Group G] [TopologicalSpace G] [CommGroup A] [TopologicalSpace A] [T2Space A]
    [IsTopologicalGroup A] [Module (PadicInt p) (Additive A)]
    [ContinuousSMul (PadicInt p) (Additive A)]
    (π : G →* Multiplicative (Fin d → PadicInt p)) (cπ : Continuous π)
    (f : G →* A) (cf : Continuous f) (I : Subgroup G) (hc : IsCompact (I : Set G))
    (hk : ∀ g ∈ I, π g = 1 → f g = 1) :
    ∃ D : Submodule (PadicInt p) (Additive A), D.FG ∧ ∀ g ∈ I, Additive.ofMul (f g) ∈ D := by
  let V := Fin d → PadicInt p
  let W := Additive A
  let : T2Space W := inferInstanceAs (T2Space A)
  let u : G → V × W := fun g => ((π g).toAdd, .ofMul (f g))
  have cu : Continuous u := (continuous_toAdd.comp cπ).prodMk (continuous_ofMul.comp cf)
  let L := span (PadicInt p) (u '' (I : Set G))
  have hl (z : V × W) (hz : z ∈ L) : z ∈ u '' (I : Set G) := by
    change z ∈ span (PadicInt p) (u '' (I : Set G)) at hz
    induction hz using span_induction with
    | mem _ hx => exact hx
    | zero => exact ⟨1, I.one_mem, by simp [u]⟩
    | add x y _ _ hx hy =>
      obtain ⟨g, hg, rfl⟩ := hx
      obtain ⟨k, hki, rfl⟩ := hy
      exact ⟨g * k, I.mul_mem hg hki, by simp [u]⟩
    | smul a x _ hx =>
      refine PadicInt.denseRange_natCast.induction_on a
        ((hc.image cu).isClosed.preimage (continuous_id.smul continuous_const)) ?_
      intro n
      obtain ⟨g, hg, rfl⟩ := hx
      refine ⟨g ^ n, I.pow_mem hg n, ?_⟩
      rw [Nat.cast_smul_eq_nsmul]
      simp [u]
  have hL : Module.Finite (PadicInt p) L := by
    apply Module.Finite.of_injective ((LinearMap.fst (PadicInt p) V W).comp L.subtype)
    intro x y he
    change x.val.1 = y.val.1 at he
    apply Subtype.ext
    obtain ⟨g, hg, eg⟩ := hl _ x.property
    obtain ⟨k, hki, ek⟩ := hl _ y.property
    rw [← eg, ← ek] at he ⊢
    have e : π g = π k := Multiplicative.toAdd.injective he
    have h := hk (g * k⁻¹) (I.mul_mem hg (I.inv_mem hki))
      (by rw [map_mul, map_inv, e, mul_inv_cancel])
    rw [map_mul, map_inv, mul_inv_eq_one] at h
    exact Prod.ext he (congrArg Additive.ofMul h)
  let b := (LinearMap.snd (PadicInt p) V W).comp L.subtype
  exact ⟨b.range, fg_range b, fun g hg => ⟨⟨u g, subset_span ⟨g, hg, rfl⟩⟩, rfl⟩⟩

theorem lattice_abelian_quotient : Statements.LatticeAbelianQuotient := by
  intro p d hp K Ω A _ _ _ _ _ _ _ _ _ _ _ π cπ sπ f cf sf hk
  let G := Ω ≃ₐ[K] Ω
  let W := Additive A
  let : CompactSpace W := inferInstanceAs (CompactSpace A)
  let : T2Space W := inferInstanceAs (T2Space A)
  let : TotallyDisconnectedSpace W := inferInstanceAs (TotallyDisconnectedSpace A)
  have he (U : AddSubgroup W) (ho : IsOpen (U : Set W)) :
      ∃ n : ℕ, ∀ x : W, p ^ n • x ∈ U := by
    let V := U.toSubgroup.comap f
    have hv : f.ker ≤ V := by
      intro g hg
      change f g ∈ U.toSubgroup
      rw [MonoidHom.mem_ker.mp hg]
      exact U.toSubgroup.one_mem
    obtain ⟨n, hn⟩ := abelian_exponent p d G π cπ sπ
      (π.ker.subtype ⁻¹' ordinaryRelations K Ω) V (ho.preimage cf)
      ((Group.Abelianization.commutator_le_ker f).trans hv)
      (hk.trans (Subgroup.comap_mono hv))
    refine ⟨n, fun x => ?_⟩
    obtain ⟨g, hg⟩ := sf x.toMul
    have h : f (g ^ p ^ n) ∈ U.toSubgroup := hn g
    rw [map_pow, hg] at h
    exact h
  obtain ⟨μ, hμ, huniq⟩ := (padic_scalars p W).mpr he
  let : Module (PadicInt p) W := μ
  let : ContinuousSMul (PadicInt p) W := hμ
  refine ⟨μ, ⟨hμ, ?_⟩, fun ν hν => huniq ν hν.1⟩
  let B := integralClosure ℤ Ω
  let : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  let S := {v : Ideal (𝓞 K) | ∃ P : Ideal B, P.IsMaximal ∧
    P.comap (integerEmbedding K Ω) = v ∧ (p : B) ∈ P}
  have : Finite S := by
    have hn : (p : B) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    apply (finite_contractions K (p : B) hn).subset
    rintro v ⟨P, _, hv, hP⟩
    exact ⟨P, hv, hP⟩
  choose P hm hv _ using fun v : S => v.property
  have ha (Q : Ideal B) [Q.IsMaximal] (g : G) (hg : g ∈ Q.inertia G)
      (hz : π g = 1) : f g = 1 := by
    let x : π.ker := ⟨g, hz⟩
    have hx : x ∈ unramifiedKernel K Ω p π.ker := Subgroup.mem_iInf.mpr fun i =>
      i.property.2.2.1 (.inl ((absolute_inertia K Ω Q).2.2.2 hg))
    exact hk hx
  have hs (v : S) : ∃ D : Submodule (PadicInt p) W, D.FG ∧
      ∀ g ∈ (P v).inertia G, Additive.ofMul (f g) ∈ D := by
    let : (P v).IsMaximal := hm v
    exact finite_image_span π cπ f cf _ (absolute_inertia K Ω (P v)).1.isCompact (ha (P v))
  choose D hd hi using hs
  refine inertia_generation p K Ω W f cf sf (iSup D) (fg_iSup D hd) ?_
  rintro x ⟨Q, hQ, hx⟩
  have h : x ∈ Q.inertia G := Ideal.mem_inertia.mpr hx
  by_cases hz : π x = 1
  · change Additive.ofMul (f x) ∈ iSup D
    rw [ha Q x h hz, ofMul_one]
    exact zero_mem _
  have hpQ : (p : B) ∈ Q := by
    by_contra hn
    have hmem : π x ∈ (Q.inertia G).map π := ⟨x, h, rfl⟩
    rw [lattice_ramification p d K Ω π cπ Q hn] at hmem
    exact hz hmem
  let v : S := ⟨_, Q, hQ, rfl, hpQ⟩
  let : (P v).IsMaximal := hm v
  obtain ⟨g, _, hg⟩ := (contraction_conjugacy K Ω Q (P v)).mp (hv v).symm
  have hmem : g * x * g⁻¹ ∈ (P v).inertia G := by
    rw [hg]
    exact ⟨x, h, rfl⟩
  have hu := hi v _ hmem
  rw [map_mul f, map_mul f, map_inv f, mul_comm (f g), mul_inv_cancel_right] at hu
  exact le_iSup D v hu

end B0193
