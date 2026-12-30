module

public import Mathlib.RingTheory.Ideal.MinimalPrime.Colon
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.Nakayama
public import Mathlib.RingTheory.KrullDimension.NonZeroDivisors

public section

namespace B0193

variable {R S : Type} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]

open Ideal

omit [IsDomain R] in
theorem mem_principal_colon {a b x : R} :
    x ∈ (span {a}).colon {b} ↔ a ∣ x * b := by
  rw [Submodule.mem_colon_singleton, mem_span_singleton, smul_eq_mul]

theorem principal_colon_change {a b x : R} (ha : a ≠ 0) (hx : x ≠ 0)
    (h : x ∈ (span {a}).colon {b}) :
    ∃ c : R, (span {a}).colon {b} = (span {x}).colon {c} := by
  obtain ⟨c, hc⟩ := mem_principal_colon.mp h
  refine ⟨c, ?_⟩
  ext z
  rw [mem_principal_colon, mem_principal_colon, ← mul_dvd_mul_iff_left hx,
    ← mul_dvd_mul_iff_left ha (b := x) (c := z * c)]
  rw [mul_comm x a, mul_left_comm x z, hc, mul_left_comm z a]

theorem height_one_principal_colon [IsNoetherianRing R] (P : Ideal R) [P.IsPrime]
    (hp : P.height < 2) {a : R} (ha : a ∈ P) (h0 : a ≠ 0) :
    ∃ b : R, P = (span {a}).colon {b} := by
  apply Submodule.exists_eq_colon_of_mem_minimalPrimes (x := (1 : R))
  have he : (span {a}).colon {1} = span {a} := by
    ext x
    rw [mem_principal_colon, mul_one, mem_span_singleton]
  rw [he]
  refine ⟨⟨inferInstance, P.span_singleton_le_iff_mem.mpr ha⟩, ?_⟩
  intro Q hQ hle
  have : Q.IsPrime := hQ.1
  by_contra hn
  have hlt : Q < P := lt_of_le_not_ge hle hn
  have hq : 1 ≤ Q.height :=
    (one_le_height_span_singleton_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero h0)).trans (height_mono hQ.2)
  exact hp.not_ge (show (2 : ENat) ≤ P.height from
    (add_le_add_left hq 1).trans (height_add_one_le_of_lt_of_isPrime hlt))

theorem principal_colon_specialization [IsNoetherianRing R] [IsNoetherianRing S]
    (f : R →+* S) (hf : Function.Surjective f) {t : R} (ht : t ≠ 0)
    (hk : ∀ r : R, f r = 0 ↔ t ∣ r) (htj : t ∈ Ring.jacobson R)
    (P : Ideal R) {a b : R} (ha : f a ≠ 0) (hb : ¬ a ∣ b)
    (hp : ∀ z ∈ P, a ∣ z * b) :
    ∃ Q : Ideal S, Q.IsPrime ∧ (∀ z ∈ P, f z ∈ Q) ∧
      ∃ c : S, Q = (span {f a}).colon {c} := by
  let L : Ideal R := (span {a}).colon (P : Set R)
  have hl (x : R) : x ∈ L ↔ ∀ z ∈ P, a ∣ z * x := by
    unfold L
    rw [Submodule.mem_colon]
    simp only [mem_span_singleton, smul_eq_mul, mul_comm x, SetLike.mem_coe]
  have hex : ∃ y ∈ L, ¬ f a ∣ f y := by
    by_contra! h
    have le : L ≤ span {a} := by
      apply Submodule.le_of_le_smul_of_le_jacobson (IsNoetherian.noetherian L)
        ((Ring.jacobson R).span_singleton_le_iff_mem.mpr htj)
      intro y hy
      obtain ⟨u, hu⟩ := h y hy
      obtain ⟨v, rfl⟩ := hf u
      obtain ⟨w, hw⟩ := (hk (y - a * v)).mp (by rw [map_sub, map_mul, hu, sub_self])
      have hw' : y = a * v + t * w := by rw [← hw, add_comm, sub_add_cancel]
      refine Submodule.mem_sup.mpr ⟨a * v, mem_span_singleton.mpr (dvd_mul_right _ _),
        t * w, Ideal.mem_span_singleton_mul.mpr ⟨w, ?_, rfl⟩, hw'.symm⟩
      rw [hl]
      intro z hz
      have hd := (hl y).mp hy z hz
      rw [hw', mul_add, mul_left_comm z a, mul_left_comm z t] at hd
      obtain ⟨r, hr⟩ := (dvd_add_right (dvd_mul_right a (z * v))).mp hd
      have hfr := congrArg f hr
      rw [map_mul, (hk t).mpr (dvd_refl _), zero_mul, map_mul] at hfr
      obtain ⟨s, rfl⟩ := (hk r).mp ((mul_eq_zero.mp hfr.symm).resolve_left ha)
      rw [mul_left_comm a t] at hr
      exact ⟨s, mul_left_cancel₀ ht hr⟩
    exact hb (mem_span_singleton.mp (le ((hl b).mpr hp)))
  obtain ⟨y, hy, hny⟩ := hex
  have hn : (span {f a}).colon {f y} ≠ ⊤ := by
    intro he
    have h1 : (1 : S) ∈ (span {f a}).colon {f y} := by rw [he]; exact Submodule.mem_top
    exact hny (by simpa using mem_principal_colon.mp h1)
  obtain ⟨Q, hQ⟩ := Ideal.nonempty_minimalPrimes hn
  refine ⟨Q, hQ.isPrime, ?_, Submodule.exists_eq_colon_of_mem_minimalPrimes hQ⟩
  intro z hz
  apply hQ.1.2
  rw [mem_principal_colon, ← map_mul]
  exact map_dvd f ((hl y).mp hy z hz)

end B0193
