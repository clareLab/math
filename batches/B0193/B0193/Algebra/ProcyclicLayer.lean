module

public import B0193.Statements.Main
import Mathlib.NumberTheory.Padics.RingHoms

public section

namespace B0193

variable {p : ℕ} [Fact p.Prime] {D Y : Type} [Group D] [AddCommGroup Y]
  (π : D →* Multiplicative (PadicInt p)) (k : ℕ)

theorem procyclic_layer_closed [TopologicalSpace D] (hπ : Continuous π) :
    IsClosed (procyclicLayer π k : Set D) := by
  have hc : Continuous fun a : PadicInt p => (k : PadicInt p) * a :=
    continuous_const.mul continuous_id
  have he : (procyclicLayer π k : Set D) =
      (fun x => (π x).toAdd) ⁻¹' Set.range (fun a : PadicInt p => (k : PadicInt p) * a) := by
    ext x
    exact exists_congr fun _ => eq_comm
  rw [he]
  exact (isCompact_range hc).isClosed.preimage (continuous_toAdd.comp hπ)

theorem procyclic_coordinates (hk : 0 < k) (e : Multiplicative Y →* D)
    (hi : Function.Injective e) (hr : e.range = π.ker)
    (s : Multiplicative (PadicInt p) →* D) (hs : ∀ a, π (s a) = a) :
    ∀ x : procyclicLayer π k, ∃! z : Y × PadicInt p,
      e (.ofAdd z.1) * s (.ofAdd (k * z.2)) = x.val := by
  intro x
  obtain ⟨a, ha⟩ := x.property
  have hp : π x.val = .ofAdd (k * a) := Multiplicative.toAdd.injective ha
  have hu : x.val * (s (.ofAdd (k * a)))⁻¹ ∈ e.range := by
    rw [hr, MonoidHom.mem_ker, map_mul, map_inv, hs, hp, mul_inv_cancel]
  obtain ⟨y, hy⟩ := hu
  refine ⟨(y.toAdd, a), by change e y * _ = _; rw [hy, inv_mul_cancel_right], ?_⟩
  rintro ⟨z, b⟩ h
  change e (.ofAdd z) * s (.ofAdd (k * b)) = x.val at h
  have he : π (e (.ofAdd z)) = 1 := by
    rw [← MonoidHom.mem_ker, ← hr]
    exact ⟨_, rfl⟩
  have hb := congrArg π h
  rw [map_mul, he, one_mul, hs, hp] at hb
  have hba : b = a := mul_left_cancel₀ (Nat.cast_ne_zero.mpr hk.ne' : (k : PadicInt p) ≠ 0)
    (Multiplicative.ofAdd.injective hb)
  subst b
  rw [← eq_mul_inv_iff_mul_eq, ← hy] at h
  exact Prod.ext (congrArg Multiplicative.toAdd (hi h)) rfl

theorem section_power (r : Multiplicative (PadicInt p) →* D) (n : ℕ) :
    r (.ofAdd (n : PadicInt p)) = r (.ofAdd 1) ^ n := by
  rw [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_one]

theorem layer_conjugate [TopologicalSpace D] [IsTopologicalGroup D]
    (r : Multiplicative (PadicInt p) →* D) (hr : Continuous r) (hs : ∀ a, π (r a) = a)
    (x : procyclicLayer π k) (t : D) (a : Multiplicative (PadicInt p))
    (h : t * x.val * t⁻¹ = r a) (u : procyclicLayer π k)
    (hu : u.val = r (.ofAdd (k : PadicInt p))) :
    ∃ b : procyclicLayer π k, b * x * b⁻¹ ∈ (Subgroup.zpowers u).topologicalClosure := by
  have ha := congrArg π h
  rw [map_mul, map_mul, map_inv, hs, mul_comm (π t), mul_assoc,
    mul_inv_cancel, mul_one] at ha
  obtain ⟨z, hz⟩ := x.property
  have haz : a = .ofAdd (k * z) := ha.symm.trans (Multiplicative.toAdd.injective hz)
  let b : procyclicLayer π k := ⟨(r (π t))⁻¹ * t, 0, by
    rw [map_mul, map_inv, hs, inv_mul_cancel, toAdd_one, mul_zero]⟩
  let v (w : PadicInt p) : procyclicLayer π k :=
    ⟨r (.ofAdd (k * w)), w, by rw [hs]; rfl⟩
  have he : b * x * b⁻¹ = v z := by
    apply Subtype.ext
    change (r (π t))⁻¹ * t * x.val * ((r (π t))⁻¹ * t)⁻¹ = r (.ofAdd (k * z))
    rw [mul_inv_rev, inv_inv, mul_assoc _ t, ← mul_assoc, mul_assoc (r (π t))⁻¹,
      h, ← haz, ← map_inv, ← map_mul, ← map_mul, mul_comm (π t)⁻¹, mul_assoc,
      inv_mul_cancel, mul_one]
  refine ⟨b, ?_⟩
  rw [he]
  have cv : Continuous v :=
    (hr.comp (continuous_ofAdd.comp (continuous_const.mul continuous_id))).subtype_mk _
  refine PadicInt.denseRange_natCast.induction_on z
    ((Subgroup.isClosed_topologicalClosure _).preimage cv) ?_
  intro n
  have hv : v n = u ^ n := by
    apply Subtype.ext
    change r (.ofAdd (k * (n : PadicInt p))) = u.val ^ n
    rw [hu, ← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_comm]
  rw [hv]
  exact Subgroup.le_topologicalClosure _ ((Subgroup.zpowers u).pow_mem
    (Subgroup.mem_zpowers _) n)

end B0193
