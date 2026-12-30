module

public import B0192.Hughes.EdgeCoefficient

public section

namespace B0192

open SkewLaurentSeries MulAction

variable (V : Type*) {U G D : Type*} [Group U] [Group G] [DivisionRing D] [MulAction G V]
  {deg : U →* G} {φ : U →* Dˣ} {E J : Subgroup G} {s t : U}
  {ψ : J →* Multiplicative ℤ}

theorem isEdgeTwist_zero : IsEdgeTwist V deg φ E ψ s t 0 0 := by
  refine ⟨fun n => by rw [coeff_zero]; exact zero_mem _, fun _ => rfl,
    fun _ h => (zero_ne_one h).elim, fun v _ h _ => ?_⟩
  rw [mul_zero, zero_mul, mul_zero, mul_zero, zero_mul, mul_zero]
  exact .zero

theorem isEdgeTwist_one : IsEdgeTwist V deg φ E ψ s s 1 1 := by
  let k := (C 1).comp (unitClosure deg φ (⊥ : Subgroup G)).subtype
  have hk : IsCharacterTwist deg φ ψ ⊥ k := by
    refine ⟨bot_le, fun u hu => ?_⟩
    rw [twistedUnit, Subgroup.mem_bot.mp hu, characterExponent_eq _ J.one_mem]
    change C 1 (φ u : D) = single _ (ψ 1).toAdd
    rw [map_one, toAdd_one, C_apply]
  refine ⟨fun n => ?_, fun h => (one_ne_zero h).elim, fun _ _ => rfl, fun v hv h hh => ?_⟩
  · rw [coeff_one]
    split
    · exact one_mem _
    · exact zero_mem _
  · rw [mul_one, mul_one, ← map_mul, ← Units.val_mul, ← Units.val_mul, ← map_mul,
      mul_inv_cancel, map_one, Units.val_one, map_one, mul_one, mul_one]
    have ht := TwistRelation.term (r := deg h • (deg s • v)) (c := deg s • v)
      hk 1 h 1 hh (by rw [map_one]; exact J.one_mem) (by rw [map_one, one_smul]) bot_le
    rw [map_one, Units.val_one, map_one, twistedUnit_one, Subfield.coe_one, mul_one,
      mul_one, mul_one, mul_one] at ht
    exact ht

theorem exists_edgeTwist (ε : U) (hε : deg ε = 1) (hφε : (φ ε : D) = -1)
    (hd : Function.Surjective deg)
    (hi : ∀ P : Subgroup G, (∀ p ∈ P, (deg s)⁻¹ * p * deg s ∈ E) →
      ∀ β : P →* Multiplicative ℤ, Function.Surjective β → IsPowerIndependent deg φ β)
    (q : D) (hq : q ∈ unitClosure deg φ E) (t : U) :
    ∃ L : Subgroup G, L.FG ∧ ∀ J : Subgroup G, L ≤ J → ∀ ψ : J →* Multiplicative ℤ,
      ∃ z, IsEdgeTwist V deg φ E ψ s t q z ∧ (z = C 1 q → L ≤ kernelSubgroup ψ) := by
  have hb : (⊥ : Subgroup G).FG :=
    (Subgroup.fg_iff _).mpr ⟨∅, Subgroup.closure_empty, Set.finite_empty⟩
  by_cases hz : q = 0
  · subst q
    exact ⟨⊥, hb, fun _ _ _ =>
      ⟨0, isEdgeTwist_zero V, fun _ => bot_le⟩⟩
  by_cases ho : s = t ∧ q = 1
  · obtain ⟨rfl, rfl⟩ := ho
    exact ⟨⊥, hb, fun _ _ _ =>
      ⟨1, isEdgeTwist_one V, fun _ => bot_le⟩⟩
  let F := E.comap (MulAut.conj (deg s)⁻¹).toMonoidHom
  have hc (p : G) : p ∈ F ↔ (deg s)⁻¹ * p * deg s ∈ E := by
    change (deg s)⁻¹ * p * (deg s)⁻¹⁻¹ ∈ E ↔ _
    rw [inv_inv]
  have hx : unitConjugation φ s q ∈ unitClosure deg φ F := by
    apply unitConjugation_mem_of_le deg φ _ hq
    intro p hp
    rw [hc, mul_assoc (deg s), inv_mul_cancel_left, inv_mul_cancel_right]
    exact hp
  have hn := (map_ne_zero_iff (unitConjugation φ s) (unitConjugation φ s).injective).mpr hz
  obtain ⟨P, a, u, hp, hf, hu, he, _, ha⟩ := exists_factorization_of_unitClosure hε hφε hd
    (fun P hP _ => hi P (fun p h => (hc p).mp (hP h))) hx hn
  let g := u * s * t⁻¹
  have hg : (deg s)⁻¹ * deg g * deg t ∈ E := by
    unfold g
    rw [map_mul, map_inv, map_mul, mul_assoc, inv_mul_cancel_right]
    rw [← mul_assoc]
    exact (hc _).mp hu
  have heq : (φ s : D) * q * (φ t⁻¹ : D) = a.val * (φ g : D) := by
    have h := congrArg (fun x : D => x * (φ s : D) * (φ t⁻¹ : D)) he
    simp only [unitConjugation_apply, mul_assoc, Units.inv_mul_cancel_left] at h
    simpa only [g, map_mul, Units.val_mul, mul_assoc] using h
  let L := P ⊔ Subgroup.closure {deg g}
  have hl : L.FG := hf.sup ((Subgroup.fg_iff _).mpr ⟨_, rfl, Set.finite_singleton _⟩)
  refine ⟨L, hl, fun J hJ ψ => ?_⟩
  have hp' (p : G) (h : p ∈ P) := (hc p).mp (hp h)
  have hj : deg g ∈ J := (show Subgroup.closure {deg g} ≤ J from
    le_sup_right.trans hJ) (Subgroup.subset_closure (Set.mem_singleton _))
  obtain ⟨k, hk⟩ := exists_characterTwist hd (le_sup_left.trans hJ) (hi P hp') ψ
  let z := C 1 (φ s⁻¹ : D) * (k a * twistedUnit deg φ ψ g) * C 1 (φ t : D)
  have hz' : C 1 (φ s : D) * z * C 1 (φ t⁻¹ : D) = k a * twistedUnit deg φ ψ g := by
    unfold z
    rw [← mul_assoc, constant_mul_inv, constant_inv_mul]
  refine ⟨z, ⟨hk.coeff_mem_of_conjugation hp' hg a, fun h => (hz h).elim,
    fun h h' => (ho ⟨h, h'⟩).elim, fun v hv h hh => ?_⟩, fun h => ?_⟩
  · rw [hz', heq]
    exact twistRelation_of_edge hk a hh hj hp' hg hv
  · have he' : k a * twistedUnit deg φ ψ g = C 1 (a.val * (φ g : D)) := by
      rw [← hz', h, ← heq, map_mul, map_mul]
    have hr := hk.eq_one_of_constant a (fun n => ha (ψ.comp (Subgroup.inclusion hk.1)) k
      (fun v hv => by
        rw [hk.2 v hv, twistedUnit, characterExponent_eq _ (hk.1 hv), characterExponent_eq _ hv]
        rfl) n) hj he'
    refine sup_le ?_ ((Subgroup.closure_le _).mpr (Set.singleton_subset_iff.mpr
      (mem_kernelSubgroup.mpr ⟨hj, hr.2⟩)))
    intro p h
    exact mem_kernelSubgroup.mpr ⟨hk.1 h, DFunLike.congr_fun hr.1 ⟨p, h⟩⟩

end B0192
