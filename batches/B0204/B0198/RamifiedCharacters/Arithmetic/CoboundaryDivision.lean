module

public import B0198.RamifiedCharacters.Arithmetic.CyclotomicKummerLifting

public section

namespace B0198.RamifiedCharacters

theorem coboundary_division : Statements.CoboundaryDivision := by
  intro F Ω _ _ _ _ _ D m k Y b hb hY
  have : ∀ i : ℕ, NeZero (2 ^ i : ℕ) := fun i => ⟨by positivity⟩
  have red (n : ℕ) (h : n ≤ m + k) (x : ℤ_[2]) :
      ZMod.castHom (pow_dvd_pow 2 h) (ZMod (2 ^ n)) (PadicInt.toZModPow (m + k) x) =
        PadicInt.toZModPow n x :=
    RingHom.congr_fun (PadicInt.zmod_cast_comp_toZModPow n (m + k) h) x
  have val (n : ℕ) (h : n ≤ m + k) (x : ℤ_[2]) :
      PadicInt.toZModPow n x = ((PadicInt.toZModPow (m + k) x).val : ZMod (2 ^ n)) := by
    rw [← red n h, ZMod.castHom_apply, ZMod.cast_eq_val]
  obtain ⟨π, hπ⟩ : ∃ π : ZMod (2 ^ (m + k)) →+* ZMod (2 ^ m),
      π = ZMod.castHom (pow_dvd_pow 2 (Nat.le_add_right m k)) (ZMod (2 ^ m)) := ⟨_, rfl⟩
  have redm (x : ℤ_[2]) : π (PadicInt.toZModPow (m + k) x) = PadicInt.toZModPow m x := by
    rw [hπ]
    exact red m (Nat.le_add_right m k) x
  have two : (2 : ZMod (2 ^ m)) ^ m = 0 := by exact_mod_cast ZMod.natCast_self (2 ^ m)
  have hcoc (g h : D) : π (b (g * h)) = π (b g) +
      PadicInt.toZModPow m (cyclotomicCharacter Ω 2 g.1.toRingEquiv : ℤ_[2]) * π (b h) := by
    have e := congrArg π (hY g h)
    simp only [redm, map_sub, map_add, map_mul, map_pow, map_ofNat, two, zero_mul] at e
    linear_combination e
  obtain ⟨e, hel, hec, her⟩ :=
    kummer_lifting F Ω D m k (fun g => π (b g)) (hb.comp π) hcoc
  rw [← hπ] at her
  have hdvd (g : D) : 2 ^ m ∣ (b g - e g).val := by
    have h0 : π (b g - e g) = 0 := by rw [map_sub, her, sub_self]
    rw [hπ, ZMod.castHom_apply, ZMod.cast_eq_val] at h0
    exact (ZMod.natCast_eq_zero_iff _ _).mp h0
  obtain ⟨P, hPd⟩ : ∃ P : D → ℕ, ∀ g, P g = (b g - e g).val / 2 ^ m := ⟨_, fun _ => rfl⟩
  have hP (g : D) : b g = ((2 ^ m * P g : ℕ) : ZMod (2 ^ (m + k))) + e g := by
    rw [hPd, Nat.mul_div_cancel' (hdvd g), ZMod.natCast_zmod_val, sub_add_cancel]
  have hPl : IsLocallyConstant (fun g => (P g : ZMod (2 ^ k))) := by
    have eq : (fun g => (P g : ZMod (2 ^ k))) =
        (fun x : ZMod (2 ^ (m + k)) => ((x.val / 2 ^ m : ℕ) : ZMod (2 ^ k))) ∘
          (fun g => b g - e g) := funext fun g => by simp only [hPd, Function.comp_apply]
    rw [eq]
    exact (hb.comp₂ hel (· - ·)).comp _
  refine ⟨fun g => (P g : ZMod (2 ^ k)), hPl, fun g h => ?_⟩
  set A := (PadicInt.toZModPow (m + k) (Y g h)).val with hA
  set X := (PadicInt.toZModPow (m + k)
    (cyclotomicCharacter Ω 2 g.1.toRingEquiv : ℤ_[2])).val with hX
  have key : (((2 ^ m * ((A : ℤ) - P g - X * P h + P (g * h)) : ℤ)) :
      ZMod (2 ^ (m + k))) = 0 := by
    have e1 := hY g h
    rw [map_mul, map_pow, map_ofNat, hP g, hP h, hP (g * h), hec g h,
      ← ZMod.natCast_zmod_val (PadicInt.toZModPow (m + k) (Y g h)),
      ← ZMod.natCast_zmod_val (PadicInt.toZModPow (m + k)
        (cyclotomicCharacter Ω 2 g.1.toRingEquiv : ℤ_[2]))] at e1
    rw [← hA, ← hX] at e1
    push_cast at e1 ⊢
    linear_combination e1
  have d1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp key
  have d2 : (2 ^ m : ℤ) * 2 ^ k ∣ 2 ^ m * ((A : ℤ) - P g - X * P h + P (g * h)) := by
    have : ((2 ^ (m + k) : ℕ) : ℤ) = 2 ^ m * 2 ^ k := by push_cast; ring
    rwa [this] at d1
  have d3 := Int.dvd_of_mul_dvd_mul_left (by positivity) d2
  have z : (((A : ℤ) - P g - X * P h + P (g * h) : ℤ) : ZMod (2 ^ k)) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by exact_mod_cast d3)
  rw [val k (Nat.le_add_left k m), val k (Nat.le_add_left k m), ← hA, ← hX]
  push_cast at z
  linear_combination z

end B0198.RamifiedCharacters
