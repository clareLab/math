module

public import B0064.Prime.Detection
public import B0064.Lift.Soundness
public import B0064.Lift.Completeness

@[expose] public section

namespace B0064

open B0040 TensorProduct

variable {P : FinPres} {w : Word P.n}

theorem detects_linOf {q : ℕ} (hq : 0 < q) (S : LinSys q) (hS : Detects P w q S.IsSol) :
    Detects P w q (LinList.IsSol (linOf q S)) where
  trivial hw H _ Y j h := hS.trivial hw H _ j (LinSys.isSol_of_linOf S hq h)
  finite hw H _ _ Y j h := hS.finite hw H _ j (LinSys.isSol_of_linOf S hq h)
  algebra hw := by
    obtain ⟨A, i1, i2, i3, X, hX⟩ := hS.algebra hw
    exact ⟨A, i1, i2, i3, S.ext X, LinSys.linOf_isSol_of_isSol S hq hX⟩
  finiteAlgebra hw := by
    obtain ⟨A, i1, i2, i3, i4, X, hX⟩ := hS.finiteAlgebra hw
    exact ⟨A, i1, i2, i3, i4, S.ext X, LinSys.linOf_isSol_of_isSol S hq hX⟩

theorem detects_liftSystem {p r m : ℕ} (hp : p.Prime) (hr : 2 ≤ r) (hm : m = p * r)
    {L : LinList r} (hL : Detects P w r (LinList.IsSol L)) :
    Detects P w m (liftSystem m L (primeSystem p P w)).IsSol where
  trivial hw H _ X J h := by
    have hS := primeSystem_detects hp P w
    have hd : ∀ d, X (.aux d) = 1 := fun d =>
      hS.trivial hw H _ _ (liftSystem_copy_isSol hp.two_le hr hm h d)
    exact hL.trivial hw H _ J (liftSystem_sound hp.two_le hr hm h hd)
  finite hw H _ _ X J h := by
    have hS := primeSystem_detects hp P w
    have hd : ∀ d, X (.aux d) = 1 := fun d =>
      hS.finite hw H _ _ (liftSystem_copy_isSol hp.two_le hr hm h d)
    exact hL.finite hw H _ J (liftSystem_sound hp.two_le hr hm h hd)
  algebra hw := by
    obtain ⟨A, _, _, _, x, hx⟩ := hL.algebra hw
    obtain ⟨B, _, _, _, y, hy⟩ := (primeSystem_detects hp P w).algebra hw
    obtain ⟨X, hX⟩ := liftSystem_algebra_isSol hp.two_le hr hm hx hy
    exact ⟨A ⊗[ℂ] B, inferInstance, inferInstance, nontrivial_tensorProduct, X, hX⟩
  finiteAlgebra hw := by
    obtain ⟨A, _, _, _, _, x, hx⟩ := hL.finiteAlgebra hw
    obtain ⟨B, _, _, _, _, y, hy⟩ := (primeSystem_detects hp P w).finiteAlgebra hw
    obtain ⟨X, hX⟩ := liftSystem_algebra_isSol hp.two_le hr hm hx hy
    exact ⟨A ⊗[ℂ] B, inferInstance, inferInstance, nontrivial_tensorProduct, inferInstance, X, hX⟩

theorem detects_reduceLin {m : ℕ} (hm : 2 ≤ m) (P : FinPres) (w : Word P.n) :
    Detects P w m (LinList.IsSol (reduceLin m P w)) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    have hp := Nat.minFac_prime (show m ≠ 1 by omega)
    have hm' : m = m.minFac * (m / m.minFac) := (Nat.mul_div_cancel' (Nat.minFac_dvd m)).symm
    by_cases h : 2 ≤ m / m.minFac
    · rw [reduceLin, dite_eq_left h]
      exact detects_linOf (by omega) _ (detects_liftSystem hp h hm'
        (ih _ (Nat.div_lt_self (by omega) hp.one_lt) h))
    · rw [reduceLin, dite_eq_right h]
      have hle : m.minFac ≤ m := Nat.minFac_le (by omega)
      have h1 : m / m.minFac = 1 := by
        have := Nat.div_pos hle hp.pos
        omega
      have hmp : m.Prime := by
        rw [hm', h1, mul_one]
        exact hp
      exact detects_linOf (by omega) _ (primeSystem_detects hmp P w)

end B0064
