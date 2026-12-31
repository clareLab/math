module

public import B0198.Cohomology.Cup

public section

namespace B0198.Cohomology.Lift

variable {V : Type} {X : DiscreteModule} {Y : V → DiscreteModule}
  {r : ∀ v, Localization X (Y v)} {P : Pairing X} {C : LocalConditions r P}
  {j : ℕ} {c : X.G → P.D} (a : Lift C j c)

theorem differential_continuous :
    IsLocallyConstant (Function.uncurry (P.differential a.u)) :=
  ((a.continuous.comp_continuous continuous_fst).add
    (P.orbit_comp continuous_fst (a.continuous.comp_continuous continuous_snd))).sub
      (a.continuous.comp_continuous continuous_mul)

theorem global_continuous : X.Continuous₃ a.pair.1 := by
  have hd : IsLocallyConstant (fun x : X.G × X.G × X.G =>
      P.differential a.u x.1 x.2.1) :=
    a.differential_continuous.comp_continuous (continuous_fst.prodMk continuous_snd.fst)
  exact hd.comp₂ (P.orbit_comp (continuous_fst.mul continuous_snd.fst)
    (a.continuous.comp_continuous continuous_snd.snd)) (fun x y => P.form x y)

theorem local_continuous (v : V) : (Y v).Continuous₂ (a.pair.2 v) := by
  have hu := a.continuous.comp_continuous (r v).continuous
  have hy := (C.cocycle v _ (a.admissible v)).1
  have hf := (hu.sub hy).comp_continuous (continuous_fst (Y := (Y v).G))
  exact hf.comp₂ (P.orbit_comp ((r v).continuous.comp continuous_fst)
    (hu.comp_continuous continuous_snd)) (fun x y => (r v).incl (P.form x y))

theorem torsion (hj : 8 ≤ j) {x : P.D} (hx : (8 : ℕ) • x = 0) :
    (2 ^ j : ℕ) • x = 0 := by
  obtain ⟨m, hm⟩ : (8 : ℕ) ∣ 2 ^ j := pow_dvd_pow 2 (show 3 ≤ j by omega)
  rw [hm, mul_comm, mul_smul, hx, smul_zero]

theorem cycle (hj : 8 ≤ j) (he : P.IsExactLevel j) : a.pair ∈ relativeCycles r := by
  refine ⟨a.global_continuous, ?_, fun v => ⟨a.local_continuous v, ?_⟩⟩
  · funext g h k l
    unfold pair
    rw [P.differential_three]
    apply P.form_zero he (a.crossed g h)
    rw [smul_comm, torsion hj (a.crossed k l), smul_zero]
  · intro g h k
    let s := (r v).res
    change (Y v).d₂ (P.localCup (r v) (fun x => a.u (s x) - a.y v x)
      (fun x => a.u (s x))) g h k = _
    rw [P.local_differential]
    have e : a.u (s g) - a.y v g + s g • (a.u (s h) - a.y v h) -
        (a.u (s (g * h)) - a.y v (g * h)) = P.differential a.u (s g) (s h) := by
      rw [(C.cocycle v _ (a.admissible v)).2, smul_sub, map_mul, Pairing.differential]
      change _ - (_ - (_ + s g • _)) = _
      grind
    have z : P.form (a.u (s g) - a.y v g)
        (s g • P.differential a.u (s h) (s k)) = 0 := by
      apply P.form_zero he (a.matchAt v g)
      rw [smul_comm, torsion hj (a.crossed (s h) (s k)), smul_zero]
    simp only [s, map_mul, Pairing.differential] at e z
    simp only [s, map_mul, e, z, sub_zero, pair, Pairing.differential]

@[expose] def cycleOf (hj : 8 ≤ j) (he : P.IsExactLevel j) : relativeCycles r :=
  ⟨a.pair, a.cycle hj he⟩

theorem eight_pair : (8 : ℕ) • a.pair = 0 := by
  apply Prod.ext
  · funext g h k
    change (8 : ℕ) • P.form (P.differential a.u g h) ((g * h) • a.u k) = 0
    rw [← AddMonoidHom.smul_apply, ← map_nsmul, a.crossed, map_zero]
    rfl
  · funext v g h
    change (8 : ℕ) • (r v).incl (P.form (a.u ((r v).res g) - a.y v g)
      ((r v).res g • a.u ((r v).res h))) = 0
    rw [← map_nsmul, ← AddMonoidHom.smul_apply, ← map_nsmul, a.matchAt, map_zero]
    exact map_zero _

end B0198.Cohomology.Lift
