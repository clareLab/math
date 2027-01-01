module

public import B0199.Moment.Main.GeneratingColumns

@[expose] public section

noncomputable section

namespace B0199.Moment

open B0198.Arithmetic B0198.Twists B0199.Cyclic NumberField Topology Filter

variable {D : Datum}

set_option linter.deprecated false in
theorem coboundary_at_new (χ : PChar D.p D.F D.L) (u : cocyclesP D.p (twistP D.p D.ρ D.Z χ.1))
    (hsel : Submodule.Quotient.mk u ∈ selmerP D.p D.L D.ρ D.Z D.S D.C χ) {q : PrimeIdeal D.F}
    (hq : q ∉ D.S) : ∃ x : SpaceP D.p D.n, ∀ g ∈ decomposition D.L (.inl q),
      u.1 g = twistP D.p D.ρ D.Z χ.1 g x - x := by
  have hv := Submodule.mem_iInf _ |>.1 hsel (.inl q)
  rw [Submodule.mem_comap] at hv
  unfold restrictionH1P at hv
  rw [Submodule.mapQ_apply, if_neg (show ¬ IsOld D.S (.inl q) from hq), Submodule.mem_bot,
    Submodule.Quotient.mk_eq_zero] at hv
  obtain ⟨x, hx⟩ := hv
  exact ⟨x, fun g hg => hx ⟨g, hg⟩⟩

set_option linter.deprecated false in
theorem selmer_transport (χ : PChar D.p D.F D.L) (e : SpaceP D.p D.n ≃ₗ[ℚ_[D.p]] SpaceP D.p D.n)
    (hρ : ∀ g x, e (D.ρ g x) = D.ρ g (e x)) (hZ : ∀ x, e (D.Z x) = D.Z (e x))
    (u : cocyclesP D.p (twistP D.p D.ρ D.Z χ.1))
    (hsel : Submodule.Quotient.mk u ∈ selmerP D.p D.L D.ρ D.Z D.S D.C χ) (x₀ : SpaceP D.p D.n)
    (u' : cocyclesP D.p (twistP D.p D.ρ D.Z χ.1))
    (hu' : ∀ g, u'.1 g = e (u.1 g - (twistP D.p D.ρ D.Z χ.1 g x₀ - x₀))) :
    Submodule.Quotient.mk u' ∈ selmerP D.p D.L D.ρ D.Z D.S D.C χ := by
  have hTe := equiv_twist e hρ hZ χ
  have econt : Continuous e := e.toLinearMap.continuous_of_finiteDimensional
  unfold selmerP at hsel ⊢
  rw [Submodule.mem_iInf] at hsel ⊢
  intro v
  have hv := hsel v
  rw [Submodule.mem_comap] at hv ⊢
  unfold restrictionH1P at hv ⊢
  rw [Submodule.mapQ_apply] at hv ⊢
  by_cases old : IsOld D.S v
  · rw [if_pos old] at hv ⊢
    set ψ := χ.1.comp (decomposition D.L v).subtype
    let r := restrictionP D.p (decomposition D.L v) (twistP D.p D.ρ D.Z χ.1)
      (localTwistP D.p D.L D.ρ D.Z v ψ) (fun _ => rfl) u
    let r' : cocyclesP D.p (localTwistP D.p D.L D.ρ D.Z v ψ) :=
      ⟨fun d => e (u.1 d.1), econt.comp (u.2.1.comp continuous_subtype_val), fun d₁ d₂ => by
        change e (u.1 (d₁.1 * d₂.1)) = e (u.1 d₁.1) + twistP D.p D.ρ D.Z χ.1 d₁.1 (e (u.1 d₂.1))
        rw [u.2.2, map_add, hTe]⟩
    have hr' : Submodule.Quotient.mk r' ∈ D.C v ψ := D.stable e hρ hZ v ψ r r' (fun d => rfl) hv
    have eq : (Submodule.Quotient.mk (restrictionP D.p (decomposition D.L v)
        (twistP D.p D.ρ D.Z χ.1) (localTwistP D.p D.L D.ρ D.Z v ψ) (fun _ => rfl) u') :
          H1P D.p (localTwistP D.p D.L D.ρ D.Z v ψ)) = Submodule.Quotient.mk r' := by
      rw [Submodule.Quotient.eq]
      refine ⟨-(e x₀), fun d => ?_⟩
      change u'.1 d.1 - e (u.1 d.1) = twistP D.p D.ρ D.Z χ.1 d.1 (-(e x₀)) - -(e x₀)
      rw [hu', map_sub e, map_sub e, hTe, map_neg]
      abel
    rw [eq]
    exact hr'
  · rw [if_neg old, Submodule.mem_bot, Submodule.Quotient.mk_eq_zero] at hv ⊢
    obtain ⟨x, hx⟩ := hv
    refine ⟨e (x - x₀), fun d => ?_⟩
    have hxd : u.1 d.1 = twistP D.p D.ρ D.Z χ.1 d.1 x - x := hx d
    change u'.1 d.1 = twistP D.p D.ρ D.Z χ.1 d.1 (e (x - x₀)) - e (x - x₀)
    rw [hu', hxd, ← hTe, ← map_sub e]
    congr 1
    rw [map_sub]
    abel

set_option linter.deprecated false in
theorem exists_liftableGenerating (hfib : Arith.CharacterFibres) (hbig : Arith.EnlargedSetSpec)
    {H : ℝ} (hb : 0 < Real.log (Real.log H)) {χ : PChar D.p D.F D.L} (hlow : χ ∈ LowGood D H)
    (hgen : IsGeneratingP D.p D.L D.ρ D.Z D.S D.C χ) :
    ∃ d : LowDatum D, liftableGenerating d H χ := by
  classical
  have hlow' := hlow
  obtain ⟨u, hsel, hg⟩ := hgen
  obtain ⟨E, C, -, -, hsupp, htame, -, -⟩ := hfib D.p D.F D.L (enlargedSet D) (hbig D).2.1
  have hτ := (htame (zetaL D) (selTau D) (zetaL_spec D)
    (fun q hq _ => selTau_spec D q (fun h => hq ((hbig D).1 h)))).1
  obtain ⟨q₀, hq₀⟩ := exists_largePrime hb hlow
  set Iset := largePrimes D H χ
  have hIfin : Iset.Finite := (hsupp χ).1.subset fun q hq => hq.1
  have : Finite Iset := hIfin.to_subtype
  have hIS : ∀ q ∈ Iset, q ∉ D.S := fun q hq hS => hq.1.1 ((hbig D).1 hS)
  choose w hw using fun q : Iset => coboundary_at_new χ u hsel (hIS q.1 q.2)
  let b : Iset := ⟨q₀, hq₀⟩
  have hΛ := differenceSpan_stable χ b u.1 u.2.1 u.2.2 hg w
  obtain ⟨T₀, hT₀, e₁, hρ₁, hZ₁, hΛe⟩ := (lowLattices_spec D).2 _ hΛ
  have hT₀s := (lowLattices_spec D).1 T₀ hT₀
  let e := e₁.symm
  have ee : ∀ x, e (e₁ x) = x := e₁.symm_apply_apply
  have ee' : ∀ x, e₁ (e x) = x := e₁.apply_symm_apply
  have hρe : ∀ g x, e (D.ρ g x) = D.ρ g (e x) := fun g x =>
    e₁.injective (by rw [hρ₁, ee', ee'])
  have hZe : ∀ x, e (D.Z x) = D.Z (e x) := fun x => e₁.injective (by rw [hZ₁, ee', ee'])
  have hTe := equiv_twist e hρe hZe χ
  have hZke : ∀ k, ∀ y, e ((D.Z ^ k) y) = (D.Z ^ k) (e y) := by
    intro k
    induction k with
    | zero => intro y; rfl
    | succ k ih =>
      intro y
      rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, hZe, ih]
  have hlat : (Lat D T₀ : Set (SpaceP D.p D.n)) = T₀ := lat_eq hT₀s
  have hLat : ∀ x ∈ differenceSpan χ u.1 w, e x ∈ Lat D T₀ := by
    intro x hx
    have hx' : x ∈ (differenceSpan χ u.1 w : Set (SpaceP D.p D.n)) := hx
    rw [hΛe] at hx'
    obtain ⟨t, ht, rfl⟩ := hx'
    rw [ee]
    show t ∈ (Lat D T₀ : Set (SpaceP D.p D.n))
    rw [hlat]
    exact ht
  set u'f : Gal(D.L/D.F) → SpaceP D.p D.n :=
    fun g => e (u.1 g - (twistP D.p D.ρ D.Z χ.1 g (w b) - w b))
  set w' : Iset → SpaceP D.p D.n := fun i => e (w i - w b)
  have hu'L : ∀ g, u'f g ∈ Lat D T₀ := fun g => hLat _ (differenceSpan_values χ u.1 w b g)
  have hw'L : ∀ i, w' i ∈ Lat D T₀ := fun i => hLat _ (differenceSpan_points χ u.1 w u.2.2 b i)
  have hcont : Continuous u'f := (e.toLinearMap.continuous_of_finiteDimensional).comp
    (u.2.1.sub ((continuous_twist_apply D χ (w b)).sub continuous_const))
  have hcoc : ∀ g h, u'f (g * h) = u'f g + twistP D.p D.ρ D.Z χ.1 g (u'f h) := by
    intro g h
    show e (u.1 (g * h) - (twistP D.p D.ρ D.Z χ.1 (g * h) (w b) - w b)) =
      e (u.1 g - (twistP D.p D.ρ D.Z χ.1 g (w b) - w b)) +
        twistP D.p D.ρ D.Z χ.1 g (e (u.1 h - (twistP D.p D.ρ D.Z χ.1 h (w b) - w b)))
    rw [← hTe, ← map_add e]
    congr 1
    rw [u.2.2 g h, twist_mul D χ, map_sub (twistP D.p D.ρ D.Z χ.1 g),
      map_sub (twistP D.p D.ρ D.Z χ.1 g)]
    abel
  let u' : cocyclesP D.p (twistP D.p D.ρ D.Z χ.1) := ⟨u'f, hcont, hcoc⟩
  have hsel' : Submodule.Quotient.mk u' ∈ selmerP D.p D.L D.ρ D.Z D.S D.C χ :=
    selmer_transport χ e hρe hZe u hsel (w b) u' (fun g => rfl)
  have hcob' : ∀ i : Iset, ∀ g ∈ decomposition D.L (.inl i.1),
      u'f g = twistP D.p D.ρ D.Z χ.1 g (w' i) - w' i := by
    intro i g hg
    show e (u.1 g - (twistP D.p D.ρ D.Z χ.1 g (w b) - w b)) =
      twistP D.p D.ρ D.Z χ.1 g (e (w i - w b)) - e (w i - w b)
    rw [hw i g hg, ← hTe, ← map_sub e]
    congr 1
    rw [map_sub (twistP D.p D.ρ D.Z χ.1 g)]
    abel
  have hspanΛ : ∀ x ∈ differenceSpan χ u.1 w, e x ∈ differenceSpan χ u'f w' := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, g, i, j, rfl⟩ := hx
      apply Submodule.subset_span
      refine ⟨k, g, i, j, ?_⟩
      rw [hZke]
      congr 1
      show e (twistP D.p D.ρ D.Z χ.1 g (w i) - u.1 g - w j) =
        twistP D.p D.ρ D.Z χ.1 g (e (w i - w b)) -
          e (u.1 g - (twistP D.p D.ρ D.Z χ.1 g (w b) - w b)) - e (w j - w b)
      rw [← hTe, ← map_sub e, ← map_sub e]
      congr 1
      rw [map_sub (twistP D.p D.ρ D.Z χ.1 g)]
      abel
    | zero => simp
    | add x y _ _ hx hy =>
      rw [map_add]
      exact add_mem hx hy
    | smul a x _ hx =>
      rw [show e (a • x) = a • e x from LinearMap.map_smul_of_tower e.toLinearMap a x]
      exact Submodule.smul_mem _ a hx
  have hspan : ∀ y ∈ Lat D T₀, y ∈ differenceSpan χ u'f w' := by
    intro y hy
    have hy' : y ∈ T₀ := by rw [← hlat]; exact hy
    have hx : e₁ y ∈ (differenceSpan χ u.1 w : Set (SpaceP D.p D.n)) := by
      rw [hΛe]
      exact ⟨y, hy', rfl⟩
    have := hspanΛ _ hx
    rwa [ee] at this
  have hc : ∀ k, reduceCocycle T₀ k u'f hu'L ∈ representatives D T₀ k χ := fun k =>
    reduceCocycle_mem hT₀s χ u' hsel' hu'L k
  set v := reduceCocycle T₀ 1 u'f hu'L
  have hv1 : v ∈ representatives D T₀ 1 χ := hc 1
  have hv0 : ∀ h ∈ (residualField D T₀).fixingSubgroup, v h = 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨h0, hh0, hne⟩ := hcon
    apply hlow'.2.1.1 T₀ hT₀
    refine ⟨v, hv1.1, fun g g' => ?_, ⟨h0, hh0, hne⟩, ?_, ?_⟩
    · show v (g * g') = v g + residueAct D T₀ 1 g (v g')
      rw [hv1.2.1, twistedAct_one_eq]
    · intro q hq hor g hg
      by_cases hqs : q ∈ supportSet D.p D.L (enlargedSet D) χ
      · have hZ : Real.exp (Real.log (Real.log H) ^ 8) < primeNorm q := by
          rcases hor with h | h
          · exact absurd hqs h
          · exact h
        have hqI : q ∈ Iset := ⟨hqs, hZ⟩
        have hqS := hIS q hqI
        have over := B0198.RamifiedCharacters.primeAbove_spec (L := D.L) q
        have hρg : D.ρ g = 1 := D.unram q hqS _ over.1 over.2 g hg
        show toResidue T₀ 1 ⟨u'f g, hu'L g⟩ = 0
        rw [toResidue_eq_zero_iff]
        show u'f g ∈ latPow D T₀ 1
        rw [hcob' ⟨q, hqI⟩ g (Ideal.inertia_le_stabilizer _ hg), twistP, mul_apply_eq_comp, hρg,
          one_apply_eq_self]
        exact Z_pow_sub_mem T₀ _ (hw'L _)
      · have hqS : q ∉ D.S := fun h => hq ((hbig D).1 h)
        have hun : ¬ ramifiedAt D.p D.L χ q := fun hr => hqs ⟨hq, hr⟩
        exact ((allowed_unramified T₀ hT₀s 1 χ q hqS hun _).1 (hv1.2.2 (.inl q))).2.2
          ⟨g, Ideal.inertia_le_stabilizer _ hg⟩ hg
    · intro q hq hZq hsplit
      have hqI : q ∈ Iset := ⟨hq, hZq⟩
      have hφ := (selPhi_spec D q).2
      have hφK : selPhi D q ∈ residualKernel T₀ := by
        rw [← (residualField_spec hT₀s).1]
        exact hsplit _ hφ
      show toResidue T₀ 1 ⟨u'f (selPhi D q), hu'L _⟩ = 0
      rw [toResidue_eq_zero_iff]
      show u'f (selPhi D q) ∈ latPow D T₀ 1
      rw [hcob' ⟨q, hqI⟩ _ hφ]
      exact twist_sub_mem_of_residualKernel T₀ χ hφK (hw'L _)
  have hlowcol : IsLowColumn D T₀ v := ⟨hv1.1, fun g h => by
    rw [hv1.2.1, twistedAct_one_eq], fun g h hh => by
    rw [hv1.2.1 g h, twistedAct_one_eq, hv0 h hh, map_zero, add_zero]⟩
  let d : LowDatum D := ⟨⟨⟨T₀, hT₀⟩, ⟨v, (lowColumns_spec hT₀s v).2 hlowcol⟩⟩,
    ⟨χ, reduceCocycle T₀ 2 u'f hu'L, hc 2, fun g => rfl⟩⟩
  refine ⟨d, hlow, ⟨u, hsel, hg⟩, reduceCocycle T₀ 2 u'f hu'L, hc 2, ?_, fun g => rfl,
    fun j hj => ⟨hj, _, hc j, fun g => rfl⟩⟩
  have : Fact (1 < D.p) := ⟨(Fact.out : D.p.Prime).one_lt⟩
  have hlab : ∀ i : Iset, inertiaLabel D T₀ 2 (reduceCocycle T₀ 2 u'f hu'L) χ i.1 =
      toResidue T₀ 1 ⟨w' i, hw'L i⟩ := by
    intro i
    have hiS := hIS i.1 i.2
    have hτi := (selTau_spec D i.1 hiS).1
    have over := B0198.RamifiedCharacters.primeAbove_spec (L := D.L) i.1
    have hρτ : D.ρ (selTau D i.1) = 1 := D.unram i.1 hiS _ over.1 over.2 _ hτi
    refine inertiaLabel_of_coboundary _ χ i.1 (hw'L i) (hτ χ i.1 i.2.1) ?_
    show toResidue T₀ 2 ⟨u'f (selTau D i.1), hu'L _⟩ = _
    congr 1
    apply Subtype.ext
    show u'f (selTau D i.1) = _
    rw [hcob' i _ (Ideal.inertia_le_stabilizer _ hτi), twistP, mul_apply_eq_comp, hρτ,
      one_apply_eq_self]
  unfold IsFull
  rw [eq_top_iff]
  rintro ⟨x, a⟩ -
  set C := AddSubgroup.closure {m : Residue D d.lattice 1 × ZMod D.p | ∃ q ∈ largePrimes D H χ,
    ∃ g : Gal(D.L/D.F), m = extendedAction d g
      (inertiaLabel D d.lattice 2 (reduceCocycle T₀ 2 u'f hu'L) χ q, 1)}
  have hgenC : ∀ (i : Iset) (g : Gal(D.L/D.F)),
      extendedAction d g (toResidue T₀ 1 ⟨w' i, hw'L i⟩, 1) ∈ C := fun i g =>
    AddSubgroup.subset_closure ⟨i.1, i.2, g, by rw [hlab i]⟩
  have hA : ∀ y ∈ differenceSpan χ u'f w', ∃ hy : y ∈ Lat D T₀,
      ((toResidue T₀ 1 ⟨y, hy⟩, (0 : ZMod D.p)) : Residue D d.lattice 1 × ZMod D.p) ∈ C := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨k, g, i, j, rfl⟩ := hy
      have hmem : twistP D.p D.ρ D.Z χ.1 g (w' i) - u'f g - w' j ∈ Lat D T₀ :=
        sub_mem (sub_mem (lat_twist D T₀ χ.1 g _ (hw'L i)) (hu'L g)) (hw'L j)
      refine ⟨lat_Z_pow D T₀ k _ hmem, ?_⟩
      rw [toResidue_Z_pow T₀ k hmem]
      have e1 : ((toResidue T₀ 1 ⟨_, hmem⟩, (0 : ZMod D.p)) :
          Residue D d.lattice 1 × ZMod D.p) =
          extendedAction d g (toResidue T₀ 1 ⟨w' i, hw'L i⟩, 1) -
            extendedAction d 1 (toResidue T₀ 1 ⟨w' j, hw'L j⟩, 1) := by
        rw [extendedAction_one]
        simp only [extendedAction, Prod.mk_sub_mk, sub_self, ZMod.val_one, one_smul]
        congr 1
        have h1 : toResidue T₀ 1 ⟨_, hmem⟩ = toResidue T₀ 1
            ⟨twistP D.p D.ρ D.Z χ.1 g (w' i), lat_twist D T₀ χ.1 g _ (hw'L i)⟩ -
            toResidue T₀ 1 ⟨u'f g, hu'L g⟩ - toResidue T₀ 1 ⟨w' j, hw'L j⟩ := by
          have e2 : (⟨_, hmem⟩ : Lat D T₀) =
              ⟨twistP D.p D.ρ D.Z χ.1 g (w' i), lat_twist D T₀ χ.1 g _ (hw'L i)⟩ -
                ⟨u'f g, hu'L g⟩ - ⟨w' j, hw'L j⟩ := rfl
          rw [e2]
          exact (map_sub ((lamLat D T₀ 1).mkQ) _ _).trans
            (congrArg (· - _) (map_sub ((lamLat D T₀ 1).mkQ) _ _))
        have h2 : toResidue T₀ 1 ⟨twistP D.p D.ρ D.Z χ.1 g (w' i),
            lat_twist D T₀ χ.1 g _ (hw'L i)⟩ =
            residueAct D T₀ 1 g (toResidue T₀ 1 ⟨w' i, hw'L i⟩) := by
          rw [← twistedAct_one_eq T₀ χ, twistedAct_toResidue]
        rw [h1, h2]
        rfl
      rw [e1]
      exact sub_mem (hgenC i g) (hgenC j 1)
    | zero => exact ⟨zero_mem _, by
        rw [show toResidue T₀ 1 ⟨0, zero_mem _⟩ = 0 from rfl, Prod.mk_zero_zero]
        exact zero_mem C⟩
    | add y z _ _ hy hz =>
      obtain ⟨hy1, hy2⟩ := hy
      obtain ⟨hz1, hz2⟩ := hz
      refine ⟨add_mem hy1 hz1, ?_⟩
      have := add_mem hy2 hz2
      rwa [Prod.mk_add_mk, ← toResidue_add, add_zero] at this
    | smul a y _ hy =>
      obtain ⟨hy1, hy2⟩ := hy
      refine ⟨Submodule.smul_mem _ a hy1, ?_⟩
      have e3 : toResidue T₀ 1 ⟨a • y, Submodule.smul_mem _ a hy1⟩ =
          a • toResidue T₀ 1 ⟨y, hy1⟩ := map_smul ((lamLat D T₀ 1).mkQ) a ⟨y, hy1⟩
      rw [e3, residue_smul_eq]
      have := nsmul_mem hy2 (PadicInt.toZMod a).val
      rwa [Prod.smul_mk, smul_zero] at this
  obtain ⟨y, rfl⟩ := exists_toResidue T₀ 1 x
  have hb1 : ((toResidue T₀ 1 ⟨w' b, hw'L b⟩, (1 : ZMod D.p)) :
      Residue D d.lattice 1 × ZMod D.p) ∈ C := by
    have := hgenC b 1
    rwa [extendedAction_one] at this
  have hmem : (y : SpaceP D.p D.n) - a.val • w' b ∈ Lat D T₀ :=
    sub_mem y.2 (Submodule.smul_of_tower_mem _ _ (hw'L b))
  obtain ⟨hy1, hy2⟩ := hA _ (hspan _ hmem)
  have hsum := add_mem hy2 (nsmul_mem hb1 a.val)
  convert hsum using 1
  rw [Prod.smul_mk, Prod.mk_add_mk, nsmul_one, ZMod.natCast_zmod_val, zero_add]
  congr 1
  show toResidue T₀ 1 y = toResidue T₀ 1 ⟨_, hy1⟩ + a.val • toResidue T₀ 1 ⟨w' b, hw'L b⟩
  have e4 : toResidue T₀ 1 ⟨_, hy1⟩ + a.val • toResidue T₀ 1 ⟨w' b, hw'L b⟩ =
      toResidue T₀ 1 (⟨_, hy1⟩ + a.val • ⟨w' b, hw'L b⟩) := by
    rw [toResidue_add]
    congr 1
  rw [e4]
  congr 1
  apply Subtype.ext
  show (y : SpaceP D.p D.n) = (y : SpaceP D.p D.n) - a.val • w' b + a.val • w' b
  abel

theorem liftableColumns (hfib : Arith.CharacterFibres) (hbig : Arith.EnlargedSetSpec)
    (D : Datum) : ∀ᶠ H in atTop, ∀ χ, χ ∈ LowGood D H →
      IsGeneratingP D.p D.L D.ρ D.Z D.S D.C χ → ∃ d : LowDatum D, liftableGenerating d H χ := by
  filter_upwards [eventually_gt_atTop (Real.exp (Real.exp 1))] with H hH χ hlow hgen
  have h1 : Real.exp 1 < Real.log H := by
    rw [Real.lt_log_iff_exp_lt (lt_trans (Real.exp_pos _) hH)]
    exact hH
  have hb : 0 < Real.log (Real.log H) := Real.log_pos (lt_trans (by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith) h1)
  exact exists_liftableGenerating hfib hbig hb hlow hgen

end B0199.Moment
