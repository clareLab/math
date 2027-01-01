module

public import B0199.Moment.Means.MajorantCharacter
public import B0199.Moment.Means.LocalVanishing
public import B0199.Moment.Means.ControlConfig
public import B0199.Moment.Means.ExtendedModule

@[expose] public section

noncomputable section

namespace B0199.Moment.Means

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment B0199.Moment.Cube B0198.Sums
open NumberField Finset
open B0198.Moment.Means (vertex flips)

theorem sum_foldr_eq_zero {G M R ι κ : Type*} [Group G] [AddCommGroup M] [AddCommGroup R]
    [Fintype ι] (act : ι → G → M → M) (hmul : ∀ ε g h X, act ε (g * h) X = act ε g (act ε h X))
    (hone : ∀ ε X, act ε 1 X = X) (hsub : ∀ ε g X Y, act ε g (X - Y) = act ε g X - act ε g Y)
    (φ : ι → M → R) (hφ : ∀ ε X Y, φ ε (X - Y) = φ ε X - φ ε Y) (z : M)
    (hW : ∀ σ, ∑ ε, φ ε (act ε σ z) = 0) (g : κ → G) (L : List κ) :
    ∑ ε, φ ε (L.foldr (fun i y => act ε (g i) y - y) z) = 0 := by
  suffices h : ∀ σ, ∑ ε, φ ε (act ε σ (L.foldr (fun i y => act ε (g i) y - y) z)) = 0 by
    simpa only [hone] using h 1
  induction L with
  | nil => exact hW
  | cons i L ih =>
    intro σ
    simp only [List.foldr_cons, hsub, hφ, ← hmul, Finset.sum_sub_distrib, ih, sub_zero]

variable {D : Datum} {d : LowDatum D} {m : ℕ}

def tauAct {T : Set (SpaceP D.p D.n)} {t : ℕ} (η : Fin t → ZMod D.p) (X : Xi D T t) : Xi D T t :=
  (X.1, fun J => ∑ I ∈ J.powerset, (∏ i ∈ I, η i).val • X.2.1 (J \ I), X.2.2)

def vertexAct (fr : Shape D d m) (x z y : Points fr.prefixAxes)
    (ε : Fin fr.prefixAxes.length → Bool) (g : Gal(D.L/D.F)) (X : Xi D d.lattice (m - 2)) :
    Xi D d.lattice (m - 2) :=
  match prefixPrimes fr (vertex fr.prefixAxes ε x z), prefixPrimes fr y with
  | some P₀, some P₁ => prefixXiAct fr P₀ P₁ g X
  | _, _ => X

variable {fr : Shape D d m} {x z y : Points fr.prefixAxes}

theorem vertexAct_eq {ε : Fin fr.prefixAxes.length → Bool} {P₀ P₁ : Fin (m - 2) → PrimeIdeal D.F}
    (hx : prefixPrimes fr (vertex fr.prefixAxes ε x z) = some P₀)
    (hy : prefixPrimes fr y = some P₁) : vertexAct fr x z y ε = prefixXiAct fr P₀ P₁ := by
  funext g X
  unfold vertexAct
  simp only [hx, hy]

theorem vertex_primes_eq {Px Pz P₀ : Fin (m - 2) → PrimeIdeal D.F}
    (hPx : prefixPrimes fr x = some Px) (hPz : prefixPrimes fr z = some Pz)
    {ε : Fin fr.prefixAxes.length → Bool}
    (hx : prefixPrimes fr (vertex fr.prefixAxes ε x z) = some P₀) (j : Fin (m - 2)) :
    P₀ j = if prefixFlip fr ε j then Pz j else Px j := by
  have e := prefixEntry_of_prefixPrimes hx j
  rw [prefixEntry_vertex] at e
  by_cases hf : prefixFlip fr ε j = true
  · rw [ite_eq_left hf, prefixEntry_of_prefixPrimes hPz j] at e
    rw [ite_eq_left hf]
    exact (Option.some_injective _ e).symm
  · rw [ite_eq_right hf, prefixEntry_of_prefixPrimes hPx j] at e
    rw [ite_eq_right hf]
    exact (Option.some_injective _ e).symm

theorem prefixXiAct_tau_trivial {P₀ P₁ : Fin (m - 2) → PrimeIdeal D.F}
    (htame : Local.TameGeneratorP) (hc : IsControlConfiguration fr P₀ P₁) {q : PrimeIdeal D.F}
    (hq : q ∉ enlargedSet D) (hpq : (D.p : 𝓞 D.F) ∉ q.asIdeal)
    (hqP : ∀ j, q ≠ P₀ j ∧ q ≠ P₁ j) (X : Xi D d.lattice (m - 2)) :
    prefixXiAct fr P₀ P₁ (selTau D q) X = X :=
  hc.trivial _ (hc.unramified q hq hqP (htame D q hpq).1.1) X

theorem prefixXiAct_tau (htame : Local.TameGeneratorP) (hζ : Main.ZetaSpec)
    (hbig : Arith.EnlargedSetSpec) (hlat : Main.LowLatticesSpec) (hcol : Main.LowColumnsSpec)
    (hsec : ∀ (D : Datum) (d : LowDatum D), IsSectionData d (sectionData d))
    {P₀ P₁ : Fin (m - 2) → PrimeIdeal D.F} (hc : IsControlConfiguration fr P₀ P₁)
    (hN : ∀ j, Ideal.absNorm (P₀ j).asIdeal ≡ 1 [MOD D.p] ∧
      Ideal.absNorm (P₁ j).asIdeal ≡ 1 [MOD D.p])
    (i : Fin (m - 2)) (hpq : (D.p : 𝓞 D.F) ∉ (P₀ i).asIdeal)
    (hne0 : ∀ j, j ≠ i → P₀ i ≠ P₀ j) (hne1 : ∀ j, P₀ i ≠ P₁ j) (X : Xi D d.lattice (m - 2)) :
    prefixXiAct fr P₀ P₁ (selTau D (P₀ i)) X =
      tauAct (Pi.single i (-fr.γ (.inl i))) X := by
  have hfs := formScaleSpec_of hlat
  have hls := levelSignSpec_of hlat
  have hq : P₀ i ∉ enlargedSet D := (hc.outside i).1
  have hτI : selTau D (P₀ i) ∈ (primeAbove D.L (P₀ i)).inertia Gal(D.L/D.F) :=
    (htame D (P₀ i) hpq).1.1
  have hK := inertia_le_residualField hζ hbig d.lattice hq hτI
  have hF : prefixSolution fr P₀ P₁ (selTau D (P₀ i)) = 0 := by
    funext J
    by_cases hJ : J = ∅
    · rw [hJ, hc.solution.2.2.1]
      exact column_fixing hcol d _ hK
    · exact (hc.solution.2.2.2.2.2 i J hJ).1
  have hη : ∀ j, fr.prefixDifference P₀ P₁ j (selTau D (P₀ i)) =
      (Pi.single i (-fr.γ (.inl i)) : Fin (m - 2) → ZMod D.p) j := by
    intro j
    unfold Shape.prefixDifference
    have h1 : sectionScalar d (P₁ j) 1 (selTau D (P₀ i)) = 0 :=
      (scalarSection_family hsec (hc.outside j).2 (hN j).2).2.2.2 (P₀ i) hq (hne1 j) _ hτI
    rw [h1]
    by_cases hj : j = i
    · have h0 : sectionScalar d (P₀ j) 1 (selTau D (P₀ i)) = 1 := by
        rw [hj]
        exact (scalarSection_family hsec (hc.outside i).1 (hN i).1).2.2.1
      rw [h0, hj, Pi.single_eq_same]
      ring
    · have h0 : sectionScalar d (P₀ j) 1 (selTau D (P₀ i)) = 0 :=
        (scalarSection_family hsec (hc.outside j).1 (hN j).1).2.2.2 (P₀ i) hq (hne0 j hj) _ hτI
      rw [h0, Pi.single_eq_of_ne hj]
      ring
  unfold prefixXiAct xiAct tauAct
  rw [hF, cyclotomicModP_selTau hζ htame (P₀ i) hpq, prefixForm_zero_left hfs hlat hls d.1.1.2,
    prefixForm_zero_left hfs hlat hls d.1.1.2]
  refine Prod.ext (by simp) (Prod.ext ?_ rfl)
  simp only [smul_zero, add_zero]
  funext J
  unfold prefixActionP
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [residueAct_of_mem_fixing hlat d.lattice d.1.1.2 _ hK, Finset.prod_congr rfl fun j _ => hη j]

end B0199.Moment.Means
