module

public import B0192.Applications.ArtinExtension
public import B0192.Applications.HomologyGrowth

public section

namespace B0192

open Filter Topology Lueck B0096 ResidualChain

universe v

theorem exists_large_index {r : ℕ} (hr : 0 < r)
    (c : Lueck.ResidualChain (FreeGroup (Fin r))) (S : Finset (FreeGroup (Fin r)))
    (hs : 1 ∉ S) (b : ℝ) :
    ∃ n, (∀ s ∈ S, s ∉ c.term n) ∧ b < (c.term n).index := by
  let f := FreeGroup.lift fun _ : Fin r => Multiplicative.ofAdd (1 : ℤ)
  have hf : Function.Surjective f := by
    intro x
    refine ⟨FreeGroup.of ⟨0, hr⟩ ^ x.toAdd, ?_⟩
    rw [map_zpow, show f (FreeGroup.of ⟨0, hr⟩) = Multiplicative.ofAdd (1 : ℤ)
      from FreeGroup.lift_apply_of, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]
  let _ : Infinite (FreeGroup (Fin r)) := Infinite.of_surjective f hf
  have ht : Tendsto (fun n => ((c.term n).index : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp c.tendsto_index
  have he := (Filter.eventually_all_finset S).mpr fun s _ => c.eventually_eq_one s
  obtain ⟨n, hn, hb⟩ := (he.and (ht.eventually (eventually_gt_atTop b))).exists
  exact ⟨n, fun s h hm => hs (hn s h hm ▸ h), hb⟩

theorem specialChainAccumulation : SpecialChainAccumulation.{v} := by
  intro p _ b
  have : CharP (ZMod p) (Setting.ofPrime p).p := ZMod.charP p
  obtain ⟨r, a, d, M, hM⟩ := (Setting.ofPrime p).exists_counterexample (ZMod p)
  replace hM : IsCounterexample p M := hM
  obtain ⟨hd, hr⟩ := nonempty_of_isCounterexample hM
  obtain ⟨⟨c, l, hc, hcp, hl, hmany⟩, ⟨w, hw, hwp⟩, -⟩ := hM
  have : Nonempty (Fin d) := hd
  obtain ⟨V, _, _, L, hL, hf, ho, ht, hdim, χ, hβ⟩ := exists_realisation (p := p) M
  obtain ⟨S, hS1, hS⟩ := specialRealisation r V L hL hf ho ht
  obtain ⟨n, hn, hb⟩ := exists_large_index hr c S hS1 b
  let N := c.term n
  have : N.Normal := c.normal n
  have : N.FiniteIndex := c.finiteIndex n
  obtain ⟨⟨X, x, -, hcompact, hconn, hdimX, ⟨e⟩, hspec⟩, -, -, hformula⟩ := hS N
  let G := SemidirectGroup hL N
  let ι : N →* G := SemidirectProduct.inr
  have hg : IsHereditarilyHughesFreeEmbeddable (ULift.{v} G) :=
    hereditarily_embeddable_ulift_artin_extension (subdivisionGraph L) N
      ((artinAction L hL).comp N.subtype)
  let C := c.drop n
  have hc' : HasLimit M C l := by
    unfold HasLimit at hc
    exact hc.comp (tendsto_add_atTop_nat n)
  have hcp' : C.IsPChain p := fun j => hcp (j + n)
  have hle (j) : C.term j ≤ N := c.antitone (Nat.le_add_left n j)
  have lift (A : Lueck.ResidualChain (FreeGroup (Fin r))) (ha : A.IsPChain p) :
      ∃ U : Lueck.ResidualChain G, U.IsPChain p ∧
        ∀ j, (U.term j).comap ι = (A.term j).subgroupOf N := by
    obtain ⟨u, hu, he, hp⟩ := exists_residualChain hL N hf ho ht A.term (residual A) p
    exact ⟨⟨u, hu.1, hu.2.1, hu.2.2.1, hu.2.2.2⟩, hp ha, he⟩
  obtain ⟨U, hu, he⟩ := lift C hcp'
  obtain ⟨W, hW, hw'⟩ := lift w hwp
  let B := intersection C w
  let Y := intersection U W
  have hy (j) : (Y.term j).comap ι = (B.term j).subgroupOf N :=
    intersection_comap ι (he j) (hw' j)
  have hbn (j) : B.term j ≤ N := le_trans inf_le_left (hle j)
  have hz : HasLimit M B 0 := intersection_zero M hcp' hwp hw
  have hχ := nonnegative_offset M N χ B Y hz
    (B0158.tendsto_sub_nullity M hL χ hβ N hformula B.term Y.term
      (residual B) (residual Y) hbn hy).2
  have transfer (A : Lueck.ResidualChain (FreeGroup (Fin r))) (Z : Lueck.ResidualChain G)
      {t : ℝ} (ha : HasLimit M A t) (hp : Z.IsPChain p) (ha' : ∀ j, A.term j ≤ N)
      (he' : ∀ j, (Z.term j).comap ι = (A.term j).subgroupOf N) :
      HasHomologyGrowth p Z.term (N.index * t) (N.index * χ.toNat) :=
    homology_limits M N χ A Z ha hp hχ
      (B0158.tendsto_sub_nullity M hL χ hβ N hformula A.term Z.term
        (residual A) (residual Z) ha' he')
  have hy' := transfer B Y hz (intersection_power hu hW) hbn hy
  rw [mul_zero] at hy'
  refine ⟨X, x, hspec hn, hcompact, hconn, hdimX hr 3 hdim, G, inferInstance, ⟨e⟩, hg,
    U.term, Y.term, N.index * l, N.index * χ.toNat, ?_, fun _ => inf_le_left,
    transfer C U hc' hu hle he, hy', ?_⟩
  · exact hb.trans_le (le_mul_of_one_le_right (Nat.cast_nonneg _) hl)
  obtain ⟨t, hlim, hpos⟩ := refinement_limits M hcp' hwp hw (fun j => hmany (j + n))
  refine ⟨fun m => (refinement U W m).term, fun m => N.index * t m,
    refinement_antitone U W, fun i j h => ?_, ?_, fun m => ⟨intersection_le U W m,
      fun _ => inf_le_left,
      mul_pos (index_cast_pos N) (hpos m).1, ?_⟩⟩
  · change U.term j ⊓ W.term (min j i) = U.term j ⊓ W.term j
    rw [min_eq_left h]
  · simpa using hlim.const_mul (N.index : ℝ)
  exact transfer (refinement C w m) (refinement U W m) (hpos m).2
    (refinement_power hu hW m) (fun j => le_trans inf_le_left (hle j))
    (fun j => intersection_comap ι (he j) (hw' (min j m)))

theorem specialChainDependence : SpecialChainDependence.{v} := by
  intro p _
  obtain ⟨X, x, hs, hc, ht, hd, G, _, e, hg, c, w, l, m, hl, hle,
    ⟨h₁, hp, h₄, h₃⟩, ⟨h₂, hp', h₄', h₃'⟩, -⟩ := specialChainAccumulation.{v} p 0
  exact ⟨X, x, hs, hc, ht, hd, G, inferInstance, e,
    isHughesFreeEmbeddable_of_injective (MonoidHom.id _) Function.injective_id hg,
    c, w, h₁, h₂, hle, hp, hp', ⟨l, hl, h₄⟩, h₄', m + l, (m : ℝ) + 0,
    fun h => hl.ne' (add_left_cancel h), h₃, h₃'⟩

end B0192
