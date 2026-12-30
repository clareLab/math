module

public import B0193.Arithmetic.OrdinaryNormRecurrence
public import B0193.Arithmetic.ProcyclicAction
public import B0193.Algebra.RadicalContraction
public import B0193.Algebra.QuotientRestriction

public section

open scoped MvPowerSeries.WithPiTopology

namespace B0193

theorem ordinary_quotient_limit : Statements.OrdinaryQuotientLimit := by
  intro p hp K Ω _ _ _ _ _ π cπ sπ G hw hI Y L A
  let C := Multiplicative (PadicInt p)
  let : T2Space C := inferInstanceAs (T2Space (PadicInt p))
  have hH : IsClosed (π.ker : Set G) := (isClosed_singleton (x := (1 : C))).preimage cπ
  obtain ⟨h₁, h₂, h₃, _⟩ := unramified_module p K Ω π.ker hH
  let : CompactSpace Y := h₁
  let : T2Space Y := h₂
  let : TotallyDisconnectedSpace Y := h₃
  obtain ⟨μ, hμ, c, _, ⟨g, hg, act⟩, J, hJ⟩ :=
    ordinary_norm_recurrence p K Ω π cπ sπ hw hI
  let : Module (PadicInt p) Y := μ
  let : ContinuousSMul (PadicInt p) Y := hμ
  obtain ⟨ν, hν, gen⟩ := procyclic_action π cπ sπ g hg
  let : Module (Series p 1) Y := ν
  let : ContinuousSMul (Series p 1) Y := hν
  let : CompactSpace (Series p 1) :=
    inferInstanceAs (CompactSpace ((Fin 1 →₀ ℕ) → PadicInt p))
  let j := fun x : π.ker => (Additive.ofMul (QuotientGroup.mk x) : Y)
  have sj : Function.Surjective j := by
    intro z
    obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective z.toMul
    exact ⟨x, congrArg Additive.ofMul hx⟩
  have hc (z : Y) : c z = (1 + MvPowerSeries.X 0 : Series p 1) • z := by
    obtain ⟨x, rfl⟩ := sj z
    exact (act x).trans (gen x).symm
  have he (k : ℕ) (x : Y) : (c ^ k) x = (1 + MvPowerSeries.X 0 : Series p 1) ^ k • x := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', pow_succ', mul_smul, ← ih, ← hc]
      rfl
  choose h f cf sf hf kf using fun n : ℕ => (hJ (p ^ n) (pow_pos hp.out.pos n)).1
  have hd : Antitone (fun n => (f n).ker) := by
    apply antitone_nat_of_succ_le
    intro n
    have hl : L (n + 1) ≤ L n := by
      rintro x ⟨a, ha⟩
      exact ⟨p * a, by rw [ha, pow_succ, Nat.cast_mul, mul_assoc]⟩
    have hi : Continuous (Subgroup.inclusion hl) := continuous_subtype_val.subtype_mk _
    have hk := (abelian_pro_p_map p (L (n + 1)) (L n)
      ((L (n + 1)).subtype ⁻¹' ordinaryRelations K Ω) ((L n).subtype ⁻¹' ordinaryRelations K Ω)
      (Subgroup.inclusion hl) hi (fun _ hx => hx)).1
    intro z hz
    obtain ⟨x, rfl⟩ := sj z
    rw [AddMonoidHom.mem_ker, hf] at hz ⊢
    exact (QuotientGroup.eq_one_iff _).mpr (hk ((QuotientGroup.eq_one_iff _).mp hz))
  have closed (n : ℕ) : IsClosed ((f n).ker : Set Y) := by
    have : T2Space (A n) :=
      (unramified_module p K Ω (L n) (procyclic_layer_closed π (p ^ n) cπ)).2.1
    exact (isClosed_singleton (x := (0 : A n))).preimage (cf n)
  have small : ∀ U : AddSubgroup Y, IsOpen (U : Set Y) → ∃ n, (f n).ker ≤ U := by
    refine radical_contraction (Series p 1) Y (fun n => ((f n).ker : Set Y))
      (fun _ _ hle => hd hle) ?_
    intro n x hx
    have hr := (hJ (p ^ n) (pow_pos hp.out.pos n)).2 p hp.out.pos
    rw [← pow_succ] at hr
    change x ∈ (f (n + 1)).ker at hx
    rw [kf, hr] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    refine ⟨y, ?_, normElement p n, (Ideal.span_singleton_le_iff_mem _).mp
      (normElement_mem_jacobson p n), ?_⟩
    · change y ∈ (f n).ker
      rw [kf]
      exact hy
    · simp only [normElement, LinearMap.sum_apply, he, Finset.sum_smul]
  exact ⟨h, f, fun n => ⟨cf n, sf n, hf n⟩, hd, small,
    quotient_restriction_limit A f hd closed small⟩

end B0193
