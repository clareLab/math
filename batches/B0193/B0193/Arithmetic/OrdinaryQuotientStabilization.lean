module

public import B0193.Arithmetic.OrdinaryQuotientLimit
public import B0193.Algebra.QuotientStabilization
public import B0193.Algebra.InvariantSubgroup

public section

open scoped MvPowerSeries.WithPiTopology

namespace B0193

theorem ordinary_quotient_stabilization : Statements.OrdinaryQuotientStabilization := by
  intro p hp K Ω _ _ _ _ _ π cπ sπ G hw hI Y j L A Z hz hZ h f hf
  let C := Multiplicative (PadicInt p)
  let : T2Space C := inferInstanceAs (T2Space (PadicInt p))
  have hH : IsClosed (π.ker : Set G) := (isClosed_singleton (x := (1 : C))).preimage cπ
  obtain ⟨h₁, h₂, h₃, _⟩ := unramified_module p K Ω π.ker hH
  let : CompactSpace Y := h₁
  let : T2Space Y := h₂
  let : TotallyDisconnectedSpace Y := h₃
  have sj : Function.Surjective j := by
    intro z
    obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective z.toMul
    exact ⟨x, congrArg Additive.ofMul hx⟩
  have uniq (n : ℕ) (u : Y →+ A n) (hu : ∀ x : π.ker,
      u (j x) = .ofMul (QuotientGroup.mk (Subgroup.inclusion (h n) x))) :
      u = f n := by
    apply AddMonoidHom.ext
    intro z
    obtain ⟨x, rfl⟩ := sj z
    exact (hu x).trans (hf n x).symm
  obtain ⟨_, v, hv, hd, ho, _⟩ := ordinary_quotient_limit p K Ω π cπ sπ hw hI
  have ev : v = f := funext fun n => uniq n (v n) (hv n).2.2
  subst v
  apply quotient_stabilization A f (fun n => (hv n).2.1) hd ho Z hz
  obtain ⟨μ, hμ, c, _, ⟨g, hg, act⟩, J, hJ⟩ :=
    ordinary_norm_recurrence p K Ω π cπ sπ hw hI
  let : Module (PadicInt p) Y := μ
  let : ContinuousSMul (PadicInt p) Y := hμ
  obtain ⟨ν, hν, gen⟩ := procyclic_action π cπ sπ g hg
  let : Module (Series p 1) Y := ν
  let : ContinuousSMul (Series p 1) Y := hν
  let : CompactSpace (Series p 1) :=
    inferInstanceAs (CompactSpace ((Fin 1 →₀ ℕ) → PadicInt p))
  have hc (z : Y) : c z = (1 + MvPowerSeries.X 0 : Series p 1) • z := by
    obtain ⟨x, rfl⟩ := sj z
    exact (act x).trans (gen x).symm
  have he (k : ℕ) (x : Y) : (c ^ k) x = (1 + MvPowerSeries.X 0 : Series p 1) ^ k • x := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', pow_succ', mul_smul, ← ih, ← hc]
      rfl
  have hzpow (k : ℕ) (x : Y) (hx : x ∈ Z) : (c ^ k) x ∈ Z := by
    induction k with
    | zero => simpa using hx
    | succ k ih =>
      rw [pow_succ']
      change c ((c ^ k) x) ∈ Z
      obtain ⟨y, hy⟩ := sj ((c ^ k) x)
      rw [← hy, act]
      exact hZ g hg y (hy.symm ▸ ih)
  have kf (n : ℕ) : (f n).ker = (J (p ^ n)).toAddSubgroup := by
    obtain ⟨_, u, _, _, hu, ku⟩ := (hJ (p ^ n) (pow_pos hp.out.pos n)).1
    rw [← uniq n u hu, ku]
  intro n hn
  let N := ∑ i ∈ Finset.range p, c ^ (p ^ n * i)
  have hN (x : Y) : N x = normElement p n • x := by
    simp only [N, normElement, LinearMap.sum_apply, he, Finset.sum_smul]
  have hNZ (x : Y) (hx : x ∈ Z) : normElement p n • x ∈ Z := by
    rw [← hN]
    unfold N
    rw [LinearMap.sum_apply]
    exact Z.sum_mem fun i _ => hzpow _ x hx
  refine invariant_subgroup (Series p 1) Z hz (normElement p n)
    ((Ideal.span_singleton_le_iff_mem _).mp (normElement_mem_jacobson p n))
    hNZ ((f n).ker : Set Y) ?_
  intro x hx
  obtain ⟨a, ha, b, hb, hab⟩ := AddSubgroup.mem_sup.mp (hn hx)
  have hr := (hJ (p ^ n) (pow_pos hp.out.pos n)).2 p hp.out.pos
  rw [← pow_succ] at hr
  rw [kf, hr] at ha
  obtain ⟨y, hy, rfl⟩ := ha
  refine ⟨y, ?_, ?_⟩
  · change y ∈ (f n).ker
    rw [kf]
    exact hy
  · change N y + b = x at hab
    rw [← hab, ← hN, add_sub_cancel_left]
    exact hb

end B0193
