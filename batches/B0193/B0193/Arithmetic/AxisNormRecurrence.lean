module

public import B0193.Arithmetic.PrimaryNormKernel
import all B0193.Arithmetic.AxisTraceOrders
import Mathlib.Tactic.Group

public section

namespace B0193

private theorem kernel_transport {p : ℕ} [Fact p.Prime] {K Ω : Type}
    [Field K] [Field Ω] [Algebra K Ω] [NumberField K] [IsAlgClosure K Ω]
    (E : IntermediateField K Ω) (H : Subgroup (Ω ≃ₐ[K] Ω)) (h : H ≤ E.fixingSubgroup)
    (L : Subgroup (Ω ≃ₐ[E] Ω))
    (hl : L = H.comap (E.fixingSubgroup.subtype.comp E.fixingSubgroupEquiv.symm.toMonoidHom)) :
    let f := E.fixingSubgroup.subtype.comp E.fixingSubgroupEquiv.symm.toMonoidHom
    ∃ e : unramifiedModule E Ω p L ≃+ unramifiedModule K Ω p H,
      ∀ (x : L) (y : H), f x.val = y.val →
        e (.ofMul (QuotientGroup.mk x)) = .ofMul (QuotientGroup.mk y) := by
  subst L
  intro f
  obtain ⟨e, _, _, he⟩ := ordinary_base_change p K Ω E H h
  refine ⟨e, fun x y hxy => ?_⟩
  have eq : (⟨f x.val, x.property⟩ : H) = y := Subtype.ext hxy
  rw [he, eq]

private theorem conjugation_lift {p : ℕ} {K Ω D : Type} [Field K] [Field Ω] [Algebra K Ω]
    [Group D] (q : (Ω ≃ₐ[K] Ω) →* D) (g h : Ω ≃ₐ[K] Ω) (he : q g = q h) (x : q.ker) :
    let j := fun y : q.ker =>
      (Additive.ofMul (QuotientGroup.mk y) : unramifiedModule K Ω p q.ker)
    j (MulAut.conjNormal g x) = j (MulAut.conjNormal h x) := by
  intro j
  let t : q.ker := ⟨g * h⁻¹, by rw [MonoidHom.mem_ker, map_mul, map_inv, he, mul_inv_cancel]⟩
  have ht : MulAut.conjNormal g x = t * MulAut.conjNormal h x * t⁻¹ := by
    apply Subtype.ext
    change g * x.val * g⁻¹ = g * h⁻¹ * (h * x.val * h⁻¹) * (g * h⁻¹)⁻¹
    group
  let a := QuotientGroup.mk' (unramifiedKernel K Ω p q.ker)
  apply congrArg Additive.ofMul
  change a (MulAut.conjNormal g x) = a (MulAut.conjNormal h x)
  rw [ht, map_mul, map_mul, map_inv, mul_comm (a t), mul_inv_cancel_right]

theorem axis_norm_recurrence : Statements.AxisNormRecurrence := by
  intro p hp K Ω _ _ _ _ _ D _ _ _ _ q cq sq hw n hI g hg Y j J k y
  let G := Ω ≃ₐ[K] Ω
  let E := axisField q n
  let f := E.fixingSubgroup.subtype.comp E.fixingSubgroupEquiv.symm.toMonoidHom
  obtain ⟨he, hfin, _⟩ := axis_fixed_field p K Ω D q cq n
  let : NumberField E := NumberField.of_module_finite K E
  let : IsAlgClosure E Ω :=
    ⟨IsAlgClosure.isAlgClosed K, ⟨fun x =>
      IsAlgebraic.tower_top E (Algebra.IsAlgebraic.isAlgebraic x : IsAlgebraic K x)⟩⟩
  obtain ⟨π, ⟨cπ, sπ, eπ, hk, hl, hi⟩, _⟩ := axis_restriction p K Ω D q cq sq n
  obtain ⟨hw', hI'⟩ := axis_inertia q n E π hi hw hI
  have hq (a : ℕ) : q.ker ≤ axisSubgroup q a := by
    intro x hx
    exact ⟨1, (map_one _).trans (MonoidHom.mem_ker.mp hx).symm⟩
  have hE : q.ker ≤ E.fixingSubgroup := by rw [he]; exact hq n
  have hu (a : ℕ) : axisSubgroup q (n + a) ≤ E.fixingSubgroup := by
    rw [he]
    rintro z ⟨x, hx⟩
    refine ⟨.ofAdd ((p : PadicInt p) ^ a * x.toAdd), ?_⟩
    rw [← hx]
    simp [axisHom, pow_add, mul_assoc]
  let Z := unramifiedModule E Ω p π.ker
  let w := fun x : π.ker => (Additive.ofMul (QuotientGroup.mk x) : Z)
  let u : π.ker ≃ q.ker :=
    { toFun := fun x => ⟨f x.val, show x.val ∈ q.ker.comap f from hk ▸ x.property⟩
      invFun := fun z => ⟨E.fixingSubgroupEquiv (Subgroup.inclusion hE z), by
        rw [hk]
        exact z.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  obtain ⟨e, he'⟩ := kernel_transport (p := p) E q.ker hE π.ker hk
  have ew (x : π.ker) : e (w x) = j (u x) := he' x (u x) rfl
  obtain ⟨μ, _, c, _, ⟨t, ht, act⟩, V, hV⟩ :=
    ordinary_norm_recurrence p E Ω π cπ sπ hw' hI'
  let : Module (PadicInt p) Z := μ
  have mem (a : ℕ) (z : Z) : e z ∈ J (n + a) ↔ z ∈ V (p ^ a) := by
    obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective z.toMul
    have hz : w x = z := congrArg Additive.ofMul hx
    let L := procyclicLayer π (p ^ a)
    obtain ⟨i, F, _, _, hF, kF⟩ := (hV (p ^ a) (pow_pos hp.out.pos a)).1
    obtain ⟨b, hb⟩ := kernel_transport (p := p) E _ (hu a) L (hl a)
    rw [← hz, ew]
    change j (u x) ∈ layerKernel p q.ker (axisSubgroup q (n + a)) ↔
      w x ∈ (V (p ^ a)).toAddSubgroup
    rw [layer_kernel_iff (hq (n + a)), ← kF, AddMonoidHom.mem_ker, hF,
      ← QuotientGroup.eq_one_iff]
    have eq := hb (Subgroup.inclusion i x) (Subgroup.inclusion (hq (n + a)) (u x)) rfl
    rw [← map_eq_zero_iff b b.injective, eq]
    rfl
  have ht' : q (f t) = q (g ^ (p ^ n)) := by
    rw [← eπ, ht, map_pow, hg]
    change (Multiplicative.ofAdd ((p : PadicInt p) ^ n * 1), (1 : D)) =
      (Multiplicative.ofAdd (1 : PadicInt p) ^ (p ^ n), (1 : D) ^ (p ^ n))
    rw [← ofAdd_nsmul, nsmul_eq_mul, Nat.cast_pow, one_pow]
  have power (x : π.ker) (i : ℕ) :
      (c ^ i) (w x) = w (MulAut.conjNormal (t ^ i) x) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, act, pow_succ', map_mul]
      rfl
  let N := ∑ i ∈ Finset.range (p ^ k), c ^ i
  have hn (x : π.ker) : e (N (w x)) =
      ∑ i ∈ Finset.range (p ^ k), j (MulAut.conjNormal (g ^ (p ^ n * i)) (u x)) := by
    unfold N
    rw [LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [power, ew]
    have eq : u (MulAut.conjNormal (t ^ i) x) =
        MulAut.conjNormal (f (t ^ i)) (u x) := by
      apply Subtype.ext
      change f (t ^ i * x.val * (t ^ i)⁻¹) = f (t ^ i) * f x.val * (f (t ^ i))⁻¹
      rw [map_mul, map_mul, map_inv]
    rw [eq]
    exact conjugation_lift q _ _ (by rw [pow_mul, map_pow f, map_pow q, ht', ← map_pow q]) _
  have hr : V (p ^ k) = (V 1).map N := by
    simpa only [one_mul] using (hV 1 one_pos).2 (p ^ k) (pow_pos hp.out.pos k)
  have h0 (x : π.ker) : j (u x) ∈ J n ↔ w x ∈ V 1 := by
    simpa only [ew, pow_zero, Nat.add_zero] using mem 0 (w x)
  obtain ⟨z, rfl⟩ := e.surjective y
  rw [mem, hr]
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective v.toMul
    have hz : w x = v := congrArg Additive.ofMul hx
    rw [← hz] at hv ⊢
    exact ⟨u x, (h0 x).mpr hv, (hn x).symm⟩
  · rintro ⟨a, ha, heq⟩
    obtain ⟨x, rfl⟩ := u.surjective a
    exact ⟨w x, (h0 x).mp ha, e.injective ((hn x).trans heq)⟩

end B0193
