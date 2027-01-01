module

public import B0199.Moment.Algebra.Conditions
public import B0198.Cohomology.TamePowers
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Intervals

public section

namespace B0199.Moment.Algebra

open B0198.Cohomology Finset

variable {G A : Type} [Group G] [TopologicalSpace G] [AddCommGroup A] {φ τ : G} {q : ℕ}
  {c : G → G → A}

omit [TopologicalSpace G] in
set_option linter.deprecated false in
theorem cyclicPrimitive_mod_prime {p : ℕ} (hp : ∀ a : A, p • a = 0) (x : G) {m : ℕ}
    (hm : 0 < m) (period : ∀ g, c (g * x ^ m) x = c g x) (a : ℕ) :
    cyclicPrimitive c x (a % (p * m)) = cyclicPrimitive c x a := by
  have shift (n : ℕ) : cyclicPrimitive c x (n + m) =
      cyclicPrimitive c x n + (cyclicPrimitive c x m - c 1 1) := by
    induction n with
    | zero => simp [cyclicPrimitive]
    | succ n ih =>
      rw [Nat.succ_add, cyclicPrimitive, ih, pow_add, period, cyclicPrimitive]
      abel
  have many (k n : ℕ) : cyclicPrimitive c x (n + k * m) =
      cyclicPrimitive c x n + k • (cyclicPrimitive c x m - c 1 1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, ← add_assoc, shift, ih, succ_nsmul]
      abel
  have full (n : ℕ) : cyclicPrimitive c x (n + p * m) = cyclicPrimitive c x n := by
    rw [many, hp, add_zero]
  rcases Nat.eq_zero_or_pos p with hp0 | hp0
  · subst hp0
    simp
  have hpm : 0 < p * m := Nat.mul_pos hp0 hm
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    by_cases h : a < p * m
    · rw [Nat.mod_eq_of_lt h]
    · push Not at h
      rw [Nat.mod_eq_sub_mod h, ih (a - p * m) (by omega), ← full (a - p * m),
        Nat.sub_add_cancel h]

theorem tame_ext_prime {p : ℕ} {B : Type} (h : HasTameCoordinatesP p φ τ) {f g : G → B}
    (hf : IsLocallyConstant f) (hg : IsLocallyConstant g)
    (e : ∀ a b : ℕ, f (τ ^ a * φ ^ b) = g (τ ^ a * φ ^ b)) (x : G) : f x = g x := by
  obtain ⟨_, he, ⟨⟨a, b⟩, rfl⟩⟩ := mem_closure_iff.mp (h.1 x)
    _ ((hf.prodMk hg).isOpen_fiber (f x, g x)) rfl
  have pr := Prod.mk.inj he
  exact pr.1.symm.trans ((e a b).trans pr.2)

theorem tame_normalize_prime [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G] {p : ℕ} (coords : HasTameCoordinatesP p φ τ)
    (hp : ∀ a : A, p • a = 0) (hc : CentralCocycle c) :
    ∃ b : G → A, IsLocallyConstant b ∧ ∀ a d : ℕ,
      b (τ ^ a * φ ^ d) =
        cyclicPrimitive c τ a + cyclicPrimitive c φ d - c (τ ^ a) (φ ^ d) := by
  obtain ⟨U, ho, hper⟩ := hc.period
  obtain ⟨m, n, hm, hn, ht, hf, i, j, hi, hj, he⟩ := coords.2 U ho
  let b (g : G) := cyclicPrimitive c τ (i g) + cyclicPrimitive c φ (j g) -
    c (τ ^ i g) ((τ ^ i g)⁻¹ * g)
  refine ⟨b, ?_, fun a d => ?_⟩
  · have ct : Continuous (fun g => τ ^ i g) := (hi.comp (fun r => τ ^ r)).continuous
    exact ((hi.comp (cyclicPrimitive c τ)).add (hj.comp (cyclicPrimitive c φ))).sub
      (hc.1.comp_continuous (ct.prodMk (ct.inv.mul continuous_id)))
  · have et := cyclicPrimitive_mod_prime (c := c) hp τ hm (fun g => hper g τ _ ht) a
    have ef := cyclicPrimitive_mod_prime (c := c) hp φ hn (fun g => hper g φ _ hf) d
    unfold b
    rw [(he a d).1, (he a d).2, et, ef]
    have e := hc.2 (τ ^ (a % (p * m))) (τ ^ (p * m * (a / (p * m)))) (φ ^ d)
    rw [← pow_add, Nat.mod_add_div] at e
    have mem : τ ^ (p * m * (a / (p * m))) ∈ U := by
      rw [mul_comm p, pow_mul, pow_mul]
      exact U.pow_mem (U.pow_mem ht p) _
    have h1 (x : G) : c (τ ^ (p * m * (a / (p * m)))) x = c 1 1 := by
      simpa only [one_mul, hc.one_left] using hper 1 x _ mem
    have z := cyclicPrimitive_add hc τ (a % (p * m)) (p * m * (a / (p * m)))
    rw [Nat.mod_add_div, et] at z
    have r (k : ℕ) : cyclicPrimitive c τ (p * m * k) = c 1 1 := by
      have t := cyclicPrimitive_mod_prime (c := c) hp τ hm (fun g => hper g τ _ ht) (p * m * k)
      simpa [cyclicPrimitive] using t.symm
    rw [r] at z
    have pw : τ ^ (a % (p * m)) * τ ^ (p * m * (a / (p * m))) = τ ^ a := by
      rw [← pow_add, Nat.mod_add_div]
    rw [← pw, mul_assoc, inv_mul_cancel_left]
    rw [h1] at e
    grind

omit [TopologicalSpace G] in
theorem tame_residual_prime (hq1 : ∀ a : A, q • a = a) (eq : φ * τ = τ ^ q * φ)
    (hcoc : ∀ g h k, c g h + c (g * h) k = c h k + c g (h * k))
    (ht : ∀ a b : ℕ, c (τ ^ a) (τ ^ b) = 0)
    (hf : ∀ a b : ℕ, c (φ ^ a) (φ ^ b) = 0)
    (hm : ∀ a b : ℕ, c (τ ^ a) (φ ^ b) = 0) (a b i j : ℕ) :
    c (τ ^ a * φ ^ b) (τ ^ i * φ ^ j) = b • i • relationError φ τ q c := by
  have left (r s t : ℕ) : c (τ ^ r) (τ ^ s * φ ^ t) = 0 := by
    have e := hcoc (τ ^ r) (τ ^ s) (φ ^ t)
    simpa only [← pow_add, ht, hm, zero_add] using e.symm
  have right (r s t : ℕ) : c (τ ^ r * φ ^ s) (φ ^ t) = 0 := by
    have e := hcoc (τ ^ r) (φ ^ s) (φ ^ t)
    simpa only [← pow_add, hf, hm, zero_add] using e
  have pure (r s t u : ℕ) : c (τ ^ r * φ ^ s) (τ ^ t * φ ^ u) = c (φ ^ s) (τ ^ t) := by
    have e := hcoc (τ ^ r) (φ ^ s) (τ ^ t * φ ^ u)
    have f := hcoc (φ ^ s) (τ ^ t) (φ ^ u)
    rw [hm, zero_add, ← mul_assoc, tame_powers eq, mul_assoc, ← pow_add, left, add_zero] at e
    rw [tame_powers eq, right, add_zero, hm, zero_add] at f
    exact e.trans f.symm
  have lp (s t u : ℕ) : c (φ ^ s) (τ ^ t * φ ^ u) = c (φ ^ s) (τ ^ t) := by
    simpa using pure 0 s t u
  have rp (r s t : ℕ) : c (τ ^ r * φ ^ s) (τ ^ t) = c (φ ^ s) (τ ^ t) := by
    simpa using pure r s t 0
  have first (s t : ℕ) : c (φ ^ s) (τ ^ t) = t • c (φ ^ s) τ := by
    induction t with
    | zero => simpa using hf s 0
    | succ t ih =>
      have e := hcoc (φ ^ s) (τ ^ t) (τ ^ 1)
      rw [tame_powers eq, rp, ht, zero_add, pow_one, ← pow_succ, ih, ← succ_nsmul] at e
      exact e.symm
  have second (s : ℕ) : c (φ ^ s) τ = s • c φ τ := by
    induction s with
    | zero => simpa using ht 0 1
    | succ s ih =>
      have e := hcoc (φ ^ s) (φ ^ 1) τ
      have l := lp s q 1
      rw [pow_one] at l
      rw [hf, zero_add, pow_one, ← pow_succ, eq, l, first, hq1, ih, add_comm (c φ τ),
        ← succ_nsmul] at e
      exact e
  have z (r : ℕ) : c (τ ^ r) τ = 0 := by simpa using ht r 1
  have w : c (τ ^ q) φ = 0 := by simpa using hm q 1
  have y : c 1 τ = 0 := by simpa using ht 0 1
  rw [pure, first, second, smul_comm i b]
  simp [relationError, w, z, y]

theorem central_error_zero_prime (hq1 : ∀ a : A, q • a = a) (eq : φ * τ = τ ^ q * φ)
    (hc : CentralBoundary c) : relationError φ τ q c = 0 := by
  obtain ⟨b, _, e⟩ := hc
  rw [← show (fun g h => b g + b h - b (g * h)) = c from funext fun g => funext (e g),
    (tameCoboundary G A φ τ q eq).2, hq1, sub_self]

theorem central_normalization_prime [IsTopologicalGroup G] (hq1 : ∀ a : A, q • a = a)
    (eq : φ * τ = τ ^ q * φ) (hc : CentralCocycle c) {b : G → A}
    (hb : IsLocallyConstant b) (he : ∀ a d : ℕ, b (τ ^ a * φ ^ d) =
      cyclicPrimitive c τ a + cyclicPrimitive c φ d - c (τ ^ a) (φ ^ d)) :
    ∃ d : G → G → A, CentralCocycle d ∧ CentralBoundary (c - d) ∧
      ∀ a r i j : ℕ, d (τ ^ a * φ ^ r) (τ ^ i * φ ^ j) = r • i • relationError φ τ q c := by
  let f (g h : G) := b g + b h - b (g * h)
  let d := c - f
  have hd : CentralCocycle d := by
    refine ⟨hc.1.sub (((hb.comp_continuous continuous_fst).add
      (hb.comp_continuous continuous_snd)).sub (hb.comp_continuous continuous_mul)), ?_⟩
    intro g h k
    simp only [d, f, Pi.sub_apply, mul_assoc]
    have e := hc.2 g h k
    grind
  have ed : d + f = c := sub_add_cancel _ _
  have err := (tameCoboundary G A φ τ q eq).1 d f
  rw [ed, central_error_zero_prime hq1 eq (show CentralBoundary f from ⟨b, hb, fun _ _ => rfl⟩),
    add_zero] at err
  have t (a : ℕ) : b (τ ^ a) = cyclicPrimitive c τ a := by
    simpa [cyclicPrimitive, hc.one_right] using he a 0
  have p (a : ℕ) : b (φ ^ a) = cyclicPrimitive c φ a := by
    simpa [cyclicPrimitive, hc.one_left] using he 0 a
  refine ⟨d, hd, ?_, fun a r i j => ?_⟩
  · rw [show c - d = f by rw [← ed, add_sub_cancel_left]]
    exact ⟨b, hb, fun _ _ => rfl⟩
  · rw [err]
    apply tame_residual_prime hq1 eq hd.2
    · intro a b
      simp only [d, f, Pi.sub_apply, ← pow_add, t, cyclicPrimitive_add hc]
      abel
    · intro a b
      simp only [d, f, Pi.sub_apply, ← pow_add, p, cyclicPrimitive_add hc]
      abel
    · intro a b
      simp only [d, f, Pi.sub_apply, t, p, he]
      abel

theorem natCast_mod_mul {p k b : ℕ} : (((b % (p * k) : ℕ)) : ZMod p) = b := by
  rw [← ZMod.natCast_mod (b % (p * k)) p, Nat.mod_mod_of_dvd _ (dvd_mul_right p k),
    ZMod.natCast_mod]

theorem cup_relation_error {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {G : Type} [Group G]
    {X Y : Type} [AddCommGroup X] [Module (ZMod p) X] [AddCommGroup Y] [Module (ZMod p) Y]
    (ρX : G → X →ₗ[ZMod p] X) (ρY : G → Y →ₗ[ZMod p] Y) (P : X →ₗ[ZMod p] Y →ₗ[ZMod p] ZMod p)
    (φ τ : G) (q : ℕ) (hq : (q : ZMod p) = 1) (eq : φ * τ = τ ^ q * φ)
    (hX : ∀ g h, ρX (g * h) = ρX g ∘ₗ ρX h) (hY : ∀ g h, ρY (g * h) = ρY g ∘ₗ ρY h)
    (hX1 : ρX 1 = LinearMap.id) (hY1 : ρY 1 = LinearMap.id) (hXτ : ρX τ = LinearMap.id)
    (hYτ : ρY τ = LinearMap.id) (x : G → X) (y : G → Y)
    (hx : ∀ g h, x (g * h) = x g + ρX g (x h)) (hy : ∀ g h, y (g * h) = y g + ρY g (y h)) :
    relationError φ τ q (fun g h => P (x g) (ρY g (y h))) = P (x φ) (y τ) - P (x τ) (y φ) := by
  have qX : ∀ a : X, q • a = a := fun a => by rw [← Nat.cast_smul_eq_nsmul (ZMod p), hq, one_smul]
  have qY : ∀ a : Y, q • a = a := fun a => by rw [← Nat.cast_smul_eq_nsmul (ZMod p), hq, one_smul]
  have pXτ : ∀ i : ℕ, ρX (τ ^ i) = LinearMap.id := by
    intro i
    induction i with
    | zero => simpa using hX1
    | succ i ih => rw [pow_succ, hX, ih, hXτ]; rfl
  have pYτ : ∀ i : ℕ, ρY (τ ^ i) = LinearMap.id := by
    intro i
    induction i with
    | zero => simpa using hY1
    | succ i ih => rw [pow_succ, hY, ih, hYτ]; rfl
  have xτ : ∀ i : ℕ, x (τ ^ i) = i • x τ := by
    intro i
    induction i with
    | zero =>
      have e := hx 1 1
      rw [one_mul, hX1, LinearMap.id_apply] at e
      simpa using (left_eq_add.mp e)
    | succ i ih => rw [pow_succ, hx, ih, pXτ, LinearMap.id_apply, succ_nsmul]
  have yτ : ∀ i : ℕ, y (τ ^ i) = i • y τ := by
    intro i
    induction i with
    | zero =>
      have e := hy 1 1
      rw [one_mul, hY1, LinearMap.id_apply] at e
      simpa using (left_eq_add.mp e)
    | succ i ih => rw [pow_succ, hy, ih, pYτ, LinearMap.id_apply, succ_nsmul]
  have hφτ : ρY φ (y τ) = y τ := by
    have e : y (φ * τ) = y (τ ^ q * φ) := by rw [eq]
    rw [hy, hy, yτ, pYτ, LinearMap.id_apply, qY] at e
    exact add_left_cancel (e.trans (add_comm _ _))
  have hsum : ((∑ i ∈ range q, i : ℕ) : ZMod p) = 0 := by
    have h2 : (2 : ZMod p) ≠ 0 := by
      intro h
      have : (p : ℕ) ∣ 2 := by
        rw [← ZMod.natCast_eq_zero_iff]
        exact_mod_cast h
      rcases (Nat.dvd_prime Nat.prime_two).mp this with h1 | h1
      · exact (Fact.out : p.Prime).one_lt.ne' h1
      · exact hp2 h1
    have hq0 : 1 ≤ q := by
      rcases Nat.eq_zero_or_pos q with h0 | h0
      · subst h0
        simp at hq
      · exact h0
    have e := Finset.sum_range_id_mul_two q
    have e2 : ((∑ i ∈ range q, i : ℕ) : ZMod p) * 2 = 0 := by
      have := congrArg (Nat.cast : ℕ → ZMod p) e
      push_cast [Nat.cast_sub hq0] at this
      push_cast
      rw [this, hq, sub_self, mul_zero]
    exact (mul_eq_zero.mp e2).resolve_right h2
  rw [relationError]
  simp only [hφτ, xτ, pYτ, LinearMap.id_apply, qX, map_nsmul, LinearMap.smul_apply]
  have x1 : x 1 = 0 := by simpa using xτ 0
  rw [x1, map_zero, LinearMap.zero_apply, add_zero]
  rw [← sum_smul, ← Nat.cast_smul_eq_nsmul (ZMod p), hsum, zero_smul, sub_zero]

theorem relationErrorTame : RelationErrorTame := by
  intro p hp hp2
  refine ⟨fun G _ _ _ _ _ _ φ τ q hq eq coords => ?_,
    fun G _ X Y _ _ _ _ ρX ρY P φ τ q hq eq hX hY hX1 hY1 hXτ hYτ x y hx hy =>
      cup_relation_error hp2 ρX ρY P φ τ q hq eq hX hY hX1 hY1 hXτ hYτ x y hx hy⟩
  have hpA : ∀ a : ZMod p, p • a = 0 := fun a => by
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have hq1 : ∀ a : ZMod p, q • a = a := fun a => by rw [nsmul_eq_mul, hq, one_mul]
  obtain ⟨m, k, _, _, _, _, i, j, hi, hj, he⟩ := coords.2 ⊤ isOpen_univ
  let u : G → ZMod p := fun g => (j g : ZMod p)
  let v : G → ZMod p := fun g => (i g : ZMod p)
  have hu : IsLocallyConstant u := hj.comp _
  have hv : IsLocallyConstant v := hi.comp _
  have uv : ∀ a b : ℕ, u (τ ^ a * φ ^ b) = b ∧ v (τ ^ a * φ ^ b) = a := fun a b =>
    ⟨by simp only [u, (he a b).2, natCast_mod_mul], by simp only [v, (he a b).1, natCast_mod_mul]⟩
  have mulc : ∀ a b r s : ℕ,
      τ ^ a * φ ^ b * (τ ^ r * φ ^ s) = τ ^ (a + q ^ b * r) * φ ^ (b + s) := by
    intro a b r s
    rw [mul_assoc, ← mul_assoc (φ ^ b), tame_powers eq, mul_assoc, ← pow_add, ← mul_assoc,
      ← pow_add]
  have uhom : ∀ g h, u (g * h) = u g + u h := by
    intro g h
    refine tame_ext_prime coords (f := fun g => u (g * h)) (g := fun g => u g + u h)
      (hu.comp_continuous (continuous_id.mul continuous_const)) (hu.add (IsLocallyConstant.const _))
      (fun a b => ?_) g
    refine tame_ext_prime coords (f := fun h => u (τ ^ a * φ ^ b * h))
      (g := fun h => u (τ ^ a * φ ^ b) + u h)
      (hu.comp_continuous (continuous_const.mul continuous_id))
      ((IsLocallyConstant.const _).add hu) (fun r s => ?_) h
    simp only [mulc, (uv _ _).1]
    push_cast
    ring
  have vhom : ∀ g h, v (g * h) = v g + v h := by
    intro g h
    refine tame_ext_prime coords (f := fun g => v (g * h)) (g := fun g => v g + v h)
      (hv.comp_continuous (continuous_id.mul continuous_const)) (hv.add (IsLocallyConstant.const _))
      (fun a b => ?_) g
    refine tame_ext_prime coords (f := fun h => v (τ ^ a * φ ^ b * h))
      (g := fun h => v (τ ^ a * φ ^ b) + v h)
      (hv.comp_continuous (continuous_const.mul continuous_id))
      ((IsLocallyConstant.const _).add hv) (fun r s => ?_) h
    simp only [mulc, (uv _ _).2]
    push_cast
    rw [hq, one_pow, one_mul]
  have cupc : CentralCocycle (fun g h => u g * v h) := by
    refine ⟨?_, fun g h l => ?_⟩
    · have : IsLocallyConstant (fun z : G × G => (u z.1, v z.2)) :=
        (hu.comp_continuous continuous_fst).prodMk (hv.comp_continuous continuous_snd)
      exact this.comp (fun w => w.1 * w.2)
    · simp only [uhom, vhom]
      ring
  have hτ0 : ∀ a : ℕ, τ ^ a = τ ^ a * φ ^ 0 := fun a => by simp
  have cuperr : relationError φ τ q (fun g h => u g * v h) = 1 := by
    have e1 : u φ = 1 := by simpa using (uv 0 1).1
    have e2 : v τ = 1 := by simpa using (uv 1 0).2
    have e3 : ∀ a : ℕ, u (τ ^ a) = 0 := fun a => by rw [hτ0 a, (uv a 0).1]; simp
    have e4 : u 1 = 0 := by simpa using e3 0
    rw [relationError]
    simp only [e1, e2, e3, e4, zero_mul, sum_const_zero, mul_one, sub_zero, add_zero]
  have bound : ∀ c : G → G → ZMod p, CentralCocycle c →
      CentralBoundary (fun g h => c g h - relationError φ τ q c * (u g * v h)) := by
    intro c hc
    obtain ⟨b, hb, hbe⟩ := tame_normalize_prime coords hpA hc
    obtain ⟨d, hd, hbd, e⟩ := central_normalization_prime hq1 eq hc hb hbe
    have ed : d = fun g h => relationError φ τ q c * (u g * v h) := by
      funext g h
      refine tame_ext_prime coords (f := fun g => d g h)
        (g := fun g => relationError φ τ q c * (u g * v h))
        (hd.1.comp_continuous (continuous_id.prodMk continuous_const))
        ((hu.comp (· * v h)).comp (relationError φ τ q c * ·)) (fun a r => ?_) g
      refine tame_ext_prime coords (f := fun h => d (τ ^ a * φ ^ r) h)
        (g := fun h => relationError φ τ q c * (u (τ ^ a * φ ^ r) * v h))
        (hd.1.comp_continuous (continuous_const.prodMk continuous_id))
        (hv.comp (fun t => relationError φ τ q c * (u (τ ^ a * φ ^ r) * t))) (fun i' j' => ?_) h
      rw [e, (uv a r).1, (uv i' j').2, nsmul_eq_mul, nsmul_eq_mul]
      ring
    rw [ed] at hbd
    exact hbd
  refine ⟨(tameCoboundary G (ZMod p) φ τ q eq).1, fun b => ?_,
    ⟨u, v, hu, hv, uv, cupc, cuperr, bound⟩, fun c hc => ⟨central_error_zero_prime hq1 eq, ?_⟩⟩
  · rw [(tameCoboundary G (ZMod p) φ τ q eq).2, hq1, sub_self]
  · intro hz
    have := bound c hc
    simpa [hz] using this

end B0199.Moment.Algebra
