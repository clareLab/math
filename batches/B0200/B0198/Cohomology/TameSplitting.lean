module

public import B0198.Cohomology.TamePowers
import Mathlib.Tactic.Abel

public section

namespace B0198.Cohomology

variable {G A : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup A] {φ τ : G} {q : ℕ} {c : G → G → A}

omit [IsTopologicalGroup G] in
theorem tame_parity (h : HasTameCoordinates φ τ) :
    ∃ u v : G → ℕ, IsLocallyConstant u ∧ IsLocallyConstant v ∧
      ∀ a b : ℕ, u (τ ^ a * φ ^ b) = b % 2 ∧ v (τ ^ a * φ ^ b) = a % 2 := by
  obtain ⟨m, n, _, _, _, _, i, j, hi, hj, he⟩ := h.2 ⊤ isOpen_univ
  refine ⟨_, _, hj.comp (fun r => r % 2), hi.comp (fun r => r % 2), fun a b => ?_⟩
  simp only [Function.comp_apply, (he a b).1, (he a b).2,
    Nat.mod_mod_of_dvd _ (dvd_mul_right 2 _), and_self]

omit [IsTopologicalGroup G] in
theorem tame_ext {B : Type} (h : HasTameCoordinates φ τ) {f g : G → B} (hf : IsLocallyConstant f)
    (hg : IsLocallyConstant g) (e : ∀ a b : ℕ, f (τ ^ a * φ ^ b) = g (τ ^ a * φ ^ b))
    (x : G) : f x = g x := by
  obtain ⟨_, he, ⟨⟨a, b⟩, rfl⟩⟩ := mem_closure_iff.mp (h.1 x)
    _ ((hf.prodMk hg).isOpen_fiber (f x, g x)) rfl
  have p := Prod.mk.inj he
  exact p.1.symm.trans ((e a b).trans p.2)

omit [IsTopologicalGroup G] in
theorem central_error_zero (hq : Odd q) (eq : φ * τ = τ ^ q * φ)
    (h2 : ∀ a : A, a + a = 0) (hc : CentralBoundary c) :
    relationError φ τ q c = 0 := by
  obtain ⟨b, _, e⟩ := hc
  rw [← show (fun g h => b g + b h - b (g * h)) = c from funext fun g => funext (e g),
    (tameCoboundary G A φ τ q eq).2, odd_smul_eq h2 hq, sub_self]

theorem central_normalization (hq : Odd q) (eq : φ * τ = τ ^ q * φ)
    (h2 : ∀ a : A, a + a = 0) (hc : CentralCocycle c) {b : G → A}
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
  rw [ed, central_error_zero hq eq h2 (show CentralBoundary f from ⟨b, hb, fun _ _ => rfl⟩),
    add_zero] at err
  have t (a : ℕ) : b (τ ^ a) = cyclicPrimitive c τ a := by
    simpa [cyclicPrimitive, hc.one_right] using he a 0
  have p (a : ℕ) : b (φ ^ a) = cyclicPrimitive c φ a := by
    simpa [cyclicPrimitive, hc.one_left] using he 0 a
  refine ⟨d, hd, ?_, fun a r i j => ?_⟩
  · rw [show c - d = f by rw [← ed, add_sub_cancel_left]]
    exact ⟨b, hb, fun _ _ => rfl⟩
  · rw [err]
    apply tame_residual hq eq h2 hd
    · intro a b
      simp only [d, f, Pi.sub_apply, ← pow_add, t, cyclicPrimitive_add hc]
      abel
    · intro a b
      simp only [d, f, Pi.sub_apply, ← pow_add, p, cyclicPrimitive_add hc]
      abel
    · intro a b
      simp only [d, f, Pi.sub_apply, t, p, he]
      abel

theorem tameSplitting : Statements.TameSplitting := by
  intro G A _ _ _ _ _ _ _ φ τ q hq eq coords h2 c hc
  obtain ⟨b, hb, he⟩ := tame_normalize coords h2 hc
  obtain ⟨d, hd, hbd, e⟩ := central_normalization hq eq h2 hc hb he
  obtain ⟨u, v, hu, hv, uv⟩ := tame_parity coords
  have modtwo (n : ℕ) (x : A) : (n % 2) • x = n • x := by
    have t := congrArg (fun r : ℕ => r • x) (Nat.mod_add_div n 2)
    simpa only [add_smul, mul_smul, two_smul, h2, add_zero] using t
  let z := relationError φ τ q c
  have ed : d = fun g h => u g • v h • z := by
    funext g h
    refine tame_ext coords (hd.1.comp_continuous (continuous_id.prodMk continuous_const))
      (hu.comp (fun n => n • v h • z)) (fun a r => ?_) g
    refine tame_ext coords (hd.1.comp_continuous (continuous_const.prodMk continuous_id))
      (hv.comp (fun n => u (τ ^ a * φ ^ r) • n • z)) (fun i j => ?_) h
    dsimp only [Function.comp_apply, Function.uncurry, id]
    rw [e, (uv a r).1, (uv i j).2, modtwo, modtwo]
  rw [ed] at hbd
  refine ⟨⟨u, v, hu, hv, uv, hbd⟩, central_error_zero hq eq h2, fun hz => ?_⟩
  have ez : (fun g h => u g • v h • z) = (0 : G → G → A) := by
    funext g h
    simp [z, hz]
  rwa [ez, sub_zero] at hbd

end B0198.Cohomology
