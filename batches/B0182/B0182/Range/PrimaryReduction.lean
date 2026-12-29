module

public import B0182.Range.ElementaryAbelian
public import B0182.Range.FiniteAction

@[expose] public section

namespace B0182

open MeasureTheory

variable {Γ : Type} [AddCommGroup Γ] {k : ℕ}

def PrimaryBounds (Γ : Type) [AddCommGroup Γ] (k : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → (Statements.primary Γ p).Infinite →
    ((p • ·) '' Statements.primary Γ p).Finite ∧ k ≤ p + 2

theorem PrimaryBounds.subgroup (h : PrimaryBounds Γ k) (H : AddSubgroup Γ) :
    PrimaryBounds H k := by
  intro p hp hinf
  have hi : Set.InjOn (Subtype.val : H → Γ) (Statements.primary H p) :=
    Subtype.val_injective.injOn
  have hsub : Subtype.val '' Statements.primary H p ⊆ Statements.primary Γ p := by
    rintro _ ⟨x, ⟨n, hx⟩, rfl⟩
    exact ⟨n, congrArg Subtype.val hx⟩
  obtain ⟨hf, hk⟩ := h p hp ((hinf.image hi).mono hsub)
  refine ⟨Set.Finite.of_finite_image (hf.subset ?_)
    (Subtype.val_injective.injOn (f := (Subtype.val : H → Γ))), hk⟩
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  exact ⟨x.val, hsub ⟨x, hx, rfl⟩, rfl⟩

theorem exists_add_of_coprime {a b : ℕ} (h : Nat.Coprime a b)
    (ht : ∀ γ : Γ, (a * b) • γ = 0) (γ : Γ) :
    ∃ x ∈ (nsmulAddMonoidHom (α := Γ) a).ker,
      ∃ y ∈ (nsmulAddMonoidHom (α := Γ) b).ker, γ = x + y := by
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.2 h
  refine ⟨v • b • γ, ?_, u • a • γ, ?_, ?_⟩
  · change a • v • b • γ = 0
    rw [smul_comm a v, ← mul_smul, ht, smul_zero]
  · change b • u • a • γ = 0
    rw [smul_comm b u, ← mul_smul, mul_comm b, ht, smul_zero]
  · have he := congrArg (fun z : ℤ => z • γ) huv
    simp only [add_smul, mul_smul, natCast_zsmul, one_smul] at he
    exact he.symm.trans (add_comm _ _)

theorem hasAbramovProperty_of_prime_powers (hk : 2 ≤ k)
    (hpow : ∀ (p r : ℕ), p.Prime → 2 ≤ r → k ≤ p + 2 →
      ∀ (G : Type) [AddCommGroup G] [Countable G] [Infinite G], (∀ g : G, p ^ r • g = 0) →
        ((p • ·) '' (Set.univ : Set G)).Finite → HasAbramovProperty G k)
    (m : ℕ) (hm : 0 < m) :
    ∀ (G : Type) [AddCommGroup G] [Countable G], (∀ g : G, m • g = 0) →
      PrimaryBounds G k → HasAbramovProperty G k := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro G _ _ ht hb
    rcases finite_or_infinite G with hf | hinf
    · exact hasAbramovProperty_of_finite (by omega)
    have hm1 : m ≠ 1 := by
      intro e
      have hzero (x : G) : x = 0 := by simpa [e] using ht x
      have : Subsingleton G := ⟨fun x y => (hzero x).trans (hzero y).symm⟩
      exact not_finite G
    obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd hm1
    obtain ⟨r, b, hpb, he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' p hp.ne_one
    have hr : r ≠ 0 := by
      intro e
      apply hpb
      simpa [he, e] using hpm
    have hb0 : b ≠ 0 := by
      intro e
      rw [he, e, mul_zero] at hm
      omega
    by_cases h1 : b = 1
    · rw [h1, mul_one] at he
      subst m
      have hall : Statements.primary G p = Set.univ :=
        Set.eq_univ_of_forall fun x => ⟨r, ht x⟩
      have h := hb p hp (by rw [hall]; exact Set.infinite_univ)
      rw [hall] at h
      by_cases hr1 : r = 1
      · exact hasAbramovProperty_of_prime hp (by simpa [hr1] using ht) h.2
      exact hpow p r hp (by omega) h.2 G ht h.1
    have hpa : 1 < p ^ r := one_lt_pow₀ hp.one_lt hr
    have hpb' := ((Nat.Prime.coprime_iff_not_dvd hp).2 hpb).pow_left r
    have : NeZero m := ⟨hm.ne'⟩
    have : NeZero (p ^ r) := ⟨by omega⟩
    have : NeZero b := ⟨hb0⟩
    have hb1 : 1 < b := by omega
    have hab : p ^ r < m := by nlinarith
    have hba : b < m := by nlinarith
    let H := (nsmulAddMonoidHom (α := G) (p ^ r)).ker
    let K := (nsmulAddMonoidHom (α := G) b).ker
    exact hasAbramovProperty_of_coprime ht H K hpb' (fun _ hx => hx) (fun _ hx => hx)
      (exists_add_of_coprime hpb' (by rwa [← he]))
      (ih _ hab (by omega) H (fun x => Subtype.ext x.property) (hb.subgroup H))
      (ih _ hba (by omega) K (fun x => Subtype.ext x.property) (hb.subgroup K))

end B0182
