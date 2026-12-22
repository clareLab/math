module

public import B0056.BalogSzemerediGowers
public import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
public import Mathlib.Combinatorics.Additive.RuzsaCovering
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Rat.Cast.CharZero
public import Mathlib.Data.Rat.Cast.Lemmas

@[expose] public section

namespace B0056

open Finset
open scoped Pointwise

variable {A Γ : Type*} [AddCommGroup A] [AddCommGroup Γ] [DecidableEq A] [DecidableEq Γ]

def largeFiberExponent (m : ℕ) : ℕ := min (m + 1) (3 + 6 * Nat.log 2 m)

theorem forty_mul_largeFiberExponent_add_five_le (m : ℕ) :
    40 * largeFiberExponent m + 5 ≤ min (40 * m + 45) (240 * (1 + Nat.log 2 m)) := by
  unfold largeFiberExponent
  omega

theorem exists_nsmul_cover {G : Type*} [AddCommGroup G] [DecidableEq G] (P T : Finset G)
    (hP : P.Nonempty) (hT : 3 • P - 2 • P ⊆ T + (P - P)) (j : ℕ) :
    ∃ F : Finset G, #F ≤ #T ^ Nat.log 2 j ∧ ∀ p ∈ P, j • p ∈ F + (P - P) := by
  obtain ⟨p₀, hp₀⟩ := hP
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  rcases lt_or_ge j 2 with hj | hj
  · rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · refine ⟨{0}, by simp, fun p _ => ?_⟩
      rw [zero_nsmul]
      exact mem_add.2 ⟨0, mem_singleton_self _, 0, mem_sub.2 ⟨p₀, hp₀, p₀, hp₀, sub_self _⟩,
        add_zero _⟩
    · refine ⟨{p₀}, by simp, fun p hp => ?_⟩
      rw [one_nsmul]
      exact mem_add.2 ⟨p₀, mem_singleton_self _, p - p₀, sub_mem_sub hp hp₀,
        add_sub_cancel _ _⟩
  · obtain ⟨F, hF, hFP⟩ := ih (j / 2) (Nat.div_lt_self (by omega) (by norm_num))
    have hlog : Nat.log 2 j = Nat.log 2 (j / 2) + 1 := by
      have := Nat.log_pos (b := 2) (by norm_num) hj
      rw [Nat.log_div_base]
      omega
    obtain ⟨c, hc⟩ : ∃ c : G, c = if j % 2 = 0 then p₀ else 0 := ⟨_, rfl⟩
    refine ⟨(F.image fun f => 2 • f - c) + T, ?_, fun p hp => ?_⟩
    · rw [hlog, pow_succ]
      exact card_add_le.trans (Nat.mul_le_mul (card_image_le.trans hF) le_rfl)
    · obtain ⟨f, hf, d, hd, hfd⟩ := mem_add.1 (hFP p hp)
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_sub.1 hd
      have hsplit : j • p = 2 • ((j / 2) • p) + (j % 2) • p := by
        rw [smul_smul, ← add_nsmul, Nat.div_add_mod]
      have hq : (j % 2) • p + c ∈ P := by
        rcases Nat.mod_two_eq_zero_or_one j with h | h <;> simp [hc, h, hp, hp₀]
      have h3 : x + x + ((j % 2) • p + c) ∈ 3 • P := by
        rw [show (3 : ℕ) = 2 + 1 by norm_num, succ_nsmul, two_nsmul]
        exact add_mem_add (add_mem_add hx hx) hq
      have h2 : y + y ∈ 2 • P := by
        rw [two_nsmul]
        exact add_mem_add hy hy
      obtain ⟨t, ht, e, he, hte⟩ := mem_add.1 (hT (sub_mem_sub h3 h2))
      refine mem_add.2 ⟨2 • f - c + t, add_mem_add (mem_image.2 ⟨f, hf, rfl⟩) ht, e, he, ?_⟩
      rw [add_assoc, hte, hsplit, ← hfd]
      abel

def graphEnergy (H : Finset A) (β : A → Γ) : ℕ :=
  #{q ∈ (H ×ˢ H) ×ˢ (H ×ˢ H) |
    q.1.1 - q.1.2 = q.2.1 - q.2.2 ∧ β q.1.1 - β q.1.2 = β q.2.1 - β q.2.2}

omit [AddCommGroup A] [AddCommGroup Γ] in
theorem mem_image_graph {H : Finset A} {β : A → Γ} {p : A × Γ}
    (hp : p ∈ H.image fun h => (h, β h)) : p.1 ∈ H ∧ p.2 = β p.1 := by
  obtain ⟨h, hh, rfl⟩ := mem_image.1 hp
  exact ⟨hh, rfl⟩

theorem additiveEnergy_image_graph (H : Finset A) (β : A → Γ) :
    additiveEnergy (H.image fun h => (h, β h)) = graphEnergy H β := by
  have hι : ∀ h ∈ H, (h, β h) ∈ H.image (fun h => (h, β h)) := fun h hh => mem_image_of_mem _ hh
  symm
  refine card_nbij' (fun q => (((q.1.1, β q.1.1), (q.1.2, β q.1.2)),
    ((q.2.1, β q.2.1), (q.2.2, β q.2.2))))
    (fun q => ((q.1.1.1, q.1.2.1), (q.2.1.1, q.2.2.1))) ?_ ?_ ?_ ?_
  · intro q hq
    rw [mem_coe, mem_filter, mem_product, mem_product, mem_product] at hq
    rw [mem_coe, mem_filter, mem_product, mem_product, mem_product]
    refine ⟨⟨⟨hι _ hq.1.1.1, hι _ hq.1.1.2⟩, hι _ hq.1.2.1, hι _ hq.1.2.2⟩, ?_⟩
    simp only [Prod.mk_sub_mk, Prod.mk.injEq]
    exact hq.2
  · intro q hq
    rw [mem_coe, mem_filter, mem_product, mem_product, mem_product] at hq
    rw [mem_coe, mem_filter, mem_product, mem_product, mem_product]
    obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩ := hq
    refine ⟨⟨⟨(mem_image_graph h1).1, (mem_image_graph h2).1⟩, (mem_image_graph h3).1,
      (mem_image_graph h4).1⟩, ?_, ?_⟩
    · exact congrArg Prod.fst h5
    · have := congrArg Prod.snd h5
      simp only [Prod.snd_sub] at this
      rw [← (mem_image_graph h1).2, ← (mem_image_graph h2).2, ← (mem_image_graph h3).2,
        ← (mem_image_graph h4).2]
      exact this
  · intro q _
    rfl
  · intro q hq
    rw [mem_coe, mem_filter, mem_product, mem_product, mem_product] at hq
    obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, -⟩ := hq
    simp only [← (mem_image_graph h1).2, ← (mem_image_graph h2).2, ← (mem_image_graph h3).2,
      ← (mem_image_graph h4).2]

theorem exists_large_fiber (m : ℕ) (hA : ∀ a : A, m • a = 0)
    (hΓ : ∀ γ : Γ, m • γ = 0 → γ = 0) (H : Finset A) (β : A → Γ) (N : ℕ) (hN : 0 < N)
    (hH : #H ≤ N) (η : ℝ) (hη : 0 < η) (hE : η * N ^ 3 ≤ graphEnergy H β) :
    ∃ γ, η / 8 * (η ^ 10 / 2 ^ 24) ^ largeFiberExponent m * N ≤ #{h ∈ H | β h = γ} := by
  set Λ := H.image fun h => (h, β h) with hΛdef
  have hΛc : #Λ ≤ N := card_image_le.trans hH
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨P, hPΛ, hP, hPP⟩ := balog_szemeredi_gowers Λ N η hN hη hΛc
    (by rw [additiveEnergy_image_graph]; exact hE)
  have hPpos : (0 : ℝ) < #P := lt_of_lt_of_le (by positivity) hP
  have hPne : P.Nonempty := by
    rw [← card_pos]
    exact_mod_cast hPpos
  have hgraph : ∀ p ∈ P, ∀ p' ∈ P, p.1 = p'.1 → p = p' := by
    intro p hp p' hp' h
    exact Prod.ext h (by rw [(mem_image_graph (hPΛ hp)).2, (mem_image_graph (hPΛ hp')).2, h])
  set mP := P.image fun p => m • p with hmP
  have hmP' : mP = (P.image Prod.snd).image fun γ => ((0 : A), m • γ) := by
    rw [hmP, image_image]
    refine image_congr fun p _ => ?_
    simp only [Function.comp_apply]
    exact Prod.ext (hA _) rfl
  have hcard_mP : #mP = #(P.image Prod.snd) := by
    rw [hmP']
    refine card_image_of_injective _ fun γ γ' h => ?_
    have h2 : m • γ = m • γ' := congrArg Prod.snd h
    have h3 : m • (γ - γ') = 0 := by rw [smul_sub, h2, sub_self]
    exact sub_eq_zero.1 (hΓ _ h3)
  have hsum : #(P + mP) = #P * #mP := by
    rw [add_def, card_image_of_injOn, card_product]
    rintro ⟨p, q⟩ hx ⟨p', q'⟩ hy hxy
    rw [mem_coe, mem_product] at hx hy
    obtain ⟨r, -, rfl⟩ := mem_image.1 hx.2
    obtain ⟨r', -, rfl⟩ := mem_image.1 hy.2
    simp only at hxy hx hy
    have h1 : p.1 = p'.1 := by
      have := congrArg Prod.fst hxy
      simpa [Prod.fst_add, Prod.smul_fst, hA] using this
    have h2 : p = p' := hgraph _ hx.1 _ hy.1 h1
    subst h2
    have h3 : m • r = m • r' := add_left_cancel hxy
    rw [h3]
  have hsub : P + mP ⊆ (m + 1) • P := by
    intro z hz
    obtain ⟨p, hp, q, hq, rfl⟩ := mem_add.1 hz
    obtain ⟨p', hp', rfl⟩ := mem_image.1 hq
    rw [succ_nsmul']
    exact add_mem_add hp (nsmul_mem_nsmul hp')
  have hpl := pluennecke_ruzsa_inequality_nsmul_sub hPne P (m + 1)
  have hpl' : (#((m + 1) • P) : ℝ) ≤ (#(P - P) / #P : ℝ) ^ (m + 1) * #P := by
    have := NNRat.cast_le (K := ℝ).2 hpl
    simp only [NNRat.cast_mul, NNRat.cast_pow, NNRat.cast_div, NNRat.cast_natCast] at this
    exact this
  have hK : (#(P - P) / #P : ℝ) ≤ 2 ^ 24 / η ^ 10 := by
    rw [div_le_iff₀ hPpos]
    calc (#(P - P) : ℝ) ≤ 2 ^ 21 / η ^ 9 * N := hPP
      _ = 2 ^ 24 / η ^ 10 * (η * N / 8) := by field_simp; ring
      _ ≤ 2 ^ 24 / η ^ 10 * #P := by gcongr
  have hπ₁ : (#(P.image Prod.snd) : ℝ) ≤ (#(P - P) / #P : ℝ) ^ (m + 1) := by
    have h1 : (#P : ℝ) * #(P.image Prod.snd) ≤ (#(P - P) / #P : ℝ) ^ (m + 1) * #P := by
      have h2 : (#(P + mP) : ℝ) ≤ #((m + 1) • P) := by exact_mod_cast card_le_card hsub
      rw [hsum, hcard_mP] at h2
      push_cast at h2
      linarith
    rw [mul_comm] at h1
    exact le_of_mul_le_mul_right h1 hPpos
  have hreal : ∀ a b : ℕ, (#(a • P - b • P) : ℝ) ≤ (#(P - P) / #P : ℝ) ^ (a + b) * #P := by
    intro a b
    have := NNRat.cast_le (K := ℝ).2
      (pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub hPne P a b)
    simp only [NNRat.cast_mul, NNRat.cast_pow, NNRat.cast_div, NNRat.cast_natCast] at this
    exact this
  obtain ⟨T, -, hT, hTcov⟩ := ruzsa_covering_add hPne (A := 3 • P - 2 • P)
    (K := (#(P - P) / #P : ℝ) ^ 6) (by
      rw [sub_add_eq_add_sub, ← succ_nsmul]
      exact hreal (3 + 1) 2)
  obtain ⟨F, hF, hFP⟩ := exists_nsmul_cover P T hPne hTcov m
  have hsub' : P + mP ⊆ F + (2 • P - 1 • P) := by
    intro z hz
    obtain ⟨p, hp, q, hq, rfl⟩ := mem_add.1 hz
    obtain ⟨p', hp', rfl⟩ := mem_image.1 hq
    obtain ⟨f, hf, d, hd, hfd⟩ := mem_add.1 (hFP p' hp')
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_sub.1 hd
    refine mem_add.2 ⟨f, hf, p + x - y, sub_mem_sub ?_ ?_, ?_⟩
    · rw [two_nsmul]
      exact add_mem_add hp hx
    · rw [one_nsmul]
      exact hy
    · rw [← hfd]
      abel
  have hπ₂ : (#(P.image Prod.snd) : ℝ) ≤ (#(P - P) / #P : ℝ) ^ (3 + 6 * Nat.log 2 m) := by
    have h1 : (#P : ℝ) * #(P.image Prod.snd) ≤
        (#(P - P) / #P : ℝ) ^ (3 + 6 * Nat.log 2 m) * #P := by
      have h2 : (#(P + mP) : ℝ) ≤ #F * #(2 • P - 1 • P) := by
        exact_mod_cast (card_le_card hsub').trans card_add_le
      rw [hsum, hcard_mP] at h2
      push_cast at h2
      have h3 : (#F : ℝ) ≤ ((#(P - P) / #P : ℝ) ^ 6) ^ Nat.log 2 m := by
        calc (#F : ℝ) ≤ (#T : ℝ) ^ Nat.log 2 m := by exact_mod_cast hF
          _ ≤ _ := by gcongr
      have h4 := hreal 2 1
      calc (#P : ℝ) * #(P.image Prod.snd) ≤ #F * #(2 • P - 1 • P) := h2
        _ ≤ ((#(P - P) / #P : ℝ) ^ 6) ^ Nat.log 2 m *
            ((#(P - P) / #P : ℝ) ^ (2 + 1) * #P) := by gcongr
        _ = _ := by ring
    rw [mul_comm] at h1
    exact le_of_mul_le_mul_right h1 hPpos
  have hπ : (#(P.image Prod.snd) : ℝ) ≤ (2 ^ 24 / η ^ 10) ^ largeFiberExponent m := by
    have hK0 : (0 : ℝ) ≤ #(P - P) / #P := by positivity
    rcases min_cases (m + 1) (3 + 6 * Nat.log 2 m) with ⟨h, -⟩ | ⟨h, -⟩
    · rw [largeFiberExponent, h]
      exact hπ₁.trans (by gcongr)
    · rw [largeFiberExponent, h]
      exact hπ₂.trans (by gcongr)
  have hfib : ∃ γ, (#P : ℝ) ≤ #(P.image Prod.snd) * #{p ∈ P | p.2 = γ} := by
    by_contra hcon
    have hlt : ∀ γ ∈ P.image Prod.snd,
        (#{p ∈ P | p.2 = γ} : ℝ) < #P / #(P.image Prod.snd) := by
      intro γ hγ
      have hpos : (0 : ℝ) < #(P.image Prod.snd) := by
        exact_mod_cast card_pos.2 (hPne.image _)
      rw [lt_div_iff₀ hpos, mul_comm]
      exact not_le.1 fun h => hcon ⟨γ, h⟩
    have h1 := Finset.sum_lt_sum_of_nonempty (hPne.image Prod.snd) hlt
    rw [sum_const, nsmul_eq_mul, mul_div_cancel₀] at h1
    · have h2 : (#P : ℝ) = ∑ γ ∈ P.image Prod.snd, (#{p ∈ P | p.2 = γ} : ℝ) := by
        rw [← Nat.cast_sum, ← card_eq_sum_card_fiberwise]
        intro p hp
        exact mem_coe.2 (mem_image_of_mem _ (mem_coe.1 hp))
      linarith
    · exact_mod_cast (card_pos.2 (hPne.image Prod.snd)).ne'
  obtain ⟨γ, hγ⟩ := hfib
  refine ⟨γ, ?_⟩
  have hinj : #{p ∈ P | p.2 = γ} ≤ #{h ∈ H | β h = γ} := by
    refine card_le_card_of_injOn Prod.fst (fun p hp => ?_) (fun p hp p' hp' h => ?_)
    · rw [mem_coe, mem_filter] at hp
      rw [mem_coe, mem_filter]
      exact ⟨(mem_image_graph (hPΛ hp.1)).1, ((mem_image_graph (hPΛ hp.1)).2).symm.trans hp.2⟩
    · rw [mem_coe, mem_filter] at hp hp'
      exact hgraph _ hp.1 _ hp'.1 h
  have hinj' : (#{p ∈ P | p.2 = γ} : ℝ) ≤ #{h ∈ H | β h = γ} := by exact_mod_cast hinj
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = (2 ^ 24 / η ^ 10) ^ largeFiberExponent m := ⟨_, rfl⟩
  rw [← hR] at hπ
  have hRpos : 0 < R := by rw [hR]; positivity
  have hXR : (η ^ 10 / 2 ^ 24) ^ largeFiberExponent m * R = 1 := by
    rw [hR, ← mul_pow, div_mul_div_comm, mul_comm (η ^ 10), div_self (by positivity), one_pow]
  have hTR : η / 8 * (η ^ 10 / 2 ^ 24) ^ largeFiberExponent m * N * R = η * N / 8 := by
    calc η / 8 * (η ^ 10 / 2 ^ 24) ^ largeFiberExponent m * N * R =
          η * N / 8 * ((η ^ 10 / 2 ^ 24) ^ largeFiberExponent m * R) := by ring
      _ = η * N / 8 := by rw [hXR, mul_one]
  have h1 : (η * N / 8 : ℝ) ≤ #{h ∈ H | β h = γ} * R := by
    calc (η * N / 8 : ℝ) ≤ #P := hP
      _ ≤ #(P.image Prod.snd) * #{p ∈ P | p.2 = γ} := hγ
      _ ≤ R * #{h ∈ H | β h = γ} :=
          mul_le_mul hπ hinj' (Nat.cast_nonneg _) hRpos.le
      _ = #{h ∈ H | β h = γ} * R := mul_comm _ _
  rw [← hTR] at h1
  exact le_of_mul_le_mul_right h1 hRpos

end B0056
