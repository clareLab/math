module

public import B0192.SkewLaurent.Polynomial

@[expose] public section

namespace B0192

noncomputable section

namespace SkewLaurentSeries

theorem exists_coeff_eq_zero_of_lt {S : Type*} [Semiring S] {σ : RingAut S}
    (f : SkewLaurentSeries S σ) : ∃ N : ℤ, ∀ i < N, f.coeff i = 0 := by
  obtain ⟨N, hN⟩ := f.bddBelow_support
  exact ⟨N, fun i hi => not_not.1 fun h => absurd (hN h) (not_le.2 hi)⟩

variable {E E' : Type*} [DivisionRing E] [DivisionRing E'] {σ : RingAut E} {τ : RingAut E'}
  (ε : E →+* E') (m : ℕ) (c : ℤ → E')

open Classical in
def transportCoeff (f : SkewLaurentSeries E σ) (k : ℤ) : E' :=
  if (m : ℤ) ∣ k then ε (f.coeff (k / m)) * c (k / m) else 0

variable {m}

theorem transportCoeff_mul_left (hm : 0 < m) (f : SkewLaurentSeries E σ) (n : ℤ) :
    transportCoeff ε m c f (m * n) = ε (f.coeff n) * c n := by
  rw [transportCoeff, ite_eq_left (dvd_mul_right _ _),
    Int.mul_ediv_cancel_left _ (by exact_mod_cast hm.ne')]

theorem transportCoeff_of_not_dvd (f : SkewLaurentSeries E σ) {k : ℤ} (hk : ¬(m : ℤ) ∣ k) :
    transportCoeff ε m c f k = 0 := by
  rw [transportCoeff, ite_eq_right hk]

theorem transportCoeff_eq_zero_of_lt (hm : 0 < m) {f : SkewLaurentSeries E σ} {N : ℤ}
    (hN : ∀ i < N, f.coeff i = 0) {k : ℤ} (hk : k < m * N) : transportCoeff ε m c f k = 0 := by
  by_cases hd : (m : ℤ) ∣ k
  · obtain ⟨q, rfl⟩ := hd
    have hq : q < N := lt_of_mul_lt_mul_left hk (by exact_mod_cast hm.le)
    rw [transportCoeff_mul_left ε c hm, hN q hq, map_zero, zero_mul]
  · exact transportCoeff_of_not_dvd ε c f hd

def transport (hm : 0 < m) (f : SkewLaurentSeries E σ) : SkewLaurentSeries E' τ :=
  mk (transportCoeff ε m c f) (by
    obtain ⟨N, hN⟩ := exists_coeff_eq_zero_of_lt f
    exact ⟨m * N, fun k hk => le_of_not_gt fun hlt => hk
      (transportCoeff_eq_zero_of_lt ε c hm hN hlt)⟩)

theorem coeff_transport (hm : 0 < m) (f : SkewLaurentSeries E σ) (k : ℤ) :
    (transport (τ := τ) ε c hm f).coeff k = transportCoeff ε m c f k :=
  coeff_mk _ _ k

theorem sum_range_mul_eq {M : Type*} [AddCommMonoid M] (hm : 0 < m) (n : ℕ) (F : ℕ → M)
    (hF : ∀ L, ¬m ∣ L → F L = 0) :
    ∑ L ∈ Finset.range (m * n + 1), F L = ∑ l ∈ Finset.range (n + 1), F (m * l) := by
  classical
  have hinj : Set.InjOn (fun l => m * l) (Finset.range (n + 1) : Set ℕ) := fun a _ b _ h =>
    Nat.eq_of_mul_eq_mul_left hm h
  rw [← Finset.sum_image hinj]
  symm
  refine Finset.sum_subset (fun L hL => ?_) fun L hL hL' => hF L fun ⟨l, hl⟩ => hL' ?_
  · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hL
    have := Finset.mem_range.1 hl
    exact Finset.mem_range.2 (by nlinarith)
  · refine Finset.mem_image.2 ⟨l, Finset.mem_range.2 ?_, hl.symm⟩
    have h1 := Finset.mem_range.1 hL
    rw [hl] at h1
    by_contra h2
    have h3 : m * (n + 1) ≤ m * l := Nat.mul_le_mul_left m (not_lt.1 h2)
    rw [Nat.mul_succ] at h3
    omega

variable (hm : 0 < m) (hc0 : c 0 = 1)
  (hc : ∀ (a b : ℤ) (e : E), ε ((σ ^ a) e) * c (a + b) = c a * (τ ^ ((m : ℤ) * a)) (ε e * c b))

include hc0 in
theorem transport_one : transport (σ := σ) (τ := τ) ε c hm 1 = 1 := by
  refine ext fun k => ?_
  rw [coeff_transport, coeff_one]
  by_cases hk : k = 0
  · have h0 := transportCoeff_mul_left ε c hm (1 : SkewLaurentSeries E σ) 0
    rw [mul_zero] at h0
    rw [hk, ite_eq_left rfl, h0, coeff_one, ite_eq_left rfl, map_one, one_mul, hc0]
  · rw [ite_eq_right hk]
    by_cases hd : (m : ℤ) ∣ k
    · obtain ⟨q, rfl⟩ := hd
      rw [transportCoeff_mul_left ε c hm, coeff_one, ite_eq_right (by rintro rfl; simp at hk),
        map_zero, zero_mul]
    · exact transportCoeff_of_not_dvd ε c _ hd

theorem transport_add (f g : SkewLaurentSeries E σ) :
    transport (τ := τ) ε c hm (f + g) = transport ε c hm f + transport ε c hm g := by
  refine ext fun k => ?_
  rw [coeff_add, coeff_transport, coeff_transport, coeff_transport]
  by_cases hd : (m : ℤ) ∣ k
  · rw [transportCoeff, transportCoeff, transportCoeff, ite_eq_left hd, ite_eq_left hd,
      ite_eq_left hd, coeff_add, map_add, add_mul]
  · rw [transportCoeff_of_not_dvd ε c _ hd, transportCoeff_of_not_dvd ε c _ hd,
      transportCoeff_of_not_dvd ε c _ hd, add_zero]

include hc in
theorem transport_mul (f g : SkewLaurentSeries E σ) :
    transport (τ := τ) ε c hm (f * g) = transport ε c hm f * transport ε c hm g := by
  obtain ⟨N, hN⟩ := exists_coeff_eq_zero_of_lt f
  obtain ⟨M, hM⟩ := exists_coeff_eq_zero_of_lt g
  have hθf : ∀ i < (m : ℤ) * N, (transport (τ := τ) ε c hm f).coeff i = 0 := fun i hi => by
    rw [coeff_transport]
    exact transportCoeff_eq_zero_of_lt ε c hm hN hi
  have hθg : ∀ i < (m : ℤ) * M, (transport (τ := τ) ε c hm g).coeff i = 0 := fun i hi => by
    rw [coeff_transport]
    exact transportCoeff_eq_zero_of_lt ε c hm hM hi
  refine ext fun k => ?_
  rw [coeff_transport]
  by_cases hk : k < (m : ℤ) * N + (m : ℤ) * M
  · rw [coeff_mul_eq_zero_of_lt _ _ hθf hθg hk]
    refine transportCoeff_eq_zero_of_lt ε c hm (N := N + M) (fun i hi => ?_) (by linarith)
    exact coeff_mul_eq_zero_of_lt f g hN hM hi
  obtain ⟨K, rfl⟩ : ∃ K : ℕ, k = (m : ℤ) * N + (m : ℤ) * M + K :=
    ⟨(k - m * N - m * M).toNat, by omega⟩
  rw [coeff_mul_eq_sum_range _ _ hθf hθg K]
  by_cases hd : (m : ℤ) ∣ (K : ℤ)
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, K = m * n := by
      obtain ⟨q, hq⟩ := hd
      exact ⟨q.toNat, by
        have : (0 : ℤ) ≤ q := by
          by_contra h
          have : (m : ℤ) * q < 0 := mul_neg_of_pos_of_neg (by exact_mod_cast hm) (not_le.1 h)
          omega
        exact_mod_cast (show (K : ℤ) = m * q.toNat by rw [Int.toNat_of_nonneg this]; exact hq)⟩
    subst hn
    rw [show (m : ℤ) * N + (m : ℤ) * M + ((m * n : ℕ) : ℤ) = m * (N + M + n) by push_cast; ring,
      transportCoeff_mul_left ε c hm, coeff_mul_eq_sum_range f g hN hM n, map_sum, Finset.sum_mul,
      sum_range_mul_eq hm n]
    · refine Finset.sum_congr rfl fun l hl => ?_
      have hl' := Finset.mem_range.1 hl
      have h1 : m * l ≤ m * n := Nat.mul_le_mul_left m (by omega)
      rw [coeff_transport, coeff_transport,
        show (m : ℤ) * N + ((m * l : ℕ) : ℤ) = m * (N + l) by push_cast; ring,
        show (m : ℤ) * M + ((m * n - m * l : ℕ) : ℤ) = m * (M + ((n - l : ℕ) : ℤ)) by
          rw [Nat.cast_sub h1, Nat.cast_sub (by omega : l ≤ n)]
          push_cast
          ring,
        transportCoeff_mul_left ε c hm, transportCoeff_mul_left ε c hm,
        show N + M + (n : ℤ) = N + l + (M + ((n - l : ℕ) : ℤ)) by omega]
      have key := hc (N + l) (M + ((n - l : ℕ) : ℤ)) (g.coeff (M + ((n - l : ℕ) : ℤ)))
      calc ε (f.coeff (N + l) * (σ ^ (N + (l : ℤ))) (g.coeff (M + ((n - l : ℕ) : ℤ)))) *
            c (N + l + (M + ((n - l : ℕ) : ℤ)))
          = ε (f.coeff (N + l)) * (ε ((σ ^ (N + (l : ℤ))) (g.coeff (M + ((n - l : ℕ) : ℤ)))) *
            c (N + l + (M + ((n - l : ℕ) : ℤ)))) := by rw [map_mul, mul_assoc]
        _ = _ := by rw [key, mul_assoc]
    · intro L hL
      rw [coeff_transport, transportCoeff_of_not_dvd ε c f, zero_mul]
      intro h
      apply hL
      have h2 : (m : ℤ) ∣ (L : ℤ) := by
        have h3 := dvd_sub h (dvd_mul_right (m : ℤ) N)
        rwa [show (m : ℤ) * N + (L : ℤ) - m * N = L by ring] at h3
      exact_mod_cast h2
  · rw [transportCoeff_of_not_dvd ε c _ (fun h => hd (by
      have h3 := dvd_sub h (dvd_add (dvd_mul_right (m : ℤ) N) (dvd_mul_right (m : ℤ) M))
      rwa [show (m : ℤ) * N + m * M + (K : ℤ) - (m * N + m * M) = K by ring] at h3))]
    refine (Finset.sum_eq_zero fun L hL => ?_).symm
    have hL' := Finset.mem_range.1 hL
    by_cases hdL : (m : ℤ) ∣ (L : ℤ)
    · rw [coeff_transport (f := g), transportCoeff_of_not_dvd ε c g, map_zero, mul_zero]
      intro h
      apply hd
      have h1 := dvd_sub h (dvd_mul_right (m : ℤ) M)
      have h2 := dvd_add h1 hdL
      rwa [show (m : ℤ) * M + ((K - L : ℕ) : ℤ) - m * M + L = K by omega] at h2
    · rw [coeff_transport, transportCoeff_of_not_dvd ε c f, zero_mul]
      intro h
      apply hdL
      have h3 := dvd_sub h (dvd_mul_right (m : ℤ) N)
      rwa [show (m : ℤ) * N + (L : ℤ) - m * N = L by ring] at h3

def transportHom : SkewLaurentSeries E σ →+* SkewLaurentSeries E' τ where
  toFun := transport ε c hm
  map_one' := transport_one ε c hm hc0
  map_mul' := transport_mul ε c hm hc
  map_zero' := ext fun k => by
    rw [coeff_transport, coeff_zero]
    by_cases hd : (m : ℤ) ∣ k
    · rw [transportCoeff, ite_eq_left hd, coeff_zero, map_zero, zero_mul]
    · exact transportCoeff_of_not_dvd ε c _ hd
  map_add' := transport_add ε c hm

end SkewLaurentSeries

end

end B0192
