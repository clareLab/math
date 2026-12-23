import B0008.Statements.Square

namespace B0008

open B0008.Statements

universe u

theorem antipodal_terms {a b d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (hdab : d ≤ a + b)
    (h : 2 * a ^ 2 + 2 * b ^ 2 - d ^ 2 = 0) : a = b ∧ d = a + b := by
  have hab : (a - b) ^ 2 = 0 := by nlinarith [sq_nonneg (a - b)]
  have hab' : a = b := by nlinarith [sq_nonneg (a - b)]
  subst hab'
  refine ⟨rfl, ?_⟩
  nlinarith [sq_nonneg (d - (a + a)), sq_nonneg (d + (a + a))]

theorem coord_midpoint_of_hasSum {ι : Type*} {T : ι → Type*} [∀ k, PseudoMetricSpace (T k)]
    (o x y : ∀ k, T k) (hx : HasSum (fun k => dist (o k) (x k) ^ 2) 1)
    (hy : HasSum (fun k => dist (o k) (y k) ^ 2) 1)
    (hxy : HasSum (fun k => dist (x k) (y k) ^ 2) 4) (k : ι) :
    dist (o k) (x k) = dist (o k) (y k) ∧
      dist (x k) (y k) = dist (o k) (x k) + dist (o k) (y k) := by
  have hg : HasSum (fun k => 2 * dist (o k) (x k) ^ 2 + 2 * dist (o k) (y k) ^ 2 -
      dist (x k) (y k) ^ 2) 0 := by
    convert ((hx.mul_left 2).add (hy.mul_left 2)).sub hxy using 1
    norm_num
  have hnn : ∀ k, 0 ≤ 2 * dist (o k) (x k) ^ 2 + 2 * dist (o k) (y k) ^ 2 -
      dist (x k) (y k) ^ 2 := by
    intro k
    have h1 := dist_triangle (x k) (o k) (y k)
    rw [dist_comm (x k) (o k)] at h1
    have h2 := mul_le_mul h1 h1 dist_nonneg (add_nonneg dist_nonneg dist_nonneg)
    nlinarith [sq_nonneg (dist (o k) (x k) - dist (o k) (y k))]
  have h0 := congrFun ((hasSum_zero_iff_of_nonneg hnn).1 hg) k
  have h1 := dist_triangle (x k) (o k) (y k)
  rw [dist_comm (x k) (o k)] at h1
  exact antipodal_terms dist_nonneg dist_nonneg dist_nonneg h1 h0

theorem far_of_antipodal {T : Type*} [PseudoMetricSpace T] (hT : FourPoint T) {o a x y : T}
    {r : ℝ} (ha : dist o a = r) (hx : dist o x = r) (hy : dist o y = r) (hxy : dist x y = 2 * r) :
    2 * r ≤ dist a x ∨ 2 * r ≤ dist a y := by
  by_contra h
  simp only [not_or, not_le] at h
  have h4 := hT x y o a
  rw [dist_comm x o, dist_comm y o, dist_comm y a, dist_comm x a] at h4
  have hm : max (r + dist a y) (dist a x + r) < 3 * r :=
    max_lt (by linarith [h.2]) (by linarith [h.1])
  rw [hx, hy] at h4
  linarith

theorem three_far {T : Type*} [PseudoMetricSpace T] (hT : FourPoint T) {o a x y z : T} {r : ℝ}
    (ha : dist o a = r) (hx : dist o x = r) (hy : dist o y = r) (hz : dist o z = r)
    (hxy : dist x y = 2 * r) (hxz : dist x z = 2 * r) (hyz : dist y z = 2 * r) :
    8 * r ^ 2 ≤ dist a x ^ 2 + dist a y ^ 2 + dist a z ^ 2 := by
  have hr : 0 ≤ r := ha ▸ dist_nonneg
  have nx : 0 ≤ dist a x := dist_nonneg
  have ny : 0 ≤ dist a y := dist_nonneg
  have nz : 0 ≤ dist a z := dist_nonneg
  rcases far_of_antipodal hT ha hx hy hxy with h1 | h1 <;>
    rcases far_of_antipodal hT ha hx hz hxz with h2 | h2 <;>
    rcases far_of_antipodal hT ha hy hz hyz with h3 | h3 <;>
    nlinarith [mul_le_mul h1 h1 (by linarith) (by linarith),
      mul_le_mul h2 h2 (by linarith) (by linarith), mul_le_mul h3 h3 (by linarith) (by linarith)]

theorem not_treeProduct_sevenPoint : ¬ TreeProductEmbeddable.{u} sevenPoint := by
  rintro ⟨ι, T, _, hT, f, hf⟩
  have s2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have t4 : (2 : ℝ) ^ 2 = 4 := by norm_num
  have h01 : HasSum (fun k => dist (f k 0) (f k 1) ^ 2) 1 := by simpa [sevenPoint] using hf 0 1
  have h02 : HasSum (fun k => dist (f k 0) (f k 2) ^ 2) 1 := by simpa [sevenPoint] using hf 0 2
  have h04 : HasSum (fun k => dist (f k 0) (f k 4) ^ 2) 1 := by simpa [sevenPoint] using hf 0 4
  have h05 : HasSum (fun k => dist (f k 0) (f k 5) ^ 2) 1 := by simpa [sevenPoint] using hf 0 5
  have h06 : HasSum (fun k => dist (f k 0) (f k 6) ^ 2) 1 := by simpa [sevenPoint] using hf 0 6
  have h15 : HasSum (fun k => dist (f k 1) (f k 5) ^ 2) 4 := by
    simpa [sevenPoint, t4] using hf 1 5
  have h54 : HasSum (fun k => dist (f k 5) (f k 4) ^ 2) 4 := by
    simpa [sevenPoint, t4] using hf 5 4
  have h24 : HasSum (fun k => dist (f k 2) (f k 4) ^ 2) 4 := by
    simpa [sevenPoint, t4] using hf 2 4
  have h26 : HasSum (fun k => dist (f k 2) (f k 6) ^ 2) 4 := by
    simpa [sevenPoint, t4] using hf 2 6
  have h46 : HasSum (fun k => dist (f k 4) (f k 6) ^ 2) 4 := by
    simpa [sevenPoint, t4] using hf 4 6
  have h12 : HasSum (fun k => dist (f k 1) (f k 2) ^ 2) 2 := by
    simpa [sevenPoint, s2] using hf 1 2
  have h14 : HasSum (fun k => dist (f k 1) (f k 4) ^ 2) 2 := by
    simpa [sevenPoint, s2] using hf 1 4
  have h16 : HasSum (fun k => dist (f k 1) (f k 6) ^ 2) 2 := by
    simpa [sevenPoint, s2] using hf 1 6
  have hsum : HasSum (fun k => dist (f k 1) (f k 2) ^ 2 + dist (f k 1) (f k 4) ^ 2 +
      dist (f k 1) (f k 6) ^ 2) 6 := by
    convert (h12.add h14).add h16 using 1
    norm_num
  have hle : ∀ k, 8 * dist (f k 0) (f k 1) ^ 2 ≤ dist (f k 1) (f k 2) ^ 2 +
      dist (f k 1) (f k 4) ^ 2 + dist (f k 1) (f k 6) ^ 2 := by
    intro k
    have p15 := coord_midpoint_of_hasSum (fun k => f k 0) (fun k => f k 1)
      (fun k => f k 5) h01 h05 h15 k
    have p54 := coord_midpoint_of_hasSum (fun k => f k 0) (fun k => f k 5)
      (fun k => f k 4) h05 h04 h54 k
    have p24 := coord_midpoint_of_hasSum (fun k => f k 0) (fun k => f k 2)
      (fun k => f k 4) h02 h04 h24 k
    have p26 := coord_midpoint_of_hasSum (fun k => f k 0) (fun k => f k 2)
      (fun k => f k 6) h02 h06 h26 k
    have p46 := coord_midpoint_of_hasSum (fun k => f k 0) (fun k => f k 4)
      (fun k => f k 6) h04 h06 h46 k
    beta_reduce at p15 p54 p24 p26 p46
    have r4 : dist (f k 0) (f k 4) = dist (f k 0) (f k 1) := by linarith [p15.1, p54.1]
    have r2 : dist (f k 0) (f k 2) = dist (f k 0) (f k 1) := by linarith [p24.1]
    have r6 : dist (f k 0) (f k 6) = dist (f k 0) (f k 1) := by linarith [p46.1]
    exact three_far (hT k) rfl r2 r4 r6 (by linarith [p24.2]) (by linarith [p26.2])
      (by linarith [p46.2])
  have := hasSum_le hle (h01.mul_left 8) hsum
  norm_num at this

end B0008
