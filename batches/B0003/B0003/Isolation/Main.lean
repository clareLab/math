import B0003.Isolation.Field

namespace B0003

open Statements

theorem compiledTests : CompiledTests := by
  intro n F eqs hn hF
  refine ⟨compile_exact3 F eqs hn hF, compile_length F eqs, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨h1, h2, -⟩ := compile_complete F eqs hF (ext z) hz
    exact ⟨h1, h2⟩
  · intro x hx hsat
    have hF' := compile_exact3 F eqs hn hF
    refine ⟨fun j => liftC n eqs x j.val, ?_, ?_⟩
    · show holds (ext _) (compileTests n F eqs) = true
      rw [holds_congr (a' := liftC n eqs x)]
      · exact compile_sound F eqs x hF hx hsat
      · intro c hc l hl
        rw [ext_of_lt _ ((hF' c hc).2.2 l hl)]
    · funext i
      rw [ext_of_lt _ (show i.val < n + eqs.length * (n + 1) by omega)]
      simp only [liftC_low eqs x i.isLt, ext_val]
  · intro z z' hz hz' he
    obtain ⟨-, -, h3⟩ := compile_complete F eqs hF (ext z) hz
    obtain ⟨-, -, h3'⟩ := compile_complete F eqs hF (ext z') hz'
    funext j
    have e1 := h3 j.val j.isLt
    have e2 := h3' j.val j.isLt
    rw [ext_val] at e1 e2
    rw [e1, e2, he]

theorem isolationDecoder : IsolationDecoder := by
  intro n F tests hn hF
  refine ⟨fun O => ?_, fun O y hy => ?_, fun O hiso hlog => ?_⟩
  · obtain ⟨⟨e, he, hl⟩, -, -⟩ := isolate_spec n F hn hF O tests []
    rw [he, List.nil_append]
    exact hl
  · exact (isolate_spec n F hn hF O tests []).2.1 y hy
  · exact (isolate_spec n F hn hF O tests []).2.2 hiso hlog

theorem sum_map_eq_const {α : Type} (l : List α) (f : α → ℕ) (c : ℕ) (h : ∀ a ∈ l, f a = c) :
    (l.map f).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, h a (by simp), ih (fun b hb => h b (by simp [hb])),
      List.length_cons]
    ring

theorem fewSolutionDecoder : FewSolutionDecoder := by
  intro K _ _ _ n m s F elems coord hn hF helems hnd hadd hinj hK
  obtain ⟨hlen, heqlen, hiso⟩ := fieldIsolation K n m s elems coord helems hadd hinj hK
  obtain ⟨hcalls, hsol, hcor⟩ := isolationDecoder n F (fieldTests n m elems coord) hn hF
  have hel : elems.length = Fintype.card K := by
    rw [← List.toFinset_card_of_nodup hnd, ← Finset.card_univ]
    congr 1
    ext a
    simp [helems a]
  refine ⟨fun O => ?_, fun O y hy => hsol O y hy, fun O hsat hs hlog => ?_⟩
  · have hsum : ((fieldTests n m elems coord).map (fun eqs => 256 * (n + eqs.length * (n + 1)) *
        gadgetSize (n + eqs.length * (n + 1)) (F.length + eqs.length * (4 * n + 8)) ^ 4)).sum =
        (fieldTests n m elems coord).length * (256 * (n + m * (n + 1)) *
          gadgetSize (n + m * (n + 1)) (F.length + m * (4 * n + 8)) ^ 4) :=
      sum_map_eq_const _ _ _ (fun eqs h => by rw [heqlen eqs h])
    calc _ ≤ _ := hcalls O
      _ = _ := hsum
      _ = Fintype.card K ^ 2 * (256 * (n + m * (n + 1)) *
          gadgetSize (n + m * (n + 1)) (F.length + m * (4 * n + 8)) ^ 4) := by rw [hlen, hel]
  · obtain ⟨x, hx⟩ := hsat
    obtain ⟨eqs, heqs, hsx, huniq⟩ :=
      hiso (Finset.univ.filter (fun x : Fin n → Bool => holds (ext x) F = true)) hs x (by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hx)
    exact hcor O ⟨eqs, heqs, x, hx, hsx, fun y hy hsy => huniq y (by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hy) hsy⟩ hlog

end B0003
