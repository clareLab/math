import B0004.VectorFinal
import B0004.AddressFibers

namespace B0004

open Finset Statements

section AddressTwoTrue

variable (P : CSP) (e : ℕ)

lemma sum_finRange_ite {Q : ℕ} (A : Fin Q) :
    ((List.finRange Q).map fun p => if p = A then 1 else 0).sum = 1 := by
  rw [← Fin.sum_univ_def, sum_ite_eq', if_pos (mem_univ _)]

theorem address_cond_count (x : Fin P.n → Bool)
    (a : Fin P.cons.length → Fin (2 ^ e) × Fin (2 ^ e)) :
    (univ.filter fun g : Fin (addrSystem P e).conds.length =>
      encode P e x a ((addrSystem P e).conds.get g).cond = true).card = 3 * P.cons.length := by
  rw [card_filter_get (addrSystem P e).conds (fun γ => encode P e x a γ.cond), conds_def,
    sum_map_flatMap]
  have hj : ∀ j : Fin P.cons.length,
      ((([false, true].flatMap fun b => (List.finRange (2 ^ e)).map (prefixCond j b)) ++
        (List.finRange (2 ^ e)).map fun p =>
          (⟨.sel j false p, [.look j (label P.w p), .one]⟩ : CondXor (AddrSym P e))).map
        fun γ : CondXor (AddrSym P e) => if encode P e x a γ.cond = true then 1 else 0).sum =
          3 := by
    intro j
    rw [List.map_append, List.sum_append, sum_map_flatMap]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.map_map]
    have hp : ∀ b, (((List.finRange (2 ^ e)).map ((fun γ : CondXor (AddrSym P e) =>
        if encode P e x a γ.cond = true then 1 else 0) ∘ prefixCond j b))).sum = 1 := by
      intro b
      have : ((fun γ : CondXor (AddrSym P e) => if encode P e x a γ.cond = true then 1 else 0) ∘
          prefixCond j b) = fun p => if p = addr a j b then 1 else 0 := by
        funext p
        simp [prefixCond, encode]
      rw [this, sum_finRange_ite]
    rw [hp false, hp true]
    have : ((fun γ : CondXor (AddrSym P e) => if encode P e x a γ.cond = true then 1 else 0) ∘
        fun p => (⟨.sel j false p, [.look j (label P.w p), .one]⟩ : CondXor (AddrSym P e))) =
        fun p => if p = addr a j false then 1 else 0 := by
      funext p
      simp [encode]
    rw [this, sum_finRange_ite]
    norm_num
  rw [List.map_congr_left (fun j _ => hj j), List.map_const', List.sum_replicate,
    List.length_finRange, smul_eq_mul, mul_comm]

theorem compilerExceptions : CompilerExceptions := by
  intro P e x hx
  have hsys := sysOK_address P e
  rw [reduceCSP] at hx ⊢
  rw [twoTrueCount_compile _ hsys x hx]
  rw [compile_holds] at hx
  have hy : (fun c => x (.inl c)) ∈ BSol (addrSystem P e) := by
    simp only [BSol, mem_filter, mem_univ, true_and]
    exact ⟨cycleEqs_par _ (cycles_ne _ hsys) x hx.1, hx.2⟩
  have hl := symSol_of_bsol _ hy
  simp only [SymSol, mem_filter, mem_univ, true_and] at hl
  obtain ⟨x', a, -, hxa⟩ := decode P e _ hl.1 hl.2
  rw [← hxa, address_cond_count P e x' a]
  ring

end AddressTwoTrue

end B0004
