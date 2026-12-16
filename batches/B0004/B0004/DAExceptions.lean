import B0004.VectorFinal
import B0004.Assembly

namespace B0004

open Finset Statements

section DAExceptions

variable (P : CSP) (e : ℕ)

lemma sum_finRange_ite {Q : ℕ} (A : Fin Q) :
    ((List.finRange Q).map fun p => if p = A then 1 else 0).sum = 1 := by
  rw [← Fin.sum_univ_def, sum_ite_eq', if_pos (mem_univ _)]

theorem da_active (x : Fin P.n → Bool) (a : Fin P.cons.length → Fin (2 ^ e) × Fin (2 ^ e)) :
    (univ.filter fun g : Fin (daSystem P e).gates.length =>
      encode P e x a ((daSystem P e).gates.get g).act = true).card = 3 * P.cons.length := by
  rw [card_filter_get (daSystem P e).gates (fun γ => encode P e x a γ.act), gates_def,
    sum_map_flatMap]
  have hj : ∀ j : Fin P.cons.length,
      ((([false, true].flatMap fun b => (List.finRange (2 ^ e)).map (prefixGate j b)) ++
        (List.finRange (2 ^ e)).map fun p =>
          (⟨.sel j false p, [.look j (label P.w p), .one]⟩ : Gate (DS P e))).map
        fun γ : Gate (DS P e) => if encode P e x a γ.act = true then 1 else 0).sum = 3 := by
    intro j
    rw [List.map_append, List.sum_append, sum_map_flatMap]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.map_map]
    have hp : ∀ b, (((List.finRange (2 ^ e)).map ((fun γ : Gate (DS P e) =>
        if encode P e x a γ.act = true then 1 else 0) ∘ prefixGate j b))).sum = 1 := by
      intro b
      have : ((fun γ : Gate (DS P e) => if encode P e x a γ.act = true then 1 else 0) ∘
          prefixGate j b) = fun p => if p = addr a j b then 1 else 0 := by
        funext p
        simp [prefixGate, encode]
      rw [this, sum_finRange_ite]
    rw [hp false, hp true]
    have : ((fun γ : Gate (DS P e) => if encode P e x a γ.act = true then 1 else 0) ∘
        fun p => (⟨.sel j false p, [.look j (label P.w p), .one]⟩ : Gate (DS P e))) =
        fun p => if p = addr a j false then 1 else 0 := by
      funext p
      simp [encode]
    rw [this, sum_finRange_ite]
    norm_num
  rw [List.map_congr_left (fun j _ => hj j), List.map_const', List.sum_replicate,
    List.length_finRange, smul_eq_mul, mul_comm]

theorem compilerExceptions : CompilerExceptions := by
  intro P e x hx
  have hsys := sysOK_da P e
  rw [reduceCSP] at hx ⊢
  rw [exceptions_compile _ hsys x hx]
  rw [compile_holds] at hx
  have hy : (fun c => x (.inl c)) ∈ BSol (daSystem P e) := by
    simp only [BSol, mem_filter, mem_univ, true_and]
    exact ⟨ringEqs_par _ (rings_ne _ hsys) x hx.1, hx.2⟩
  have hl := logSol_of_bsol _ hy
  simp only [LogSol, mem_filter, mem_univ, true_and] at hl
  obtain ⟨x', a, -, hxa⟩ := decode P e _ hl.1 hl.2
  rw [← hxa, da_active P e x' a]
  ring

end DAExceptions

end B0004
