module

public import B0029.Words.Table

@[expose] public section

namespace B0029.Words.One

private def acceptor := automaton 10 (readRow 40 (glue 256 [
  0x30000c80b028000480000008044090200008807018050480400c020000000000,
  0x80701800088000000508010014000040f0000e0880403800048000000c0440d0,
  0x440f00000000000000e044000000a08012000000441102000004000000608]))

private def counter := tracker 10 (readRow 128 (glue 256 [
  0x100200100300000000000000000000000001000801,
  0x801c05001c0600000000000000000000001003101405,
  0x240810240900000000000000000000001c06102008,
  0x380b0280410280a00000000000000000000c02c04001003,
  0xf03804102c0b0000000000000000000000340c101004,
  0x120440810240900000000000000000441002005101c07]))

private theorem safe : Correct acceptor 1 19 1 :=
  ⟨by decide, by decide, by decide, of_every (by decide +kernel)⟩

private theorem exact_cover : Complete acceptor counter 1 12 :=
  ⟨by decide, by decide, by decide, of_every (by decide +kernel)⟩

theorem half (n : ℕ) (large : 1 ≤ n) : Reaches n 1 ((n + 1) / 2) := by
  rw [show (n + 1) / 2 = target n 1 by unfold target; omega]
  exact partition safe exact_cover (by decide) large

end B0029.Words.One
