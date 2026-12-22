module

public import B0029.Words.Three.Data

@[expose] public section

namespace B0029.Words.Three

theorem consistent6912 : Window (ConsistentMod acceptor dfa residue 3 30590) 6912 6936 :=
  window (by decide +kernel)

theorem consistent6936 : Window (ConsistentMod acceptor dfa residue 3 30590) 6936 6960 :=
  window (by decide +kernel)

theorem consistent6960 : Window (ConsistentMod acceptor dfa residue 3 30590) 6960 6984 :=
  window (by decide +kernel)

theorem consistent6984 : Window (ConsistentMod acceptor dfa residue 3 30590) 6984 7008 :=
  window (by decide +kernel)

theorem consistent7008 : Window (ConsistentMod acceptor dfa residue 3 30590) 7008 7032 :=
  window (by decide +kernel)

theorem consistent7032 : Window (ConsistentMod acceptor dfa residue 3 30590) 7032 7056 :=
  window (by decide +kernel)

theorem consistent7056 : Window (ConsistentMod acceptor dfa residue 3 30590) 7056 7080 :=
  window (by decide +kernel)

theorem consistent7080 : Window (ConsistentMod acceptor dfa residue 3 30590) 7080 7104 :=
  window (by decide +kernel)

theorem consistent7104 : Window (ConsistentMod acceptor dfa residue 3 30590) 7104 7128 :=
  window (by decide +kernel)

theorem consistent7128 : Window (ConsistentMod acceptor dfa residue 3 30590) 7128 7152 :=
  window (by decide +kernel)

theorem consistent7152 : Window (ConsistentMod acceptor dfa residue 3 30590) 7152 7176 :=
  window (by decide +kernel)

theorem consistent7176 : Window (ConsistentMod acceptor dfa residue 3 30590) 7176 7200 :=
  window (by decide +kernel)

theorem consistent7200 : Window (ConsistentMod acceptor dfa residue 3 30590) 7200 7224 :=
  window (by decide +kernel)

theorem consistent7224 : Window (ConsistentMod acceptor dfa residue 3 30590) 7224 7248 :=
  window (by decide +kernel)

theorem consistent7248 : Window (ConsistentMod acceptor dfa residue 3 30590) 7248 7272 :=
  window (by decide +kernel)

theorem consistent7272 : Window (ConsistentMod acceptor dfa residue 3 30590) 7272 7296 :=
  window (by decide +kernel)

theorem consistent7296 : Window (ConsistentMod acceptor dfa residue 3 30590) 7296 7320 :=
  window (by decide +kernel)

theorem consistent7320 : Window (ConsistentMod acceptor dfa residue 3 30590) 7320 7344 :=
  window (by decide +kernel)

theorem consistent7344 : Window (ConsistentMod acceptor dfa residue 3 30590) 7344 7368 :=
  window (by decide +kernel)

theorem consistent7368 : Window (ConsistentMod acceptor dfa residue 3 30590) 7368 7392 :=
  window (by decide +kernel)

theorem consistent7392 : Window (ConsistentMod acceptor dfa residue 3 30590) 7392 7416 :=
  window (by decide +kernel)

theorem consistent7416 : Window (ConsistentMod acceptor dfa residue 3 30590) 7416 7440 :=
  window (by decide +kernel)

theorem consistent7440 : Window (ConsistentMod acceptor dfa residue 3 30590) 7440 7464 :=
  window (by decide +kernel)

theorem consistent7464 : Window (ConsistentMod acceptor dfa residue 3 30590) 7464 7488 :=
  window (by decide +kernel)

theorem consistent7488 : Window (ConsistentMod acceptor dfa residue 3 30590) 7488 7512 :=
  window (by decide +kernel)

theorem consistent7512 : Window (ConsistentMod acceptor dfa residue 3 30590) 7512 7536 :=
  window (by decide +kernel)

theorem consistent7536 : Window (ConsistentMod acceptor dfa residue 3 30590) 7536 7560 :=
  window (by decide +kernel)

theorem consistent7560 : Window (ConsistentMod acceptor dfa residue 3 30590) 7560 7584 :=
  window (by decide +kernel)

theorem consistent7584 : Window (ConsistentMod acceptor dfa residue 3 30590) 7584 7608 :=
  window (by decide +kernel)

theorem consistent7608 : Window (ConsistentMod acceptor dfa residue 3 30590) 7608 7632 :=
  window (by decide +kernel)

theorem consistent7632 : Window (ConsistentMod acceptor dfa residue 3 30590) 7632 7656 :=
  window (by decide +kernel)

theorem consistent7656 : Window (ConsistentMod acceptor dfa residue 3 30590) 7656 7680 :=
  window (by decide +kernel)

theorem consistent_from6912 : Window (ConsistentMod acceptor dfa residue 3 30590) 6912 7680 :=
  (consistent6912
    |>.append consistent6936
    |>.append consistent6960
    |>.append consistent6984
    |>.append consistent7008
    |>.append consistent7032
    |>.append consistent7056
    |>.append consistent7080
    |>.append consistent7104
    |>.append consistent7128
    |>.append consistent7152
    |>.append consistent7176
    |>.append consistent7200
    |>.append consistent7224
    |>.append consistent7248
    |>.append consistent7272
    |>.append consistent7296
    |>.append consistent7320
    |>.append consistent7344
    |>.append consistent7368
    |>.append consistent7392
    |>.append consistent7416
    |>.append consistent7440
    |>.append consistent7464
    |>.append consistent7488
    |>.append consistent7512
    |>.append consistent7536
    |>.append consistent7560
    |>.append consistent7584
    |>.append consistent7608
    |>.append consistent7632
    |>.append consistent7656)

end B0029.Words.Three
