module

public import B0029.Words.Three.Data

@[expose] public section

namespace B0029.Words.Three

theorem consistent24576 : Window (ConsistentMod acceptor dfa residue 3 30590) 24576 24600 :=
  window (by decide +kernel)

theorem consistent24600 : Window (ConsistentMod acceptor dfa residue 3 30590) 24600 24624 :=
  window (by decide +kernel)

theorem consistent24624 : Window (ConsistentMod acceptor dfa residue 3 30590) 24624 24648 :=
  window (by decide +kernel)

theorem consistent24648 : Window (ConsistentMod acceptor dfa residue 3 30590) 24648 24672 :=
  window (by decide +kernel)

theorem consistent24672 : Window (ConsistentMod acceptor dfa residue 3 30590) 24672 24696 :=
  window (by decide +kernel)

theorem consistent24696 : Window (ConsistentMod acceptor dfa residue 3 30590) 24696 24720 :=
  window (by decide +kernel)

theorem consistent24720 : Window (ConsistentMod acceptor dfa residue 3 30590) 24720 24744 :=
  window (by decide +kernel)

theorem consistent24744 : Window (ConsistentMod acceptor dfa residue 3 30590) 24744 24768 :=
  window (by decide +kernel)

theorem consistent24768 : Window (ConsistentMod acceptor dfa residue 3 30590) 24768 24792 :=
  window (by decide +kernel)

theorem consistent24792 : Window (ConsistentMod acceptor dfa residue 3 30590) 24792 24816 :=
  window (by decide +kernel)

theorem consistent24816 : Window (ConsistentMod acceptor dfa residue 3 30590) 24816 24840 :=
  window (by decide +kernel)

theorem consistent24840 : Window (ConsistentMod acceptor dfa residue 3 30590) 24840 24864 :=
  window (by decide +kernel)

theorem consistent24864 : Window (ConsistentMod acceptor dfa residue 3 30590) 24864 24888 :=
  window (by decide +kernel)

theorem consistent24888 : Window (ConsistentMod acceptor dfa residue 3 30590) 24888 24912 :=
  window (by decide +kernel)

theorem consistent24912 : Window (ConsistentMod acceptor dfa residue 3 30590) 24912 24936 :=
  window (by decide +kernel)

theorem consistent24936 : Window (ConsistentMod acceptor dfa residue 3 30590) 24936 24960 :=
  window (by decide +kernel)

theorem consistent24960 : Window (ConsistentMod acceptor dfa residue 3 30590) 24960 24984 :=
  window (by decide +kernel)

theorem consistent24984 : Window (ConsistentMod acceptor dfa residue 3 30590) 24984 25008 :=
  window (by decide +kernel)

theorem consistent25008 : Window (ConsistentMod acceptor dfa residue 3 30590) 25008 25032 :=
  window (by decide +kernel)

theorem consistent25032 : Window (ConsistentMod acceptor dfa residue 3 30590) 25032 25056 :=
  window (by decide +kernel)

theorem consistent25056 : Window (ConsistentMod acceptor dfa residue 3 30590) 25056 25080 :=
  window (by decide +kernel)

theorem consistent25080 : Window (ConsistentMod acceptor dfa residue 3 30590) 25080 25104 :=
  window (by decide +kernel)

theorem consistent25104 : Window (ConsistentMod acceptor dfa residue 3 30590) 25104 25128 :=
  window (by decide +kernel)

theorem consistent25128 : Window (ConsistentMod acceptor dfa residue 3 30590) 25128 25152 :=
  window (by decide +kernel)

theorem consistent25152 : Window (ConsistentMod acceptor dfa residue 3 30590) 25152 25176 :=
  window (by decide +kernel)

theorem consistent25176 : Window (ConsistentMod acceptor dfa residue 3 30590) 25176 25200 :=
  window (by decide +kernel)

theorem consistent25200 : Window (ConsistentMod acceptor dfa residue 3 30590) 25200 25224 :=
  window (by decide +kernel)

theorem consistent25224 : Window (ConsistentMod acceptor dfa residue 3 30590) 25224 25248 :=
  window (by decide +kernel)

theorem consistent25248 : Window (ConsistentMod acceptor dfa residue 3 30590) 25248 25272 :=
  window (by decide +kernel)

theorem consistent25272 : Window (ConsistentMod acceptor dfa residue 3 30590) 25272 25296 :=
  window (by decide +kernel)

theorem consistent25296 : Window (ConsistentMod acceptor dfa residue 3 30590) 25296 25320 :=
  window (by decide +kernel)

theorem consistent25320 : Window (ConsistentMod acceptor dfa residue 3 30590) 25320 25344 :=
  window (by decide +kernel)

theorem consistent_from24576 : Window (ConsistentMod acceptor dfa residue 3 30590) 24576 25344 :=
  (consistent24576
    |>.append consistent24600
    |>.append consistent24624
    |>.append consistent24648
    |>.append consistent24672
    |>.append consistent24696
    |>.append consistent24720
    |>.append consistent24744
    |>.append consistent24768
    |>.append consistent24792
    |>.append consistent24816
    |>.append consistent24840
    |>.append consistent24864
    |>.append consistent24888
    |>.append consistent24912
    |>.append consistent24936
    |>.append consistent24960
    |>.append consistent24984
    |>.append consistent25008
    |>.append consistent25032
    |>.append consistent25056
    |>.append consistent25080
    |>.append consistent25104
    |>.append consistent25128
    |>.append consistent25152
    |>.append consistent25176
    |>.append consistent25200
    |>.append consistent25224
    |>.append consistent25248
    |>.append consistent25272
    |>.append consistent25296
    |>.append consistent25320)

end B0029.Words.Three
