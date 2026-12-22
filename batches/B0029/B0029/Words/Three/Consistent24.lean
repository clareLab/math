module

public import B0029.Words.Three.Data

@[expose] public section

namespace B0029.Words.Three

theorem consistent18432 : Window (ConsistentMod acceptor dfa residue 3 30590) 18432 18456 :=
  window (by decide +kernel)

theorem consistent18456 : Window (ConsistentMod acceptor dfa residue 3 30590) 18456 18480 :=
  window (by decide +kernel)

theorem consistent18480 : Window (ConsistentMod acceptor dfa residue 3 30590) 18480 18504 :=
  window (by decide +kernel)

theorem consistent18504 : Window (ConsistentMod acceptor dfa residue 3 30590) 18504 18528 :=
  window (by decide +kernel)

theorem consistent18528 : Window (ConsistentMod acceptor dfa residue 3 30590) 18528 18552 :=
  window (by decide +kernel)

theorem consistent18552 : Window (ConsistentMod acceptor dfa residue 3 30590) 18552 18576 :=
  window (by decide +kernel)

theorem consistent18576 : Window (ConsistentMod acceptor dfa residue 3 30590) 18576 18600 :=
  window (by decide +kernel)

theorem consistent18600 : Window (ConsistentMod acceptor dfa residue 3 30590) 18600 18624 :=
  window (by decide +kernel)

theorem consistent18624 : Window (ConsistentMod acceptor dfa residue 3 30590) 18624 18648 :=
  window (by decide +kernel)

theorem consistent18648 : Window (ConsistentMod acceptor dfa residue 3 30590) 18648 18672 :=
  window (by decide +kernel)

theorem consistent18672 : Window (ConsistentMod acceptor dfa residue 3 30590) 18672 18696 :=
  window (by decide +kernel)

theorem consistent18696 : Window (ConsistentMod acceptor dfa residue 3 30590) 18696 18720 :=
  window (by decide +kernel)

theorem consistent18720 : Window (ConsistentMod acceptor dfa residue 3 30590) 18720 18744 :=
  window (by decide +kernel)

theorem consistent18744 : Window (ConsistentMod acceptor dfa residue 3 30590) 18744 18768 :=
  window (by decide +kernel)

theorem consistent18768 : Window (ConsistentMod acceptor dfa residue 3 30590) 18768 18792 :=
  window (by decide +kernel)

theorem consistent18792 : Window (ConsistentMod acceptor dfa residue 3 30590) 18792 18816 :=
  window (by decide +kernel)

theorem consistent18816 : Window (ConsistentMod acceptor dfa residue 3 30590) 18816 18840 :=
  window (by decide +kernel)

theorem consistent18840 : Window (ConsistentMod acceptor dfa residue 3 30590) 18840 18864 :=
  window (by decide +kernel)

theorem consistent18864 : Window (ConsistentMod acceptor dfa residue 3 30590) 18864 18888 :=
  window (by decide +kernel)

theorem consistent18888 : Window (ConsistentMod acceptor dfa residue 3 30590) 18888 18912 :=
  window (by decide +kernel)

theorem consistent18912 : Window (ConsistentMod acceptor dfa residue 3 30590) 18912 18936 :=
  window (by decide +kernel)

theorem consistent18936 : Window (ConsistentMod acceptor dfa residue 3 30590) 18936 18960 :=
  window (by decide +kernel)

theorem consistent18960 : Window (ConsistentMod acceptor dfa residue 3 30590) 18960 18984 :=
  window (by decide +kernel)

theorem consistent18984 : Window (ConsistentMod acceptor dfa residue 3 30590) 18984 19008 :=
  window (by decide +kernel)

theorem consistent19008 : Window (ConsistentMod acceptor dfa residue 3 30590) 19008 19032 :=
  window (by decide +kernel)

theorem consistent19032 : Window (ConsistentMod acceptor dfa residue 3 30590) 19032 19056 :=
  window (by decide +kernel)

theorem consistent19056 : Window (ConsistentMod acceptor dfa residue 3 30590) 19056 19080 :=
  window (by decide +kernel)

theorem consistent19080 : Window (ConsistentMod acceptor dfa residue 3 30590) 19080 19104 :=
  window (by decide +kernel)

theorem consistent19104 : Window (ConsistentMod acceptor dfa residue 3 30590) 19104 19128 :=
  window (by decide +kernel)

theorem consistent19128 : Window (ConsistentMod acceptor dfa residue 3 30590) 19128 19152 :=
  window (by decide +kernel)

theorem consistent19152 : Window (ConsistentMod acceptor dfa residue 3 30590) 19152 19176 :=
  window (by decide +kernel)

theorem consistent19176 : Window (ConsistentMod acceptor dfa residue 3 30590) 19176 19200 :=
  window (by decide +kernel)

theorem consistent_from18432 : Window (ConsistentMod acceptor dfa residue 3 30590) 18432 19200 :=
  (consistent18432
    |>.append consistent18456
    |>.append consistent18480
    |>.append consistent18504
    |>.append consistent18528
    |>.append consistent18552
    |>.append consistent18576
    |>.append consistent18600
    |>.append consistent18624
    |>.append consistent18648
    |>.append consistent18672
    |>.append consistent18696
    |>.append consistent18720
    |>.append consistent18744
    |>.append consistent18768
    |>.append consistent18792
    |>.append consistent18816
    |>.append consistent18840
    |>.append consistent18864
    |>.append consistent18888
    |>.append consistent18912
    |>.append consistent18936
    |>.append consistent18960
    |>.append consistent18984
    |>.append consistent19008
    |>.append consistent19032
    |>.append consistent19056
    |>.append consistent19080
    |>.append consistent19104
    |>.append consistent19128
    |>.append consistent19152
    |>.append consistent19176)

end B0029.Words.Three
