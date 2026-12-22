module

public import B0029.Words.Three.Data

@[expose] public section

namespace B0029.Words.Three

theorem consistent12288 : Window (ConsistentMod acceptor dfa residue 3 30590) 12288 12312 :=
  window (by decide +kernel)

theorem consistent12312 : Window (ConsistentMod acceptor dfa residue 3 30590) 12312 12336 :=
  window (by decide +kernel)

theorem consistent12336 : Window (ConsistentMod acceptor dfa residue 3 30590) 12336 12360 :=
  window (by decide +kernel)

theorem consistent12360 : Window (ConsistentMod acceptor dfa residue 3 30590) 12360 12384 :=
  window (by decide +kernel)

theorem consistent12384 : Window (ConsistentMod acceptor dfa residue 3 30590) 12384 12408 :=
  window (by decide +kernel)

theorem consistent12408 : Window (ConsistentMod acceptor dfa residue 3 30590) 12408 12432 :=
  window (by decide +kernel)

theorem consistent12432 : Window (ConsistentMod acceptor dfa residue 3 30590) 12432 12456 :=
  window (by decide +kernel)

theorem consistent12456 : Window (ConsistentMod acceptor dfa residue 3 30590) 12456 12480 :=
  window (by decide +kernel)

theorem consistent12480 : Window (ConsistentMod acceptor dfa residue 3 30590) 12480 12504 :=
  window (by decide +kernel)

theorem consistent12504 : Window (ConsistentMod acceptor dfa residue 3 30590) 12504 12528 :=
  window (by decide +kernel)

theorem consistent12528 : Window (ConsistentMod acceptor dfa residue 3 30590) 12528 12552 :=
  window (by decide +kernel)

theorem consistent12552 : Window (ConsistentMod acceptor dfa residue 3 30590) 12552 12576 :=
  window (by decide +kernel)

theorem consistent12576 : Window (ConsistentMod acceptor dfa residue 3 30590) 12576 12600 :=
  window (by decide +kernel)

theorem consistent12600 : Window (ConsistentMod acceptor dfa residue 3 30590) 12600 12624 :=
  window (by decide +kernel)

theorem consistent12624 : Window (ConsistentMod acceptor dfa residue 3 30590) 12624 12648 :=
  window (by decide +kernel)

theorem consistent12648 : Window (ConsistentMod acceptor dfa residue 3 30590) 12648 12672 :=
  window (by decide +kernel)

theorem consistent12672 : Window (ConsistentMod acceptor dfa residue 3 30590) 12672 12696 :=
  window (by decide +kernel)

theorem consistent12696 : Window (ConsistentMod acceptor dfa residue 3 30590) 12696 12720 :=
  window (by decide +kernel)

theorem consistent12720 : Window (ConsistentMod acceptor dfa residue 3 30590) 12720 12744 :=
  window (by decide +kernel)

theorem consistent12744 : Window (ConsistentMod acceptor dfa residue 3 30590) 12744 12768 :=
  window (by decide +kernel)

theorem consistent12768 : Window (ConsistentMod acceptor dfa residue 3 30590) 12768 12792 :=
  window (by decide +kernel)

theorem consistent12792 : Window (ConsistentMod acceptor dfa residue 3 30590) 12792 12816 :=
  window (by decide +kernel)

theorem consistent12816 : Window (ConsistentMod acceptor dfa residue 3 30590) 12816 12840 :=
  window (by decide +kernel)

theorem consistent12840 : Window (ConsistentMod acceptor dfa residue 3 30590) 12840 12864 :=
  window (by decide +kernel)

theorem consistent12864 : Window (ConsistentMod acceptor dfa residue 3 30590) 12864 12888 :=
  window (by decide +kernel)

theorem consistent12888 : Window (ConsistentMod acceptor dfa residue 3 30590) 12888 12912 :=
  window (by decide +kernel)

theorem consistent12912 : Window (ConsistentMod acceptor dfa residue 3 30590) 12912 12936 :=
  window (by decide +kernel)

theorem consistent12936 : Window (ConsistentMod acceptor dfa residue 3 30590) 12936 12960 :=
  window (by decide +kernel)

theorem consistent12960 : Window (ConsistentMod acceptor dfa residue 3 30590) 12960 12984 :=
  window (by decide +kernel)

theorem consistent12984 : Window (ConsistentMod acceptor dfa residue 3 30590) 12984 13008 :=
  window (by decide +kernel)

theorem consistent13008 : Window (ConsistentMod acceptor dfa residue 3 30590) 13008 13032 :=
  window (by decide +kernel)

theorem consistent13032 : Window (ConsistentMod acceptor dfa residue 3 30590) 13032 13056 :=
  window (by decide +kernel)

theorem consistent_from12288 : Window (ConsistentMod acceptor dfa residue 3 30590) 12288 13056 :=
  (consistent12288
    |>.append consistent12312
    |>.append consistent12336
    |>.append consistent12360
    |>.append consistent12384
    |>.append consistent12408
    |>.append consistent12432
    |>.append consistent12456
    |>.append consistent12480
    |>.append consistent12504
    |>.append consistent12528
    |>.append consistent12552
    |>.append consistent12576
    |>.append consistent12600
    |>.append consistent12624
    |>.append consistent12648
    |>.append consistent12672
    |>.append consistent12696
    |>.append consistent12720
    |>.append consistent12744
    |>.append consistent12768
    |>.append consistent12792
    |>.append consistent12816
    |>.append consistent12840
    |>.append consistent12864
    |>.append consistent12888
    |>.append consistent12912
    |>.append consistent12936
    |>.append consistent12960
    |>.append consistent12984
    |>.append consistent13008
    |>.append consistent13032)

end B0029.Words.Three
