module

public import B0029.Words.Three.Data

@[expose] public section

namespace B0029.Words.Three

theorem consistent1536 : Window (ConsistentMod acceptor dfa residue 3 30590) 1536 1560 :=
  window (by decide +kernel)

theorem consistent1560 : Window (ConsistentMod acceptor dfa residue 3 30590) 1560 1584 :=
  window (by decide +kernel)

theorem consistent1584 : Window (ConsistentMod acceptor dfa residue 3 30590) 1584 1608 :=
  window (by decide +kernel)

theorem consistent1608 : Window (ConsistentMod acceptor dfa residue 3 30590) 1608 1632 :=
  window (by decide +kernel)

theorem consistent1632 : Window (ConsistentMod acceptor dfa residue 3 30590) 1632 1656 :=
  window (by decide +kernel)

theorem consistent1656 : Window (ConsistentMod acceptor dfa residue 3 30590) 1656 1680 :=
  window (by decide +kernel)

theorem consistent1680 : Window (ConsistentMod acceptor dfa residue 3 30590) 1680 1704 :=
  window (by decide +kernel)

theorem consistent1704 : Window (ConsistentMod acceptor dfa residue 3 30590) 1704 1728 :=
  window (by decide +kernel)

theorem consistent1728 : Window (ConsistentMod acceptor dfa residue 3 30590) 1728 1752 :=
  window (by decide +kernel)

theorem consistent1752 : Window (ConsistentMod acceptor dfa residue 3 30590) 1752 1776 :=
  window (by decide +kernel)

theorem consistent1776 : Window (ConsistentMod acceptor dfa residue 3 30590) 1776 1800 :=
  window (by decide +kernel)

theorem consistent1800 : Window (ConsistentMod acceptor dfa residue 3 30590) 1800 1824 :=
  window (by decide +kernel)

theorem consistent1824 : Window (ConsistentMod acceptor dfa residue 3 30590) 1824 1848 :=
  window (by decide +kernel)

theorem consistent1848 : Window (ConsistentMod acceptor dfa residue 3 30590) 1848 1872 :=
  window (by decide +kernel)

theorem consistent1872 : Window (ConsistentMod acceptor dfa residue 3 30590) 1872 1896 :=
  window (by decide +kernel)

theorem consistent1896 : Window (ConsistentMod acceptor dfa residue 3 30590) 1896 1920 :=
  window (by decide +kernel)

theorem consistent1920 : Window (ConsistentMod acceptor dfa residue 3 30590) 1920 1944 :=
  window (by decide +kernel)

theorem consistent1944 : Window (ConsistentMod acceptor dfa residue 3 30590) 1944 1968 :=
  window (by decide +kernel)

theorem consistent1968 : Window (ConsistentMod acceptor dfa residue 3 30590) 1968 1992 :=
  window (by decide +kernel)

theorem consistent1992 : Window (ConsistentMod acceptor dfa residue 3 30590) 1992 2016 :=
  window (by decide +kernel)

theorem consistent2016 : Window (ConsistentMod acceptor dfa residue 3 30590) 2016 2040 :=
  window (by decide +kernel)

theorem consistent2040 : Window (ConsistentMod acceptor dfa residue 3 30590) 2040 2064 :=
  window (by decide +kernel)

theorem consistent2064 : Window (ConsistentMod acceptor dfa residue 3 30590) 2064 2088 :=
  window (by decide +kernel)

theorem consistent2088 : Window (ConsistentMod acceptor dfa residue 3 30590) 2088 2112 :=
  window (by decide +kernel)

theorem consistent2112 : Window (ConsistentMod acceptor dfa residue 3 30590) 2112 2136 :=
  window (by decide +kernel)

theorem consistent2136 : Window (ConsistentMod acceptor dfa residue 3 30590) 2136 2160 :=
  window (by decide +kernel)

theorem consistent2160 : Window (ConsistentMod acceptor dfa residue 3 30590) 2160 2184 :=
  window (by decide +kernel)

theorem consistent2184 : Window (ConsistentMod acceptor dfa residue 3 30590) 2184 2208 :=
  window (by decide +kernel)

theorem consistent2208 : Window (ConsistentMod acceptor dfa residue 3 30590) 2208 2232 :=
  window (by decide +kernel)

theorem consistent2232 : Window (ConsistentMod acceptor dfa residue 3 30590) 2232 2256 :=
  window (by decide +kernel)

theorem consistent2256 : Window (ConsistentMod acceptor dfa residue 3 30590) 2256 2280 :=
  window (by decide +kernel)

theorem consistent2280 : Window (ConsistentMod acceptor dfa residue 3 30590) 2280 2304 :=
  window (by decide +kernel)

theorem consistent_from1536 : Window (ConsistentMod acceptor dfa residue 3 30590) 1536 2304 :=
  (consistent1536
    |>.append consistent1560
    |>.append consistent1584
    |>.append consistent1608
    |>.append consistent1632
    |>.append consistent1656
    |>.append consistent1680
    |>.append consistent1704
    |>.append consistent1728
    |>.append consistent1752
    |>.append consistent1776
    |>.append consistent1800
    |>.append consistent1824
    |>.append consistent1848
    |>.append consistent1872
    |>.append consistent1896
    |>.append consistent1920
    |>.append consistent1944
    |>.append consistent1968
    |>.append consistent1992
    |>.append consistent2016
    |>.append consistent2040
    |>.append consistent2064
    |>.append consistent2088
    |>.append consistent2112
    |>.append consistent2136
    |>.append consistent2160
    |>.append consistent2184
    |>.append consistent2208
    |>.append consistent2232
    |>.append consistent2256
    |>.append consistent2280)

end B0029.Words.Three
