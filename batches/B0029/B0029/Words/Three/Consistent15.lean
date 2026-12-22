module

public import B0029.Words.Three.Data

@[expose] public section

namespace B0029.Words.Three

theorem consistent11520 : Window (ConsistentMod acceptor dfa residue 3 30590) 11520 11544 :=
  window (by decide +kernel)

theorem consistent11544 : Window (ConsistentMod acceptor dfa residue 3 30590) 11544 11568 :=
  window (by decide +kernel)

theorem consistent11568 : Window (ConsistentMod acceptor dfa residue 3 30590) 11568 11592 :=
  window (by decide +kernel)

theorem consistent11592 : Window (ConsistentMod acceptor dfa residue 3 30590) 11592 11616 :=
  window (by decide +kernel)

theorem consistent11616 : Window (ConsistentMod acceptor dfa residue 3 30590) 11616 11640 :=
  window (by decide +kernel)

theorem consistent11640 : Window (ConsistentMod acceptor dfa residue 3 30590) 11640 11664 :=
  window (by decide +kernel)

theorem consistent11664 : Window (ConsistentMod acceptor dfa residue 3 30590) 11664 11688 :=
  window (by decide +kernel)

theorem consistent11688 : Window (ConsistentMod acceptor dfa residue 3 30590) 11688 11712 :=
  window (by decide +kernel)

theorem consistent11712 : Window (ConsistentMod acceptor dfa residue 3 30590) 11712 11736 :=
  window (by decide +kernel)

theorem consistent11736 : Window (ConsistentMod acceptor dfa residue 3 30590) 11736 11760 :=
  window (by decide +kernel)

theorem consistent11760 : Window (ConsistentMod acceptor dfa residue 3 30590) 11760 11784 :=
  window (by decide +kernel)

theorem consistent11784 : Window (ConsistentMod acceptor dfa residue 3 30590) 11784 11808 :=
  window (by decide +kernel)

theorem consistent11808 : Window (ConsistentMod acceptor dfa residue 3 30590) 11808 11832 :=
  window (by decide +kernel)

theorem consistent11832 : Window (ConsistentMod acceptor dfa residue 3 30590) 11832 11856 :=
  window (by decide +kernel)

theorem consistent11856 : Window (ConsistentMod acceptor dfa residue 3 30590) 11856 11880 :=
  window (by decide +kernel)

theorem consistent11880 : Window (ConsistentMod acceptor dfa residue 3 30590) 11880 11904 :=
  window (by decide +kernel)

theorem consistent11904 : Window (ConsistentMod acceptor dfa residue 3 30590) 11904 11928 :=
  window (by decide +kernel)

theorem consistent11928 : Window (ConsistentMod acceptor dfa residue 3 30590) 11928 11952 :=
  window (by decide +kernel)

theorem consistent11952 : Window (ConsistentMod acceptor dfa residue 3 30590) 11952 11976 :=
  window (by decide +kernel)

theorem consistent11976 : Window (ConsistentMod acceptor dfa residue 3 30590) 11976 12000 :=
  window (by decide +kernel)

theorem consistent12000 : Window (ConsistentMod acceptor dfa residue 3 30590) 12000 12024 :=
  window (by decide +kernel)

theorem consistent12024 : Window (ConsistentMod acceptor dfa residue 3 30590) 12024 12048 :=
  window (by decide +kernel)

theorem consistent12048 : Window (ConsistentMod acceptor dfa residue 3 30590) 12048 12072 :=
  window (by decide +kernel)

theorem consistent12072 : Window (ConsistentMod acceptor dfa residue 3 30590) 12072 12096 :=
  window (by decide +kernel)

theorem consistent12096 : Window (ConsistentMod acceptor dfa residue 3 30590) 12096 12120 :=
  window (by decide +kernel)

theorem consistent12120 : Window (ConsistentMod acceptor dfa residue 3 30590) 12120 12144 :=
  window (by decide +kernel)

theorem consistent12144 : Window (ConsistentMod acceptor dfa residue 3 30590) 12144 12168 :=
  window (by decide +kernel)

theorem consistent12168 : Window (ConsistentMod acceptor dfa residue 3 30590) 12168 12192 :=
  window (by decide +kernel)

theorem consistent12192 : Window (ConsistentMod acceptor dfa residue 3 30590) 12192 12216 :=
  window (by decide +kernel)

theorem consistent12216 : Window (ConsistentMod acceptor dfa residue 3 30590) 12216 12240 :=
  window (by decide +kernel)

theorem consistent12240 : Window (ConsistentMod acceptor dfa residue 3 30590) 12240 12264 :=
  window (by decide +kernel)

theorem consistent12264 : Window (ConsistentMod acceptor dfa residue 3 30590) 12264 12288 :=
  window (by decide +kernel)

theorem consistent_from11520 : Window (ConsistentMod acceptor dfa residue 3 30590) 11520 12288 :=
  (consistent11520
    |>.append consistent11544
    |>.append consistent11568
    |>.append consistent11592
    |>.append consistent11616
    |>.append consistent11640
    |>.append consistent11664
    |>.append consistent11688
    |>.append consistent11712
    |>.append consistent11736
    |>.append consistent11760
    |>.append consistent11784
    |>.append consistent11808
    |>.append consistent11832
    |>.append consistent11856
    |>.append consistent11880
    |>.append consistent11904
    |>.append consistent11928
    |>.append consistent11952
    |>.append consistent11976
    |>.append consistent12000
    |>.append consistent12024
    |>.append consistent12048
    |>.append consistent12072
    |>.append consistent12096
    |>.append consistent12120
    |>.append consistent12144
    |>.append consistent12168
    |>.append consistent12192
    |>.append consistent12216
    |>.append consistent12240
    |>.append consistent12264)

end B0029.Words.Three
