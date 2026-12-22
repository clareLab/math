module

public import B0029.Words.Three.Data

@[expose] public section

namespace B0029.Words.Three

theorem consistent2304 : Window (ConsistentMod acceptor dfa residue 3 30590) 2304 2328 :=
  window (by decide +kernel)

theorem consistent2328 : Window (ConsistentMod acceptor dfa residue 3 30590) 2328 2352 :=
  window (by decide +kernel)

theorem consistent2352 : Window (ConsistentMod acceptor dfa residue 3 30590) 2352 2376 :=
  window (by decide +kernel)

theorem consistent2376 : Window (ConsistentMod acceptor dfa residue 3 30590) 2376 2400 :=
  window (by decide +kernel)

theorem consistent2400 : Window (ConsistentMod acceptor dfa residue 3 30590) 2400 2424 :=
  window (by decide +kernel)

theorem consistent2424 : Window (ConsistentMod acceptor dfa residue 3 30590) 2424 2448 :=
  window (by decide +kernel)

theorem consistent2448 : Window (ConsistentMod acceptor dfa residue 3 30590) 2448 2472 :=
  window (by decide +kernel)

theorem consistent2472 : Window (ConsistentMod acceptor dfa residue 3 30590) 2472 2496 :=
  window (by decide +kernel)

theorem consistent2496 : Window (ConsistentMod acceptor dfa residue 3 30590) 2496 2520 :=
  window (by decide +kernel)

theorem consistent2520 : Window (ConsistentMod acceptor dfa residue 3 30590) 2520 2544 :=
  window (by decide +kernel)

theorem consistent2544 : Window (ConsistentMod acceptor dfa residue 3 30590) 2544 2568 :=
  window (by decide +kernel)

theorem consistent2568 : Window (ConsistentMod acceptor dfa residue 3 30590) 2568 2592 :=
  window (by decide +kernel)

theorem consistent2592 : Window (ConsistentMod acceptor dfa residue 3 30590) 2592 2616 :=
  window (by decide +kernel)

theorem consistent2616 : Window (ConsistentMod acceptor dfa residue 3 30590) 2616 2640 :=
  window (by decide +kernel)

theorem consistent2640 : Window (ConsistentMod acceptor dfa residue 3 30590) 2640 2664 :=
  window (by decide +kernel)

theorem consistent2664 : Window (ConsistentMod acceptor dfa residue 3 30590) 2664 2688 :=
  window (by decide +kernel)

theorem consistent2688 : Window (ConsistentMod acceptor dfa residue 3 30590) 2688 2712 :=
  window (by decide +kernel)

theorem consistent2712 : Window (ConsistentMod acceptor dfa residue 3 30590) 2712 2736 :=
  window (by decide +kernel)

theorem consistent2736 : Window (ConsistentMod acceptor dfa residue 3 30590) 2736 2760 :=
  window (by decide +kernel)

theorem consistent2760 : Window (ConsistentMod acceptor dfa residue 3 30590) 2760 2784 :=
  window (by decide +kernel)

theorem consistent2784 : Window (ConsistentMod acceptor dfa residue 3 30590) 2784 2808 :=
  window (by decide +kernel)

theorem consistent2808 : Window (ConsistentMod acceptor dfa residue 3 30590) 2808 2832 :=
  window (by decide +kernel)

theorem consistent2832 : Window (ConsistentMod acceptor dfa residue 3 30590) 2832 2856 :=
  window (by decide +kernel)

theorem consistent2856 : Window (ConsistentMod acceptor dfa residue 3 30590) 2856 2880 :=
  window (by decide +kernel)

theorem consistent2880 : Window (ConsistentMod acceptor dfa residue 3 30590) 2880 2904 :=
  window (by decide +kernel)

theorem consistent2904 : Window (ConsistentMod acceptor dfa residue 3 30590) 2904 2928 :=
  window (by decide +kernel)

theorem consistent2928 : Window (ConsistentMod acceptor dfa residue 3 30590) 2928 2952 :=
  window (by decide +kernel)

theorem consistent2952 : Window (ConsistentMod acceptor dfa residue 3 30590) 2952 2976 :=
  window (by decide +kernel)

theorem consistent2976 : Window (ConsistentMod acceptor dfa residue 3 30590) 2976 3000 :=
  window (by decide +kernel)

theorem consistent3000 : Window (ConsistentMod acceptor dfa residue 3 30590) 3000 3024 :=
  window (by decide +kernel)

theorem consistent3024 : Window (ConsistentMod acceptor dfa residue 3 30590) 3024 3048 :=
  window (by decide +kernel)

theorem consistent3048 : Window (ConsistentMod acceptor dfa residue 3 30590) 3048 3072 :=
  window (by decide +kernel)

theorem consistent_from2304 : Window (ConsistentMod acceptor dfa residue 3 30590) 2304 3072 :=
  (consistent2304
    |>.append consistent2328
    |>.append consistent2352
    |>.append consistent2376
    |>.append consistent2400
    |>.append consistent2424
    |>.append consistent2448
    |>.append consistent2472
    |>.append consistent2496
    |>.append consistent2520
    |>.append consistent2544
    |>.append consistent2568
    |>.append consistent2592
    |>.append consistent2616
    |>.append consistent2640
    |>.append consistent2664
    |>.append consistent2688
    |>.append consistent2712
    |>.append consistent2736
    |>.append consistent2760
    |>.append consistent2784
    |>.append consistent2808
    |>.append consistent2832
    |>.append consistent2856
    |>.append consistent2880
    |>.append consistent2904
    |>.append consistent2928
    |>.append consistent2952
    |>.append consistent2976
    |>.append consistent3000
    |>.append consistent3024
    |>.append consistent3048)

end B0029.Words.Three
