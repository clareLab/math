module

public import B0029.Words.Three.Data

@[expose] public section

namespace B0029.Words.Three

theorem full2304 : Window (AtPhase acceptor counter phase 3 30590) 2304 2328 :=
  window (by decide +kernel)

theorem full2328 : Window (AtPhase acceptor counter phase 3 30590) 2328 2352 :=
  window (by decide +kernel)

theorem full2352 : Window (AtPhase acceptor counter phase 3 30590) 2352 2376 :=
  window (by decide +kernel)

theorem full2376 : Window (AtPhase acceptor counter phase 3 30590) 2376 2400 :=
  window (by decide +kernel)

theorem full2400 : Window (AtPhase acceptor counter phase 3 30590) 2400 2424 :=
  window (by decide +kernel)

theorem full2424 : Window (AtPhase acceptor counter phase 3 30590) 2424 2448 :=
  window (by decide +kernel)

theorem full2448 : Window (AtPhase acceptor counter phase 3 30590) 2448 2472 :=
  window (by decide +kernel)

theorem full2472 : Window (AtPhase acceptor counter phase 3 30590) 2472 2496 :=
  window (by decide +kernel)

theorem full2496 : Window (AtPhase acceptor counter phase 3 30590) 2496 2520 :=
  window (by decide +kernel)

theorem full2520 : Window (AtPhase acceptor counter phase 3 30590) 2520 2544 :=
  window (by decide +kernel)

theorem full2544 : Window (AtPhase acceptor counter phase 3 30590) 2544 2568 :=
  window (by decide +kernel)

theorem full2568 : Window (AtPhase acceptor counter phase 3 30590) 2568 2592 :=
  window (by decide +kernel)

theorem full2592 : Window (AtPhase acceptor counter phase 3 30590) 2592 2616 :=
  window (by decide +kernel)

theorem full2616 : Window (AtPhase acceptor counter phase 3 30590) 2616 2640 :=
  window (by decide +kernel)

theorem full2640 : Window (AtPhase acceptor counter phase 3 30590) 2640 2664 :=
  window (by decide +kernel)

theorem full2664 : Window (AtPhase acceptor counter phase 3 30590) 2664 2688 :=
  window (by decide +kernel)

theorem full2688 : Window (AtPhase acceptor counter phase 3 30590) 2688 2712 :=
  window (by decide +kernel)

theorem full2712 : Window (AtPhase acceptor counter phase 3 30590) 2712 2736 :=
  window (by decide +kernel)

theorem full2736 : Window (AtPhase acceptor counter phase 3 30590) 2736 2760 :=
  window (by decide +kernel)

theorem full2760 : Window (AtPhase acceptor counter phase 3 30590) 2760 2784 :=
  window (by decide +kernel)

theorem full2784 : Window (AtPhase acceptor counter phase 3 30590) 2784 2808 :=
  window (by decide +kernel)

theorem full2808 : Window (AtPhase acceptor counter phase 3 30590) 2808 2832 :=
  window (by decide +kernel)

theorem full2832 : Window (AtPhase acceptor counter phase 3 30590) 2832 2856 :=
  window (by decide +kernel)

theorem full2856 : Window (AtPhase acceptor counter phase 3 30590) 2856 2880 :=
  window (by decide +kernel)

theorem full2880 : Window (AtPhase acceptor counter phase 3 30590) 2880 2904 :=
  window (by decide +kernel)

theorem full2904 : Window (AtPhase acceptor counter phase 3 30590) 2904 2928 :=
  window (by decide +kernel)

theorem full2928 : Window (AtPhase acceptor counter phase 3 30590) 2928 2952 :=
  window (by decide +kernel)

theorem full2952 : Window (AtPhase acceptor counter phase 3 30590) 2952 2976 :=
  window (by decide +kernel)

theorem full2976 : Window (AtPhase acceptor counter phase 3 30590) 2976 3000 :=
  window (by decide +kernel)

theorem full3000 : Window (AtPhase acceptor counter phase 3 30590) 3000 3024 :=
  window (by decide +kernel)

theorem full3024 : Window (AtPhase acceptor counter phase 3 30590) 3024 3048 :=
  window (by decide +kernel)

theorem full3048 : Window (AtPhase acceptor counter phase 3 30590) 3048 3072 :=
  window (by decide +kernel)

theorem full_from2304 : Window (AtPhase acceptor counter phase 3 30590) 2304 3072 :=
  (full2304
    |>.append full2328
    |>.append full2352
    |>.append full2376
    |>.append full2400
    |>.append full2424
    |>.append full2448
    |>.append full2472
    |>.append full2496
    |>.append full2520
    |>.append full2544
    |>.append full2568
    |>.append full2592
    |>.append full2616
    |>.append full2640
    |>.append full2664
    |>.append full2688
    |>.append full2712
    |>.append full2736
    |>.append full2760
    |>.append full2784
    |>.append full2808
    |>.append full2832
    |>.append full2856
    |>.append full2880
    |>.append full2904
    |>.append full2928
    |>.append full2952
    |>.append full2976
    |>.append full3000
    |>.append full3024
    |>.append full3048)

end B0029.Words.Three
