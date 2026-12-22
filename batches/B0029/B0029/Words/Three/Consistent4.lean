module

public import B0029.Words.Three.Data

@[expose] public section

namespace B0029.Words.Three

theorem consistent3072 : Window (ConsistentMod acceptor dfa residue 3 30590) 3072 3096 :=
  window (by decide +kernel)

theorem consistent3096 : Window (ConsistentMod acceptor dfa residue 3 30590) 3096 3120 :=
  window (by decide +kernel)

theorem consistent3120 : Window (ConsistentMod acceptor dfa residue 3 30590) 3120 3144 :=
  window (by decide +kernel)

theorem consistent3144 : Window (ConsistentMod acceptor dfa residue 3 30590) 3144 3168 :=
  window (by decide +kernel)

theorem consistent3168 : Window (ConsistentMod acceptor dfa residue 3 30590) 3168 3192 :=
  window (by decide +kernel)

theorem consistent3192 : Window (ConsistentMod acceptor dfa residue 3 30590) 3192 3216 :=
  window (by decide +kernel)

theorem consistent3216 : Window (ConsistentMod acceptor dfa residue 3 30590) 3216 3240 :=
  window (by decide +kernel)

theorem consistent3240 : Window (ConsistentMod acceptor dfa residue 3 30590) 3240 3264 :=
  window (by decide +kernel)

theorem consistent3264 : Window (ConsistentMod acceptor dfa residue 3 30590) 3264 3288 :=
  window (by decide +kernel)

theorem consistent3288 : Window (ConsistentMod acceptor dfa residue 3 30590) 3288 3312 :=
  window (by decide +kernel)

theorem consistent3312 : Window (ConsistentMod acceptor dfa residue 3 30590) 3312 3336 :=
  window (by decide +kernel)

theorem consistent3336 : Window (ConsistentMod acceptor dfa residue 3 30590) 3336 3360 :=
  window (by decide +kernel)

theorem consistent3360 : Window (ConsistentMod acceptor dfa residue 3 30590) 3360 3384 :=
  window (by decide +kernel)

theorem consistent3384 : Window (ConsistentMod acceptor dfa residue 3 30590) 3384 3408 :=
  window (by decide +kernel)

theorem consistent3408 : Window (ConsistentMod acceptor dfa residue 3 30590) 3408 3432 :=
  window (by decide +kernel)

theorem consistent3432 : Window (ConsistentMod acceptor dfa residue 3 30590) 3432 3456 :=
  window (by decide +kernel)

theorem consistent3456 : Window (ConsistentMod acceptor dfa residue 3 30590) 3456 3480 :=
  window (by decide +kernel)

theorem consistent3480 : Window (ConsistentMod acceptor dfa residue 3 30590) 3480 3504 :=
  window (by decide +kernel)

theorem consistent3504 : Window (ConsistentMod acceptor dfa residue 3 30590) 3504 3528 :=
  window (by decide +kernel)

theorem consistent3528 : Window (ConsistentMod acceptor dfa residue 3 30590) 3528 3552 :=
  window (by decide +kernel)

theorem consistent3552 : Window (ConsistentMod acceptor dfa residue 3 30590) 3552 3576 :=
  window (by decide +kernel)

theorem consistent3576 : Window (ConsistentMod acceptor dfa residue 3 30590) 3576 3600 :=
  window (by decide +kernel)

theorem consistent3600 : Window (ConsistentMod acceptor dfa residue 3 30590) 3600 3624 :=
  window (by decide +kernel)

theorem consistent3624 : Window (ConsistentMod acceptor dfa residue 3 30590) 3624 3648 :=
  window (by decide +kernel)

theorem consistent3648 : Window (ConsistentMod acceptor dfa residue 3 30590) 3648 3672 :=
  window (by decide +kernel)

theorem consistent3672 : Window (ConsistentMod acceptor dfa residue 3 30590) 3672 3696 :=
  window (by decide +kernel)

theorem consistent3696 : Window (ConsistentMod acceptor dfa residue 3 30590) 3696 3720 :=
  window (by decide +kernel)

theorem consistent3720 : Window (ConsistentMod acceptor dfa residue 3 30590) 3720 3744 :=
  window (by decide +kernel)

theorem consistent3744 : Window (ConsistentMod acceptor dfa residue 3 30590) 3744 3768 :=
  window (by decide +kernel)

theorem consistent3768 : Window (ConsistentMod acceptor dfa residue 3 30590) 3768 3792 :=
  window (by decide +kernel)

theorem consistent3792 : Window (ConsistentMod acceptor dfa residue 3 30590) 3792 3816 :=
  window (by decide +kernel)

theorem consistent3816 : Window (ConsistentMod acceptor dfa residue 3 30590) 3816 3840 :=
  window (by decide +kernel)

theorem consistent_from3072 : Window (ConsistentMod acceptor dfa residue 3 30590) 3072 3840 :=
  (consistent3072
    |>.append consistent3096
    |>.append consistent3120
    |>.append consistent3144
    |>.append consistent3168
    |>.append consistent3192
    |>.append consistent3216
    |>.append consistent3240
    |>.append consistent3264
    |>.append consistent3288
    |>.append consistent3312
    |>.append consistent3336
    |>.append consistent3360
    |>.append consistent3384
    |>.append consistent3408
    |>.append consistent3432
    |>.append consistent3456
    |>.append consistent3480
    |>.append consistent3504
    |>.append consistent3528
    |>.append consistent3552
    |>.append consistent3576
    |>.append consistent3600
    |>.append consistent3624
    |>.append consistent3648
    |>.append consistent3672
    |>.append consistent3696
    |>.append consistent3720
    |>.append consistent3744
    |>.append consistent3768
    |>.append consistent3792
    |>.append consistent3816)

end B0029.Words.Three
