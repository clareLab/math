module

public import B0029.Words.Three.Data

@[expose] public section

namespace B0029.Words.Three

theorem consistent3840 : Window (ConsistentMod acceptor dfa residue 3 30590) 3840 3864 :=
  window (by decide +kernel)

theorem consistent3864 : Window (ConsistentMod acceptor dfa residue 3 30590) 3864 3888 :=
  window (by decide +kernel)

theorem consistent3888 : Window (ConsistentMod acceptor dfa residue 3 30590) 3888 3912 :=
  window (by decide +kernel)

theorem consistent3912 : Window (ConsistentMod acceptor dfa residue 3 30590) 3912 3936 :=
  window (by decide +kernel)

theorem consistent3936 : Window (ConsistentMod acceptor dfa residue 3 30590) 3936 3960 :=
  window (by decide +kernel)

theorem consistent3960 : Window (ConsistentMod acceptor dfa residue 3 30590) 3960 3984 :=
  window (by decide +kernel)

theorem consistent3984 : Window (ConsistentMod acceptor dfa residue 3 30590) 3984 4008 :=
  window (by decide +kernel)

theorem consistent4008 : Window (ConsistentMod acceptor dfa residue 3 30590) 4008 4032 :=
  window (by decide +kernel)

theorem consistent4032 : Window (ConsistentMod acceptor dfa residue 3 30590) 4032 4056 :=
  window (by decide +kernel)

theorem consistent4056 : Window (ConsistentMod acceptor dfa residue 3 30590) 4056 4080 :=
  window (by decide +kernel)

theorem consistent4080 : Window (ConsistentMod acceptor dfa residue 3 30590) 4080 4104 :=
  window (by decide +kernel)

theorem consistent4104 : Window (ConsistentMod acceptor dfa residue 3 30590) 4104 4128 :=
  window (by decide +kernel)

theorem consistent4128 : Window (ConsistentMod acceptor dfa residue 3 30590) 4128 4152 :=
  window (by decide +kernel)

theorem consistent4152 : Window (ConsistentMod acceptor dfa residue 3 30590) 4152 4176 :=
  window (by decide +kernel)

theorem consistent4176 : Window (ConsistentMod acceptor dfa residue 3 30590) 4176 4200 :=
  window (by decide +kernel)

theorem consistent4200 : Window (ConsistentMod acceptor dfa residue 3 30590) 4200 4224 :=
  window (by decide +kernel)

theorem consistent4224 : Window (ConsistentMod acceptor dfa residue 3 30590) 4224 4248 :=
  window (by decide +kernel)

theorem consistent4248 : Window (ConsistentMod acceptor dfa residue 3 30590) 4248 4272 :=
  window (by decide +kernel)

theorem consistent4272 : Window (ConsistentMod acceptor dfa residue 3 30590) 4272 4296 :=
  window (by decide +kernel)

theorem consistent4296 : Window (ConsistentMod acceptor dfa residue 3 30590) 4296 4320 :=
  window (by decide +kernel)

theorem consistent4320 : Window (ConsistentMod acceptor dfa residue 3 30590) 4320 4344 :=
  window (by decide +kernel)

theorem consistent4344 : Window (ConsistentMod acceptor dfa residue 3 30590) 4344 4368 :=
  window (by decide +kernel)

theorem consistent4368 : Window (ConsistentMod acceptor dfa residue 3 30590) 4368 4392 :=
  window (by decide +kernel)

theorem consistent4392 : Window (ConsistentMod acceptor dfa residue 3 30590) 4392 4416 :=
  window (by decide +kernel)

theorem consistent4416 : Window (ConsistentMod acceptor dfa residue 3 30590) 4416 4440 :=
  window (by decide +kernel)

theorem consistent4440 : Window (ConsistentMod acceptor dfa residue 3 30590) 4440 4464 :=
  window (by decide +kernel)

theorem consistent4464 : Window (ConsistentMod acceptor dfa residue 3 30590) 4464 4488 :=
  window (by decide +kernel)

theorem consistent4488 : Window (ConsistentMod acceptor dfa residue 3 30590) 4488 4512 :=
  window (by decide +kernel)

theorem consistent4512 : Window (ConsistentMod acceptor dfa residue 3 30590) 4512 4536 :=
  window (by decide +kernel)

theorem consistent4536 : Window (ConsistentMod acceptor dfa residue 3 30590) 4536 4560 :=
  window (by decide +kernel)

theorem consistent4560 : Window (ConsistentMod acceptor dfa residue 3 30590) 4560 4584 :=
  window (by decide +kernel)

theorem consistent4584 : Window (ConsistentMod acceptor dfa residue 3 30590) 4584 4608 :=
  window (by decide +kernel)

theorem consistent_from3840 : Window (ConsistentMod acceptor dfa residue 3 30590) 3840 4608 :=
  (consistent3840
    |>.append consistent3864
    |>.append consistent3888
    |>.append consistent3912
    |>.append consistent3936
    |>.append consistent3960
    |>.append consistent3984
    |>.append consistent4008
    |>.append consistent4032
    |>.append consistent4056
    |>.append consistent4080
    |>.append consistent4104
    |>.append consistent4128
    |>.append consistent4152
    |>.append consistent4176
    |>.append consistent4200
    |>.append consistent4224
    |>.append consistent4248
    |>.append consistent4272
    |>.append consistent4296
    |>.append consistent4320
    |>.append consistent4344
    |>.append consistent4368
    |>.append consistent4392
    |>.append consistent4416
    |>.append consistent4440
    |>.append consistent4464
    |>.append consistent4488
    |>.append consistent4512
    |>.append consistent4536
    |>.append consistent4560
    |>.append consistent4584)

end B0029.Words.Three
