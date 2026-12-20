module

public import B0029.Words.Three.Data

@[expose] public section

namespace B0029.Words.Three

theorem safe2112 : Window (Safe acceptor 3 21278 3) 2112 2208 :=
  window (by decide +kernel)

theorem safe2208 : Window (Safe acceptor 3 21278 3) 2208 2304 :=
  window (by decide +kernel)

theorem safe2304 : Window (Safe acceptor 3 21278 3) 2304 2400 :=
  window (by decide +kernel)

theorem safe2400 : Window (Safe acceptor 3 21278 3) 2400 2496 :=
  window (by decide +kernel)

theorem safe2496 : Window (Safe acceptor 3 21278 3) 2496 2592 :=
  window (by decide +kernel)

theorem safe2592 : Window (Safe acceptor 3 21278 3) 2592 2688 :=
  window (by decide +kernel)

theorem safe2688 : Window (Safe acceptor 3 21278 3) 2688 2784 :=
  window (by decide +kernel)

theorem safe2784 : Window (Safe acceptor 3 21278 3) 2784 2880 :=
  window (by decide +kernel)

theorem safe2880 : Window (Safe acceptor 3 21278 3) 2880 2976 :=
  window (by decide +kernel)

theorem safe2976 : Window (Safe acceptor 3 21278 3) 2976 3072 :=
  window (by decide +kernel)

theorem safe3072 : Window (Safe acceptor 3 21278 3) 3072 3168 :=
  window (by decide +kernel)

theorem safe3168 : Window (Safe acceptor 3 21278 3) 3168 3264 :=
  window (by decide +kernel)

theorem safe3264 : Window (Safe acceptor 3 21278 3) 3264 3360 :=
  window (by decide +kernel)

theorem safe3360 : Window (Safe acceptor 3 21278 3) 3360 3456 :=
  window (by decide +kernel)

theorem safe3456 : Window (Safe acceptor 3 21278 3) 3456 3552 :=
  window (by decide +kernel)

theorem safe3552 : Window (Safe acceptor 3 21278 3) 3552 3648 :=
  window (by decide +kernel)

theorem safe3648 : Window (Safe acceptor 3 21278 3) 3648 3744 :=
  window (by decide +kernel)

theorem safe3744 : Window (Safe acceptor 3 21278 3) 3744 3840 :=
  window (by decide +kernel)

theorem safe3840 : Window (Safe acceptor 3 21278 3) 3840 3936 :=
  window (by decide +kernel)

theorem safe3936 : Window (Safe acceptor 3 21278 3) 3936 4032 :=
  window (by decide +kernel)

theorem safe4032 : Window (Safe acceptor 3 21278 3) 4032 4128 :=
  window (by decide +kernel)

theorem safe4128 : Window (Safe acceptor 3 21278 3) 4128 4224 :=
  window (by decide +kernel)

theorem safe_from2112 : Window (Safe acceptor 3 21278 3) 2112 4224 :=
  (safe2112
    |>.append safe2208
    |>.append safe2304
    |>.append safe2400
    |>.append safe2496
    |>.append safe2592
    |>.append safe2688
    |>.append safe2784
    |>.append safe2880
    |>.append safe2976
    |>.append safe3072
    |>.append safe3168
    |>.append safe3264
    |>.append safe3360
    |>.append safe3456
    |>.append safe3552
    |>.append safe3648
    |>.append safe3744
    |>.append safe3840
    |>.append safe3936
    |>.append safe4032
    |>.append safe4128)

end B0029.Words.Three
