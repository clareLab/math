module

public import B0032.Five.Check.Window25
public import B0032.Restrict

@[expose] public section

namespace B0032.Five
open B0023.Statements B0025.Statements B0025 B0032 B0032.Statements B0032.UnitPropagation

theorem all_steps : ∀ k < stepCount, step k = true := by
  intro k hk
  have hk' : k < 13249 := hk
  rcases Nat.lt_or_ge k 512 with h | h
  · exact of_allFrom window00 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 1024 with h | h
  · exact of_allFrom window01 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 1536 with h | h
  · exact of_allFrom window02 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 2048 with h | h
  · exact of_allFrom window03 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 2560 with h | h
  · exact of_allFrom window04 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 3072 with h | h
  · exact of_allFrom window05 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 3584 with h | h
  · exact of_allFrom window06 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 4096 with h | h
  · exact of_allFrom window07 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 4608 with h | h
  · exact of_allFrom window08 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 5120 with h | h
  · exact of_allFrom window09 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 5632 with h | h
  · exact of_allFrom window10 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 6144 with h | h
  · exact of_allFrom window11 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 6656 with h | h
  · exact of_allFrom window12 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 7168 with h | h
  · exact of_allFrom window13 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 7680 with h | h
  · exact of_allFrom window14 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 8192 with h | h
  · exact of_allFrom window15 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 8704 with h | h
  · exact of_allFrom window16 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 9216 with h | h
  · exact of_allFrom window17 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 9728 with h | h
  · exact of_allFrom window18 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 10240 with h | h
  · exact of_allFrom window19 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 10752 with h | h
  · exact of_allFrom window20 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 11264 with h | h
  · exact of_allFrom window21 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 11776 with h | h
  · exact of_allFrom window22 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 12288 with h | h
  · exact of_allFrom window23 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 12800 with h | h
  · exact of_allFrom window24 k (by omega) (by omega)
  exact of_allFrom window25 k (by omega) (by omega)

theorem last_empty : cl (stepCount - 1) = [] := by
  decide +kernel

theorem no_scheme : ¬ HasScheme 2 5 2 := by
  rintro ⟨C⟩
  exact derivation_contradiction (σ := model C) all_steps (by decide) last_empty
    fun i h => base C (baseCode i) h

theorem works_two_five : Works 2 5 :=
  works_of_lower (by decide : 0 < 2) fun _ k large S => by
    by_contra! small
    exact no_scheme (scheme_restrict large (B0025.Compression.mono (by omega) S))

end B0032.Five
