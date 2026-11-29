import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R1_H2_R1_H2_R3
import Mathlib

-- Step Erdos396.erdos_396.R3.H2.R3.H2.R2.H3.R1.H2.R1.H2.R3.H1: hypothesis H1 of reduction
-- Erdos396.erdos_396.R3.H2.R3.H2.R2.H3.R1.H2.R1.H2.R3
-- Credit: @0aisi09
-- H1 := ∀ p n j : ℕ, 0 < p →
--   (2 * n) / p ^ j - 2 * (n / p ^ j) = if p ^ j ≤ 2 * (n % p ^ j) then 1 else 0

namespace OMA.Step396Carry

open Nat

/-- The `j`-th Legendre term of `C(2n,n)` is the carry indicator of `n + n` at position `j`. -/
theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R1_H2_R1_H2_R3.H1 := by
  intro p n j hp
  have hpj : 0 < p ^ j := pow_pos hp j
  have hn : p ^ j * (n / p ^ j) + n % p ^ j = n := Nat.div_add_mod n (p ^ j)
  have hkey : 2 * n = p ^ j * (2 * (n / p ^ j)) + 2 * (n % p ^ j) := by
    calc 2 * n = 2 * (p ^ j * (n / p ^ j) + n % p ^ j) := by rw [hn]
      _ = p ^ j * (2 * (n / p ^ j)) + 2 * (n % p ^ j) := by ring
  have hrr : 2 * (n % p ^ j) / p ^ j = if p ^ j ≤ 2 * (n % p ^ j) then 1 else 0 := by
    rcases Nat.lt_or_ge (2 * (n % p ^ j)) (p ^ j) with hlt | hge
    · rw [if_neg (by omega), Nat.div_eq_of_lt hlt]
    · rw [if_pos hge]
      exact Nat.div_eq_of_lt_le (by omega) (by omega)
  rw [hkey]
  have h1 : (p ^ j * (2 * (n / p ^ j)) + 2 * (n % p ^ j)) / p ^ j
      = 2 * (n / p ^ j) + 2 * (n % p ^ j) / p ^ j := Nat.mul_add_div hpj _ _
  rw [h1, hrr, Nat.add_sub_cancel_left]

end OMA.Step396Carry
