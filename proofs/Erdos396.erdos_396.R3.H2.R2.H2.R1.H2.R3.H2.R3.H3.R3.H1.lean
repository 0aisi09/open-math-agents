import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R3_H2_R3_H3_R3
import Mathlib

-- Step Erdos396.erdos_396.R3.H2.R2.H2.R1.H2.R3.H2.R3.H3.R3.H1: hypothesis H1 of reduction
-- Erdos396.erdos_396.R3.H2.R2.H2.R1.H2.R3.H2.R3.H3.R3
-- Credit: @0aisi09
-- H1 := ∀ p n j : ℕ, p.Prime → 1 ≤ j → p ^ j ≤ 2 * (n % p ^ j) → j ≤ Nat.log p (2 * n)

namespace OMA.Step396Log

theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R3_H2_R3_H3_R3.H1 := by
  intro p n j hp hj h
  -- `p ^ j ≤ 2 * (n % p ^ j) ≤ 2 * n`, so `j ≤ log_p (2 n)` by the Galois connection
  have h2n : p ^ j ≤ 2 * n := by
    have hmod : n % p ^ j ≤ n := Nat.mod_le _ _
    omega
  have hpos : 2 * n ≠ 0 := by
    have : 0 < p ^ j := pow_pos (by have := hp.two_le; omega) j
    omega
  rw [Nat.le_log_iff_pow_le (by have := hp.two_le; omega : 1 < p) hpos]
  exact h2n

end OMA.Step396Log
