import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Data.Nat.Prime.Pow

/-!
Formalization of the prime-index and conditional prime-square root bounds in
section 3 of PairedSourceBound.md by @ali-hamdan-007 and collaborators (commit
2ece7105312fbf8603c41050632c7e25e09b0eb2). This file does not assume the
conclusion about unitary perfect numbers or the cost-five numerical certificate.
-/

namespace Paired1052

private theorem odd_divisor_bound {d q : ℕ} (hd : Odd d) (hq : Odd q) (hq1 : 1 < q)
    (e : d ∣ q - 1) : 2 * d + 1 ≤ q := by
  obtain ⟨j,hj⟩ := hq
  have e2 : 2 ∣ q - 1 := by omega
  have E := hd.coprime_two_left.mul_dvd_of_dvd_of_dvd e2 e
  have := Nat.le_of_dvd (show 0 < q - 1 by omega) E
  omega

/-- An ordinary root over an odd exponent yields an odd prime divisor of
that exponent and costs at least twice that divisor plus one. -/
theorem root_has_order_prime {a r : ℕ} (ha : Odd a) (hr : r.Prime) (hr3 : r ≠ 3)
    (hd : r ∣ 2 ^ a + 1) : ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ∣ a ∧ 2 * q + 1 ≤ r := by
  let : Fact r.Prime := ⟨hr⟩
  have er : r ≠ 2 := by
    intro h
    subst r
    have := dvd_pow_self (2 : ℕ) ha.pos.ne'
    omega
  have hgt := lt_of_le_of_ne hr.two_le (Ne.symm er)
  have e2 : (2 : ZMod r) ≠ 0 := by
    intro h
    have d := (ZMod.natCast_eq_zero_iff 2 r).mp (by simpa using h)
    exact (Nat.not_le_of_gt hgt) (Nat.le_of_dvd (by decide) d)
  have hs : (2 : ZMod r) ^ a + 1 = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff (2 ^ a + 1) r).mpr hd
  have hu : (-(2 : ZMod r)) ^ a = 1 := by
    rw [ha.neg_pow, eq_neg_of_add_eq_zero_left hs, neg_neg]
  have hn : orderOf (-(2 : ZMod r)) ≠ 1 := by
    intro h
    have hx := orderOf_eq_one_iff.mp h
    have ht : (3 : ZMod r) = 0 := calc
      (3 : ZMod r) = 2 + 1 := by norm_num
      _ = 2 + -(2 : ZMod r) := by rw [hx]
      _ = 0 := add_neg_cancel _
    have e := (ZMod.natCast_eq_zero_iff 3 r).mp (by simpa using ht)
    exact hr3 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp e)
  obtain ⟨q,hq,hqo⟩ := Nat.exists_prime_and_dvd hn
  have hqa := hqo.trans (orderOf_dvd_of_pow_eq_one hu)
  have hqr := hqo.trans (ZMod.orderOf_dvd_card_sub_one (neg_ne_zero.mpr e2))
  have hq2 : q ≠ 2 := fun he => ha.not_two_dvd_nat (he ▸ hqa)
  exact ⟨q,hq,hq2,hqa,odd_divisor_bound (hq.odd_of_ne_two hq2) (hr.odd_of_ne_two er) hr.one_lt hqr⟩

private theorem order_data {k q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hd : q ∣ 2 ^ k - 1) :
    orderOf (2 : ZMod q) ≠ 1 ∧ orderOf (2 : ZMod q) ∣ k ∧ orderOf (2 : ZMod q) ∣ q - 1 := by
  let : Fact q.Prime := ⟨hq⟩
  have hgt := lt_of_le_of_ne hq.two_le (Ne.symm hq2)
  have ne : (2 : ZMod q) ≠ 0 := by
    intro h
    have d := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h)
    exact (Nat.not_le_of_gt hgt) (Nat.le_of_dvd (by decide) d)
  have me := (Nat.modEq_iff_dvd' (Nat.one_le_pow' k 1)).mpr hd
  have u : (2 : ZMod q) ^ k = 1 := by simpa using ((ZMod.natCast_eq_natCast_iff 1 (2 ^ k) q).mpr me).symm
  refine ⟨?_, orderOf_dvd_of_pow_eq_one u, ZMod.orderOf_dvd_card_sub_one ne⟩
  intro h
  have hh : (1 : ZMod q) = (2 : ZMod q) := (orderOf_eq_one_iff.mp h).symm
  have m := (ZMod.natCast_eq_natCast_iff 1 2 q).mp (by simpa using hh)
  have hd1 := (Nat.modEq_iff_dvd' (by decide : 1 ≤ 2)).mp m
  have := Nat.le_of_dvd (by decide : 0 < 2 - 1) hd1
  omega

/-- On the odd prime-index branch the bound needs no support or abundance
hypotheses whatsoever. -/
theorem prime_index_root {k a r : ℕ} (hk : k.Prime) (hk2 : k ≠ 2) (ea : a + 1 = 2 ^ k)
    (hr : r.Prime) (hr3 : r ≠ 3) (hd : r ∣ 2 ^ a + 1) : 4 * k + 3 ≤ r := by
  have he := dvd_pow_self (2 : ℕ) hk.ne_zero
  have ha : Odd a := by obtain ⟨j,hj⟩ := he; exact ⟨j - 1, by omega⟩
  obtain ⟨q,hq,hq2,hqa,bd⟩ := root_has_order_prime ha hr hr3 hd
  have eq : 2 ^ k - 1 = a := by omega
  obtain ⟨hn,ho,hqr⟩ := order_data hq hq2 (eq ▸ hqa : q ∣ 2 ^ k - 1)
  have E := (hk.eq_one_or_self_of_dvd _ ho).resolve_left hn
  rw [E] at hqr
  have := odd_divisor_bound (hk.odd_of_ne_two hk2) (hq.odd_of_ne_two hq2) hq.one_lt hqr
  omega

private theorem exp_lower {t : ℕ} (ht : 7 ≤ t) : 2 * t ^ 2 + 2 ≤ 2 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ (2 : ℕ) n]
    have mult := Nat.mul_le_mul_right n (show 4 ≤ n by omega)
    nlinarith

/-- For large prime-square indices the only additional input here is that
2^t-1 is prime. No unproved finiteness assumption occurs in this lemma. -/
theorem prime_square_index_root {t a r : ℕ} (ht : t.Prime) (h7 : 7 ≤ t)
    (hM : (2 ^ t - 1).Prime) (ea : a + 1 = 2 ^ (t ^ 2))
    (hr : r.Prime) (hr3 : r ≠ 3) (hd : r ∣ 2 ^ a + 1) : 4 * t ^ 2 + 3 ≤ r := by
  have he := dvd_pow_self (2 : ℕ) (pow_ne_zero 2 ht.ne_zero)
  have ha : Odd a := by obtain ⟨j,hj⟩ := he; exact ⟨j - 1, by omega⟩
  obtain ⟨q,hq,hq2,hqa,bd⟩ := root_has_order_prime ha hr hr3 hd
  have eq : 2 ^ (t ^ 2) - 1 = a := by omega
  obtain ⟨hn,ho,hqr⟩ := order_data hq hq2 (eq ▸ hqa : q ∣ 2 ^ (t ^ 2) - 1)
  obtain ⟨i,hi,ei⟩ := (Nat.dvd_prime_pow ht).mp ho
  have cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases cases with h0 | h1 | h2
  · rw [h0, pow_zero] at ei
    exact (hn ei).elim
  · rw [h1, pow_one] at ei
    have u : (2 : ZMod q) ^ t = 1 := ei ▸ pow_orderOf_eq_one (2 : ZMod q)
    have me := (ZMod.natCast_eq_natCast_iff 1 (2 ^ t) q).mp (by simpa using u.symm)
    have eqM := (Nat.prime_dvd_prime_iff_eq hq hM).mp ((Nat.modEq_iff_dvd' (Nat.one_le_pow' t 1)).mp me)
    have := exp_lower h7
    omega
  · rw [h2] at ei
    rw [ei] at hqr
    have oddt := ht.odd_of_ne_two (by omega)
    have := odd_divisor_bound (oddt.pow (n := 2)) (hq.odd_of_ne_two hq2) hq.one_lt hqr
    omega

end Paired1052

namespace Paired1052

/-- A single estimate for every odd index. If k = p or p² is the only
remaining shape, growth with p already suffices for a fixed exclusion window;
no primality assumption on the Mersenne number is needed for that use. -/
theorem minFac_index_root {k a r : ℕ} (hk : Odd k) (ea : a + 1 = 2 ^ k)
    (hr : r.Prime) (hr3 : r ≠ 3) (hd : r ∣ 2 ^ a + 1) : 4 * k.minFac + 3 ≤ r := by
  have he := dvd_pow_self (2 : ℕ) hk.pos.ne'
  have ha : Odd a := by obtain ⟨j,hj⟩ := he; exact ⟨j - 1, by omega⟩
  obtain ⟨q,hq,hq2,hqa,bd⟩ := root_has_order_prime ha hr hr3 hd
  have eq : 2 ^ k - 1 = a := by omega
  obtain ⟨hn,ho,hqr⟩ := order_data hq hq2 (eq ▸ hqa : q ∣ 2 ^ k - 1)
  have pos := Nat.pos_of_dvd_of_pos ho hk.pos
  have low := Nat.minFac_le_of_dvd (show 2 ≤ orderOf (2 : ZMod q) by omega) ho
  have := odd_divisor_bound (hk.of_dvd_nat ho) (hq.odd_of_ne_two hq2) hq.one_lt hqr
  omega

/-- In particular the base prime of any odd prime-power index gives a lower
bound independently of the power and of all unitary-perfectness hypotheses. -/
theorem prime_power_index_root {p e a r : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (he : e ≠ 0)
    (ea : a + 1 = 2 ^ (p ^ e)) (hr : r.Prime) (hr3 : r ≠ 3)
    (hd : r ∣ 2 ^ a + 1) : 4 * p + 3 ≤ r := by
  simpa only [hp.pow_minFac he] using minFac_index_root ((hp.odd_of_ne_two hp2).pow (n := e)) ea hr hr3 hd

end Paired1052
