import Mathlib.NumberTheory.Multiplicity
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Factorization.Basic

/-!
A partial result for the powerful-part step of Erdős 1052.  This is not a
proof of the step's uniform bound, nor of finiteness of unitary perfect numbers.
-/

namespace Seed1052

/-- Exact odd-prime valuation of the seed. Primality and divisibility suffice;
no unitary-perfectness assumption is needed. -/
theorem seed_val {a p : ℕ} (ha : a ≠ 0) (hp : p.Prime) (hp2 : p ≠ 2)
    (hz : p ∣ 2 ^ a + 1) :
    padicValNat p (2 ^ a + 1) = padicValNat p (2 ^ (p - 1) - 1) + padicValNat p a := by
  let : Fact p.Prime := ⟨hp⟩
  have hgt : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm hp2)
  have nd2 : ¬ p ∣ 2 := fun h => (Nat.not_le_of_gt hgt) (Nat.le_of_dvd (by decide) h)
  have ndpow (k : ℕ) : ¬ p ∣ 2 ^ k := fun h => nd2 (hp.dvd_of_dvd_pow h)
  have ho : Odd p := hp.odd_of_ne_two hp2
  have hm : p - 1 ≠ 0 := by omega
  have he : a * 2 ≠ 0 := Nat.mul_ne_zero ha (by decide)
  have hA : 1 < (2 : ℕ) ^ a := one_lt_pow₀ (by decide) ha
  have hB : 1 < (2 : ℕ) ^ (p - 1) := one_lt_pow₀ (by decide) hm
  have hC : 1 < (2 : ℕ) ^ (a * 2) := one_lt_pow₀ (by decide) he
  have hf : p ∣ 2 ^ (p - 1) - 1 := Nat.dvd_of_mod_eq_zero
    (Nat.pow_card_sub_one_sub_one_mod_card hp (hp.coprime_iff_not_dvd.mpr nd2).symm)
  have hfac : 2 ^ (a * 2) - 1 = (2 ^ a + 1) * (2 ^ a - 1) := by
    simpa only [pow_mul, one_pow] using Nat.pow_two_sub_pow_two (2 ^ a) 1
  have hd : p ∣ 2 ^ (a * 2) - 1 := hfac ▸ dvd_mul_of_dvd_left hz _
  have ndm : ¬ p ∣ 2 ^ a - 1 := by
    intro h
    have hdiff := Nat.dvd_sub hz h
    have E : (2 ^ a + 1) - (2 ^ a - 1) = 2 := by omega
    exact nd2 (E ▸ hdiff)
  have ed : padicValNat p (2 ^ (a * 2) - 1) = padicValNat p (2 ^ a + 1) := by
    rw [hfac, padicValNat.mul (by omega) (by omega), padicValNat.eq_zero_of_not_dvd ndm, add_zero]
  have ndpred : ¬ p ∣ p - 1 := fun h => (show ¬p ≤ p - 1 by omega) (Nat.le_of_dvd (by omega) h)
  have T := padicValNat.pow_sub_pow ho hC hd (ndpow (a * 2)) hm
  have U := padicValNat.pow_sub_pow ho hB hf (ndpow (p - 1)) he
  simp only [one_pow, ← pow_mul] at T U
  rw [ed, padicValNat.eq_zero_of_not_dvd ndpred, add_zero] at T
  rw [padicValNat.mul ha (by decide), padicValNat.eq_zero_of_not_dvd nd2, add_zero] at U
  rw [Nat.mul_comm (p - 1) (a * 2)] at U
  exact T.symm.trans U

/-- A repeated prime in the seed is explained by the exponent or by a
base-two Wieferich congruence, and either obstruction suffices. -/
theorem square_dvd_seed_iff {a p : ℕ} (ha : a ≠ 0) (hp : p.Prime) (hp2 : p ≠ 2)
    (hz : p ∣ 2 ^ a + 1) :
    p ^ 2 ∣ 2 ^ a + 1 ↔ p ∣ a ∨ p ^ 2 ∣ 2 ^ (p - 1) - 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hgt : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm hp2)
  have nd2 : ¬ p ∣ 2 := fun h => (Nat.not_le_of_gt hgt) (Nat.le_of_dvd (by decide) h)
  have hf : p ∣ 2 ^ (p - 1) - 1 := Nat.dvd_of_mod_eq_zero
    (Nat.pow_card_sub_one_sub_one_mod_card hp (hp.coprime_iff_not_dvd.mpr nd2).symm)
  have hb : 1 < (2 : ℕ) ^ (p - 1) := one_lt_pow₀ (by decide) (by omega)
  have hb' : 2 ^ (p - 1) - 1 ≠ 0 := by omega
  have hf' : 1 ≤ padicValNat p (2 ^ (p - 1) - 1) :=
    (padicValNat_dvd_iff_le hb').mp (by simpa only [pow_one] using hf)
  have hpa : p ∣ a ↔ 1 ≤ padicValNat p a := by
    simpa only [pow_one] using (padicValNat_dvd_iff_le (p := p) (n := 1) ha)
  rw [padicValNat_dvd_iff_le (Nat.succ_ne_zero _), seed_val ha hp hp2 hz,
    hpa, padicValNat_dvd_iff_le hb']
  omega

end Seed1052

namespace Seed1052

/-- Primes whose whole prime-power components form the powerful part of z. -/
def repeatSupport (z : ℕ) : Finset ℕ := z.primeFactors.filter fun p => z.factorization p ≠ 1

def powerfulPart (z : ℕ) : ℕ := ∏ p ∈ repeatSupport z, p ^ z.factorization p

/-- The exceptional contribution is the full Fermat valuation for Wieferich
primes, not the (potentially larger) valuation of the seed. -/
def exceptionalExponent (p : ℕ) : ℕ :=
  let w := (2 ^ (p - 1) - 1).factorization p
  if 2 ≤ w then w else 0

def exceptionalPart (z : ℕ) : ℕ := ∏ p ∈ repeatSupport z, p ^ exceptionalExponent p

/-- With D = gcd(a, 2^a+1), P the powerful part of the seed, and W the
exceptional part, the two divisibilities D W ∣ P ∣ D² W hold for every a > 0.
Thus it is enough, and also necessary, to bound D and W on admissible exponents. -/
theorem powerful_part_sandwich {a : ℕ} (ha : a ≠ 0) :
    let z := 2 ^ a + 1
    let D := a.gcd z
    D * exceptionalPart z ∣ powerfulPart z ∧ powerfulPart z ∣ D ^ 2 * exceptionalPart z := by
  let z := 2 ^ a + 1
  let D := a.gcd z
  let R := repeatSupport z
  let w := fun p : ℕ => (2 ^ (p - 1) - 1).factorization p
  have hz : z ≠ 0 := Nat.succ_ne_zero _
  have hD : D ≠ 0 := Nat.gcd_ne_zero_left ha
  have hnot2 : ¬ 2 ∣ z := by
    dsimp [z]
    have := dvd_pow_self (2 : ℕ) ha
    omega
  have vals (p : ℕ) (h : p ∈ z.primeFactors) :
      0 < w p ∧ z.factorization p = w p + a.factorization p := by
    have hp := Nat.prime_of_mem_primeFactors h
    have hd := Nat.dvd_of_mem_primeFactors h
    have hp2 : p ≠ 2 := fun he => hnot2 (he ▸ hd)
    have hgt := lt_of_le_of_ne hp.two_le (Ne.symm hp2)
    have nd2 : ¬ p ∣ 2 := fun e => (Nat.not_le_of_gt hgt) (Nat.le_of_dvd (by decide) e)
    have hb : 1 < (2 : ℕ) ^ (p - 1) := one_lt_pow₀ (by decide) (by omega)
    have hf : p ∣ 2 ^ (p - 1) - 1 := Nat.dvd_of_mod_eq_zero
      (Nat.pow_card_sub_one_sub_one_mod_card hp (hp.coprime_iff_not_dvd.mpr nd2).symm)
    refine ⟨hp.factorization_pos_of_dvd (by omega) hf, ?_⟩
    simpa only [w, z, Nat.factorization_def _ hp] using seed_val ha hp hp2 hd
  have hs : D.primeFactors ⊆ R := by
    intro p h
    have e := Nat.dvd_of_mem_primeFactors h
    have hp := Nat.prime_of_mem_primeFactors h
    have e1 := hp.factorization_pos_of_dvd ha (e.trans (Nat.gcd_dvd_left a z))
    have e2 : p ∈ z.primeFactors := hp.mem_primeFactors (e.trans (Nat.gcd_dvd_right a z)) hz
    obtain ⟨h1,h2⟩ := vals p e2
    exact Finset.mem_filter.mpr ⟨e2, by omega⟩
  have hdprod : (∏ p ∈ R, p ^ a.factorization p) = D := calc
    _ = ∏ p ∈ R, p ^ D.factorization p := by
      apply Finset.prod_congr rfl
      intro p h
      have eqn := (vals p (Finset.mem_filter.mp h).1).2
      have le : a.factorization p ≤ z.factorization p := by omega
      rw [show D = a.gcd z from rfl, Nat.factorization_gcd ha hz, Finsupp.inf_apply, inf_eq_left.mpr le]
    _ = ∏ p ∈ D.primeFactors, p ^ D.factorization p := by
      symm
      apply Finset.prod_subset hs
      intro p _ h
      rw [show D.factorization p = 0 from Finsupp.notMem_support_iff.mp h, pow_zero]
    _ = D := (Nat.prod_primeFactors_pow_factorization hD).symm
  have powers (p : ℕ) (h : p ∈ R) :
      a.factorization p + exceptionalExponent p ≤ z.factorization p ∧
      z.factorization p ≤ a.factorization p * 2 + exceptionalExponent p := by
    obtain ⟨hp, hn⟩ := Finset.mem_filter.mp h
    obtain ⟨h1,h2⟩ := vals p hp
    change a.factorization p + (if 2 ≤ w p then w p else 0) ≤ z.factorization p ∧ _
    change _ ∧ z.factorization p ≤ a.factorization p * 2 + (if 2 ≤ w p then w p else 0)
    split <;> omega
  change D * (∏ p ∈ R, p ^ exceptionalExponent p) ∣ (∏ p ∈ R, p ^ z.factorization p) ∧
    (∏ p ∈ R, p ^ z.factorization p) ∣ D ^ 2 * (∏ p ∈ R, p ^ exceptionalExponent p)
  rw [← hdprod, ← Finset.prod_pow]
  constructor
  · rw [← Finset.prod_mul_distrib]
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    rw [← pow_add]
    exact pow_dvd_pow p (powers p hp).1
  · rw [← Finset.prod_mul_distrib]
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    rw [← pow_mul, ← pow_add]
    exact pow_dvd_pow p (powers p hp).2

end Seed1052
