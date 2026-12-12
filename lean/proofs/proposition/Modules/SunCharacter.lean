import Mathlib.NumberTheory.ArithmeticFunction.Liouville
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped BigOperators
open ArithmeticFunction

namespace SunSum

def chi28 (n : ℕ) : ℤ :=
  if n % 28 ∈ ({1, 3, 9, 19, 25, 27} : Finset ℕ) then 1
  else if n % 28 ∈ ({5, 11, 13, 15, 17, 23} : Finset ℕ) then -1 else 0

def chi11 (n : ℕ) : ℤ :=
  if n % 11 = 0 then 0
  else if n % 11 ∈ ({1, 3, 4, 5, 9} : Finset ℕ) then 1 else -1

theorem chi28_mod (n : ℕ) : chi28 (n % 28) = chi28 n := by
  simp [chi28]

theorem chi11_mod (n : ℕ) : chi11 (n % 11) = chi11 n := by
  simp [chi11]

theorem chi28_mul (a b : ℕ) : chi28 (a * b) = chi28 a * chi28 b := by
  have h : ∀ i j : Fin 28, chi28 (i.val * j.val) = chi28 i.val * chi28 j.val := by
    decide +kernel
  simpa only [← chi28_mod (a * b), Nat.mul_mod a b 28, chi28_mod] using
    h ⟨a % 28, Nat.mod_lt _ (by decide)⟩ ⟨b % 28, Nat.mod_lt _ (by decide)⟩

theorem chi11_mul (a b : ℕ) : chi11 (a * b) = chi11 a * chi11 b := by
  have h : ∀ i j : Fin 11, chi11 (i.val * j.val) = chi11 i.val * chi11 j.val := by
    decide +kernel
  simpa only [← chi11_mod (a * b), Nat.mul_mod a b 11, chi11_mod] using
    h ⟨a % 11, Nat.mod_lt _ (by decide)⟩ ⟨b % 11, Nat.mod_lt _ (by decide)⟩

theorem sum_alternating (k : ℕ) :
    (∑ i ∈ Finset.range (k + 1), (-1 : ℤ) ^ i) = if Even k then 1 else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.even_or_odd k with h | h
    · have hk : Odd (k + 1) := h.add_odd odd_one
      simp [h, hk.neg_one_pow, Nat.not_even_iff_odd.mpr hk]
    · have hk : Even (k + 1) := h.add_odd odd_one
      simp [Nat.not_even_iff_odd.mpr h, hk, hk.neg_one_pow]

theorem liouville_prime_power_sum {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (∑ d ∈ (p ^ k).divisors, liouville d) = if Even k then 1 else 0 := by
  rw [Nat.divisors_prime_pow hp, Finset.sum_map, ← sum_alternating]
  apply Finset.sum_congr rfl
  intro i hi
  change liouville (p ^ i) = _
  rw [liouville_apply (pow_ne_zero _ hp.ne_zero), cardFactors_apply_prime_pow hp]

theorem negative_sign (n k : ℕ) (h : k ≤ n) :
    (-1 : ℤ) ^ (n - k) = (-1 : ℤ) ^ n * (-1 : ℤ) ^ k := by
  have hpow : (-1 : ℤ) ^ k * (-1 : ℤ) ^ k = 1 := by
    rw [← mul_pow]
    norm_num
  calc
    _ = ((-1 : ℤ) ^ (n-k)) * 1 := by rw [mul_one]
    _ = (-1 : ℤ) ^ n * (-1 : ℤ) ^ k := by
      calc
        _ = (-1 : ℤ) ^ (n-k) * ((-1 : ℤ) ^ k * (-1 : ℤ) ^ k) :=
          congrArg (fun z => (-1 : ℤ) ^ (n-k) * z) hpow.symm
        _ = (-1 : ℤ) ^ n * (-1 : ℤ) ^ k := by
          rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel h]

theorem cardFactors_le_arg {n : ℕ} (hn : n ≠ 0) : cardFactors n ≤ n := by
  have hp : ∀ p ∈ n.primeFactorsList, 2 ≤ p := fun p h =>
    (Nat.prime_of_mem_primeFactorsList h).two_le
  suffices h : ∀ f : List ℕ, (∀ p ∈ f, 2 ≤ p) → f.length + 1 ≤ f.prod by
    have hh := h n.primeFactorsList hp
    rw [Nat.prod_primeFactorsList hn] at hh
    rw [cardFactors_apply]
    omega
  intro f
  induction f with
  | nil => simp
  | cons p ps ih =>
    intro h
    have hp := h p (by simp)
    have hm := ih (fun q hq => h q (by simp [hq]))
    have hh := Nat.mul_le_mul hp hm
    simp only [List.length_cons, List.prod_cons] at *
    omega

def squareFlag : ArithmeticFunction ℤ where
  toFun n := if n ≠ 0 ∧ IsSquare n then 1 else 0
  map_zero' := by simp

theorem squareFlag_mult : squareFlag.IsMultiplicative := by
  constructor
  · simpa [squareFlag] using (isSquare_one : IsSquare (1 : ℕ))
  · intro m n hc
    by_cases hm : m = 0
    · simp [hm]
    by_cases hn : n = 0
    · simp [hn]
    have hs : IsSquare (m * n) ↔ IsSquare m ∧ IsSquare n := by
      constructor
      · intro h
        simp only [Nat.isSquare_iff_even_factorization] at h ⊢
        constructor
        · intro p hp
          specialize h p hp
          rw [Nat.factorization_mul hm hn, Finsupp.add_apply] at h
          by_cases hd : p ∣ m
          · have hn' : ¬ p ∣ n := fun he => hp.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hd he)
            simpa [Nat.factorization_eq_zero_of_not_dvd hn'] using h
          · simp [Nat.factorization_eq_zero_of_not_dvd hd]
        · intro p hp
          specialize h p hp
          rw [Nat.factorization_mul hm hn, Finsupp.add_apply] at h
          by_cases hd : p ∣ n
          · have hm' : ¬ p ∣ m := fun he => hp.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd he hd)
            simpa [Nat.factorization_eq_zero_of_not_dvd hm'] using h
          · simp [Nat.factorization_eq_zero_of_not_dvd hd]
      · rintro ⟨h₁, h₂⟩
        exact h₁.mul h₂
    by_cases h₁ : IsSquare m <;> by_cases h₂ : IsSquare n <;>
      simp [squareFlag, hm, hn, mul_ne_zero hm hn, hs, h₁, h₂]

theorem liouville_zeta_eq_squareFlag :
    (liouville * (zeta : ArithmeticFunction ℤ)) = squareFlag := by
  apply (IsMultiplicative.eq_iff_eq_on_prime_powers _
    (isMultiplicative_liouville.mul isMultiplicative_zeta.natCast) _ squareFlag_mult).2
  intro p k hp
  rw [coe_mul_zeta_apply, liouville_prime_power_sum hp]
  have hs : IsSquare (p ^ k) ↔ Even k := by
    constructor
    · intro h
      have hh := (Nat.isSquare_iff_even_factorization.mp h) p hp
      rwa [Nat.factorization_pow_self hp] at hh
    · intro h
      exact h.isSquare_pow p
  simp [squareFlag, hp.ne_zero, hs]

end SunSum
