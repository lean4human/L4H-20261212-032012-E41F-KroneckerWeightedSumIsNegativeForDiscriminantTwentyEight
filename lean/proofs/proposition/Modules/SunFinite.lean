import SunGrouped

open scoped BigOperators
open ArithmeticFunction

namespace SunSum

theorem char_periodic (χ : ℕ → ℤ) (P : ℕ) (h : ∀ n, χ (n % P) = χ n) (n : ℕ) :
    χ (n + P) = χ n := by
  rw [← h (n + P), Nat.add_mod_right, h]

def groupedStep (χ : ℕ → ℤ) (P : ℕ) (F : ℕ → ℤ) (N : ℕ) : ℤ :=
  let s := N.sqrt
  (∑ j ∈ Finset.Ioc 0 s, χ j * χ j) -
    (∑ a ∈ Finset.Ioc 1 s, χ a * F (N / a)) -
    ∑ b ∈ Finset.Ioc 0 s,
      (intervalSum χ ((N / b) % P) - intervalSum χ ((max s (N / (b + 1))) % P)) * F b

theorem prefix_groupedStep (χ : ℕ → ℤ) {P : ℕ}
    (hP : 0 < P) (hper : ∀ n, χ (n % P) = χ n)
    (hz : intervalSum χ P = 0) (hone : χ 1 = 1)
    (hm : ∀ a b, χ (a * b) = χ a * χ b) {N : ℕ} (hN : 0 < N) :
    prefixSum (twist χ liouville) N = groupedStep χ P (prefixSum (twist χ liouville)) N := by
  rw [char_recurrence χ hone hm N]
  unfold groupedStep
  have h₁ : 1 ≤ N.sqrt := Nat.le_sqrt.mpr (by omega)
  have h₂ : N.sqrt ≤ N := Nat.sqrt_le_self N
  let F := prefixSum (twist χ liouville)
  rw [← Finset.sum_Ioc_consecutive (fun a => χ a * F (N / a)) h₁ h₂,
    grouped_tail]
  rw [sub_add_eq_sub_sub]
  congr 1
  apply Finset.sum_congr rfl
  intro b hb
  have hperiod := char_periodic χ P hper
  rw [intervalSum_mod χ hP hperiod hz (N / b),
    intervalSum_mod χ hP hperiod hz (max N.sqrt (N / (b + 1)))]

theorem groupedStep_congr (χ : ℕ → ℤ) (P N : ℕ)
    (F G : ℕ → ℤ)
    (hlo : ∀ b ∈ Finset.Ioc 0 N.sqrt, F b = G b)
    (hhi : ∀ a ∈ Finset.Ioc 1 N.sqrt, F (N / a) = G (N / a)) :
    groupedStep χ P F N = groupedStep χ P G N := by
  have hi : (∑ a ∈ Finset.Ioc 1 N.sqrt, χ a * F (N / a)) =
      ∑ a ∈ Finset.Ioc 1 N.sqrt, χ a * G (N / a) := by
    exact Finset.sum_congr rfl (fun a ha => by rw [hhi a ha])
  have lo :
      (∑ b ∈ Finset.Ioc 0 N.sqrt,
        (intervalSum χ ((N / b) % P) - intervalSum χ ((max N.sqrt (N / (b + 1))) % P)) * F b) =
      ∑ b ∈ Finset.Ioc 0 N.sqrt,
        (intervalSum χ ((N / b) % P) - intervalSum χ ((max N.sqrt (N / (b + 1))) % P)) * G b := by
    exact Finset.sum_congr rfl (fun b hb => by rw [hlo b hb])
  dsimp only [groupedStep]
  rw [hi, lo]

theorem chi28_period_zero : intervalSum chi28 28 = 0 := by decide +kernel
theorem chi11_period_zero : intervalSum chi11 11 = 0 := by decide +kernel

end SunSum
