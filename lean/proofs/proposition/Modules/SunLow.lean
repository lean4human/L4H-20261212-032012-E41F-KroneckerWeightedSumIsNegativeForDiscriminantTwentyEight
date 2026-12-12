import SunCheck
open ArithmeticFunction
namespace SunSum

theorem prefix_eq_table_of_steps (χ : ℕ → ℤ)
    (hm : ∀ a b, χ (a * b) = χ a * χ b) (G : ℕ → ℤ) (limit : ℕ)
    (hzero : G 0 = 0)
    (hstep : ∀ n < limit, G (n+1) = G n + findTwist χ (n+1)) (n : ℕ) (hn : n ≤ limit) :
    prefixSum (twist χ liouville) n = G n := by
  rw [prefix_findTwist χ hm]
  induction n with
  | zero => simpa [rangeTotal] using hzero.symm
  | succ k ih =>
    rw [rangeTotal, ih (by omega), hstep k (by omega)]

theorem checkedRange_true {f : ℕ → Bool} {start width n : ℕ}
    (h : (List.range width).all (fun i => f (start + i)) = true)
    (hstart : start ≤ n) (hend : n < start + width) :
    f n = true := by
  have hi : n - start ∈ List.range width := List.mem_range.mpr (by omega)
  have hh := List.all_eq_true.mp h _ hi
  rwa [show start + (n - start) = n by omega] at hh

theorem grouped_certificate_with_low (χ : ℕ → ℤ) {P M : ℕ} (hP : 0 < P)
    (hper : ∀ n, χ (n % P) = χ n) (hz : intervalSum χ P = 0)
    (hone : χ 1 = 1) (hm : ∀ a b, χ (a * b) = χ a * χ b)
    (G : ℕ → ℤ)
    (hl : ∀ n ≤ M.sqrt, prefixSum (twist χ liouville) n = G n)
    (hh : ∀ i ∈ Finset.Ioc 0 M.sqrt, G (M / i) = groupedStep χ P G (M / i))
    {n : ℕ} (hn : admissibleQuotient M n) :
    prefixSum (twist χ liouville) n = G n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsmall : n ≤ M.sqrt
    · exact hl n hsmall
    have hn0 : 0 < n := by omega
    have hq : ∃ a : ℕ, n = M / a := hn.resolve_left hsmall
    have hms : n ≤ M := by
      obtain ⟨a, rfl⟩ := hq
      exact Nat.div_le_self _ _
    have hp : 0 < M / n := Nat.div_pos hms hn0
    have hrec := hh (M / n)
      (Finset.mem_Ioc.mpr ⟨hp, sqrt_quotient_lt (by omega)⟩)
    rw [quotient_round_trip hn0 hq] at hrec
    rw [prefix_groupedStep χ hP hper hz hone hm hn0, hrec]
    apply groupedStep_congr
    · intro b hb
      have hroot : n.sqrt ≤ M.sqrt :=
        Nat.le_sqrt.mpr ((Nat.le_sqrt.mp (le_refl n.sqrt)).trans hms)
      exact hl b ((Finset.mem_Ioc.mp hb).2.trans hroot)
    · intro a ha
      exact ih (n / a) (Nat.div_lt_self hn0 (Finset.mem_Ioc.mp ha).1)
        (quotient_closed hn)

theorem groupedStep_eq_of_fast (χ C : ℕ → ℤ) {P : ℕ} (F : ℕ → ℤ) (N : ℕ)
    (hP : 0 < P) (hc : ∀ i < P, C i = intervalSum χ i)
    (h : F N = rangeTotal (contribution χ C P F N) N.sqrt) :
    F N = groupedStep χ P F N := by
  rw [← fastStep_eq χ C F N hP hc, fastStep_as_sum]
  exact h

end SunSum
