import SunLow
import Mathlib.Tactic.IntervalCases

open scoped BigOperators
open ArithmeticFunction

namespace SunSum

theorem groupedStep_congr_on_support (χ : ℕ → ℤ) (P N : ℕ)
    (F G : ℕ → ℤ)
    (hlo : ∀ b ∈ Finset.Ioc 0 N.sqrt, F b = G b)
    (hhi : ∀ a ∈ Finset.Ioc 1 N.sqrt, χ a ≠ 0 → F (N / a) = G (N / a)) :
    groupedStep χ P F N = groupedStep χ P G N := by
  have hi : (∑ a ∈ Finset.Ioc 1 N.sqrt, χ a * F (N / a)) =
      ∑ a ∈ Finset.Ioc 1 N.sqrt, χ a * G (N / a) := by
    apply Finset.sum_congr rfl
    intro a ha
    by_cases h : χ a = 0
    · simp [h]
    · rw [hhi a ha h]
  have lo :
      (∑ b ∈ Finset.Ioc 0 N.sqrt,
        (intervalSum χ ((N / b) % P) - intervalSum χ ((max N.sqrt (N / (b + 1))) % P)) * F b) =
      ∑ b ∈ Finset.Ioc 0 N.sqrt,
        (intervalSum χ ((N / b) % P) - intervalSum χ ((max N.sqrt (N / (b + 1))) % P)) * G b := by
    apply Finset.sum_congr rfl
    intro b hb
    rw [hlo b hb]
  dsimp only [groupedStep]
  rw [hi, lo]

def supportedQuotient (χ : ℕ → ℤ) (M n : ℕ) : Prop :=
  n ≤ M.sqrt ∨ ∃ a, χ a ≠ 0 ∧ n = M / a

theorem supported_certificate (χ : ℕ → ℤ) {P M : ℕ} (hP : 0 < P)
    (hper : ∀ n, χ (n % P) = χ n) (hz : intervalSum χ P = 0)
    (hone : χ 1 = 1) (hm : ∀ a b, χ (a * b) = χ a * χ b)
    (G : ℕ → ℤ)
    (hl : ∀ n ≤ M.sqrt, prefixSum (twist χ liouville) n = G n)
    (hh : ∀ i ∈ Finset.Ioc 0 M.sqrt, χ i ≠ 0 → G (M / i) = groupedStep χ P G (M / i))
    {n : ℕ} (hn : supportedQuotient χ M n) :
    prefixSum (twist χ liouville) n = G n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsmall : n ≤ M.sqrt
    · exact hl n hsmall
    have hn0 : 0 < n := by omega
    obtain ⟨a, hχa, ha⟩ := hn.resolve_left hsmall
    have ha0 : 0 < a := by
      by_contra! h
      simp [show a = 0 by omega] at ha
      omega
    have haM : a ≤ M := Nat.le_of_not_gt (fun h => hn0.ne' (ha.trans (Nat.div_eq_of_lt h)))
    have hav : a ≤ M / n := by
      rw [ha]
      exact (block_bounds ha0 haM).1
    have hams := hav.trans (sqrt_quotient_lt (by omega : M.sqrt < n))
    have hrec := hh a (Finset.mem_Ioc.mpr ⟨ha0, hams⟩) hχa
    rw [← ha] at hrec
    rw [prefix_groupedStep χ hP hper hz hone hm hn0, hrec]
    apply groupedStep_congr_on_support
    · intro b hb
      have hms : n ≤ M := ha.trans_le (Nat.div_le_self _ _)
      have hroot : n.sqrt ≤ M.sqrt := Nat.le_sqrt.mpr
        ((Nat.le_sqrt.mp (le_refl n.sqrt)).trans hms)
      exact hl b ((Finset.mem_Ioc.mp hb).2.trans hroot)
    · intro b hb hχb
      apply ih (n / b) (Nat.div_lt_self hn0 (Finset.mem_Ioc.mp hb).1)
      exact Or.inr ⟨a * b, by rw [hm]; exact mul_ne_zero hχa hχb,
        by rw [ha, Nat.div_div_eq_div_mul]⟩

def contributionSparse (χ C : ℕ → ℤ) (P : ℕ) (F : ℕ → ℤ) (N s i : ℕ) : ℤ :=
  let hi := N / i
  let low := max s (N / (i + 1))
  let c := χ i
  let delta := C (hi % P) - C (low % P)
  c * c - (if i = 1 ∨ c = 0 then 0 else c * F hi) -
    (if delta = 0 then 0 else delta * F i)

theorem contributionSparse_eq (χ C : ℕ → ℤ) (P : ℕ) (F : ℕ → ℤ) (N i : ℕ) :
    contributionSparse χ C P F N N.sqrt i = contribution χ C P F N i := by
  let delta := C ((N / i) % P) - C ((max N.sqrt (N / (i + 1))) % P)
  have ht : (if delta = 0 then 0 else delta * F i) = delta * F i := by
    split
    · rename_i hd
      rw [hd, zero_mul]
    · rfl
  have hh : (if i = 1 ∨ χ i = 0 then 0 else χ i * F (N / i)) =
      (if i = 1 then 0 else χ i * F (N / i)) := by
    by_cases h₁ : i = 1 <;> by_cases h₂ : χ i = 0 <;> simp [h₁, h₂]
  change χ i * χ i - _ - (if delta = 0 then 0 else delta * F i) =
    χ i * χ i - _ - delta * F i
  rw [ht, hh]

theorem groupedStep_eq_of_sparse (χ C : ℕ → ℤ) {P : ℕ} (F : ℕ → ℤ) (N s : ℕ)
    (hP : 0 < P) (hc : ∀ i < P, C i = intervalSum χ i) (hs : N.sqrt = s)
    (h : F N = rangeTotal (contributionSparse χ C P F N s) s) :
    F N = groupedStep χ P F N := by
  apply groupedStep_eq_of_fast χ C F N hP hc
  subst s
  have he : contributionSparse χ C P F N N.sqrt = contribution χ C P F N :=
    funext (contributionSparse_eq χ C P F N)
  rwa [he] at h

end SunSum
