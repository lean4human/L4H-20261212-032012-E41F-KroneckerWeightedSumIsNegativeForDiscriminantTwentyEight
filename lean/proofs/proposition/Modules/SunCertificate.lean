import SunFinite

open scoped BigOperators
open ArithmeticFunction

namespace SunSum

def certificateGet (M : ℕ) (lo hi : Array ℤ) (n : ℕ) : ℤ :=
  if n ≤ M.sqrt then lo[n]?.getD 0 else hi[M / n]?.getD 0

def admissibleQuotient (M n : ℕ) : Prop :=
  n ≤ M.sqrt ∨ ∃ a : ℕ, n = M / a

theorem quotient_closed {M n a : ℕ} (hn : admissibleQuotient M n) :
    admissibleQuotient M (n / a) := by
  rcases hn with h | ⟨u, rfl⟩
  · exact Or.inl ((Nat.div_le_self _ _).trans h)
  · exact Or.inr ⟨u * a, Nat.div_div_eq_div_mul _ _ _⟩

theorem quotient_round_trip {M n : ℕ} (hn : 0 < n)
    (h : ∃ a : ℕ, n = M / a) : M / (M / n) = n := by
  obtain ⟨a, ha⟩ := h
  by_cases h0 : a = 0
  · simp [h0] at ha
    omega
  have ha0 : 0 < a := Nat.pos_of_ne_zero h0
  have haM : a ≤ M := by
    by_contra! hh
    have : M / a = 0 := Nat.div_eq_of_lt hh
    omega
  have hac : a ≤ M / (M / a) := (block_bounds ha0 haM).1
  have hb := quotient_constant ha0 haM hac le_rfl
  simpa only [ha] using hb

theorem sqrt_quotient_lt {M n : ℕ} (h : M.sqrt < n) :
    M / n ≤ M.sqrt := by
  have hn0 : 0 < n := by omega
  have hl : M < (M.sqrt + 1) * (M.sqrt + 1) :=
    Nat.sqrt_lt.mp (Nat.lt_succ_self _)
  have hm := Nat.mul_le_mul_left (M.sqrt + 1) (show M.sqrt + 1 ≤ n by omega)
  exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hn0).mpr (hl.trans_le hm))

theorem grouped_certificate (χ : ℕ → ℤ) {P M : ℕ} (hP : 0 < P)
    (hper : ∀ n, χ (n % P) = χ n) (hz : intervalSum χ P = 0)
    (hone : χ 1 = 1) (hm : ∀ a b, χ (a * b) = χ a * χ b)
    (G : ℕ → ℤ) (h0 : G 0 = 0) (h1 : G 1 = 1)
    (hl : ∀ n ∈ Finset.Ioc 0 M.sqrt, G n = groupedStep χ P G n)
    (hh : ∀ i ∈ Finset.Ioc 0 M.sqrt, G (M / i) = groupedStep χ P G (M / i))
    {n : ℕ} (hn : admissibleQuotient M n) :
    prefixSum (twist χ liouville) n = G n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hzero : n = 0
    · simp [hzero, prefixSum, h0]
    by_cases hunit : n = 1
    · subst n
      simp [prefixSum, Nat.Ioc_succ_singleton, twist, liouville_apply_one, hone, h1]
    have hn0 : 0 < n := Nat.pos_of_ne_zero hzero
    have hnot : 1 < n := by omega
    have hrec : G n = groupedStep χ P G n := by
      rcases hn with hn | hn
      · exact hl n (Finset.mem_Ioc.mpr ⟨hn0, hn⟩)
      · by_cases hsmall : n ≤ M.sqrt
        · exact hl n (Finset.mem_Ioc.mpr ⟨hn0, hsmall⟩)
        · have hp : 0 < M / n := by
            obtain ⟨u, rfl⟩ := hn
            exact Nat.div_pos (Nat.div_le_self _ _) hn0
          have hq := hh (M / n) (Finset.mem_Ioc.mpr ⟨hp, sqrt_quotient_lt (by omega)⟩)
          simpa only [quotient_round_trip hn0 hn] using hq
    rw [prefix_groupedStep χ hP hper hz hone hm hn0, hrec]
    apply groupedStep_congr
    · intro b hb
      have hms : n ≤ M := by
        rcases hn with hn | ⟨a, rfl⟩
        · exact hn.trans (Nat.sqrt_le_self _)
        · exact Nat.div_le_self _ _
      have hb₁ := (Finset.mem_Ioc.mp hb).2
      have hroot : n.sqrt ≤ M.sqrt :=
        Nat.le_sqrt.mpr ((Nat.le_sqrt.mp (le_refl n.sqrt)).trans hms)
      exact ih b (hb₁.trans_lt (Nat.sqrt_lt_self hnot)) (Or.inl (hb₁.trans hroot))
    · intro a ha
      exact ih (n / a) (Nat.div_lt_self hn0 (Finset.mem_Ioc.mp ha).1) (quotient_closed hn)

end SunSum
