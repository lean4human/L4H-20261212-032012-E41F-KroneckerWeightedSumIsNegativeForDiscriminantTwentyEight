import SunIntervals

open scoped BigOperators
open ArithmeticFunction

namespace SunSum

theorem quotient_fiber {N a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    N / a = b ↔ N / (b + 1) < a ∧ a ≤ N / b := by
  constructor
  · intro h
    constructor
    · apply (Nat.div_lt_iff_lt_mul (Nat.succ_pos b)).mpr
      simpa [Nat.mul_comm] using (Nat.div_lt_iff_lt_mul ha).mp (by omega : N / a < b + 1)
    · exact (Nat.le_div_iff_mul_le hb).mpr
        (by rw [← h, Nat.mul_comm]; exact Nat.div_mul_le_self N a)
  · rintro ⟨hlo, hhi⟩
    have hlt : N / a < b + 1 := (Nat.div_lt_iff_lt_mul ha).mpr
      ((Nat.div_lt_iff_lt_mul (Nat.succ_pos b)).mp hlo |>.trans_le (by rw [Nat.mul_comm]))
    have hge := (Nat.le_div_iff_mul_le ha).mpr
      (by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hb).mp hhi)
    omega

theorem grouped_tail (χ : ℕ → ℤ) (F : ℕ → ℤ) (N : ℕ) :
    (∑ a ∈ Finset.Ioc N.sqrt N, χ a * F (N / a)) =
      ∑ b ∈ Finset.Ioc 0 N.sqrt,
        (intervalSum χ (N / b) - intervalSum χ (max N.sqrt (N / (b + 1)))) * F b := by
  classical
  have hmap (a : ℕ) (ha : a ∈ Finset.Ioc N.sqrt N) : N / a ∈ Finset.Ioc 0 N.sqrt := by
    obtain ⟨ha₁, ha₂⟩ := Finset.mem_Ioc.mp ha
    have ha₀ : 0 < a := by omega
    have hl : N < (N.sqrt + 1) * (N.sqrt + 1) :=
      Nat.sqrt_lt.mp (Nat.lt_succ_self _)
    have hm := Nat.mul_le_mul_left (N.sqrt + 1) (show N.sqrt + 1 ≤ a by omega)
    exact Finset.mem_Ioc.mpr ⟨Nat.div_pos ha₂ ha₀,
      Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul ha₀).mpr (hl.trans_le hm))⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  apply Finset.sum_congr rfl
  intro b hb
  obtain ⟨hb₀, hb₁⟩ := Finset.mem_Ioc.mp hb
  have hf : (Finset.Ioc N.sqrt N).filter (fun a => N / a = b) =
      Finset.Ioc (max N.sqrt (N / (b + 1))) (N / b) := by
    ext a
    simp only [Finset.mem_Ioc, Finset.mem_filter, max_lt_iff]
    constructor
    · rintro ⟨⟨ha, _⟩, he⟩
      have hh := (quotient_fiber (by omega : 0 < a) hb₀).mp he
      omega
    · rintro ⟨⟨ha, hdiv⟩, hhi⟩
      exact ⟨⟨ha, hhi.trans (Nat.div_le_self _ _)⟩, (quotient_fiber (by omega) hb₀).mpr ⟨hdiv,hhi⟩⟩
  simp only [hf]
  have he : max N.sqrt (N / (b + 1)) ≤ N / b := max_le
    ((Nat.le_div_iff_mul_le hb₀).mpr
      ((Nat.mul_le_mul_left N.sqrt hb₁).trans (Nat.le_sqrt.mp le_rfl)))
    (Nat.div_le_div_left (Nat.le_succ b) hb₀)
  have hh := Finset.sum_Ioc_consecutive χ (Nat.zero_le (max N.sqrt (N / (b + 1)))) he
  have hc : ∑ i ∈ Finset.Ioc (max N.sqrt (N / (b + 1))) (N / b), χ i =
      intervalSum χ (N / b) - intervalSum χ (max N.sqrt (N / (b + 1))) := by
    unfold intervalSum
    omega
  rw [← hc, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  obtain ⟨hl, hh⟩ := Finset.mem_Ioc.mp ha
  have hquot := (quotient_fiber (by omega : 0 < a) hb₀).2
    ⟨(le_max_right _ _).trans_lt hl, hh⟩
  rw [hquot]

end SunSum
