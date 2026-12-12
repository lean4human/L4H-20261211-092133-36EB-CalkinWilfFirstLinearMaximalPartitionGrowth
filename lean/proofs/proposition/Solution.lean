-- trureturing-ref: 5f1bb01d92f79c036c93b564d2a7931573620ef4
import Target
import D5.S1.Digit.DigitCapLeastCap

theorem wishpool_solution : wishpool_target_prop := by
  change ∀ radix : ℕ, 2 ≤ radix →
    D5.S1.Digit.CoonsAdjacentGrowthRefutation.exponent (radix ^ 2 - 2) radix <
      ((1 : ℝ) : EReal)
  intro radix hradix
  have hleast := D5.S1.Digit.DigitCapLeastCap.least_cap radix 2 hradix (by decide)
  have hthreshold : (((2 : ℕ) : ℝ) - 1 : ℝ) = 1 := by norm_num
  rw [hthreshold] at hleast
  apply lt_of_not_ge
  intro hlinear
  have hmem : radix ^ 2 - 2 ∈ {k : ℕ | ((1 : ℝ) : EReal) ≤
      D5.S1.Digit.CoonsAdjacentGrowthRefutation.exponent k radix} := hlinear
  have hle : radix ^ 2 - 1 ≤ radix ^ 2 - 2 := hleast.2 hmem
  have hsq : 2 ≤ radix ^ 2 := by
    rw [pow_two]
    exact hradix.trans (by simpa using
      Nat.mul_le_mul_left radix (show 1 ≤ radix by omega))
  omega
