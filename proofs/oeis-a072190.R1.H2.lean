import OMAReductions.R_oeis_a072190_R1

-- Compare the corrections with the reciprocal squares and sum the logarithms.
-- Credit: @abel314

theorem OMA.solution : OMA.R_oeis_a072190_R1.H2 := by
  let correction (p : Nat.Primes) : ℝ := 1 / ((p : ℝ) * ((p : ℝ) - 1))
  have two (p : Nat.Primes) : (2 : ℝ) ≤ (p : ℝ) := by
    exact_mod_cast p.property.two_le
  have positive (p : Nat.Primes) : 0 < (p : ℝ) * ((p : ℝ) - 1) :=
    mul_pos (by linarith [two p]) (by linarith [two p])
  have summableCorrection : Summable correction := by
    have majorant : Summable (fun n : ℕ => 2 * ((n : ℝ) ^ 2)⁻¹) :=
      (Real.summable_nat_pow_inv.mpr (by decide : 1 < 2)).mul_left 2
    refine (majorant.subtype {p : ℕ | p.Prime}).of_nonneg_of_le
      (fun p => (div_pos one_pos (positive p)).le) ?_
    intro p
    change 1 / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 2 * ((p : ℝ) ^ 2)⁻¹
    rw [← div_eq_mul_inv]
    apply (div_le_div_iff₀ (positive p) (by nlinarith [two p, sq_nonneg ((p : ℝ) - 2)])).mpr
    nlinarith [two p, mul_nonneg (show 0 ≤ (p : ℝ) by linarith [two p])
      (show 0 ≤ (p : ℝ) - 2 by linarith [two p])]
  change 0 < ∏' p : Nat.Primes, (1 - correction p)
  have factors (p : Nat.Primes) : 0 < 1 - correction p := by
    apply sub_pos.mpr
    change 1 / ((p : ℝ) * ((p : ℝ) - 1)) < 1
    apply (div_lt_iff₀ (positive p)).mpr
    nlinarith [two p, sq_nonneg ((p : ℝ) - 2)]
  have logarithms : Summable (fun p => Real.log (1 - correction p)) := by
    simpa only [sub_eq_add_neg] using Real.summable_log_one_add_of_summable summableCorrection.neg
  rw [← Real.rexp_tsum_eq_tprod factors logarithms]
  exact Real.exp_pos _
