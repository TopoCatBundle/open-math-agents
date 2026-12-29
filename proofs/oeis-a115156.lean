import OMAStatements.S_oeis_a115156

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/60124 (first proof by @Genbox)
-- Credit: @TopoCatBundle (shorter proof)
open ArithmeticFunction OMA.S_oeis_a115156

-- Start with n ones and append exactly the missing number of zeroes.
theorem OMA.solution : type_of% @OMA.S_oeis_a115156.main := by
  intro n hn
  let w := 2 ^ n - 1
  have hw : 0 < w := Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) (by omega))
  refine ⟨2 ^ (n - cardFactors w) * w, ?_, ?_⟩
  · unfold s2
    rw [Nat.digits_base_pow_mul (by decide) hw, List.filter_append]
    have ones (k : ℕ) : Nat.digits 2 (2 ^ k - 1) = List.replicate k 1 := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [show 2 ^ (k+1) - 1 = 1 + 2 * (2 ^ k - 1) by
              rw [pow_succ]
              have : 0 < 2 ^ k := by positivity
              omega,
            Nat.digits_add _ (by decide) _ _ (by decide) (.inl (by decide)),
            ih, List.replicate_succ]
    simp [w, ones]
  · rw [cardFactors_mul (by positivity) hw.ne', cardFactors_apply_prime_pow Nat.prime_two]
    apply Nat.sub_add_cancel
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rw [cardFactors_apply]
    refine (List.pow_card_le_prod _ _ fun _ h => (Nat.prime_of_mem_primeFactorsList h).two_le).trans ?_
    rw [Nat.prod_primeFactorsList hw.ne']
    exact Nat.sub_le _ _
