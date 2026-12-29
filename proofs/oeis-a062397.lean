import OMAStatements.S_oeis_a062397

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/23019 (first Lean proof by @xor2k)
-- Credit: @TopoCatBundle (unit group proof)
-- Marco Ripà's observation. Earlier shortenings in #42473, #68721 and #120512.
open Nat

theorem OMA.solution : type_of% @OMA.S_oeis_a062397.main := by
  rintro n ⟨m, k, hk, h⟩
  unfold OMA.S_oeis_a062397.a at h
  have small : ¬ (2 ∣ k ∨ k = 3) := by
    have e := congrArg (Nat.cast : ℕ → ZMod 9) h
    push_cast at e
    rw [show (10 : ZMod 9) = 1 from rfl, one_pow] at e
    rintro (⟨t, rfl⟩ | rfl)
    · rw [mul_comm, pow_mul] at e
      exact (by decide : ∀ z : ZMod 9, 1+1 ≠ z^2) _ e
    · exact (by decide : ∀ z : ZMod 9, 1+1 ≠ z^3) _ e
  have hm : 1 < m := by
    rcases m with _ | _ | m <;> simp [show k ≠ 0 by omega] at h ⊢
  have hl : 2^n ≤ m-1 := by
    apply le_of_dvd (by omega)
    rw [← modEq_iff_dvd' hm.le, ← ZMod.natCast_eq_natCast_iff, Nat.cast_one]
    have e : (m : ZMod (2^n)) ^ k = 1 := by
      rw [← Nat.cast_pow, ← h, Nat.cast_add, Nat.cast_one,
        (ZMod.natCast_eq_zero_iff _ _).mpr (pow_dvd_pow_of_dvd (by decide : 2 ∣ 10) n), zero_add]
    obtain ⟨u, hu⟩ := IsUnit.of_pow_eq_one e (by omega)
    have g : (2^n).totient.Coprime k := by
      cases n with
      | zero => simp
      | succ n =>
        rw [totient_prime_pow_succ prime_two, show 2-1=1 by rfl, mul_one]
        exact (coprime_two_left.mpr (by rw [odd_iff]; omega)).pow_left _
    have t := pow_gcd_eq_one.mpr ⟨ZMod.pow_totient u, show u^k = 1 by
      apply Units.ext
      simpa [hu] using e⟩
    rw [g.gcd_eq_one, pow_one] at t
    rw [← hu, t, Units.val_one]
  have h₁ : 10 ^ n < m ^ 4 := by
    calc
      _ ≤ (2 ^ 4) ^ n := Nat.pow_le_pow_left (by decide) _
      _ = (2 ^ n) ^ 4 := pow_right_comm _ _ _
      _ < _ := Nat.pow_lt_pow_left (by omega) (by decide)
  have := Nat.pow_lt_pow_right hm (show 4 < k by omega)
  omega