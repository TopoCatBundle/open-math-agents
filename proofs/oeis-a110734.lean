import OMAStatements.S_oeis_a110734
import Mathlib.Tactic.Ring

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/46356 (first disproof by @Genbox)
-- Credit: @TopoCatBundle (quotient bounds)
open Nat

private lemma bound (l : List ℕ) (h : ∀ d ∈ l, d < 10) :
    11 * ofDigits 100 l + 1 ≤ 100 ^ l.length := by
  induction l with
  | nil => decide
  | cons d l ih =>
    simp only [List.forall_mem_cons] at h
    rw [ofDigits_cons, List.length_cons, pow_succ]
    have := ih h.2
    omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a110734.main) := by
  rintro ⟨N, h⟩
  let D := 100 ^ (N+1)
  have hd : N+1 < D := Nat.lt_pow_self (by decide)
  obtain ⟨l, len, digits, dvd⟩ := h (D+1) (by omega) (by omega)
  have e : D = 10 * 10^(2*N+1) := by
    rw [← Nat.pow_succ']
    exact (pow_mul 10 2 (N+1)).symm
  have repr : Nat.digits 10 (D+1) = 1 :: (List.replicate (2*N+1) 0 ++ [1]) := by
    rw [add_comm, e, digits_add 10 (by decide) 1 _ (by decide) (.inl (by decide))]
    simpa using digits_base_pow_mul (k := 2*N+1) (b := 10) (m := 1) (by decide) (by decide)
  rw [repr] at len dvd
  simp at len
  obtain ⟨a,b,rfl,ha,hb⟩ : ∃ a b : List ℕ, l = a ++ b ∧ a.length = N+1 ∧ b.length = N+1 :=
    ⟨l.take (N+1), l.drop (N+1), (List.take_append_drop _ _).symm, by simp; omega, by simp; omega⟩
  simp only [List.forall_mem_append] at digits
  have A := bound a digits.1
  have B := bound b digits.2
  rw [ha] at A
  rw [hb] at B
  have sq : 100 * 100^(2*N+1) = D^2 := by
    unfold D
    rw [← pow_mul, ← Nat.pow_succ', mul_comm (N+1)]
    rfl
  simp [ofDigits_cons, ofDigits_append, ha, sq] at dvd
  obtain ⟨q, hq⟩ := dvd
  rw [← show D = 100 ^ (N+1) from rfl] at A B hq
  -- Multiply each comparison for q+1 by D+1, then compare coefficients.
  rcases lt_trichotomy (q+1) (D + 10 * ofDigits 100 b) with u|u|u
  all_goals
    first
    | have t := Nat.mul_le_mul_left (D+1) (Nat.add_one_le_of_lt u)
    | have t := congrArg ((D+1) * ·) u
    ring_nf at t hq
    omega