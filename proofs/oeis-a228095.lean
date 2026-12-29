import OMAStatements.S_oeis_a228095
import Mathlib

-- Source: https://oeis.org/A228095 (Zhi-Wei Sun)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/47565 (first proof by @Volkopat)
-- Credit: @TopoCatBundle (left kernel proof)
-- The earlier proof on main uses the right kernel. On the left, multiplying
-- by the character of i completes a difference of cubes in every column.
open OMA.S_oeis_a228095 Matrix

theorem OMA.solution : type_of% @OMA.S_oeis_a228095.main := by
  intro p hp h
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have cube : Function.Bijective (fun x : ZMod p => x ^ 3) := by
    refine Finite.injective_iff_bijective.mp fun x y e => ?_
    have inv (t : ZMod p) : (t ^ 3) ^ ((2 * p - 1) / 3) = t := by
      rw [← pow_mul, show 3 * ((2 * p - 1) / 3) = 2 * (p - 1) + 1 by omega,
        pow_succ, mul_comm 2, pow_mul]
      by_cases ht : t = 0
      · simp [ht]
      · rw [ZMod.pow_card_sub_one_eq_one ht, one_pow, one_mul]
    simpa only [inv] using congrArg (· ^ ((2 * p - 1) / 3)) e
  let χ := quadraticChar (ZMod p)
  let v : Fin p → ℤ := fun i => χ (i.val : ZMod p)
  have hv : v ᵥ* sunMatrix p = 0 := by
    ext j
    let y := (j.val : ZMod p)
    let e := ((ZMod.finEquiv p).toEquiv.trans (Equiv.addRight y)).trans
      ((Equiv.ofBijective _ cube).trans (Equiv.subRight (y ^ 3)))
    change ∑ i : Fin p, v i * sunMatrix p i j = 0
    rw [← quadraticChar_sum_zero (F := ZMod p) (by rw [ZMod.ringChar_zmod_n]; omega)]
    refine Fintype.sum_equiv e _ _ fun i => ?_
    have hi : ZMod.finEquiv p i = (i.val : ZMod p) := by
      cases p with
      | zero => exact absurd rfl hp.out.ne_zero
      | succ k => exact (ZMod.natCast_zmod_val (ZMod.finEquiv (k + 1) i)).symm
    change χ (i.val : ZMod p) * χ (((i.val : ℤ)^2 + 3*i.val*j.val + 3*(j.val : ℤ)^2 : ℤ) : ZMod p)
      = χ ((ZMod.finEquiv p i + y)^3 - y^3)
    rw [← map_mul, hi]
    congr 1
    dsimp [y]
    push_cast
    ring
  have he := congrFun (congrArg (fun w => w ᵥ* (sunMatrix p).adjugate) hv) ⟨1, by omega⟩
  simp [vecMul_vecMul, mul_adjugate, v, χ] at he
  exact he
