import OMAStatements.S_mo_165907
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp

/-!
The sharp constant is p^p. The formal argument proves the upper bound by
telescoping powers of the tails of absolute row averages. Since those tails
decrease, each row weight can move left to the corresponding column.

Sharpness (informal). Set u(i,i) = i^(-1/p) for i ≤ N and all other entries
to zero. The right-hand sum before the constant is H_N = ∑_{i=1}^N 1/i.
Integrating t^(-1-1/p) on [j,N+1] bounds the j-th output from below by
p (j^(-1/p) - (N+1)^(-1/p)). By the triangle inequality in finite ℓ^p,
the output norm is at least p (H_N^(1/p) - (N/(N+1))^(1/p)).
Divide by H_N^(1/p) and let N tend to infinity. The ratio of norms
tends to p, so no smaller constant works in the powered inequality.

For an infinite array with finite right side, first apply the finite result
to absolute values. Monotone convergence gives the same bound on the
limiting tails, which are consequently finite. This also proves absolute
convergence for the signed array and bounds its output by those tails.
-/

open Finset Real

-- Use the same tangent twice, first on successive tails, then on column sums.
private lemma tangent {x y p : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : 1 ≤ p) :
    x ^ p - y ^ p ≤ p * (x - y) * x ^ (p - 1) := by
  rcases hx.eq_or_lt with h | h
  · subst x
    rcases hp.eq_or_lt with e | e
    · subst p
      simp
    · rw [zero_rpow (by linarith : p ≠ 0), zero_rpow (by linarith : p - 1 ≠ 0)]
      simpa using Real.rpow_nonneg hy p
  have a := one_add_mul_self_le_rpow_one_add
    (show -1 ≤ y / x - 1 by linarith [div_nonneg hy hx]) hp
  rw [add_sub_cancel, div_rpow hy hx, le_div_iff₀ (by positivity)] at a
  have b : x ^ p = x * x ^ (p - 1) := by
    simpa using Real.rpow_add h 1 (p - 1)
  rw [b] at a ⊢
  field_simp at a
  linarith

private lemma swap (N : ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ k ∈ Icc 1 N, ∑ i ∈ Icc k N, f i k =
      ∑ i ∈ Icc 1 N, ∑ k ∈ Icc 1 i, f i k :=
  sum_comm' (by intros; simp only [mem_Icc]; omega)

theorem OMA.solution : type_of% @OMA.S_mo_165907.main := by
  intro p hp
  have h : 0 < p := by linarith
  refine ⟨p ^ p, by positivity, fun N u => ?_⟩
  let a (i : ℕ) := ∑ k ∈ Icc 1 i, |u i k|
  let b (k : ℕ) := ∑ i ∈ Icc k N, |u i k|
  let y (k : ℕ) := ∑ i ∈ Icc k N, a i / (i : ℝ)
  have ha (i) : 0 ≤ a i := by exact sum_nonneg fun _ _ => abs_nonneg _
  have hb (k) : 0 ≤ b k := by exact sum_nonneg fun _ _ => abs_nonneg _
  have hy (k) : 0 ≤ y k := sum_nonneg fun i _ => div_nonneg (ha i) (by positivity)
  have hdec : Antitone y := fun _ _ hki => sum_le_sum_of_subset_of_nonneg
    (Icc_subset_Icc hki le_rfl) fun i _ _ => div_nonneg (ha i) (by positivity)
  let D (i : ℕ) := y i ^ p - y (i+1) ^ p
  have H : ∑ k ∈ Icc 1 N, y k ^ p ≤ ∑ k ∈ Icc 1 N, p * b k * y k ^ (p-1) := by
    calc
      _ = ∑ k ∈ Icc 1 N, ∑ i ∈ Icc k N, D i := by
        refine sum_congr rfl fun k hk => ?_
        have t := sum_Icc_sub (mem_Icc.mp hk).2 (fun i => y i ^ p)
        have hz : y (N+1) = 0 := by simp [y]
        simp only [sum_sub_distrib, hz, zero_rpow h.ne', zero_sub] at t
        unfold D
        rw [sum_sub_distrib]
        linarith
      _ ≤ ∑ i ∈ Icc 1 N, ∑ k ∈ Icc 1 i, p * |u i k| * y k ^ (p-1) := by
        rw [swap N (fun i _ => D i)]
        refine sum_le_sum fun i hi => ?_
        obtain ⟨hi₁, hi₂⟩ := mem_Icc.mp hi
        have hi' : 0 < (i : ℝ) := by exact_mod_cast hi₁
        have d : y i - y (i+1) = a i / (i : ℝ) := by
          have s : Icc i N = insert i (Icc (i+1) N) := by ext; simp; omega
          unfold y
          rw [s, sum_insert (by simp)]
          ring
        have t := tangent (hy i) (hy (i+1)) hp
        rw [d] at t
        rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        calc
          _ ≤ i * (p * (a i / (i : ℝ)) * y i ^ (p-1)) := mul_le_mul_of_nonneg_left t hi'.le
          _ = p * a i * y i ^ (p-1) := by field_simp
          _ ≤ _ := by
            unfold a
            rw [mul_sum, sum_mul]
            exact sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
              (rpow_le_rpow (hy i) (hdec (mem_Icc.mp hk).2) (by linarith)) (by positivity)
      _ = _ := by
        rw [← swap N (fun i k => p * |u i k| * y k ^ (p-1))]
        simp only [b, mul_sum, sum_mul]
  have J : ∑ k ∈ Icc 1 N, (y k ^ p - (p * b k) ^ p) ≤
      ∑ k ∈ Icc 1 N, (p * y k ^ p - p * (p * b k * y k ^ (p-1))) := by
    refine sum_le_sum fun k _ => ?_
    have t := tangent (hy k) (mul_nonneg h.le (hb k)) hp
    have e : y k * y k ^ (p-1) = y k ^ p := by
      simpa using (rpow_add_of_nonneg (hy k) zero_le_one (sub_nonneg.mpr hp)).symm
    linarith [congrArg (p * ·) e]
  simp only [sum_sub_distrib, ← mul_sum, Real.mul_rpow h.le (hb _)] at J
  refine le_trans (b := ∑ k ∈ Icc 1 N, y k ^ p) ?_ (by
    change _ ≤ p ^ p * ∑ k ∈ Icc 1 N, b k ^ p
    linarith [mul_le_mul_of_nonneg_left H h.le])
  refine sum_le_sum fun k _ => rpow_le_rpow (abs_nonneg _) ?_ h.le
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_div, abs_of_nonneg (Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)
