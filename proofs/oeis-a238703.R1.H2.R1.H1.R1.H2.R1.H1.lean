import OMAReductions.R_oeis_a238703_R1_H2_R1_H1_R1_H2_R1

-- Credit: @TopoCatBundle
-- Source: Zhi-Wei Sun, OEIS A238703. Write n = m*q + r.
-- Each row covers the possible ratios r/m by intervals [1/k, 2/k).
-- Inside such an interval the required floor is the prime k*q + 1.
set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_oeis_a238703_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro n m hlo hhi hm _ hcop _ h4 hnp h11 hsmall
  have hpos : 0 < n % m := by
    by_contra! h
    have hd := Nat.dvd_of_mod_eq_zero (show n % m = 0 by omega)
    have hgm : m ∣ Nat.gcd m n := Nat.dvd_gcd (dvd_refl _) hd
    rw [hcop.gcd_eq_one] at hgm
    have := Nat.dvd_one.mp hgm
    omega
  have hm150 : m ≤ 150 := by
    have := (Nat.le_div_iff_mul_le (show 0 < m by omega)).mp h4
    omega
  have he := Nat.div_add_mod n m
  generalize n / m = q at h4 hnp h11 he
  generalize n % m = r at hsmall hpos he
  by_contra hnone
  have step (k : ℕ) (hk : 0 < k) (hk' : k ≤ 158) (hp : (k * q + 1).Prime)
      (hu : k * r < 2 * m) : k * r < m := by
    by_contra! hl
    apply hnone
    refine ⟨k, hk, by omega, ?_⟩
    have eq : k * n / m = k * q + 1 := by
      have heq : k * n = k * q * m + k * r := by rw [← he]; ring
      apply Nat.div_eq_of_lt_le
      · rw [heq, Nat.add_mul, one_mul]
        omega
      · rw [heq, Nat.add_mul, Nat.add_mul, one_mul]
        omega
    rwa [eq]
  interval_cases q
  · have h13 := step 13 (by decide) (by decide) (by norm_num) (by omega)
    have h22 := step 22 (by decide) (by decide) (by norm_num) (by omega)
    have h39 := step 39 (by decide) (by decide) (by norm_num) (by omega)
    have h78 := step 78 (by decide) (by decide) (by norm_num) (by omega)
    have h150 := step 150 (by decide) (by decide) (by norm_num) (by omega)
    omega
  · exact hnp (by decide)
  · have h11 := step 11 (by decide) (by decide) (by norm_num) (by omega)
    have h21 := step 21 (by decide) (by decide) (by norm_num) (by omega)
    have h38 := step 38 (by decide) (by decide) (by norm_num) (by omega)
    have h76 := step 76 (by decide) (by decide) (by norm_num) (by omega)
    have h151 := step 151 (by decide) (by decide) (by norm_num) (by omega)
    omega
  · exact hnp (by decide)
  · have h12 := step 12 (by decide) (by decide) (by norm_num) (by omega)
    have h24 := step 24 (by decide) (by decide) (by norm_num) (by omega)
    have h39 := step 39 (by decide) (by decide) (by norm_num) (by omega)
    have h75 := step 75 (by decide) (by decide) (by norm_num) (by omega)
    have h150 := step 150 (by decide) (by decide) (by norm_num) (by omega)
    omega
  · have h12 := step 12 (by decide) (by decide) (by norm_num) (by omega)
    have h22 := step 22 (by decide) (by decide) (by norm_num) (by omega)
    have h42 := step 42 (by decide) (by decide) (by norm_num) (by omega)
    have h82 := step 82 (by decide) (by decide) (by norm_num) (by omega)
    have h158 := step 158 (by decide) (by decide) (by norm_num) (by omega)
    omega
  · have h13 := step 13 (by decide) (by decide) (by norm_num) (by omega)
    have h21 := step 21 (by decide) (by decide) (by norm_num) (by omega)
    have h40 := step 40 (by decide) (by decide) (by norm_num) (by omega)
    have h76 := step 76 (by decide) (by decide) (by norm_num) (by omega)
    have h151 := step 151 (by decide) (by decide) (by norm_num) (by omega)
    omega
  · exact hnp (by decide)