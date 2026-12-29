import OMAStatements.S_oeis_a088212

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/14452 (first proof by @justusklocke-cloud)
-- Credit: @TopoCatBundle (factorial-gap proof)

-- The first prime after N + 1 has a long prime-free interval on its left.
theorem OMA.solution : type_of% @OMA.S_oeis_a088212.main := by
  intro m hm
  let N := (m ^ 2).factorial
  have ex := Nat.exists_infinite_primes (N + 2)
  let p := Nat.find ex
  have hp : N + 2 ≤ p ∧ p.Prime := Nat.find_spec ex
  have gap : N + m ^ 2 < p := by
    by_contra! h
    have hd : p - N ∣ N := Nat.dvd_factorial (by omega) (by omega)
    have hpd : p - N ∣ p := by
      simpa [Nat.sub_add_cancel (show N ≤ p by omega)] using dvd_add (dvd_refl (p - N)) hd
    have := hp.2.eq_one_or_self_of_dvd _ hpd
    have hN : 0 < N := Nat.factorial_pos _
    omega
  let n := p - m ^ 2
  have hn : N < n := by omega
  have hit : m ∈ {k : ℕ | 1 < k ∧ (n + k ^ 2).Prime} :=
    ⟨hm, by rw [show n + m ^ 2 = p by omega]; exact hp.2⟩
  refine ⟨n, by omega, le_antisymm (Nat.sInf_le hit) (le_csInf ⟨m, hit⟩ ?_)⟩
  rintro k ⟨hk, hprime⟩
  have hmin : p ≤ n + k ^ 2 := Nat.find_min' ex ⟨by nlinarith, hprime⟩
  by_contra! h
  have := Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)
  omega
