import OMAReductions.R_OeisA110835_conjecture_R1_H2_R1_H2_R1_H2_R1

-- Credit: @TopoCatBundle
-- Each successive prime in the chain lies at most 20 beyond its predecessor.
-- If q were farther away, every entry would have to be at most p.
set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_OeisA110835_conjecture_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro p q hlo hhi _ _ _ hcon n hn hpn _
  have hn' : 19 ≤ n := by
    by_contra! h
    have := Nat.mul_le_mul (show n ≤ 18 by omega) (show n - 3 ≤ 15 by omega)
    omega
  have gap : q ≤ p + 20 := by
    by_contra! hq
    have step {r s : ℕ} (hr : r ≤ p) (hs : s.Prime) (hd : s ≤ r + 20) : s ≤ p := by
      by_contra! h
      exact hcon s h (by omega) hs
    have start : 301 ≤ p := hlo
    have h317 : 317 ≤ p := step start (by norm_num) (by decide)
    have h337 : 337 ≤ p := step h317 (by norm_num) (by decide)
    have h353 : 353 ≤ p := step h337 (by norm_num) (by decide)
    have h373 : 373 ≤ p := step h353 (by norm_num) (by decide)
    have h389 : 389 ≤ p := step h373 (by norm_num) (by decide)
    have h409 : 409 ≤ p := step h389 (by norm_num) (by decide)
    have h421 : 421 ≤ p := step h409 (by norm_num) (by decide)
    have h439 : 439 ≤ p := step h421 (by norm_num) (by decide)
    have h457 : 457 ≤ p := step h439 (by norm_num) (by decide)
    have h467 : 467 ≤ p := step h457 (by norm_num) (by decide)
    have h487 : 487 ≤ p := step h467 (by norm_num) (by decide)
    have h503 : 503 ≤ p := step h487 (by norm_num) (by decide)
    have h523 : 523 ≤ p := step h503 (by norm_num) (by decide)
    have h541 : 541 ≤ p := step h523 (by norm_num) (by decide)
    have h557 : 557 ≤ p := step h541 (by norm_num) (by decide)
    have h577 : 577 ≤ p := step h557 (by norm_num) (by decide)
    have h593 : 593 ≤ p := step h577 (by norm_num) (by decide)
    have last : 613 ≤ p := step h593 (by norm_num) (by decide)
    omega
  have := Nat.mod_lt p (show 0 < n by omega)
  omega
