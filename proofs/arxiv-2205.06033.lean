import OMAStatements.S_arxiv_2205_06033

-- Source: https://arxiv.org/abs/2205.06033, Question 11.
-- Credit: @marcusbuffett for the first disproof (PR #65737).
-- Here the unrestricted part is 16. Each of the five other parts has
-- multiplicity a fourth power, hence 0 or 1 modulo 16. Their sum is
-- congruent to a subset sum of -1, 1, 2, 3, 4. None is -2 modulo 16.
/-!
This example attains the last possible bad length for t = 5. Here is the
complementary argument (informal) for any t ≥ 2 and L ≥ t+2, with a
threshold allowed to depend on the parameters as in the Lean statement.
For related work on the free-part case, see isitsolved.com/journal/2612.01266.

Write U for the r = L-t unrestricted sizes on the right, and g for their
gcd. Two different multiples of g lie in the interval, so g ≤ L-1.
For each N choose residues for the t roots modulo g so the sum of their
weighted (t-1)-st powers is N modulo g. Use all zeros for residue zero.
Otherwise set just one root to 1, for a size congruent to N modulo g.
Such a size exists in the interval and necessarily belongs to V.

Keeping those residues, let each root lie between 0 and
(N/(2t(L+s)))^(1/(t-1)). This gives ≫ N^(t/(t-1)) distinct choices,
each leaving a multiple R of g with R ≥ N/2. For each such R, the free
sizes give ≫ N^(r-1) completions. Indeed, divide sizes and R by g, fix
one resulting size a, and choose residues of the other r-1 multiplicities
modulo a to hit R/g modulo a, possible by Bézout. Vary them independently
in those classes up to R/(2r(L+s)), then fill the rest with a.

Thus the right count is ≫ N^(r+1/(t-1)), while the left is O(N^r)
since the r free counts determine the multiplicity of s. In particular
for t = 5 the inequality holds for every L ≥ 7 but can fail at L = 6.
-/
open OMA.S_arxiv_2205_06033

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2205_06033.main) := by
  intro h
  let V : Finset ℕ := {15, 17, 18, 19, 20}
  obtain ⟨M, H⟩ := h 6 14 V (by decide) (by decide) (by decide) (by decide)
  let N := (8 * M + 1) * 14
  have pos : Nonempty {p : Nat.Partition N // Ipart 6 14 V p} :=
    ⟨⟨⟨Multiset.replicate (8 * M + 1) 14, by simp [Multiset.mem_replicate],
        by rw [Multiset.sum_replicate, smul_eq_mul]⟩,
      by simp [Ipart, Multiset.mem_replicate, V]⟩⟩
  obtain ⟨⟨p, -, hp, he⟩⟩ := (Nat.card_pos_iff.mp
    (lt_of_lt_of_le Nat.card_pos (H N (by omega)))).1
  have sum := Finset.sum_multiset_count_of_subset p.parts {15, 16, 17, 18, 19, 20}
    (by intro i hi; have := hp i (by simpa using hi); simp; omega)
  simp [p.parts_sum, N] at sum
  have f (i) (hi : i ∈ V) : p.parts.count i % 16 ≤ 1 := by
    obtain ⟨a, ha⟩ := he i hi
    rw [ha, show V.card - 1 = 4 by decide, Nat.pow_mod]
    exact (show ∀ j < 16, j ^ 4 % 16 ≤ 1 by decide) _ (Nat.mod_lt _ (by decide))
  have := f 15 (by decide)
  have := f 17 (by decide)
  have := f 18 (by decide)
  have := f 19 (by decide)
  have := f 20 (by decide)
  -- Separate off the multiple of 16 and compare its quotient with 7 * M.
  let c := p.parts.count
  let t i := c i / 16
  by_cases hQ : 7 * M + t 15 < c 15 + c 16 + c 17 + c 18 + c 19 + c 20 +
      t 17 + 2 * t 18 + 3 * t 19 + 4 * t 20 <;> simp only [t, c] at hQ <;> omega
