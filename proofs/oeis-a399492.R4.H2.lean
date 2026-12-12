import OMAReductions.R_oeis_a399492_R4

/-!
# Uniform local sparsity of the step-echo sequence

Split a window into disjoint blocks of two gaps. An ordered pair of gaps
smaller than 2*K can occur at most once. All other blocks contribute at
least 2*K to the span. Credit: @TopoCatBundle.
-/

/-- A strictly increasing integer sequence with distinct ordered consecutive gap pairs
has arbitrarily small uniform upper density on sufficiently long intervals. -/
private theorem local_sparsity (a : ℕ → ℕ) (ha : StrictMono a)
    (hinj : Function.Injective (fun i : ℕ =>
      (a (i+1) - a i, a (i+2) - a (i+1)))) :
    ∀ K : ℕ, ∃ B : ℕ, ∀ l j : ℕ, l ≤ j → K*(j-l) ≤ a j-a l+B := by
  classical
  intro K
  refine ⟨2*K*(2*K)^2+K, ?_⟩
  intro l j hlj
  let g (i : ℕ) := a (i+1)-a i
  let short (t : ℕ) := g (l+2*t) < 2*K ∧ g (l+2*t+1) < 2*K
  let bad (q : ℕ) := (Finset.range q).filter short
  have card_bound (q : ℕ) : (bad q).card ≤ (2*K)^2 := by
    calc
      (bad q).card ≤ ((Finset.range (2*K)) ×ˢ (Finset.range (2*K))).card := by
        apply Finset.card_le_card_of_injOn (fun t => (g (l+2*t), g (l+2*t+1)))
        · intro t ht
          have h := (Finset.mem_filter.mp ht).2
          exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr h.1, Finset.mem_range.mpr h.2⟩
        · intro t _ u _ ht
          have he : l+2*t = l+2*u := hinj ht
          omega
      _ = (2*K)^2 := by simp [pow_two]
  have blocks (q : ℕ) : 2*K*q + a l ≤ a (l+2*q) + 2*K*(bad q).card := by
    induction q with
    | zero => simp [bad]
    | succ q ih =>
      have he : l+2*(q+1) = l+2*q+2 := by omega
      have hmono : a (l+2*q) ≤ a (l+2*q+2) := ha.monotone (by omega)
      by_cases h : short q
      · have hc : (bad (q+1)).card = (bad q).card + 1 := by
          simp [bad, Finset.range_add_one, Finset.filter_insert, h]
        rw [hc, he, Nat.mul_succ, Nat.mul_succ]
        omega
      · have hc : (bad (q+1)).card = (bad q).card := by
          simp [bad, Finset.range_add_one, Finset.filter_insert, h]
        have h01 : a (l+2*q) ≤ a (l+2*q+1) := ha.monotone (by omega)
        have h12 : a (l+2*q+1) ≤ a (l+2*q+2) := ha.monotone (by omega)
        change ¬(a (l+2*q+1)-a (l+2*q) < 2*K ∧
          a (l+2*q+2)-a (l+2*q+1) < 2*K) at h
        rw [hc, he, Nat.mul_succ]
        omega
  let q := (j-l)/2
  have hspan : j-l ≤ 2*q+1 := by dsimp [q]; omega
  have hend : l+2*q ≤ j := by dsimp [q]; omega
  have h1 := Nat.mul_le_mul_left K hspan
  have h2 := Nat.mul_le_mul_left (2*K) (card_bound q)
  have h3 := ha.monotone hend
  have h4 := blocks q
  have h5 := Nat.sub_add_cancel (ha.monotone hlj)
  nlinarith only [h1, h2, h3, h4, h5]

theorem OMA.solution : OMA.R_oeis_a399492_R4.H2 := by
  obtain ⟨ha, _, hinj⟩ := OMA.R_oeis_a399492_R4.echoFacts
  exact local_sparsity OMA.S_oeis_a399492.a ha hinj 8
