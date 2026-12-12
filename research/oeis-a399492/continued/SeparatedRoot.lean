import OMAReductions.R_oeis_a399492_R4

/-!
The import is the checked research module in the contributor fork at commit
5765cf61a91dad3e11c2c139796a4b9e1e02bdc4, staged by the local OMA checker.
Only its public theorem echoFacts is used, to connect the counts to the OEIS recurrence.
-/
open Finset OMA.S_oeis_a399492

namespace StepEcho.Root

def gap (i : ℕ) := a (i+1) - a i
def edges (i : ℕ) := ((range (i+2)) ×ˢ (range (i+2))).filter fun z : ℕ × ℕ =>
  z.1 < z.2 ∧ a z.2 - a z.1 = gap i

def separated (i : ℕ) := ((edges i) ×ˢ (edges i)).filter
  (fun w => w.1.2 < w.2.1 ∨ w.2.2 < w.1.1)

/-- Ordered distinct edge pairs that touch or cross. -/
def overlapping (i : ℕ) := (edges i).offDiag \ separated i

def deficit (i : ℕ) := (edges i).card - 1 - (separated i).card.sqrt

private theorem size_pos (i : ℕ) : 0 < (edges i).card := by
  apply card_pos.mpr
  exact ⟨(i,i+1), mem_filter.mpr ⟨by simp, by omega, rfl⟩⟩

private theorem counting (i : ℕ) : (overlapping i).card + (separated i).card +
    (edges i).card = (edges i).card * (edges i).card := by
  have sub : separated i ⊆ (edges i).offDiag := by
    rintro ⟨e,f⟩ hm
    obtain ⟨hp, hs⟩ := mem_filter.mp hm
    obtain ⟨he, hf⟩ := mem_product.mp hp
    refine mem_offDiag.mpr ⟨he,hf,?_⟩
    intro eq
    change e = f at eq
    subst f
    have hlt : e.1 < e.2 := (mem_filter.mp he).2.1
    change e.2 < e.1 ∨ e.2 < e.1 at hs
    omega
  have h := card_sdiff_add_card_eq_card sub
  change (overlapping i).card + (separated i).card = ((edges i).offDiag).card at h
  rw [offDiag_card] at h
  have hp := size_pos i
  have hb : (edges i).card ≤ (edges i).card * (edges i).card := by
    simpa using Nat.mul_le_mul_left (edges i).card hp
  omega

private theorem root_lt (i : ℕ) : (separated i).card.sqrt < (edges i).card :=
  Nat.sqrt_lt.mpr (by have := counting i; have := size_pos i; omega)

/-- The integer square root is maximal precisely when the number of directed
overlaps is smaller than the number of edges. -/
theorem deficit_zero_iff (i : ℕ) : deficit i = 0 ↔ (overlapping i).card < (edges i).card := by
  have hc := counting i
  have hp := size_pos i
  have hroot := root_lt i
  have pred : (edges i).card - 1 + 1 = (edges i).card := by omega
  have fact : ((edges i).card - 1)^2 + 2*(edges i).card =
      (edges i).card * (edges i).card + 1 := by
    generalize (edges i).card = r at *
    nlinarith only [congrArg (fun x : ℕ => x*x) pred, pred]
  unfold deficit
  rw [Nat.sub_eq_zero_iff_le, Nat.le_sqrt']
  omega

/-- Each unit lost by rounding below the maximal root costs at least r
ordered, off-diagonal overlaps. -/
theorem deficit_cost (i : ℕ) : deficit i * (edges i).card ≤ (overlapping i).card := by
  let z := (separated i).card.sqrt
  have hz : (separated i).card < (z+1)^2 := Nat.sqrt_lt'.mp (Nat.lt_succ_self _)
  have hsplit : (edges i).card = z + 1 + deficit i := by
    have := root_lt i
    dsimp [z, deficit]
    omega
  have hc := counting i
  rw [hsplit] at hc ⊢
  cases he : deficit i with
  | zero => simp
  | succ k =>
    rw [he] at hc
    nlinarith only [hc, hz, Nat.zero_le (k*z)]

/-- A uniform bound on off-diagonal overlaps at a single width bounds the
number of exceptional queries at that width, independently of the prefix. -/
theorem exception_count (N d B : ℕ)
    (bound : ∀ i ∈ range N, gap i = d → (overlapping i).card ≤ B) :
    ((range N).filter (fun i => gap i = d ∧ 0 < deficit i)).card ≤ B := by
  obtain ⟨_, hstep, hinj⟩ := OMA.R_oeis_a399492_R4.echoFacts
  change ∀ i, gap (i+1) = 1 + (edges i).card at hstep
  change Function.Injective (fun i : ℕ => (gap i, gap (i+1))) at hinj
  let E := (range N).filter (fun i => gap i = d ∧ 0 < deficit i)
  have hc : E.card ≤ (Icc 1 B).card := by
    apply card_le_card_of_injOn (fun i => (edges i).card)
    · intro i hi
      obtain ⟨hiN, hd, he⟩ := mem_filter.mp hi
      have hz : deficit i ≠ 0 := Nat.ne_of_gt he
      have hbad := mt (deficit_zero_iff i).mpr hz
      exact mem_Icc.mpr ⟨size_pos i, (le_of_not_gt hbad).trans (bound i hiN hd)⟩
    · intro i hi j hj eq
      apply hinj
      apply Prod.ext
      · exact (mem_filter.mp hi).2.1.trans (mem_filter.mp hj).2.1.symm
      · change gap (i+1) = gap (j+1)
        change (edges i).card = (edges j).card at eq
        rw [hstep, hstep, eq]
  simpa [E, Nat.card_Icc] using hc

/-- The difference between the true prefix and its integer-root sum has an
exact linear part and a nondecreasing remainder. -/
theorem prefix_identity (N : ℕ) : a (N+1) =
    2*N + 1 + (∑ i ∈ range N, (separated i).card.sqrt) + (∑ i ∈ range N, deficit i) := by
  obtain ⟨ha, hstep, _⟩ := OMA.R_oeis_a399492_R4.echoFacts
  change ∀ i, gap (i+1) = 1 + (edges i).card at hstep
  induction N with
  | zero => simp; decide
  | succ N ih =>
    rw [sum_range_succ, sum_range_succ]
    have hg := hstep N
    have hl := ha (show N+1 < N+2 by omega)
    change a (N+2) - a (N+1) = 1 + (edges N).card at hg
    change a (N+1) < a (N+2) at hl
    change a (N+2) = _
    have hroot := root_lt N
    have hd : deficit N = (edges N).card - 1 - (separated N).card.sqrt := rfl
    omega

end StepEcho.Root
