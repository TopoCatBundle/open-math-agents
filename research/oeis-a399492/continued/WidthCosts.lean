import Mathlib

open Finset
namespace StepEcho.FixedWidth

/-- Non-diagonal overlapping edge pairs pay r units for each unit of
integer-square-root deficit. -/
theorem deficit_cost (r s b : ℕ) (hr : 0 < r)
    (balance : s+b+r = r*r) : (r-1-s.sqrt)*r ≤ b := by
  let t := s.sqrt
  have ht : t < r := Nat.sqrt_lt.mpr (by omega)
  let k := r-1-t
  have decomp : r = t+k+1 := by dsimp [k]; omega
  change k*r ≤ b
  by_cases hk : k = 0
  · simp [hk]
  have hk1 : 1 ≤ k := by omega
  have hs : s < (t+1)*(t+1) := by
    apply Nat.sqrt_lt.mp
    change t < t+1
    omega
  have htk : t ≤ t*k := by simpa using Nat.mul_le_mul_left t hk1
  rw [decomp] at balance ⊢
  nlinarith only [balance,hs,htk]

/-- Each width has a finite exception budget once its stock of distinct
overlapping pairs is bounded, regardless of the number of queries. -/
theorem row_cost (I : Finset ℕ) (r δ : ℕ → ℕ) (B : ℕ)
    (hr : ∀ i ∈ I, 0 < r i)
    (inj : Set.InjOn r (I:Set ℕ))
    (paid : ∀ i ∈ I, δ i * r i ≤ B) :
    (I.filter (fun i => 0 < δ i)).card ≤ B ∧
    (∑ i ∈ I, δ i) ≤ ∑ j ∈ Icc 1 B, B / j := by
  classical
  let X := I.filter fun i => 0 < δ i
  have sub : X ⊆ I := filter_subset _ _
  have into (i : ℕ) (hi : i ∈ X) : r i ∈ Icc 1 B := by
    have h1 := (mem_filter.mp hi).2
    have hh := paid i (sub hi)
    have hr' := hr i (sub hi)
    have h2 : 1*r i ≤ δ i * r i := Nat.mul_le_mul_right _ h1
    exact mem_Icc.mpr ⟨hr',by omega⟩
  have imsub : X.image r ⊆ Icc 1 B := by
    rintro _ hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact into i hi
  have hinj : Set.InjOn r (X:Set ℕ) := fun _ hi _ hj eq => inj (sub hi) (sub hj) eq
  constructor
  · calc
      X.card = (X.image r).card := (card_image_of_injOn hinj).symm
      _ ≤ (Icc 1 B).card := card_le_card imsub
      _ = B := by simp
  · calc
      (∑ i ∈ I, δ i) = ∑ i ∈ X, δ i := by
        symm
        exact sum_subset_zero_on_sdiff sub (by
          intro i hi
          obtain ⟨hI,hX⟩ := mem_sdiff.mp hi
          by_contra! nz
          exact hX (mem_filter.mpr ⟨hI,Nat.pos_of_ne_zero nz⟩)) (by intros; rfl)
      _ ≤ ∑ i ∈ X, B / r i := by
        apply sum_le_sum
        intro i hi
        exact (Nat.le_div_iff_mul_le (hr i (sub hi))).mpr (paid i (sub hi))
      _ = ∑ j ∈ X.image r, B/j := (sum_image hinj).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg imsub (by intros; exact Nat.zero_le _)

end StepEcho.FixedWidth
