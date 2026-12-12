import Mathlib

/-!
# Frozen representations on a block

The prefix through v contains the vertices with indices 0 through v.
The transition from v to v+1 adds the gap with index v.
-/

namespace StepEcho.FrozenBlock
open Finset

def gap (a : ℕ → ℕ) (i : ℕ) : ℕ := a (i+1)-a i

def edges (a : ℕ → ℕ) (v d : ℕ) : Finset (ℕ × ℕ) :=
  ((range (v+1)) ×ˢ (range (v+1))).filter fun e =>
    e.1 < e.2 ∧ a e.2-a e.1 = d

def representations (a : ℕ → ℕ) (v d : ℕ) : ℕ := (edges a v d).card

private theorem mem_edges (a : ℕ → ℕ) (v d u w : ℕ) :
    (u,w) ∈ edges a v d ↔ u < w ∧ w ≤ v ∧ a w-a u = d := by
  simp only [edges, mem_filter, mem_product, mem_range]
  omega

/-- If the two gaps ending at the new right endpoint have combined width
above M, a width at most M can only appear there as the last single gap. -/
theorem single_step (a : ℕ → ℕ) (ha : StrictMono a) (v M d : ℕ)
    (hv : 1 ≤ v) (hd : d ≤ M) (hbig : M < gap a (v-1) + gap a v) :
    representations a (v+1) d =
      representations a v d + (if gap a v = d then 1 else 0) := by
  have hspan {u : ℕ} (hu : u < v) : d < a (v+1)-a u := by
    have h1 : a u ≤ a (v-1) := ha.monotone (by omega)
    have h2 : a (v-1) ≤ a v := ha.monotone (by omega)
    have h3 : a v ≤ a (v+1) := ha.monotone (by omega)
    have e1 := Nat.sub_add_cancel h2
    have e2 := Nat.sub_add_cancel h3
    have e3 := Nat.sub_add_cancel (h1.trans (h2.trans h3))
    have hprev : v-1+1=v := by omega
    simp only [gap, hprev] at hbig
    omega
  have classify (u w : ℕ) :
      (u,w) ∈ edges a (v+1) d ↔
        (u,w) ∈ edges a v d ∨ (u=v ∧ w=v+1 ∧ gap a v=d) := by
    rw [mem_edges, mem_edges]
    constructor
    · rintro ⟨hlt, hend, hw⟩
      by_cases hwold : w ≤ v
      · exact Or.inl ⟨hlt, hwold, hw⟩
      · have hwnew : w=v+1 := by omega
        subst w
        have hu : u=v := by
          by_contra hne
          have := hspan (by omega : u < v)
          omega
        subst u
        exact Or.inr ⟨rfl,rfl,hw⟩
    · rintro (⟨hlt,hend,hw⟩ | ⟨rfl,rfl,hg⟩)
      · exact ⟨hlt, by omega, hw⟩
      · exact ⟨by omega, le_rfl, hg⟩
  unfold representations
  by_cases hg : gap a v = d
  · have he : edges a (v+1) d = insert (v,v+1) (edges a v d) := by
      ext ⟨u,w⟩
      rw [classify, mem_insert]
      simp only [Prod.mk.injEq, hg, and_true, or_comm]
    have hn : (v,v+1) ∉ edges a v d := by simp [mem_edges]
    simp [he,hg,hn]
  · have he : edges a (v+1) d = edges a v d := by
      ext ⟨u,w⟩
      simp [classify, hg]
    simp [he,hg]

/-- Through every endpoint v in such a block, all additions to the stock
of width d are the occurrences of that gap with indices in [T,v). -/
theorem block_formula (a : ℕ → ℕ) (ha : StrictMono a) (T v M d : ℕ)
    (hT : 1 ≤ T) (hTv : T ≤ v) (hd : d ≤ M)
    (hbig : ∀ j : ℕ, T ≤ j → j < v → M < gap a (j-1) + gap a j) :
    representations a v d = representations a T d +
      ((Ico T v).filter (fun j => gap a j = d)).card := by
  revert hbig
  induction v, hTv using Nat.le_induction with
  | base => intro _; simp
  | succ v hv ih =>
    intro hb
    have hprev := ih (fun j hl hr => hb j hl (by omega))
    rw [single_step a ha v M d (by omega) hd (hb v hv (by omega)), hprev,
      Nat.Ico_succ_right_eq_insert_Ico hv]
    by_cases hg : gap a v=d <;> simp [filter_insert,hg,add_assoc]

end StepEcho.FrozenBlock
