import OMAStatements.S_oeis_a359558
import Mathlib.Data.Nat.Fib.Zeckendorf
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Order.BigOperators.Group.List

-- Source: Robert Israel, OEIS A359558, https://oeis.org/A359558 (CC BY-SA 4.0).
/-!
The bound below is sharp for every pair 1 ≤ k ≤ m (informal construction,
using m for the number of summands and k for the Zeckendorf length).
Take k Fibonacci terms with indices 2m, 4m, ..., 2km, using F₂ = 1.
This is already a Zeckendorf expansion. For each composition of m into
k positive lengths, expand each of these k terms to the designated length
by repeatedly splitting its smallest descendant F_j into F_(j-1)+F_(j-2).
Within a block all terms are distinct, and the smallest possible final
index from F_j is j-2(m-1). The blocks therefore lie in disjoint fixed
index intervals with all indices at least 2. Their sizes recover the
composition, giving binom(m-1,k-1) different representations.
In particular k = 3 and m = 5 attain six, the maximum in the question.
-/

open OMA.S_oeis_a359558 Finset Nat

/- For m+1 distinct summands and a Zeckendorf expansion of length k+1,
the number of representations is at most m.choose k. We also allow a
prescribed first target weight j that might be smaller than the greedy
choice. Taking that weight finishes a block. Taking the next smaller
weight continues it, giving precisely the two branches of Pascal's rule. -/
namespace FibBlocks

private def total (l : List ℕ) := (l.map weight).sum

private lemma total_cons (a l) : total (a :: l) = weight a + total l := by
  simp [total]

private lemma cap {a : ℕ} {l : List ℕ} (p : (a :: l).Pairwise (· > ·)) :
    total (a :: l) < weight (a + 2) := by
  induction l generalizing a with
  | nil =>
    simp [total]
    exact fib_add_two_strictMono (by omega)
  | cons b l ih =>
    obtain ⟨h, q⟩ := List.pairwise_cons.mp p
    have hb : b < a := h b (by simp)
    have hle : weight (b + 2) ≤ weight (a + 1) :=
      fib_add_two_strictMono.monotone (by omega)
    have e : weight (a + 2) = weight a + weight (a + 1) := fib_add_two (n := a+2)
    rw [total_cons, e]
    exact Nat.add_lt_add_left ((ih q).trans_le hle) _

private def Fits (m j r : ℕ) (l : List ℕ) : Prop :=
  l.Pairwise (· > ·) ∧ l.length = m + 1 ∧ total l = weight j + r ∧ ∀ a ∈ l, a ≤ j

private lemma greedy {m n : ℕ} {l : List ℕ} (p : l.Pairwise (· > ·))
    (e : l.length = m + 1) (h : total l = n) :
    0 < n ∧ Fits m (n.greatestFib - 2) (n - n.greatestFib.fib) l := by
  subst n
  have h (a) (ha : a ∈ l) : a + 2 ≤ (total l).greatestFib := by
    rw [le_greatestFib]
    exact List.le_sum_of_mem (List.mem_map_of_mem (f := weight) ha)
  obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil l (by intro he; simp [he] at e)
  have := h a ha
  refine ⟨greatestFib_pos.mp (by omega), p, e, ?_, fun b hb => by have := h b hb; omega⟩
  unfold weight
  rw [Nat.sub_add_cancel (by omega), Nat.add_sub_of_le (fib_greatestFib_le _)]

private lemma tails {m j r : ℕ} {s : Finset (List ℕ)}
    (hs : ∀ l ∈ s, Fits m j r l) : (s.image List.tail).card = s.card := by
  apply card_image_iff.mpr
  intro l hl u hu he
  obtain ⟨_,el,vl,_⟩ := hs l hl
  obtain ⟨_,eu,vu,_⟩ := hs u hu
  obtain ⟨a,l,rfl,_⟩ := List.length_eq_succ_iff.mp el
  obtain ⟨b,u,rfl,_⟩ := List.length_eq_succ_iff.mp eu
  change l = u at he
  subst u
  rw [total_cons] at vl vu
  rw [fib_add_two_strictMono.injective (show weight a = weight b by omega)]

private lemma bound (m j r : ℕ) (s : Finset (List ℕ))
    (hs : ∀ l ∈ s, Fits m j r l) : s.card ≤ m.choose r.zeckendorf.length := by
  classical
  induction m generalizing j r s with
  | zero =>
    by_cases h : s.Nonempty
    · obtain ⟨l,hl⟩ := h
      obtain ⟨_,e,v,b⟩ := hs l hl
      obtain ⟨a,t,rfl,ht⟩ := List.length_eq_succ_iff.mp e
      have hw : weight a ≤ weight j := fib_add_two_strictMono.monotone (b a (by simp))
      rw [List.length_eq_zero_iff.mp ht, total_cons, show total [] = 0 from rfl] at v
      have hr : r = 0 := by omega
      rw [← tails hs, hr]
      suffices s.image List.tail ⊆ {[]} from by simpa using card_le_card this
      simpa only [image_subset_iff, mem_singleton] using
        (show ∀ x ∈ s, x.tail = [] from fun x hx =>
          List.length_eq_zero_iff.mp (by simp [(hs x hx).2.1]))
    · simp [not_nonempty_iff_eq_empty.mp h]
  | succ m ih =>
    let u := s.image List.tail
    let p (t : List ℕ) := total t = r
    have info (t) (h : t ∈ u) :
        (t.Pairwise (· > ·) ∧ t.length = m+1) ∧ (p t ∨ Fits m (j-2) r t) := by
      obtain ⟨l,hl,rfl⟩ := mem_image.mp h
      obtain ⟨q,e,v,b⟩ := hs l hl
      obtain ⟨a,t,rfl,ht⟩ := List.length_eq_succ_iff.mp e
      obtain ⟨h₁,h₂⟩ := List.pairwise_cons.mp q
      refine ⟨⟨h₂, ht⟩, ?_⟩
      have hle := b a (by simp)
      have hc := cap q
      rw [total_cons] at v
      rcases hle.eq_or_lt with rfl | lt
      · exact .inl (add_left_cancel v)
      have hgt : j < a + 2 := by
        by_contra! h
        have : weight (a+2) ≤ weight j := fib_add_two_strictMono.monotone h
        rw [total_cons] at hc
        omega
      obtain ⟨d,ds,rfl,_⟩ := List.length_eq_succ_iff.mp ht
      have := h₁ d (by simp)
      have hw : weight j = weight (j-2) + weight a := by
        unfold weight
        rw [Nat.sub_add_cancel (by omega), show a + 2 = j + 1 by omega, fib_add_two]
      right
      change Fits m (j-2) r (d :: ds)
      exact ⟨h₂, ht, by omega, fun i hi => by have := h₁ i hi; omega⟩
    have split : (u.filter (fun t => ¬p t)).card ≤ m.choose r.zeckendorf.length := by
      apply ih (j-2)
      intro t ht
      obtain ⟨h,h'⟩ := mem_filter.mp ht
      exact (info t h).2.resolve_left h'
    have rest (t) (h : t ∈ u.filter p) := greedy
      (info t (mem_filter.mp h).1).1.1 (info t (mem_filter.mp h).1).1.2
      (show total t = r from (mem_filter.mp h).2)
    rw [← tails hs, ← card_filter_add_card_filter_not p]
    change (u.filter p).card + _ ≤ _
    by_cases hr : r = 0
    · have hempty : u.filter p = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro t ht
        exact (rest t ht).1.ne' hr
      simpa [hempty,hr,u] using split
    · have exactStep := ih _ _ _ (fun t ht => (rest t ht).2)
      rw [zeckendorf_of_pos (pos_of_ne_zero hr), List.length_cons,
        choose_succ_succ]
      rw [zeckendorf_of_pos (pos_of_ne_zero hr), List.length_cons] at split
      exact Nat.add_le_add exactStep split

/-- At most binom(m,k) representations with m+1 summands when the
Zeckendorf expansion has length k+1. -/
theorem zeckendorf_bound (m n : ℕ) (s : Finset (List ℕ))
    (hs : ∀ l ∈ s, l.Pairwise (· > ·) ∧ l.length = m + 1 ∧ (l.map weight).sum = n) :
    s.card ≤ m.choose (n.zeckendorf.length - 1) := by
  by_cases h : s.Nonempty
  · obtain ⟨l,hl⟩ := h
    obtain ⟨a,e,v⟩ := hs l hl
    simp only [zeckendorf_of_pos (greedy a e v).1, List.length_cons, Nat.add_sub_cancel]
    apply bound m (n.greatestFib - 2)
    intro u hu
    obtain ⟨q, f, w⟩ := hs u hu
    exact (greedy q f w).2
  · simp [not_nonempty_iff_eq_empty.mp h]

end FibBlocks

theorem OMA.solution : type_of% @OMA.S_oeis_a359558.main := by
  intro n s hs
  apply (FibBlocks.zeckendorf_bound 4 n s hs).trans
  generalize n.zeckendorf.length - 1 = k
  match k with
  | 0 | 1 | 2 | 3 | 4 => decide
  | k + 5 => rw [choose_eq_zero_of_lt (by omega)]; decide
