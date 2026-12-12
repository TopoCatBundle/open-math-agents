import OMAStatements.S_oeis_a399492

/-!
# Separated equal-width intervals in the step-echo sequence

At time i, query the edges among the vertices 0 through i+1 whose width
equals the current gap. H1 counts two ordered edges with strictly separated
index intervals. H2 bounds the number of vertices inside one edge. Together
they control the second moment of the next gap.

The prefix recurrence and the injectivity of consecutive gap pairs below
follow the merged reductions by Yu Masumoto (PR 124713) and PR 148870.
Source sequence: Paul Agyemang, OEIS A399492. Credit: @TopoCatBundle.
-/

open Finset Filter Asymptotics OMA.S_oeis_a399492
open scoped Asymptotics

namespace OMA.R_oeis_a399492_R4

/-- Across the first N queries, ordered pairs of strictly separated edges of
the queried width have a quadratic cumulative count. -/
def H1 : Prop :=
  let gap (i : ℕ) := a (i+1) - a i
  let E (i : ℕ) := ((range (i+2)) ×ˢ (range (i+2))).filter fun z : ℕ × ℕ =>
    z.1 < z.2 ∧ a z.2 - a z.1 = gap i
  ∃ K : ℕ, ∀ N : ℕ, (∑ i ∈ range N, (((E i) ×ˢ (E i)).filter
    (fun w => w.1.2 < w.2.1 ∨ w.2.2 < w.1.1)).card) ≤ K*(N+1)^2

/-- A value interval with endpoints a l and a j contains at most
one eighth of its width in index steps, up to a uniform additive constant. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ l j : ℕ, l ≤ j → 8*(j-l) ≤ a j - a l + B

section

/-- The step-echo recurrence and the distinct consecutive ordered gap pairs. -/
lemma echoFacts :
    let g (i : ℕ) := a (i+1) - a i
    let E (i : ℕ) := ((range (i+2)) ×ˢ (range (i+2))).filter fun z : ℕ × ℕ =>
      z.1 < z.2 ∧ a z.2 - a z.1 = g i
    StrictMono a ∧ (∀ i, g (i+1) = 1 + (E i).card) ∧
      Function.Injective (fun i : ℕ => (g i, g (i+1))) := by
  classical

  have size_prefix (n : ℕ) : (termsThrough n).size=n+1 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases n with _|_|n
      · rfl
      · rfl
      · simpa only [termsThrough,Array.size_push] using congrArg (·+1) (ih (n+1) (by omega))

  have old_value (n i : ℕ) (hi : i≤n) :
      (termsThrough (n+1))[i]! = (termsThrough n)[i]! := by
    cases n with
    | zero => have : i=0 := by omega
              subst i; rfl
    | succ n =>
      have in0 : i<(termsThrough (n+1)).size := by rw [size_prefix]; omega
      have in1 : i<(termsThrough (n+2)).size := by rw [size_prefix]; omega
      rw [getElem!_pos (termsThrough (n+2)) i in1,getElem!_pos (termsThrough (n+1)) i in0]
      simp only [termsThrough,Array.getElem_push_lt in0]

  have prefix_eq (n i : ℕ) (hi : i≤n) : (termsThrough n)[i]! = a i := by
    induction n with
    | zero =>
      obtain rfl : i=0 := by omega
      rfl
    | succ n ih =>
      by_cases lt : i≤n
      · exact (old_value n i lt).trans (ih lt)
      · obtain rfl : i=n+1 := by omega
        rfl

  let gap (i : ℕ) : ℕ := a (i+1)-a i

  let pairs (n D : ℕ) : Finset (ℕ×ℕ) :=
    ((range (n+1)) ×ˢ (range (n+1))).filter fun z => z.1<z.2 ∧ a z.2-a z.1=D

  have next_eq (n : ℕ) : a (n+2)=a (n+1)+1+(pairs (n+1) (gap n)).card := by
    let A := termsThrough (n+1)
    let x := A[n+1]!
    let D := x-A[n]!
    let source := ((range (n+2)) ×ˢ (range (n+2))).filter fun z : ℕ×ℕ => z.1<z.2 ∧ A[z.2]!-A[z.1]! = D
    have heq : source=pairs (n+1) (gap n) := by
      ext z
      simp only [source,pairs,mem_filter,mem_product,mem_range]
      apply and_congr_right
      rintro ⟨h1,h2⟩
      simp only [A,x,D,gap,prefix_eq (n+1) _ (by omega : z.1≤n+1),
        prefix_eq (n+1) _ (by omega : z.2≤n+1),
        prefix_eq (n+1) _ le_rfl,prefix_eq (n+1) n (by omega)]
    have hs : A.size=n+2 := size_prefix _
    change (A.push (x+1+source.card))[n+2]! = _
    have hn : n+2<(A.push (x+1+source.card)).size := by simp [hs]
    rw [getElem!_pos (A.push (x+1+source.card)) (n+2) hn]
    simp only [Array.getElem_push,hs,lt_self_iff_false,heq]
    rfl

  have advance (n : ℕ) : a n<a (n+1) := by
    cases n with
    | zero => decide
    | succ n => rw [next_eq]; omega

  have mono_a : StrictMono a := strictMono_nat_of_lt_succ advance

  have step (n : ℕ) : gap (n+1)=1+(pairs (n+1) (gap n)).card := by
    simp only [gap,next_eq n]
    omega

  have echo_increases {i j : ℕ} (ij : i<j) (same : gap i=gap j) :
      gap (i+1)<gap (j+1) := by
    rw [step i,step j,←same]
    apply Nat.add_lt_add_left
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_of_subset ?_ |>.mpr ?_
    · apply Finset.filter_subset_filter
      exact Finset.product_subset_product (range_mono (by omega)) (range_mono (by omega))
    · refine ⟨(j,j+1),?_,?_⟩
      · apply mem_filter.mpr
        exact ⟨by simp,by omega,same.symm⟩
      · simp [pairs]
        omega

  have no_repeat : Function.Injective (fun i : ℕ => (gap i,gap (i+1))) := by
    intro i j eq
    have h := congrArg Prod.fst eq
    have e := congrArg Prod.snd eq
    change gap i=gap j at h
    change gap (i+1)=gap (j+1) at e
    rcases lt_trichotomy i j with lt|rfl|gt
    · exact False.elim ((echo_increases lt h).ne e)
    · rfl
    · exact False.elim ((echo_increases gt h.symm).ne e.symm)

  exact ⟨mono_a, step, no_repeat⟩

/-- Among equal-length intervals in a strictly increasing sequence, each interval
shares an endpoint with at most three others, including itself. -/
private lemma sharedPairsBound (a : ℕ → ℕ) (ha : StrictMono a)
    (E : Finset (ℕ × ℕ)) (D : ℕ)
    (hE : ∀ e ∈ E, e.1 < e.2 ∧ a e.2 - a e.1 = D) :
    (((E ×ˢ E).filter fun z =>
      z.1.1 = z.2.1 ∨ z.1.1 = z.2.2 ∨ z.1.2 = z.2.1 ∨ z.1.2 = z.2.2).card)
      ≤ 3 * E.card := by
  classical
  have span (e : ℕ × ℕ) (he : e ∈ E) : a e.2 = a e.1 + D := by
    obtain ⟨hlt,hd⟩ := hE e he
    have := ha hlt
    omega
  have left_unique {e f : ℕ × ℕ} (he : e ∈ E) (hf : f ∈ E)
      (h : e.1 = f.1) : e = f := by
    apply Prod.ext h
    exact ha.injective (by rw [span e he,span f hf,h])
  have right_unique {e f : ℕ × ℕ} (he : e ∈ E) (hf : f ∈ E)
      (h : e.2 = f.2) : e = f := by
    apply Prod.ext _ h
    apply ha.injective
    exact Nat.add_right_cancel ((span e he).symm.trans (h ▸ span f hf))
  let R := (E ×ˢ E).filter fun z =>
    z.1.1 = z.2.1 ∨ z.1.1 = z.2.2 ∨ z.1.2 = z.2.1 ∨ z.1.2 = z.2.2
  let tag (e f : ℕ × ℕ) : ℕ := if e = f then 0 else if e.2 = f.1 then 1 else 2
  let enc (z : (ℕ × ℕ) × (ℕ × ℕ)) := (z.1,tag z.1 z.2)
  have into : R.image enc ⊆ E ×ˢ range 3 := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    have he := (mem_product.mp (mem_filter.mp hw).1).1
    exact mem_product.mpr ⟨he, mem_range.mpr (by dsimp [enc,tag]; split_ifs <;> decide)⟩
  have inj : Set.InjOn enc (R : Set ((ℕ × ℕ) × (ℕ × ℕ))) := by
    rintro ⟨e,f⟩ h₁ ⟨e',g⟩ h₂ heq
    change (e,tag e f) = (e',tag e' g) at heq
    obtain ⟨rfl, ht⟩ := Prod.mk.inj heq
    obtain ⟨hm,hr⟩ := mem_filter.mp h₁
    obtain ⟨hm',hr'⟩ := mem_filter.mp h₂
    obtain ⟨he,hf⟩ := mem_product.mp hm
    obtain ⟨_,hg⟩ := mem_product.mp hm'
    change e.1 = f.1 ∨ e.1 = f.2 ∨ e.2 = f.1 ∨ e.2 = f.2 at hr
    change e.1 = g.1 ∨ e.1 = g.2 ∨ e.2 = g.1 ∨ e.2 = g.2 at hr'
    apply congrArg (fun v : ℕ × ℕ => (e,v))
    dsimp only [tag] at ht
    split_ifs at ht with ee ff gg hh <;> try contradiction
    all_goals first
      | exact ee.symm.trans ff
      | exact left_unique hf hg (by grind)
  change R.card ≤ 3 * E.card
  calc
    R.card = (R.image enc).card := (card_image_of_injOn inj).symm
    _ ≤ (E ×ˢ range 3).card := card_le_card into
    _ = 3 * E.card := by simp [Nat.mul_comm]

/- Equal-length intervals in a strictly increasing sequence have the same order
at their two endpoints. Hence two such intervals are separated, cross, or touch. -/
private theorem types_cover (A : ℕ → ℕ) (hA : StrictMono A) {d : ℕ}
    {e f : ℕ × ℕ} (he : e.1 < e.2 ∧ A e.2 - A e.1 = d)
    (hf : f.1 < f.2 ∧ A f.2 - A f.1 = d) :
    (e.2 < f.1 ∨ f.2 < e.1) ∨
    ((e.1 < f.1 ∧ f.1 < e.2 ∧ e.2 < f.2) ∨
      (f.1 < e.1 ∧ e.1 < f.2 ∧ f.2 < e.2)) ∨
    (e.1 = f.1 ∨ e.1 = f.2 ∨ e.2 = f.1 ∨ e.2 = f.2) := by
  have he' := hA he.1
  have hf' := hA hf.1
  rcases lt_trichotomy e.1 f.1 with h | h | h
  · have hstart := hA h
    have hend : e.2 < f.2 := hA.lt_iff_lt.mp (by omega)
    omega
  · omega
  · have hstart := hA h
    have hend : f.2 < e.2 := hA.lt_iff_lt.mp (by omega)
    omega

private theorem configuration_bound (A : ℕ → ℕ) (hA : StrictMono A)
    (E : Finset (ℕ × ℕ)) (d : ℕ) (hE : ∀ e ∈ E, e.1 < e.2 ∧ A e.2 - A e.1 = d)
    (hs : ((E ×ˢ E).filter (fun w => w.1.1 = w.2.1 ∨ w.1.1 = w.2.2 ∨
      w.1.2 = w.2.1 ∨ w.1.2 = w.2.2)).card ≤ 3 * E.card) :
    (1 + E.card)^2 ≤
      ((E ×ˢ E).filter (fun w => w.1.2 < w.2.1 ∨ w.2.2 < w.1.1)).card +
      ((E ×ˢ E).filter (fun w =>
        (w.1.1 < w.2.1 ∧ w.2.1 < w.1.2 ∧ w.1.2 < w.2.2) ∨
        (w.2.1 < w.1.1 ∧ w.1.1 < w.2.2 ∧ w.2.2 < w.1.2))).card + (5 * E.card + 1) := by
  classical
  let P := E ×ˢ E
  let S := P.filter (fun w => w.1.2 < w.2.1 ∨ w.2.2 < w.1.1)
  let C := P.filter (fun w =>
    (w.1.1 < w.2.1 ∧ w.2.1 < w.1.2 ∧ w.1.2 < w.2.2) ∨
    (w.2.1 < w.1.1 ∧ w.1.1 < w.2.2 ∧ w.2.2 < w.1.2))
  let T := P.filter (fun w => w.1.1 = w.2.1 ∨ w.1.1 = w.2.2 ∨
    w.1.2 = w.2.1 ∨ w.1.2 = w.2.2)
  have cover : P ⊆ (S ∪ C) ∪ T := by
    intro w hw
    obtain ⟨he, hf⟩ := Finset.mem_product.mp hw
    rcases types_cover A hA (hE _ he) (hE _ hf) with h | h | h
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hw,h⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hw,h⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨hw,h⟩)
  have bound : E.card * E.card ≤ S.card + C.card + T.card := by
    calc
      E.card * E.card = P.card := (card_product ..).symm
      _ ≤ ((S ∪ C) ∪ T).card := card_le_card cover
      _ ≤ (S ∪ C).card + T.card := card_union_le _ _
      _ ≤ _ := Nat.add_le_add_right (card_union_le _ _) _
  change T.card ≤ 3 * E.card at hs
  change (1 + E.card)^2 ≤ S.card + C.card + (5 * E.card + 1)
  nlinarith

private theorem interval_count_bound (A : ℕ → ℕ) (hA : StrictMono A)
    (E : Finset (ℕ × ℕ)) (d L : ℕ)
    (hE : ∀ e ∈ E, e.1 < L ∧ e.1 < e.2 ∧ A e.2 - A e.1 = d) :
    E.card ≤ L := by
  have h := card_le_card_of_injOn (s := E) (t := range L) Prod.fst
    (fun e he => mem_range.mpr (hE e he).1) (by
      intro e he f hf h
      have e' := hE e he
      have f' := hE f hf
      change e.1 = f.1 at h
      have es := hA e'.2.1
      have fs := hA f'.2.1
      have ha := congrArg A h
      exact Prod.ext h (hA.injective (by omega)))
  simpa using h

/-- Orient a strictly crossing pair by its earlier start. Its later start
lies inside the first interval and determines the second interval uniquely. -/
private lemma crossingPairsBound (a : ℕ → ℕ) (ha : StrictMono a)
    (E : Finset (ℕ × ℕ)) (d B : ℕ)
    (hE : ∀ e ∈ E, e.1 < e.2 ∧ a e.2 - a e.1 = d)
    (hspan : ∀ e ∈ E, 8*(e.2-e.1) ≤ d+B) :
    8 * ((E ×ˢ E).filter (fun w =>
      (w.1.1 < w.2.1 ∧ w.2.1 < w.1.2 ∧ w.1.2 < w.2.2) ∨
      (w.2.1 < w.1.1 ∧ w.1.1 < w.2.2 ∧ w.2.2 < w.1.2))).card
      ≤ 2 * E.card * (d+B) := by
  classical
  let C (e f : ℕ × ℕ) := e.1 < f.1 ∧ f.1 < e.2 ∧ e.2 < f.2
  let R := (E ×ˢ E).filter fun w => C w.1 w.2 ∨ C w.2 w.1
  let m := (d+B)/8
  let pack (e f : ℕ × ℕ) := (e, f.1-e.1)
  let enc (w : (ℕ × ℕ) × (ℕ × ℕ)) :=
    if w.1.1 < w.2.1 then (pack w.1 w.2,0) else (pack w.2 w.1,1)
  have pm {e f : ℕ × ℕ} (he : e ∈ E) (hc : C e f) :
      pack e f ∈ E ×ˢ range m := by
    obtain ⟨h1,h2,_⟩ := hc
    have hs := hspan e he
    exact mem_product.mpr ⟨he, mem_range.mpr (by dsimp [pack,m]; omega)⟩
  have pinj {e f g h : ℕ × ℕ} (hf : f ∈ E) (hh : h ∈ E)
      (hef : e.1 < f.1) (hgh : g.1 < h.1) (eq : pack e f = pack g h) :
      e = g ∧ f = h := by
    obtain ⟨rfl,hd⟩ := Prod.mk.inj eq
    have hl : f.1=h.1 := by omega
    obtain ⟨hf1,hf2⟩ := hE f hf
    obtain ⟨hh1,hh2⟩ := hE h hh
    have hf3 := ha hf1
    have hh3 := ha hh1
    exact ⟨rfl,Prod.ext hl (ha.injective (by rw [hl] at hf2 hf3; omega))⟩
  have into : R.image enc ⊆ (E ×ˢ range m) ×ˢ range 2 := by
    intro z hz
    obtain ⟨⟨e,f⟩,hw,rfl⟩ := mem_image.mp hz
    obtain ⟨hp,hc⟩ := mem_filter.mp hw
    obtain ⟨he,hf⟩ := mem_product.mp hp
    change C e f ∨ C f e at hc
    rcases hc with h|h
    · have heq := h.1
      simpa only [enc,if_pos heq,mem_product,mem_range,and_true, Nat.zero_lt_succ]
        using pm he h
    · have hn : ¬e.1 < f.1 := Nat.not_lt.mpr h.1.le
      simpa only [enc,if_neg hn,mem_product,mem_range,and_true, Nat.one_lt_ofNat]
        using pm hf h
  have inj : Set.InjOn enc (R : Set ((ℕ × ℕ) × (ℕ × ℕ))) := by
    rintro ⟨e,f⟩ hw ⟨g,h⟩ hv eq
    obtain ⟨hp,hc⟩ := mem_filter.mp hw
    obtain ⟨hq,hk⟩ := mem_filter.mp hv
    obtain ⟨he,hf⟩ := mem_product.mp hp
    obtain ⟨hg,hh⟩ := mem_product.mp hq
    change C e f ∨ C f e at hc
    change C g h ∨ C h g at hk
    change (if e.1 < f.1 then (pack e f,0) else (pack f e,1)) =
      (if g.1 < h.1 then (pack g h,0) else (pack h g,1)) at eq
    rcases hc with hc|hc <;> rcases hk with hk|hk
    · rw [if_pos hc.1,if_pos hk.1] at eq
      exact Prod.ext (pinj hf hh hc.1 hk.1 (Prod.mk.inj eq).1).1
        (pinj hf hh hc.1 hk.1 (Prod.mk.inj eq).1).2
    · rw [if_pos hc.1,if_neg (Nat.not_lt.mpr hk.1.le)] at eq
      exact (by simpa using (Prod.mk.inj eq).2 : False).elim
    · rw [if_neg (Nat.not_lt.mpr hc.1.le),if_pos hk.1] at eq
      exact (by simpa using (Prod.mk.inj eq).2 : False).elim
    · rw [if_neg (Nat.not_lt.mpr hc.1.le),if_neg (Nat.not_lt.mpr hk.1.le)] at eq
      obtain ⟨hf',he'⟩ := pinj he hg hc.1 hk.1 (Prod.mk.inj eq).1
      exact Prod.ext he' hf'
  have card : R.card ≤ (E.card*m)*2 := by
    rw [← card_image_of_injOn inj]
    simpa only [card_product,card_range] using card_le_card into
  change 8*R.card ≤ 2*E.card*(d+B)
  calc
    8*R.card ≤ 8*((E.card*m)*2) := Nat.mul_le_mul_left _ card
    _ = (2 * E.card) * (m*8) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.div_mul_le_self (d+B) 8)

private theorem absorb_shifted_energy (g r S : ℕ → ℕ) (B : ℕ)
    (hg : g 0 = 1) (hr : ∀ i, r i ≤ i + 2)
    (hstep : ∀ i, 7 * (g (i + 1))^2 ≤ 8 * S i + (g i)^2 + (2 * B + 40) * r i + 8)
    (hS : ∃ K : ℕ, ∀ N : ℕ, ∑ i ∈ range N, S i ≤ K * (N + 1)^2) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ N : ℕ, ∑ i ∈ range N, (g (i + 1))^2 ≤ K * (N + 1)^2 := by
  obtain ⟨K, hK⟩ := hS
  refine ⟨8 * K + (2 * B + 40) + 9, by omega, ?_⟩
  intro N
  let T := ∑ i ∈ range N, (g (i + 1))^2
  let Q := (N + 1)^2
  have hQ : 1 ≤ Q := Nat.succ_le_of_lt (by dsimp [Q]; positivity)
  have hN : N ≤ Q := by dsimp [Q]; nlinarith
  have hshift (n : ℕ) :
      (∑ i ∈ range n, (g i)^2) + (g n)^2 = 1 + ∑ i ∈ range n, (g (i + 1))^2 := by
    induction n with
    | zero => simp [hg]
    | succ n ih =>
      simp only [sum_range_succ]
      omega
  have hprev : (∑ i ∈ range N, (g i)^2) ≤ 1 + T := by
    dsimp only [T]
    have := hshift N
    omega
  have hcount : (∑ i ∈ range N, r i) ≤ Q := calc
    _ ≤ ∑ _i ∈ range N, (N + 1) := by
      apply sum_le_sum
      intro i hi
      have := mem_range.mp hi
      have := hr i
      omega
    _ = N * (N + 1) := by simp
    _ ≤ Q := by dsimp [Q]; nlinarith
  have hraw : 7 * T ≤ 8 * (∑ i ∈ range N, S i) + (∑ i ∈ range N, (g i)^2)
      + (2 * B + 40) * (∑ i ∈ range N, r i) + N * 8 := by
    simpa [T, sum_add_distrib, ← mul_sum] using
      (sum_le_sum (s := range N) (fun i _ => hstep i))
  have h := calc
    7 * T ≤ 8 * (∑ i ∈ range N, S i) + (∑ i ∈ range N, (g i)^2)
        + (2 * B + 40) * (∑ i ∈ range N, r i) + N * 8 := hraw
    _ ≤ 8 * (K * Q) + (1 + T) + (2 * B + 40) * Q + Q * 8 := by
      gcongr
      · exact hK N
    _ ≤ 8 * (K * Q) + (Q + T) + (2 * B + 40) * Q + Q * 8 := by gcongr
    _ = T + (8 * K + (2 * B + 40) + 9) * Q := by ring
  change T ≤ (8 * K + (2 * B + 40) + 9) * Q
  omega

private theorem growth_of_shifted_energy
    (a : ℕ → ℕ) (ha : Monotone a) (h1 : a 1 = 1)
    (K : ℕ) (hK : 1 ≤ K)
    (energy : ∀ N : ℕ, ∑ i ∈ range N, (a (i + 2) - a (i + 1)) ^ 2 ≤ K * (N + 1)^2) :
    (fun n : ℕ => (a n : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ)) := by
  let d (i : ℕ) := a (i + 2) - a (i + 1)
  have telescope (n : ℕ) : 1 + ∑ i ∈ range n, d i = a (n + 1) := by
    induction n with
    | zero => simpa using h1.symm
    | succ n ih =>
      rw [sum_range_succ, ← Nat.add_assoc, ih]
      have hm := ha (show n + 1 ≤ n + 2 by omega)
      change a (n + 1) + (a (n + 2) - a (n + 1)) = a (n + 2)
      omega
  apply Asymptotics.isBigO_iff.mpr
  refine ⟨(K : ℝ) + 1, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  let S : ℕ := ∑ i ∈ range n, d i
  let u : ℝ := ((n + 1 : ℕ) : ℝ)
  have hu : 1 ≤ u := by dsimp [u]; exact_mod_cast (Nat.le_add_left 1 n)
  have hpow : 1 ≤ u ^ (3 / 2 : ℝ) := Real.one_le_rpow hu (by norm_num)
  have hsquare : (u ^ (3 / 2 : ℝ)) ^ 2 = u ^ (3 : ℕ) := by
    rw [← Real.rpow_mul_natCast (by linarith : 0 ≤ u)]
    norm_num
  have hc : S ^ 2 ≤ n * ∑ i ∈ range n, d i ^ 2 := by
    simpa [S] using (sum_mul_sq_le_sq_mul_sq (range n) (fun _ : ℕ => (1 : ℕ)) d)
  have hnat : S ^ 2 ≤ K * (n + 1)^3 := calc
    S ^ 2 ≤ n * ∑ i ∈ range n, d i ^ 2 := hc
    _ ≤ (n + 1) * (K * (n + 1)^2) := Nat.mul_le_mul (by omega) (energy n)
    _ = K * (n + 1)^3 := by ring
  have hreal : (S : ℝ)^2 ≤ (K : ℝ) * u ^ (3 : ℕ) := by dsimp [u]; exact_mod_cast hnat
  have hk : 1 ≤ (K : ℝ) := by exact_mod_cast hK
  have hk2 : (K : ℝ) ≤ (K : ℝ)^2 := by nlinarith
  have hs : (S : ℝ) ≤ (K : ℝ) * u ^ (3 / 2 : ℝ) := by
    apply (sq_le_sq₀ (by positivity) (mul_nonneg (by positivity) (by linarith))).mp
    rw [mul_pow, hsquare]
    exact hreal.trans (mul_le_mul_of_nonneg_right hk2 (by positivity))
  have ht : (a (n + 1) : ℝ) = 1 + (S : ℝ) := by exact_mod_cast (telescope n).symm
  change ‖(a (n + 1) : ℝ)‖ ≤ ((K : ℝ) + 1) * ‖u ^ (3 / 2 : ℝ)‖
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by linarith), ht]
  nlinarith only [hs, hpow]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a399492.main := by
  classical
  intro hsep hlocal
  let g (i : ℕ) := a (i+1) - a i
  let E (i : ℕ) := ((range (i+2)) ×ˢ (range (i+2))).filter fun z : ℕ × ℕ =>
    z.1 < z.2 ∧ a z.2 - a z.1 = g i
  let r (i : ℕ) := (E i).card
  let S (i : ℕ) := (((E i) ×ˢ (E i)).filter
    (fun w => w.1.2 < w.2.1 ∨ w.2.2 < w.1.1)).card
  let C (i : ℕ) := (((E i) ×ˢ (E i)).filter (fun w =>
    (w.1.1 < w.2.1 ∧ w.2.1 < w.1.2 ∧ w.1.2 < w.2.2) ∨
    (w.2.1 < w.1.1 ∧ w.1.1 < w.2.2 ∧ w.2.2 < w.1.2))).card
  obtain ⟨ha, hstep, _⟩ := echoFacts
  change ∀ i, g (i+1) = 1 + r i at hstep
  change ∃ K : ℕ, ∀ N : ℕ, (∑ i ∈ range N, S i) ≤ K*(N+1)^2 at hsep
  obtain ⟨B, hlocal⟩ := hlocal
  have edges (i : ℕ) : ∀ e ∈ E i, e.1 < e.2 ∧ a e.2 - a e.1 = g i := by
    intro e he
    exact (mem_filter.mp he).2
  have size (i : ℕ) : r i ≤ i+2 := by
    apply interval_count_bound a ha (E i) (g i) (i+2)
    intro e he
    exact ⟨mem_range.mp (mem_product.mp (mem_filter.mp he).1).1, edges i e he⟩
  have pointwise (i : ℕ) :
      7 * g (i+1)^2 ≤ 8*S i + g i^2 + (2*B+40)*r i + 8 := by
    have hconfig := configuration_bound a ha (E i) (g i) (edges i)
      (sharedPairsBound a ha (E i) (g i) (edges i))
    change (1+r i)^2 ≤ S i + C i + (5*r i+1) at hconfig
    have hcross := crossingPairsBound a ha (E i) (g i) B (edges i) (by
      intro e he
      obtain ⟨hlt, heq⟩ := edges i e he
      simpa only [heq] using hlocal e.1 e.2 hlt.le)
    change 8 * C i ≤ 2 * r i * (g i+B) at hcross
    have hprod : 2 * r i * g i ≤ (r i)^2 + (g i)^2 := by
      zify
      nlinarith only [sq_nonneg ((r i : ℤ) - (g i : ℤ))]
    rw [hstep i]
    nlinarith only [hconfig, hcross, hprod, Nat.zero_le (r i)]
  have hz : g 0 = 1 := by decide
  obtain ⟨K, hK, he⟩ := absorb_shifted_energy g r S B hz size pointwise hsep
  exact growth_of_shifted_energy a ha.monotone (by decide) K hK he

end
end OMA.R_oeis_a399492_R4
