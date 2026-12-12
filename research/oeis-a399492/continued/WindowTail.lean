import Mathlib

/-!
# Window tails and equal-width crossings in the step-echo sequence

The proof of global_tail adapts Yu Masumoto's argument from LeftToSolve
PR 124713, Apache-2.0. The crossing cutoff, its square-root bound, and the
positive lattice-point cost estimate are the additional steps here.
-/

open Finset

namespace StepEchoWindow

def windows (a : ℕ → ℕ) (P d h : ℕ) : Finset ℕ :=
  (range P).filter fun u => u+2*h+1 < P ∧ a (u+2*h+1) ≤ a u+d

def crossing (E : Finset (ℕ × ℕ)) :=
  (E ×ˢ E).filter fun w =>
    (w.1.1 < w.2.1 ∧ w.2.1 < w.1.2 ∧ w.1.2 < w.2.2) ∨
    (w.2.1 < w.1.1 ∧ w.1.1 < w.2.2 ∧ w.2.2 < w.1.2)

/-- Cut crossing pairs at their half-offset. Before the cutoff only the
selected starts are charged; beyond the cutoff charge the global windows. -/
theorem crossing_cutoff (a : ℕ → ℕ) (ha : StrictMono a)
    (E : Finset (ℕ × ℕ)) (P d b : ℕ)
    (hE : ∀ e ∈ E, e.1 < e.2 ∧ e.2 < P ∧ a e.2 - a e.1 = d) :
    (crossing E).card ≤ 4 * (b * E.card + ∑ h ∈ Ico b (b+P), (windows a P d h).card) := by
  classical
  let U := E.image Prod.fst
  let V (h : ℕ) := if h < b then U else windows a P d h
  let T := (range (b+P)).sigma (fun h : ℕ => (V h ×ˢ range 2) ×ˢ range 2)
  let order (e f : ℕ × ℕ) := e.1 < f.1 ∧ f.1 < e.2 ∧ e.2 < f.2
  let pack (e f : ℕ × ℕ) (tag : ℕ) : Σ _ : ℕ, (ℕ × ℕ) × ℕ :=
    ⟨(f.1-e.1-1)/2, (e.1,(f.1-e.1-1)%2),tag⟩
  let enc (w : (ℕ × ℕ) × (ℕ × ℕ)) :=
    if w.1.1 < w.2.1 then pack w.1 w.2 0 else pack w.2 w.1 1
  have pack_in {e f : ℕ × ℕ} (he : e ∈ E) (hc : order e f) (tag : ℕ) (ht : tag < 2) :
      pack e f tag ∈ T := by
    obtain ⟨h1,h2,_⟩ := hc
    obtain ⟨ev,eP,ed⟩ := hE e he
    let h := (f.1-e.1-1)/2
    have bound : e.1+2*h+1 ≤ e.2 := by dsimp [h]; omega
    have e0 := ha ev
    have extent : a (e.1+2*h+1) ≤ a e.1+d := (ha.monotone bound).trans (by omega)
    have member : e.1 ∈ V h := by
      by_cases hb : h < b
      · rw [show V h = U from if_pos hb]
        exact mem_image.mpr ⟨e,he,rfl⟩
      · rw [show V h = windows a P d h from if_neg hb]
        exact mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, extent⟩
    apply mem_sigma.mpr
    exact ⟨mem_range.mpr (by dsimp [pack,h]; omega), mem_product.mpr
      ⟨mem_product.mpr ⟨member, mem_range.mpr (Nat.mod_lt _ (by decide))⟩, mem_range.mpr ht⟩⟩
  have first_inj {e f : ℕ × ℕ} (he : e ∈ E) (hf : f ∈ E) (eq : e.1=f.1) : e=f := by
    have h1 := hE e he
    have h2 := hE f hf
    have h3 := ha h1.1
    have h4 := ha h2.1
    have h5 := congrArg a eq
    exact Prod.ext eq (ha.injective (by omega))
  have pinj {e f x y : ℕ × ℕ} (he : e ∈ E) (hf : f ∈ E) (hx : x ∈ E) (hy : y ∈ E)
      (h1 : e.1 < f.1) (h2 : x.1 < y.1) {s t : ℕ} (eq : pack e f s = pack x y t) :
      (e = x ∧ f = y) ∧ s = t := by
    have b1 := congrArg Sigma.fst eq
    have b2 := congrArg (fun v : Σ _ : ℕ, (ℕ × ℕ) × ℕ => v.2.1.1) eq
    have b3 := congrArg (fun v : Σ _ : ℕ, (ℕ × ℕ) × ℕ => v.2.1.2) eq
    have b4 := congrArg (fun v : Σ _ : ℕ, (ℕ × ℕ) × ℕ => v.2.2) eq
    dsimp [pack] at b1 b2 b3 b4
    exact ⟨⟨first_inj he hx b2, first_inj hf hy (by omega)⟩, b4⟩
  have sub : (crossing E).image enc ⊆ T := by
    intro y hy
    obtain ⟨⟨e,f⟩,hm,rfl⟩ := mem_image.mp hy
    obtain ⟨hp,ho⟩ := mem_filter.mp hm
    obtain ⟨he,hf⟩ := mem_product.mp hp
    change order e f ∨ order f e at ho
    rcases ho with ho|ho
    · simpa only [enc,if_pos ho.1] using pack_in he ho 0 (by decide)
    · simpa only [enc,if_neg (Nat.not_lt.mpr ho.1.le)] using pack_in hf ho 1 (by decide)
  have inj : Set.InjOn enc (crossing E) := by
    rintro ⟨e,f⟩ hw ⟨x,y⟩ hv eq
    obtain ⟨hp,h1⟩ := mem_filter.mp hw
    obtain ⟨hq,h2⟩ := mem_filter.mp hv
    obtain ⟨he,hf⟩ := mem_product.mp hp
    obtain ⟨hx,hy⟩ := mem_product.mp hq
    change order e f ∨ order f e at h1
    change order x y ∨ order y x at h2
    change (if e.1 < f.1 then pack e f 0 else pack f e 1) =
      (if x.1 < y.1 then pack x y 0 else pack y x 1) at eq
    rcases h1 with h1|h1 <;> rcases h2 with h2|h2
    · rw [if_pos h1.1,if_pos h2.1] at eq
      obtain ⟨⟨rfl,rfl⟩,_⟩ := pinj he hf hx hy h1.1 h2.1 eq
      rfl
    · rw [if_pos h1.1,if_neg (Nat.not_lt.mpr h2.1.le)] at eq
      exact (by simpa using (pinj he hf hy hx h1.1 h2.1 eq).2 : False).elim
    · rw [if_neg (Nat.not_lt.mpr h1.1.le),if_pos h2.1] at eq
      exact (by simpa using (pinj hf he hx hy h1.1 h2.1 eq).2 : False).elim
    · rw [if_neg (Nat.not_lt.mpr h1.1.le),if_neg (Nat.not_lt.mpr h2.1.le)] at eq
      obtain ⟨⟨rfl,rfl⟩,_⟩ := pinj hf he hy hx h1.1 h2.1 eq
      rfl
  have tc : T.card = 4 * ∑ h ∈ range (b+P), (V h).card := by
    simp [T,card_sigma,Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  have head : (∑ h ∈ range b, (V h).card) ≤ b*E.card := by
    calc
      _ = ∑ _h ∈ range b, U.card := by
        apply sum_congr rfl
        intro h hh
        simp [V,mem_range.mp hh]
      _ ≤ _ := by simpa using Nat.mul_le_mul_left b (card_image_le (s:=E) (f:=Prod.fst))
  have tail : (∑ h ∈ Ico b (b+P), (V h).card) =
      ∑ h ∈ Ico b (b+P), (windows a P d h).card := by
    apply sum_congr rfl
    intro h hh
    simp [V, Nat.not_lt.mpr (mem_Ico.mp hh).1]
  calc
    (crossing E).card = ((crossing E).image enc).card := (card_image_of_injOn inj).symm
    _ ≤ T.card := card_le_card sub
    _ = _ := tc
    _ ≤ _ := by
      rw [←sum_range_add_sum_Ico (f:=fun h => (V h).card) (Nat.le_add_right b P), tail]
      omega


/-- This inverse-square window estimate and its summation are due to Yu
Masumoto, LeftToSolve A399492 reduction R1 (PR 124713). The extraction below
keeps the original finite proof and exposes its actual two hypotheses. -/
theorem global_tail (a : ℕ → ℕ) (mono : StrictMono a)
    (inj : Function.Injective (fun i : ℕ =>
      (a (i+1)-a i, a (i+2)-a (i+1)))) (P d b m : ℕ) (bp : 0 < b) :
    (∑ h ∈ Ico b (b+m), ((windows a P d h).card : ℝ)) ≤
      64*(d:ℝ)^2*(1/b-1/(b+m:ℕ)) := by
  classical
  let gap (i : ℕ) := a (i+1)-a i
  have advance (i : ℕ) : a i < a (i+1) := mono (Nat.lt_succ_self i)
  have no_repeat : Function.Injective (fun i : ℕ => (gap i,gap (i+1))) := inj
  have add_gap (i : ℕ) : a i+gap i=a (i+1) := by
    have := advance i
    unfold gap
    omega

  have sum_width (i m : ℕ) :
      (∑ t ∈ Ico i (i+m), (gap t+gap (t+1)))+a i+a (i+1)=a (i+m)+a (i+m+1) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.add_succ,Finset.sum_Ico_succ_top (by omega)]
      simp only [Nat.succ_eq_add_one] at *
      have h := add_gap (i+m)
      have h' := add_gap (i+m+1)
      omega

  let windows (N D r : ℕ) : Finset ℕ :=
    (range N).filter fun i => i+2*r+1<N ∧ a (i+2*r+1)≤a i+D

  /- A window of 2r+1 steps and length at most D contains at least r
  starting points of consecutive-gap pairs of total width at most H. -/
  have many_small {i r H D : ℕ} (large : 2*D<r*H) (short : a (i+2*r+1)≤a i+D) :
      r ≤ ((Ico i (i+2*r)).filter fun t => gap t+gap (t+1)≤H).card := by
    let S := Ico i (i+2*r)
    let bad := S.filter fun t => ¬gap t+gap (t+1)≤H
    have smallSum : (∑ t ∈ S, (gap t+gap (t+1)))≤2*D := by
      have tot := sum_width i (2*r)
      have mid := (advance (i+2*r)).le
      have start := (advance i).le
      dsimp [S]
      omega
    have total : bad.card*H ≤ ∑ t ∈ S, (gap t+gap (t+1)) := by
      calc
        _ = ∑ _t ∈ bad, H := by simp
        _ ≤ ∑ t ∈ bad, (gap t+gap (t+1)) := by
          apply sum_le_sum
          intro t ht
          exact Nat.le_of_lt (Nat.lt_of_not_ge (mem_filter.mp ht).2)
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; omega)
    have br : bad.card<r := by
      by_contra! h
      exact (not_lt_of_ge (by exact (Nat.mul_le_mul_right H h).trans (total.trans smallSum))) large
    have split := card_filter_add_card_filter_not (s:=S) (fun t => gap t+gap (t+1)≤H)
    change _+bad.card=S.card at split
    change r ≤ (S.filter fun t => gap t+gap (t+1)≤H).card
    have cardS : S.card=2*r := by simp [S]
    omega

  /- Each ordered adjacent-gap pair occurs at most once, so there are only
  quadratically many possible short pairs in the entire prefix. -/
  have small_pair_count (N H : ℕ) :
      ((range N).filter fun t => gap t+gap (t+1)≤H).card ≤ (H+1)^2 := by
    let box := range (H+1) ×ˢ range (H+1)
    have ho : box.card=(H+1)^2 := by simp [box,pow_two]
    rw [←ho]
    apply card_le_card_of_injOn (fun i => (gap i,gap (i+1))) _ no_repeat.injOn
    intro i hi
    have := (mem_filter.mp hi).2
    change (gap i,gap (i+1)) ∈ range (H+1) ×ˢ range (H+1)
    simpa only [mem_product,mem_range] using (show gap i<H+1 ∧ gap (i+1)<H+1 by omega)

  /- Count short spans of a given index length over all start positions.
  A fixed adjacent gap pair lies in at most 2r of the windows. -/
  have window_count {N D r H : ℕ} (rp : 0<r) (large : 2*D<r*H) :
      (windows N D r).card ≤ 2*(H+1)^2 := by
    let S := windows N D r
    let B := (range N).filter fun t => gap t+gap (t+1)≤H
    let rel (i t : ℕ) : Prop := i≤t ∧ t < i+2*r
    let : DecidableRel rel := fun i t => inferInstanceAs (Decidable (i≤t ∧ t < i+2*r))
    have low (i : ℕ) (hi : i∈S) : r ≤ (B.bipartiteAbove rel i).card := by
      obtain ⟨endpt,dist⟩ := (mem_filter.mp hi).2
      apply (many_small large dist).trans
      apply card_le_card
      intro t ht
      obtain ⟨hm,hs⟩ := mem_filter.mp ht
      obtain ⟨lo,up⟩ := mem_Ico.mp hm
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),hs⟩,lo,up⟩
    have high (t : ℕ) (_ht : t∈B) : (S.bipartiteBelow rel t).card ≤2*r := by
      apply (card_le_card (t:=Ico (t+1-2*r) (t+1)) ?_).trans
      · rw [Nat.card_Ico]; omega
      · intro i hi
        obtain ⟨lo,up⟩ := (mem_filter.mp hi).2
        exact mem_Ico.mpr ⟨by omega,by omega⟩
    have q := Finset.card_nsmul_le_card_nsmul (R:=ℕ) (s:=S) (t:=B) (m:=r) (n:=2*r) rel low high
    change S.card*r≤B.card*(2*r) at q
    have bd := small_pair_count N H
    change B.card≤(H+1)^2 at bd
    apply Nat.le_of_mul_le_mul_right (c:=r) _ rp
    calc
      _ ≤ B.card*(2*r) := q
      _ ≤ (H+1)^2*(2*r) := Nat.mul_le_mul_right _ bd
      _ = _ := by ring

  have window_moment (N D r : ℕ) (rp : 0<r) :
      (windows N D r).card*r^2 ≤ 32*D^2 := by
    by_cases non : (windows N D r).Nonempty
    · obtain ⟨i,hi⟩ := non
      have short : a (i+2*r+1)≤a i+D := (mem_filter.mp hi).2.2
      have dist : ∀ m : ℕ, a i+m≤a (i+m) := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          have p := advance (i+m)
          change a i+m+1 ≤ a (i+m+1)
          omega
      have small : r≤D := by have h := dist (2*r+1); simp only [←Nat.add_assoc] at h; omega
      let H := 2*D/r+1
      have lb : 2*D<r*H := Nat.lt_mul_div_succ _ rp
      have c := window_count (N:=N) rp lb
      have ub : (H+1)*r≤4*D := by
        have hr := Nat.div_mul_le_self (2*D) r
        dsimp [H]
        nlinarith
      calc
        _ ≤ 2*(H+1)^2*r^2 := Nat.mul_le_mul_right _ c
        _ = 2*((H+1)*r)^2 := by ring
        _ ≤ 2*(4*D)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ub _)
        _ = _ := by ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp non]
      simp

  /- Summing the inverse-square bound by telescoping at an arbitrary cutoff.
  This avoids taking a maximum over the spans of individual windows. -/
  have window_tail (N D b m : ℕ) (bp : 0<b) :
      (∑ r ∈ Ico b (b+m), ((windows N D r).card:ℝ)) ≤
        64*(D:ℝ)^2*(1/b-1/(b+m:ℕ)) := by
    induction m with
    | zero => simp
    | succ m ih =>
      let r := b+m
      have rp : 0<r := by dsimp [r]; omega
      have rpos : (0:ℝ)<r := by exact_mod_cast rp
      have one : (1:ℝ)≤r := by exact_mod_cast rp
      have moment : ((windows N D r).card:ℝ)*(r:ℝ)^2 ≤32*(D:ℝ)^2 := by exact_mod_cast window_moment N D r rp
      have num : ((windows N D r).card:ℝ)*((r:ℝ)*(r+1)) ≤64*(D:ℝ)^2 := by
        have bb : (r:ℝ)*(r+1)≤2*(r:ℝ)^2 := by nlinarith [mul_nonneg rpos.le (sub_nonneg.mpr one)]
        nlinarith [mul_le_mul_of_nonneg_left bb (Nat.cast_nonneg (windows N D r).card)]
      have inv : 1/(r:ℝ)-1/((r:ℝ)+1) = 1/((r:ℝ)*(r+1)) := by field_simp; ring
      have add : ((windows N D r).card:ℝ) ≤64*(D:ℝ)^2*(1/(r:ℝ)-1/((r:ℝ)+1)) := by
        rw [inv,←div_eq_mul_one_div,le_div_iff₀ (by positivity)]
        exact num
      rw [Nat.add_succ,Finset.sum_Ico_succ_top (by omega),Nat.cast_succ]
      change _ + ((windows N D r).card:ℝ) ≤ 64*(D:ℝ)^2*(1/(b:ℝ)-1/((r:ℝ)+1))
      change _ ≤ 64*(D:ℝ)^2*(1/(b:ℝ)-1/(r:ℝ)) at ih
      linarith


  exact window_tail P d b m bp

/-- Uniform crossing bound at one positive queried width. It applies to any
selection of r edges, even if the surrounding prefix contains many other vertices. -/
theorem crossing_sqrt (a : ℕ → ℕ) (ha : StrictMono a)
    (inj : Function.Injective (fun i : ℕ =>
      (a (i+1)-a i, a (i+2)-a (i+1))))
    (E : Finset (ℕ × ℕ)) (P d : ℕ) (hd : 0 < d) (hr : 0 < E.card)
    (hE : ∀ e ∈ E, e.1 < e.2 ∧ e.2 < P ∧ a e.2-a e.1 = d) :
    ((crossing E).card : ℝ) ≤ 4*(E.card:ℝ) + 64*(d:ℝ)*Real.sqrt (E.card:ℝ) := by
  let s := Real.sqrt (E.card:ℝ)
  have hs : 0 < s := Real.sqrt_pos.2 (by exact_mod_cast hr)
  have hss : s^2 = (E.card:ℝ) := Real.sq_sqrt (by positivity)
  have dd : 0 < (d:ℝ) := by exact_mod_cast hd
  let x := 8*(d:ℝ)/s
  let b := ⌈x⌉₊
  have hx : 0 < x := div_pos (by positivity) hs
  have hb : 0 < b := Nat.ceil_pos.mpr hx
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
  have lo : 8*(d:ℝ) ≤ (b:ℝ)*s := (div_le_iff₀ hs).mp (Nat.le_ceil x)
  have hi : (b:ℝ)*s ≤ 8*(d:ℝ)+s := by
    have h := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one hx.le).le hs.le
    dsimp [x] at h
    rw [add_mul, div_mul_cancel₀ _ hs.ne', one_mul] at h
    exact h
  have scaled := mul_le_mul_of_nonneg_right hi hs.le
  have hh : (b:ℝ)*(E.card:ℝ) ≤ 8*(d:ℝ)*s+(E.card:ℝ) := by nlinarith only [hss,scaled]
  have ht := global_tail a ha inj P d b P hb
  have ht' : (∑ h ∈ Ico b (b+P), ((windows a P d h).card : ℝ)) ≤
      64*(d:ℝ)^2/(b:ℝ) := by
    apply ht.trans
    calc
      _ ≤ 64*(d:ℝ)^2*(1/(b:ℝ)) :=
        mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity : 0 ≤ 1/((b+P:ℕ):ℝ))) (by positivity)
      _ = _ := by ring
  have hdiv : 64*(d:ℝ)^2/(b:ℝ) ≤ 8*(d:ℝ)*s := by
    apply (div_le_iff₀ hb').mpr
    nlinarith only [mul_le_mul_of_nonneg_left lo (show 0 ≤ 8*(d:ℝ) by positivity)]
  have raw : ((crossing E).card:ℝ) ≤ 4*((b:ℝ)*(E.card:ℝ)+
      ∑ h ∈ Ico b (b+P), ((windows a P d h).card:ℝ)) := by
    exact_mod_cast crossing_cutoff a ha E P d b hE
  change ((crossing E).card:ℝ) ≤ 4*(E.card:ℝ)+64*(d:ℝ)*s
  linarith [ht'.trans hdiv]

/-- A first-moment loss estimate on distinct positive lattice points (d,r).
Outside a small rectangle the cost is at most d/X. The rectangle contains
at most X^5 points whose individual costs are bounded by X^2. -/
theorem grid_loss (T : Finset (ℕ × ℕ)) (X : ℝ) (hX : 0 < X)
    (hp : ∀ p ∈ T, 0 < p.1 ∧ 0 < p.2) :
    (∑ p ∈ T, min (p.2:ℝ) ((p.1:ℝ)/Real.sqrt (p.2:ℝ))) ≤
      (∑ p ∈ T, (p.1:ℝ))/X + X^7 := by
  classical
  let B := T.filter fun p => (p.2:ℝ) < X^2 ∧ (p.1:ℝ) < X*(p.2:ℝ)
  have sub : B ⊆ Icc 1 ⌊X^3⌋₊ ×ˢ Icc 1 ⌊X^2⌋₊ := by
    intro p hb
    obtain ⟨ht,hr,hd⟩ := mem_filter.mp hb
    obtain ⟨pd,pr⟩ := hp p ht
    apply mem_product.mpr
    refine ⟨mem_Icc.mpr ⟨pd, Nat.le_floor ?_⟩, mem_Icc.mpr ⟨pr,Nat.le_floor hr.le⟩⟩
    calc
      (p.1:ℝ) ≤ X*(p.2:ℝ) := hd.le
      _ ≤ X*X^2 := mul_le_mul_of_nonneg_left hr.le hX.le
      _ = _ := by ring
  have bc : (B.card:ℝ) ≤ X^5 := by
    have cs := card_le_card sub
    simp only [card_product,Nat.card_Icc,Nat.add_sub_cancel] at cs
    calc
      (B.card:ℝ) ≤ (⌊X^3⌋₊:ℝ)*(⌊X^2⌋₊:ℝ) := by exact_mod_cast cs
      _ ≤ X^3*X^2 := mul_le_mul (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity))
        (by positivity) (by positivity)
      _ = _ := by ring
  let extra (p : ℕ × ℕ) : ℝ := if p ∈ B then X^2 else 0
  have cost (p : ℕ × ℕ) (ht : p ∈ T) :
      min (p.2:ℝ) ((p.1:ℝ)/Real.sqrt (p.2:ℝ)) ≤ (p.1:ℝ)/X + extra p := by
    by_cases hb : p ∈ B
    · have hr : (p.2:ℝ) < X^2 := (mem_filter.mp hb).2.1
      dsimp [extra]
      rw [if_pos hb]
      exact (min_le_left _ _).trans (by linarith [show 0 ≤ (p.1:ℝ)/X by positivity])
    · change _ ≤ _ + (if p ∈ B then X^2 else 0)
      rw [if_neg hb, add_zero]
      by_cases hr : X^2 ≤ (p.2:ℝ)
      · have hs : X ≤ Real.sqrt (p.2:ℝ) :=
          (Real.le_sqrt (by positivity) (by positivity)).mpr hr
        exact (min_le_right _ _).trans (div_le_div_of_nonneg_left (by positivity) hX hs)
      · have hd : X*(p.2:ℝ) ≤ p.1 := by
          by_contra! hn
          exact hb (mem_filter.mpr ⟨ht,lt_of_not_ge hr,hn⟩)
        exact (min_le_left _ _).trans ((le_div_iff₀ hX).mpr (by linarith))
  have ex : (∑ p ∈ T, extra p) = (B.card:ℝ)*X^2 := by
    have hsub : B ⊆ T := filter_subset _ _
    calc
      _ = ((T ∩ B).card:ℝ)*X^2 := by simp [extra]
      _ = _ := by rw [inter_eq_right.mpr hsub]
  calc
    _ ≤ ∑ p ∈ T, ((p.1:ℝ)/X + extra p) := sum_le_sum cost
    _ = (∑ p ∈ T, (p.1:ℝ))/X + (B.card:ℝ)*X^2 := by rw [sum_add_distrib,ex,sum_div]
    _ ≤ _ := by
      gcongr
      calc
        (B.card:ℝ)*X^2 ≤ X^5*X^2 := mul_le_mul_of_nonneg_right bc (by positivity)
        _ = X^7 := by ring

end StepEchoWindow
