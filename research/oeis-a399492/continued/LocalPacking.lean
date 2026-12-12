import Mathlib

/-!
# Local packing from distinct consecutive gap pairs

For any interval of L+1 successive positive gaps, the L overlapping pairs
of gaps are distinct. At most (t choose 2) of them have sum at most t.
Summation over t gives the discrete bound in `threshold`. Optimizing it at
the integer square root of 2L gives `cubic`, with the sharp leading constant.
The finite Hölder bound in `step_echo_crossing` controls all strictly crossing
ordered edge pairs. The final theorem gives an elementary lower bound for energy.
-/

namespace StepEcho.Packing
open Finset

private theorem triangle (t : ℕ) : ∑ i ∈ range t, i = t.choose 2 := by
  induction t with
  | zero => decide
  | succ t ih => rw [sum_range_succ, ih, Nat.choose_succ_succ]; simp [add_comm]

/-- The exact discrete family of bounds, before optimizing the threshold.
The two endpoint gaps of the window each contribute at least one. -/
theorem threshold (a : ℕ → ℕ) (ha : StrictMono a)
    (hinj : Function.Injective (fun i : ℕ =>
      (a (i+1) - a i, a (i+2) - a (i+1))))
    (l L t : ℕ) :
    t*L ≤ 2*(a (l+L+1) - a l - 1) + t.choose 3 := by
  classical
  let g (i : ℕ) := a (i+1) - a i
  let w (i : ℕ) := g (l+i) + g (l+i+1)
  have positive (j : ℕ) : 0 < g j := Nat.sub_pos_of_lt (ha (Nat.lt_succ_self j))
  have step (j : ℕ) : a j + g j = a (j+1) :=
    Nat.add_sub_of_le (ha.monotone (Nat.le_succ j))
  have light (s : ℕ) : ((range L).filter fun i => w i ≤ s).card ≤ s.choose 2 := by
    let label (i : ℕ) : Σ _ : ℕ, ℕ := ⟨w i-1, g (l+i)-1⟩
    have h := card_le_card_of_injOn (s := (range L).filter fun i => w i ≤ s)
      (t := (range s).sigma fun n => range n) label (by
        intro i hi
        obtain ⟨_, h⟩ := mem_filter.mp hi
        obtain hp := positive (l+i)
        obtain hq := positive (l+i+1)
        apply mem_sigma.mpr
        constructor
        · apply mem_range.mpr
          change w i-1 < s
          dsimp [w] at h ⊢
          omega
        · apply mem_range.mpr
          change g (l+i)-1 < w i-1
          dsimp [w]
          omega) (by
        intro i _ j _ he
        have h1 := congrArg Sigma.fst he
        have h2 := congrArg (fun x : Σ _ : ℕ, ℕ => x.2) he
        dsimp [label,w] at h1 h2
        have p := positive (l+i)
        have q := positive (l+j)
        have e : l+i=l+j := hinj (Prod.ext (by change g (l+i)=g (l+j); omega)
          (by change g (l+i+1)=g (l+j+1); omega))
        omega)
    simpa only [card_sigma,card_range,triangle] using h
  have deficit (s : ℕ) : ∑ i ∈ range L, (s-w i) ≤ s.choose 3 := by
    induction s with
    | zero => simp
    | succ s ih =>
      have add (i : ℕ) : s+1-w i = (s-w i)+(if w i ≤ s then 1 else 0) := by
        split <;> omega
      simp_rw [add, sum_add_distrib]
      rw [Nat.choose_succ_succ]
      simpa [Finset.sum_boole, add_comm] using Nat.add_le_add ih (light s)
  have telescope (q : ℕ) : 2*a l + ∑ i ∈ range q, w i + g l + g (l+q) =
      2*a (l+q+1) := by
    induction q with
    | zero => simpa using (show 2*a l + g l + g l = 2*a (l+1) by have := step l; omega)
    | succ q ih =>
      rw [sum_range_succ]
      have hs := step (l+q+1)
      change 2*a l + ((∑ i ∈ range q, w i) + (g (l+q)+g (l+q+1))) +
        g l + g (l+q+1) = 2*a (l+q+1+1)
      omega
  have hs : (∑ i ∈ range L, w i) ≤ 2*(a (l+L+1) - a l - 1) := by
    have := telescope L
    have := positive l
    have := positive (l+L)
    omega
  calc
    t*L = ∑ _i ∈ range L, t := by simp [mul_comm]
    _ ≤ ∑ i ∈ range L, (w i + (t-w i)) := sum_le_sum fun i _ => by omega
    _ = _ := sum_add_distrib
    _ ≤ _ := Nat.add_le_add hs (deficit t)

private theorem six_choose (s : ℕ) : 6*(s+1).choose 3 + s = s^3 := by
  have two (n : ℕ) : 2*n.choose 2 + n = n^2 := by
    induction n with
    | zero => decide
    | succ n ih =>
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
      nlinarith
  induction s with
  | zero => decide
  | succ s ih =>
    rw [Nat.choose_succ_succ (s+1) 2]
    nlinarith [two (s+1)]

/-- The packing inequality on any nonempty window, with natural-number
exponents and the optimal asymptotic coefficient. -/
theorem cubic (a : ℕ → ℕ) (ha : StrictMono a)
    (hinj : Function.Injective (fun i : ℕ =>
      (a (i+1) - a i, a (i+2) - a (i+1)))) (l j : ℕ) (h : l < j) :
    2*(j-l-1)^3 ≤ 9*(a j-a l-1)^2 := by
  obtain ⟨L, rfl⟩ : ∃ L, j=l+L+1 := ⟨j-l-1, by omega⟩
  let d := a (l+L+1) - a l - 1
  let s := (2*L).sqrt
  have hroot : s^2 ≤ 2*L := Nat.sqrt_le' _
  have hu : 2*L ≤ (s+1)^2 := (Nat.lt_succ_sqrt' _).le
  have ht : (s+1)*L ≤ 2*d + (s+1).choose 3 := threshold a ha hinj l L (s+1)
  have hcube := Nat.mul_le_mul_left s hroot
  have hs : (s+1)*L ≤ 3*d := by
    nlinarith only [ht, six_choose s, hcube, Nat.zero_le s, Nat.zero_le L]
  have sq := Nat.mul_le_mul hs hs
  have left := Nat.mul_le_mul_right (L^2) hu
  have idx : l+L+1-l-1 = L := by omega
  rw [idx]
  change 2*L^3 ≤ 9*d^2
  nlinarith only [left, sq]

private theorem moment_interpolation (N : ℕ) (m : ℕ → ℕ) :
    (∑ i ∈ range N, (m i)^2)^3 ≤ N*(∑ i ∈ range N, (m i)^3)^2 := by
  let x (i : ℕ) := (m i : ℝ)
  have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg
    (range N) (f:=fun i => (x i)^2) (p:=3/2) (by norm_num) (fun i _ => sq_nonneg _)
  have hpow (i : ℕ) : ((x i)^2)^(3/2 : ℝ) = (x i)^3 := by
    rw [← Real.rpow_natCast_mul (by dsimp [x]; positivity : 0 ≤ x i)]
    norm_num
  simp only [hpow, card_range] at h
  have hs := Nat.zero_le N
  have hsum : 0 ≤ ∑ i ∈ range N, (x i)^2 := sum_nonneg fun _ _ => sq_nonneg _
  have hsq := (sq_le_sq₀ (Real.rpow_nonneg hsum _) (by positivity)).mpr h
  rw [mul_pow, ← Real.rpow_mul_natCast hsum,
    ← Real.rpow_mul_natCast (by exact_mod_cast hs : (0 : ℝ) ≤ N)] at hsq
  norm_num at hsq
  dsimp [x] at hsq
  exact_mod_cast hsq

/-- If each query has at most twice its edge count times its interior
occupancy in ordered crossings, the cubic packing estimate yields an
unconditional sixth-power comparison with the gap energy. -/
theorem crossing_moment (N Q : ℕ) (cross edges inside width : ℕ → ℕ)
    (hcross : ∀ i ∈ range N, cross i ≤ 2*(edges i)*(inside i))
    (hpack : ∀ i ∈ range N, 2*(inside i)^3 ≤ 9*(width i)^2)
    (hedges : (∑ i ∈ range N, (edges i)^2) ≤ Q)
    (hwidth : (∑ i ∈ range N, (width i)^2) ≤ Q) :
    (∑ i ∈ range N, cross i)^6 ≤ 1296*N*Q^5 := by
  let U := ∑ i ∈ range N, (inside i)^2
  let V := ∑ i ∈ range N, (inside i)^3
  let S := ∑ i ∈ range N, edges i * inside i
  let C := ∑ i ∈ range N, cross i
  have hc : C ≤ 2*S := by
    simpa [C,S,Finset.mul_sum, mul_assoc] using sum_le_sum hcross
  have hv : 2*V ≤ 9*Q := by
    have h := sum_le_sum hpack
    simp only [← mul_sum] at h
    exact h.trans (Nat.mul_le_mul_left _ hwidth)
  have hcs : S^2 ≤ Q*U :=
    (sum_mul_sq_le_sq_mul_sq (range N) edges inside).trans (Nat.mul_le_mul_right _ hedges)
  have hc2 : C^2 ≤ 4*Q*U := by
    nlinarith only [Nat.pow_le_pow_left hc 2, hcs]
  have hUV := moment_interpolation N inside
  change U^3 ≤ N*V^2 at hUV
  have hscale : 4*U^3 ≤ N*(2*V)^2 := by nlinarith only [hUV]
  change C^6 ≤ _
  calc
    C^6 = (C^2)^3 := by ring
    _ ≤ (4*Q*U)^3 := Nat.pow_le_pow_left hc2 3
    _ = (16*Q^3)*(4*U^3) := by ring
    _ ≤ (16*Q^3)*(N*(2*V)^2) := Nat.mul_le_mul_left _ hscale
    _ ≤ (16*Q^3)*(N*(9*Q)^2) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hv 2))
    _ = _ := by ring

/-- Number of ordered pairs of edges whose endpoints strictly interlace. -/
def crossings (E : Finset (ℕ × ℕ)) : ℕ :=
  ((E ×ˢ E).filter (fun w =>
    (w.1.1 < w.2.1 ∧ w.2.1 < w.1.2 ∧ w.1.2 < w.2.2) ∨
    (w.2.1 < w.1.1 ∧ w.1.1 < w.2.2 ∧ w.2.2 < w.1.2))).card

/-- Orient a strictly crossing pair by its earlier start. Its later start
lies inside the first interval and determines the second interval uniquely. -/
private lemma count_crossings (a : ℕ → ℕ) (ha : StrictMono a)
    (E : Finset (ℕ × ℕ)) (d m : ℕ)
    (hE : ∀ e ∈ E, e.1 < e.2 ∧ a e.2 - a e.1 = d)
    (hspan : ∀ e ∈ E, e.2-e.1-1 ≤ m) :
    crossings E ≤ 2 * E.card * m := by
  classical
  let C (e f : ℕ × ℕ) := e.1 < f.1 ∧ f.1 < e.2 ∧ e.2 < f.2
  let R := (E ×ˢ E).filter fun w => C w.1 w.2 ∨ C w.2 w.1
  let pack (e f : ℕ × ℕ) := (e, f.1-e.1-1)
  let enc (w : (ℕ × ℕ) × (ℕ × ℕ)) :=
    if w.1.1 < w.2.1 then (pack w.1 w.2,0) else (pack w.2 w.1,1)
  have pm {e f : ℕ × ℕ} (he : e ∈ E) (hc : C e f) :
      pack e f ∈ E ×ˢ range m := by
    obtain ⟨h1,h2,_⟩ := hc
    have hs := hspan e he
    exact mem_product.mpr ⟨he, mem_range.mpr (by dsimp [pack]; omega)⟩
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
  change R.card ≤ 2*E.card*m
  simpa [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using card

/-- For equal-width edge queries on a sequence with distinct ordered gap
pairs, the accumulated number of strictly crossing pairs is sublinear in
the energy once the energy grows faster than the number of queries. -/
theorem crossing_prefix (a : ℕ → ℕ) (ha : StrictMono a)
    (hinj : Function.Injective (fun i : ℕ =>
      (a (i+1) - a i, a (i+2) - a (i+1))))
    (N Q : ℕ) (E : ℕ → Finset (ℕ × ℕ)) (width : ℕ → ℕ)
    (hedge : ∀ i ∈ range N, ∀ e ∈ E i, e.1 < e.2 ∧ a e.2-a e.1 = width i)
    (hedges : (∑ i ∈ range N, (E i).card^2) ≤ Q)
    (hwidth : (∑ i ∈ range N, (width i)^2) ≤ Q) :
    (∑ i ∈ range N, crossings (E i))^6 ≤ 1296*N*Q^5 := by
  classical
  let interior (e : ℕ × ℕ) := e.2-e.1-1
  let m (i : ℕ) := (E i).sup interior
  apply crossing_moment N Q (fun i => crossings (E i)) (fun i => (E i).card) m width
    _ _ hedges hwidth
  · intro i hi
    exact count_crossings a ha (E i) (width i) (m i) (hedge i hi)
      (fun e he => Finset.le_sup (f:=interior) he)
  · intro i hi
    by_cases hne : (E i).Nonempty
    · obtain ⟨e, he, hmax⟩ := exists_mem_eq_sup (E i) hne interior
      obtain ⟨hlt, hw⟩ := hedge i hi e he
      have h := cubic a ha hinj e.1 e.2 hlt
      rw [hw] at h
      change 2*((E i).sup interior)^3 ≤ _
      rw [hmax]
      exact h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le (width i) 1) 2))
    · have hem := not_nonempty_iff_eq_empty.mp hne
      simp [m,hem]

/-- Specialization to the step-echo recurrence. Only the initial gap, exact recurrence, and distinct consecutive gap pairs enter. -/
theorem step_echo_crossing (a g : ℕ → ℕ) (ha : StrictMono a)
    (hinj : Function.Injective (fun i : ℕ =>
      (a (i+1) - a i, a (i+2) - a (i+1))))
    (E : ℕ → Finset (ℕ × ℕ))
    (hedge : ∀ i, ∀ e ∈ E i, e.1 < e.2 ∧ a e.2-a e.1 = g i)
    (h0 : g 0 = 1) (hstep : ∀ i, g (i+1) = 1+(E i).card) (N : ℕ) :
    (∑ i ∈ range N, crossings (E i))^6 ≤
      1296*N*(∑ i ∈ range N, (g (i+1))^2)^5 := by
  apply crossing_prefix a ha hinj N _ E g (fun i _ => hedge i)
  · apply sum_le_sum
    intro i _
    apply Nat.pow_le_pow_left
    rw [hstep i]
    omega
  · have hn : 1 ≤ g N := by
      cases N with
      | zero => simp [h0]
      | succ n => rw [hstep]; omega
    have hsum := (sum_range_succ (fun i => (g i)^2) N).symm.trans
      (sum_range_succ' (fun i => (g i)^2) N)
    rw [h0] at hsum
    nlinarith only [hsum, Nat.pow_le_pow_left hn 2]

/-- An elementary quadratic lower bound using the number of positive
lattice points of squared radius at most s. -/
theorem energy_lower (g : ℕ → ℕ) (hg : ∀ i, 0 < g i) (h0 : g 0 = 1)
    (hinj : Function.Injective (fun i : ℕ => (g i, g (i+1)))) (N : ℕ) :
    N*(N+1) ≤ 4*∑ i ∈ range N, (g (i+1))^2 := by
  classical
  let w (i : ℕ) := (g i)^2 + (g (i+1))^2
  have light (s : ℕ) : ((range N).filter fun i => w i ≤ s).card ≤ s := by
    have h := card_le_card_of_injOn (s := (range N).filter fun i => w i ≤ s)
      (t := (range s.sqrt) ×ˢ (range s.sqrt))
      (fun i => (g i-1,g (i+1)-1)) (by
        intro i hi
        have h := (mem_filter.mp hi).2
        change (g i)^2 + (g (i+1))^2 ≤ s at h
        have hp : g i ≤ s.sqrt := Nat.le_sqrt.mpr (by nlinarith only [h, Nat.zero_le ((g (i+1))^2)])
        have hq : g (i+1) ≤ s.sqrt := Nat.le_sqrt.mpr (by nlinarith only [h, Nat.zero_le ((g i)^2)])
        exact mem_product.mpr ⟨mem_range.mpr (by change g i-1 < s.sqrt; have := hg i; omega),
          mem_range.mpr (by change g (i+1)-1 < s.sqrt; have := hg (i+1); omega)⟩) (by
        intro i _ j _ he
        obtain ⟨hp,hq⟩ := Prod.mk.inj he
        apply hinj
        change g i-1=g j-1 at hp
        change g (i+1)-1=g (j+1)-1 at hq
        exact Prod.ext (by change g i=g j; have := hg i; have := hg j; omega)
          (by change g (i+1)=g (j+1); have := hg (i+1); have := hg (j+1); omega))
    simpa only [card_product,card_range] using h.trans
      (by simpa only [card_product,card_range] using Nat.sqrt_le s)
  have deficit (s : ℕ) : ∑ i ∈ range N, (s-w i) ≤ s.choose 2 := by
    induction s with
    | zero => simp
    | succ s ih =>
      have add (i : ℕ) : s+1-w i = (s-w i)+(if w i ≤ s then 1 else 0) := by
        split <;> omega
      simp_rw [add, sum_add_distrib]
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
      simpa [Finset.sum_boole,add_comm] using Nat.add_le_add ih (light s)
  have mass : N*N ≤ (∑ i ∈ range N, w i) + N.choose 2 := calc
    _ = ∑ _i ∈ range N, N := by simp
    _ ≤ ∑ i ∈ range N, (w i+(N-w i)) := sum_le_sum fun _ _ => by omega
    _ = _ := sum_add_distrib
    _ ≤ _ := Nat.add_le_add_left (deficit N) _
  have two (n : ℕ) : 2*n.choose 2 + n = n^2 := by
    induction n with
    | zero => decide
    | succ n ih => rw [Nat.choose_succ_succ, Nat.choose_one_right]; nlinarith
  have tel := (sum_range_succ (fun i => (g i)^2) N).symm.trans
    (sum_range_succ' (fun i => (g i)^2) N)
  rw [h0] at tel
  simp only [w,sum_add_distrib] at mass
  nlinarith only [mass, tel, two N, Nat.pow_le_pow_left (hg N) 2]

end StepEcho.Packing
