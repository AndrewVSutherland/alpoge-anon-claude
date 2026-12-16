import P.MilnorWoodMethod.BoundedCocycles.BirationalData

noncomputable section

open Finset

namespace Arithmetic.MilnorWood.Order

private def arithmeticOrder_14 {α : Type} [LinearOrder α] (a b : α) : ℝ :=
  if a < b then 1 else if b < a then -1 else 0

private lemma unfoldExfalso {α : Type} [LinearOrder α] (a b c : α) :
    |arithmeticOrder_14 a b + arithmeticOrder_14 b c + arithmeticOrder_14 c a| ≤ 1 := by
  unfold arithmeticOrder_14
  split_ifs <;> first | (exfalso; order) | norm_num

private lemma sumIdentity_803 {k m : ℕ} (ι : Fin k → Fin m) (H : Fin m → ℝ)
    (b : Fin k → ℝ) : ∑ j, H (ι j) * b j = ∑ q, H q * ∑ j with ι j = q, b j := by
  rw [← Finset.sum_fiberwise Finset.univ ι (fun j => H (ι j) * b j)]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [(Finset.mem_filter.1 hj).2]

private lemma sumIdentity_711 {k m : ℕ} (ι : Fin k → Fin m) (G : Fin m → Fin m → ℝ)
    (a b : Fin k → ℝ) : ∑ i, ∑ j, G (ι i) (ι j) * a i * b j =
      ∑ p, ∑ q, G p q * (∑ i with ι i = p, a i) * ∑ j with ι j = q, b j := by
  have h1 : ∀ i, ∑ j, G (ι i) (ι j) * a i * b j =
      (∑ q, G (ι i) q * ∑ j with ι j = q, b j) * a i := by
    intro i
    rw [← sumIdentity_803 ι (G (ι i)) b, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp_rw [h1]
  have h2 := sumIdentity_803 ι (fun p => ∑ q, G p q * ∑ j with ι j = q, b j) a
  rw [h2]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun q _ => by ring

private lemma sumEqStar {m : ℕ} (w : Fin m → ℂ) :
    ∑ p, ∑ q, arithmeticOrder_14 p q * (w p).re * (w q).im =
      ∑ q, ∑ p with p < q, (star (w p) * w q).im := by
  have hsplit : ∀ p q : Fin m, arithmeticOrder_14 p q * (w p).re * (w q).im =
      (if p < q then (w p).re * (w q).im else 0) - if q < p then (w p).re * (w q).im else 0 := by
    intro p q
    unfold arithmeticOrder_14
    split_ifs <;> first | (exfalso; order) | ring
  have hUopenInProof : ∀ p q : Fin m, (if p < q then (star (w p) * w q).im else 0) =
      (if p < q then (w p).re * (w q).im else 0) - if p < q then (w q).re * (w p).im else 0 := by
    intro p q
    split_ifs
    · simp only [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    · ring
  simp_rw [Finset.sum_filter, hUopenInProof, hsplit, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun p q => if p < q then (w p).re * (w q).im else 0)]

private lemma sumBound_159 (hP : StarCondition) {k m : ℕ} (ι : Fin k → Fin m) (v : Fin k → ℂ)
    (hvImpl : ∑ i, v i = 0) :
    2 * Real.pi * |∑ i, ∑ j, arithmeticOrder_14 (ι i) (ι j) * (v i).re * (v j).im| ≤
      (∑ i, ‖v i‖) ^ 2 := by
  set w : Fin m → ℂ := fun p => ∑ i with ι i = p, v i
  have hw : ∑ p, w p = 0 := by
    simp only [w]
    rw [Finset.sum_fiberwise]
    exact hvImpl
  have hnorm : ∑ p, ‖w p‖ ≤ ∑ i, ‖v i‖ :=
    calc ∑ p, ‖w p‖ ≤ ∑ p, ∑ i with ι i = p, ‖v i‖ :=
          Finset.sum_le_sum fun p _ => norm_sum_le _ _
      _ = ∑ i, ‖v i‖ := Finset.sum_fiberwise Finset.univ ι _
  have hreImpl : ∀ p, ∑ i with ι i = p, (v i).re = (w p).re := fun p => by
    simp only [w, Complex.re_sum]
  have himImpl : ∀ p, ∑ i with ι i = p, (v i).im = (w p).im := fun p => by
    simp only [w, Complex.im_sum]
  have hsum : ∑ i, ∑ j, arithmeticOrder_14 (ι i) (ι j) * (v i).re * (v j).im =
      ∑ q, ∑ p with p < q, (star (w p) * w q).im := by
    have h := sumIdentity_711 ι arithmeticOrder_14 (fun i => (v i).re) (fun j => (v j).im)
    rw [h]
    simp_rw [hreImpl, himImpl]
    exact sumEqStar w
  rw [hsum]
  calc _ ≤ (∑ p, ‖w p‖) ^ 2 := hP m w hw
    _ ≤ _ := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _) hnorm 2

private lemma sumBound_145 (hP : StarCondition) {α : Type} [LinearOrder α] {k : ℕ} (y : Fin k → α)
    (v : Fin k → ℂ) (hvImpl : ∑ i, v i = 0) :
    2 * Real.pi * |∑ i, ∑ j, arithmeticOrder_14 (y i) (y j) * (v i).re * (v j).im| ≤
      (∑ i, ‖v i‖) ^ 2 := by
  classical
  set S := Finset.univ.image y
  let φ := S.orderIsoOfFin rfl
  let ι : Fin k → Fin S.card := fun i => φ.symm ⟨y i, Finset.mem_image_of_mem y (Finset.mem_univ i)⟩
  have hι : ∀ i j, arithmeticOrder_14 (y i) (y j) = arithmeticOrder_14 (ι i) (ι j) := by
    intro i j
    simp only [arithmeticOrder_14, ι, OrderIso.lt_iff_lt, Subtype.mk_lt_mk]
  simp_rw [hι]
  exact sumBound_159 hP ι v hvImpl

section reduceInProof_6

variable {T : Type} [LinearOrder T]

private def toEquivInProof (z : T ≃o T) (n : ℤ) (t : T) : T := (z.toEquiv ^ n) t

private lemma toEquivEqT (z : T ≃o T) (t : T) : toEquivInProof z 0 t = t := by
  simp [toEquivInProof]

private lemma toEquivIdentity_3 (z : T ≃o T) (a b : ℤ) (t : T) :
    toEquivInProof z (a + b) t = toEquivInProof z a (toEquivInProof z b t) := by
  simp [toEquivInProof, zpow_add, Equiv.Perm.mul_apply]

private lemma toEquivIdentity (z : T ≃o T) (t : T) : toEquivInProof z 1 t = z t := by
  simp [toEquivInProof]

private lemma toEquivEqPow (z : T ≃o T) (n : ℕ) (t : T) : toEquivInProof z n t = z^[n] t := by
  simp [toEquivInProof, zpow_natCast, Equiv.Perm.coe_pow]

private lemma toEquivIff (z : T ≃o T) (n : ℤ) (a b : T) :
    toEquivInProof z n a ≤ toEquivInProof z n b ↔ a ≤ b := by
  induction n using Int.induction_on with
  | zero => simp [toEquivEqT]
  | succ n ih =>
    rw [add_comm, toEquivIdentity_3, toEquivIdentity_3, toEquivIdentity, toEquivIdentity, z.le_iff_le, ih]
  | pred n ih =>
    have key : ∀ x, toEquivInProof z (-(n : ℤ)) x = toEquivInProof z 1 (toEquivInProof z (-(n : ℤ) - 1) x) := by
      intro x
      rw [← toEquivIdentity_3]
      congr 1
      ring
    rw [← ih, key a, key b, toEquivIdentity, toEquivIdentity, z.le_iff_le]

private lemma toEquivIff_2 (z : T ≃o T) (n : ℤ) (a b : T) :
    toEquivInProof z n a < toEquivInProof z n b ↔ a < b := by
  simp only [lt_iff_not_ge, toEquivIff]

private lemma toEquivIdentity_2 (z : T ≃o T) {g : T → T} (hgzImpl : ∀ t, g (z t) = z (g t)) (n : ℤ)
    (t : T) : g (toEquivInProof z n t) = toEquivInProof z n (g t) := by
  induction n using Int.induction_on generalizing t with
  | zero => simp [toEquivEqT]
  | succ n ih => rw [add_comm, toEquivIdentity_3, toEquivIdentity_3, toEquivIdentity, toEquivIdentity, hgzImpl, ih]
  | pred n ih =>
    have key : ∀ x, toEquivInProof z (-(n : ℤ)) x = z (toEquivInProof z (-(n : ℤ) - 1) x) := by
      intro x
      rw [← toEquivIdentity, ← toEquivIdentity_3]
      congr 1
      ring
    apply z.injective
    rw [← hgzImpl, ← key, ← key, ih]

variable (z : T ≃o T) (hz : ∀ s t, ∃ n : ℕ, t < z^[n] s)
include hz

private lemma bStrictBound_2 (s : T) : s < z s := by
  by_contra h
  replace h := not_lt.mp h
  obtain ⟨n, hn⟩ := hz s s
  have : ∀ m : ℕ, z^[m] s ≤ s := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact (z.monotone ih).trans h
  exact (this n).not_gt hn

private lemma strictMonoGtToEquiv (s : T) : StrictMono fun n : ℤ => toEquivInProof z n s := by
  refine strictMono_int_of_lt_succ fun n => ?_
  rw [add_comm, toEquivIdentity_3, toEquivIdentity]
  exact bStrictBound_2 z hz _

private lemma toEquivBound_2 (s t : T) :
    ∃ n : ℤ, toEquivInProof z n s ≤ t ∧ t < toEquivInProof z (n + 1) s := by
  obtain ⟨M, hM⟩ := hz s t
  obtain ⟨L, hL⟩ := hz t s
  rw [← toEquivEqPow] at hM hL
  have hlowImpl : toEquivInProof z (-(L : ℤ)) s ≤ t := by
    rw [← toEquivIff z L, ← toEquivIdentity_3, add_neg_cancel, toEquivEqT]
    exact hL.le
  have hbdd : ∀ n : ℤ, toEquivInProof z n s ≤ t → n ≤ M := fun n hn =>
    ((strictMonoGtToEquiv z hz s).lt_iff_lt.1 (hn.trans_lt hM)).le
  obtain ⟨n, hn, hmax⟩ := Int.exists_greatest_of_bdd ⟨M, hbdd⟩ ⟨_, hlowImpl⟩
  exact ⟨n, hn, lt_of_not_ge fun h => by have := hmax (n + 1) h; omega⟩

private def arithmeticOrder_10 (s t : T) : ℤ := Classical.choose (toEquivBound_2 z hz s t)

private lemma toEquivBound (s t : T) :
    toEquivInProof z (arithmeticOrder_10 z hz s t) s ≤ t ∧ t < toEquivInProof z (arithmeticOrder_10 z hz s t + 1) s :=
  Classical.choose_spec (toEquivBound_2 z hz s t)

private lemma nIdentity_59 {s t : T} {n : ℤ} (h1 : toEquivInProof z n s ≤ t)
    (h2 : t < toEquivInProof z (n + 1) s) : arithmeticOrder_10 z hz s t = n := by
  obtain ⟨h3, h4⟩ := toEquivBound z hz s t
  have hm := strictMonoGtToEquiv z hz s
  have ha : n < arithmeticOrder_10 z hz s t + 1 := hm.lt_iff_lt.1 (h1.trans_lt h4)
  have hb : arithmeticOrder_10 z hz s t < n + 1 := hm.lt_iff_lt.1 (h3.trans_lt h2)
  omega

private lemma toEquivEqAdd (s t : T) (a b : ℤ) :
    arithmeticOrder_10 z hz (toEquivInProof z a s) (toEquivInProof z b t) = arithmeticOrder_10 z hz s t + b - a := by
  obtain ⟨h1, h2⟩ := toEquivBound z hz s t
  apply nIdentity_59
  · rw [← toEquivIdentity_3, show arithmeticOrder_10 z hz s t + b - a + a = b + arithmeticOrder_10 z hz s t by ring,
      toEquivIdentity_3, toEquivIff]
    exact h1
  · rw [← toEquivIdentity_3, show arithmeticOrder_10 z hz s t + b - a + 1 + a = b + (arithmeticOrder_10 z hz s t + 1)
      by ring, toEquivIdentity_3, toEquivIff_2]
    exact h2

private lemma nIdentityMonotoneEq {g : T → T} (hg : StrictMono g) (hgzImpl : ∀ t, g (z t) = z (g t))
    (s t : T) : arithmeticOrder_10 z hz (g s) (g t) = arithmeticOrder_10 z hz s t := by
  obtain ⟨h1, h2⟩ := toEquivBound z hz s t
  apply nIdentity_59
  · rw [← toEquivIdentity_2 z hgzImpl]
    exact hg.monotone h1
  · rw [← toEquivIdentity_2 z hgzImpl]
    exact hg h2

private lemma nIdentityZeroAddLe {b s t : T} (hs : b ≤ s ∧ s < z b) (ht : b ≤ t ∧ t < z b) :
    arithmeticOrder_10 z hz s t = if s ≤ t then 0 else -1 := by
  split_ifs with h
  · apply nIdentity_59
    · rwa [toEquivEqT]
    · rw [zero_add, toEquivIdentity]
      exact ht.2.trans_le (z.monotone hs.1)
  · replace h := not_le.mp h
    apply nIdentity_59
    · rw [← toEquivIff z 1, ← toEquivIdentity_3, add_neg_cancel, toEquivEqT,
        toEquivIdentity]
      exact hs.2.le.trans (z.monotone ht.1)
    · rwa [neg_add_cancel, toEquivEqT]

private def arithmeticOrder_9 (s t : T) : ℝ := ((arithmeticOrder_10 z hz s t : ℝ) - arithmeticOrder_10 z hz t s) / 2

private def reduce (b t : T) : T := toEquivInProof z (-arithmeticOrder_10 z hz b t) t

private lemma bLeReduce (b t : T) : b ≤ reduce z hz b t ∧ reduce z hz b t < z b := by
  obtain ⟨h1, h2⟩ := toEquivBound z hz b t
  have ht : toEquivInProof z (arithmeticOrder_10 z hz b t) (reduce z hz b t) = t := by
    rw [reduce, ← toEquivIdentity_3, add_neg_cancel, toEquivEqT]
  set n := arithmeticOrder_10 z hz b t
  rw [← ht, toEquivIff] at h1
  rw [← ht, toEquivIdentity_3, toEquivIff_2, toEquivIdentity] at h2
  exact ⟨h1, h2⟩

private lemma reduceIdentity_10 (b s t : T) : arithmeticOrder_9 z hz s t =
    arithmeticOrder_14 (reduce z hz b s) (reduce z hz b t) / 2 + arithmeticOrder_10 z hz b t - arithmeticOrder_10 z hz b s := by
  have hs : s = toEquivInProof z (arithmeticOrder_10 z hz b s) (reduce z hz b s) := by
    rw [reduce, ← toEquivIdentity_3, add_neg_cancel, toEquivEqT]
  have ht : t = toEquivInProof z (arithmeticOrder_10 z hz b t) (reduce z hz b t) := by
    rw [reduce, ← toEquivIdentity_3, add_neg_cancel, toEquivEqT]
  have hst := toEquivEqAdd z hz (reduce z hz b s) (reduce z hz b t)
    (arithmeticOrder_10 z hz b s) (arithmeticOrder_10 z hz b t)
  have htsImpl := toEquivEqAdd z hz (reduce z hz b t) (reduce z hz b s)
    (arithmeticOrder_10 z hz b t) (arithmeticOrder_10 z hz b s)
  rw [← hs, ← ht] at hst
  rw [← hs, ← ht] at htsImpl
  have h1 := nIdentityZeroAddLe z hz (bLeReduce z hz b s) (bLeReduce z hz b t)
  have h2 := nIdentityZeroAddLe z hz (bLeReduce z hz b t) (bLeReduce z hz b s)
  unfold arithmeticOrder_9
  rw [hst, htsImpl, h1, h2]
  unfold arithmeticOrder_14
  push_cast
  split_ifs <;> first | (exfalso; order) | ring

end reduceInProof_6

theorem unfoldReduceIdentity : StarConditionCondition := by
  intro hP T _ z hz
  refine ⟨arithmeticOrder_9 z hz, ⟨fun s t => ?_, fun r s t => ?_, ?_⟩, fun s t => ?_, ?_⟩
  · unfold arithmeticOrder_9
    ring
  · unfold arithmeticOrder_2
    rw [reduceIdentity_10 z hz r r s, reduceIdentity_10 z hz r s t, reduceIdentity_10 z hz r t r]
    have h := unfoldExfalso (reduce z hz r r) (reduce z hz r s) (reduce z hz r t)
    rw [show arithmeticOrder_14 (reduce z hz r r) (reduce z hz r s) / 2 + arithmeticOrder_10 z hz r s -
        arithmeticOrder_10 z hz r r + (arithmeticOrder_14 (reduce z hz r s) (reduce z hz r t) / 2 +
        arithmeticOrder_10 z hz r t - arithmeticOrder_10 z hz r s) + (arithmeticOrder_14 (reduce z hz r t)
        (reduce z hz r r) / 2 + arithmeticOrder_10 z hz r r - arithmeticOrder_10 z hz r t) =
        (arithmeticOrder_14 (reduce z hz r r) (reduce z hz r s) + arithmeticOrder_14 (reduce z hz r s)
        (reduce z hz r t) + arithmeticOrder_14 (reduce z hz r t) (reduce z hz r r)) / 2 by ring,
      abs_div, abs_two]
    linarith
  · intro k x v hvImpl
    cases k with
    | zero => simp
    | succ k =>
      set b := x 0
      have hR : ∑ i, (v i).re = 0 := by rw [← Complex.re_sum, hvImpl, Complex.zero_re]
      have hI : ∑ i, (v i).im = 0 := by rw [← Complex.im_sum, hvImpl, Complex.zero_im]
      have hc : ∀ i j, arithmeticOrder_9 z hz (x i) (x j) * (v i).re * (v j).im =
          arithmeticOrder_14 (reduce z hz b (x i)) (reduce z hz b (x j)) * (v i).re * (v j).im / 2 +
            (v i).re * ((arithmeticOrder_10 z hz b (x j) : ℝ) * (v j).im) -
            (arithmeticOrder_10 z hz b (x i) : ℝ) * (v i).re * (v j).im := by
        intro i j
        rw [reduceIdentity_10 z hz b]
        ring
      have h1 : ∑ i, ∑ j, (v i).re * ((arithmeticOrder_10 z hz b (x j) : ℝ) * (v j).im) = 0 := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hR, zero_mul]
      have h2 : ∑ i, ∑ j, (arithmeticOrder_10 z hz b (x i) : ℝ) * (v i).re * (v j).im = 0 := by
        simp_rw [← Finset.mul_sum, hI, mul_zero, Finset.sum_const_zero]
      simp_rw [hc, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_div]
      rw [h1, h2, add_zero, sub_zero, abs_div, abs_two]
      have h := sumBound_145 hP (fun i => reduce z hz b (x i)) v hvImpl
      linarith
  · unfold arithmeticOrder_9
    have h1 := toEquivEqAdd z hz s t 0 1
    have h2 := toEquivEqAdd z hz t s 1 0
    simp only [toEquivEqT, toEquivIdentity] at h1 h2
    rw [h1, h2]
    push_cast
    ring
  · intro g hg hgzImpl s t
    unfold arithmeticOrder_9
    rw [nIdentityMonotoneEq z hz hg hgzImpl s t, nIdentityMonotoneEq z hz hg hgzImpl t s]

end Arithmetic.MilnorWood.Order
