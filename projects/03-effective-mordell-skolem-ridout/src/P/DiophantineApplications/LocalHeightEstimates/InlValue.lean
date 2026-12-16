module
public import P.DiophantineApplications.LocalHeightEstimates.LiftConditionCondition3

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial Arithmetic.V Arithmetic.V.EffectiveForm AbcStatement

section Ball
variable {F : Type} [Field F]

private def subalgebraInProof_58 (w : AbsoluteValue F ℝ) (hw : IsNonarchimedean w) : Subring F where
  carrier := {x | w x ≤ 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, map_mul] at *
    nlinarith [w.nonneg a, w.nonneg b]
  one_mem' := by simp
  add_mem' {a b} ha hb := (hw a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha

private theorem factorialEqOne_8 (w : AbsoluteValue F ℝ) (hw : IsNonarchimedean w) {L n : ℕ}
    (hL : w (L.factorial : F) = 1) (hn : n ≤ L) : w (n.factorial : F) = 1 := by
  obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial hn
  have h1 : w (n.factorial : F) ≤ 1 := IsNonarchimedean.apply_natCast_le_one (by simp) (by simp) hw
  have h2 : w (c : F) ≤ 1 := IsNonarchimedean.apply_natCast_le_one (by simp) (by simp) hw
  rw [hc, Nat.cast_mul, map_mul] at hL
  nlinarith [w.nonneg (n.factorial : F), w.nonneg (c : F)]

end Ball

section CharZeroDerivationCondition
variable {A : Type} [CommRing A]

private theorem detMemS_2 {n : Type} [Fintype n] [DecidableEq n] (S : Subring A)
    (M : Matrix n n A) (h : ∀ i j, M i j ∈ S) : M.det ∈ S := by
  rw [Matrix.det_apply']
  exact S.sum_mem fun σ _ => S.mul_mem (intCast_mem S _) (S.prod_mem fun i _ => h _ _)

private theorem adjugateMemS {n : Type} [Fintype n] [DecidableEq n] (S : Subring A)
    (M : Matrix n n A) (h : ∀ i j, M i j ∈ S) (i j : n) : M.adjugate i j ∈ S := by
  rw [Matrix.adjugate_apply]
  refine detMemS_2 S _ fun a b => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    · exact S.one_mem
    · exact S.zero_mem
  · exact h _ _

private theorem subringMembership_114 {k : Type} [CommRing k] [Algebra k A] (δ : Derivation k A A)
    (s : Set A) (hs : ∀ a ∈ s, δ a ∈ Subring.closure s) :
    ∀ a ∈ Subring.closure s, δ a ∈ Subring.closure s := by
  intro a ha
  induction ha using Subring.closure_induction with
  | mem x hx => exact hs x hx
  | zero => simp
  | one => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | neg x _ hx => rw [map_neg]; exact neg_mem hx
  | mul x y hx' hy' hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx' hy) (mul_mem hy' hx)

private def subringMvPolynomial_14 {σ : Type} (S : Subring A) : Subring (MvPolynomial σ A) :=
  (MvPolynomial.map S.subtype).range

private theorem coeffIff_28 {σ : Type} (S : Subring A) (p : MvPolynomial σ A) :
    p ∈ subringMvPolynomial_14 S ↔ ∀ β, p.coeff β ∈ S := by
  classical
  unfold subringMvPolynomial_14
  rw [RingHom.mem_range, ← Set.mem_range, MvPolynomial.mem_range_map_iff_coeffs_subset]
  constructor
  · intro h β
    by_cases hβ : p.coeff β = 0
    · rw [hβ]; exact S.zero_mem
    · obtain ⟨c, hc⟩ := h (MvPolynomial.coeff_mem_coeffs β hβ)
      rw [← hc]; exact c.2
  · intro h c hc
    obtain ⟨β, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 (Finset.mem_coe.1 hc)
    exact ⟨⟨_, h β⟩, rfl⟩

private theorem mvPolynomialMembership_67 {σ : Type} (S : Subring A) (β : σ →₀ ℕ) {c : A}
    (hc : c ∈ S) : MvPolynomial.monomial β c ∈ subringMvPolynomial_14 (σ := σ) S :=
  (coeffIff_28 S _).2 fun γ => by
    classical
    rw [MvPolynomial.coeff_monomial]
    split_ifs
    · exact hc
    · exact S.zero_mem

end CharZeroDerivationCondition

section Point
variable {F L : Type} [Field F] [Field L]

private theorem valueEqZero_201 (z : PointImpl L F) : z.val 0 = 0 := by
  unfold PointImpl.val
  split_ifs with h
  · exact map_zero z.φ
  · exact absurd z.A.zero_mem h

private theorem unfoldPointEq_2 (z : PointImpl L F) (a : z.A) : z.val (a : L) = z.φ a := by
  unfold PointImpl.val
  split_ifs with h
  · rfl
  · exact absurd a.2 h

private theorem coeffIdentity_86 {σ : Type} (z : PointImpl L F) (p : MvPolynomial σ L)
    (γ : σ →₀ ℕ) :
    (onePointZMod_6 z p).coeff γ = z.val (p.coeff γ) := by
  classical
  rw [onePointZMod_6, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [MvPolynomial.notMem_support_iff.1 h, valueEqZero_201]

private theorem valuationEqMax (z : PointImpl L F) {a b : L} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a - b) = z.val a - z.val b := by
  have := unfoldPointEq_2 z (⟨a, ha⟩ - ⟨b, hb⟩)
  rw [map_sub, ← unfoldPointEq_2 z ⟨a, ha⟩, ← unfoldPointEq_2 z ⟨b, hb⟩] at this
  exact this

private theorem nIdentity_55 (z : PointImpl L F) (n : ℕ) : z.val (n : L) = n := by
  have := unfoldPointEq_2 z (n : z.A)
  rw [map_natCast] at this
  simpa using this

private theorem mapOneSubtypeMem (z : PointImpl L F) (hinv : ∀ a ∈ z.A, z.val a ≠ 0 → a⁻¹ ∈ z.A) {a : L}
    (ha : a ∈ z.A) (h0 : z.val a ≠ 0) : a⁻¹ ∈ z.A ∧ z.val a⁻¹ = (z.val a)⁻¹ := by
  have hi := hinv a ha h0
  refine ⟨hi, ?_⟩
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact h0 (valueEqZero_201 z)
  have hm : z.φ (⟨a⁻¹, hi⟩ * ⟨a, ha⟩) = 1 := by
    rw [← map_one z.φ]
    congr 1
    exact Subtype.ext (inv_mul_cancel₀ ha0)
  rw [map_mul, ← unfoldPointEq_2 z ⟨a⁻¹, hi⟩, ← unfoldPointEq_2 z ⟨a, ha⟩] at hm
  exact eq_inv_of_mul_eq_one_left hm

private theorem detIdentity_79 {n : Type} [Fintype n] [DecidableEq n] (z : PointImpl L F)
    (M : Matrix n n L) (hM : ∀ i j, M i j ∈ z.A) :
    M.det ∈ z.A ∧ z.val M.det = (M.map z.val).det := by
  let M₀ : Matrix n n z.A := Matrix.of fun i j => ⟨M i j, hM i j⟩
  have hOneBound_23 : M = M₀.map z.A.subtype := by ext i j; rfl
  have hd : M.det = z.A.subtype M₀.det := by
    rw [hOneBound_23, RingHom.map_det]; rfl
  refine ⟨hd ▸ (M₀.det).2, ?_⟩
  rw [hd]
  change z.val ((M₀.det : z.A) : L) = _
  rw [unfoldPointEq_2, RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply]
  exact (unfoldPointEq_2 z (M₀ i j)).symm

private def subringInProof_362 (z : PointImpl L F) (w : AbsoluteValue F ℝ) (hw : IsNonarchimedean w) :
    Subring L :=
  ((subalgebraInProof_58 w hw).comap z.φ).map z.A.subtype

private theorem aMemSubring_4 (z : PointImpl L F) {w : AbsoluteValue F ℝ} (hw : IsNonarchimedean w)
    {a : L} (ha : a ∈ z.A) (h : w (z.val a) ≤ 1) : a ∈ subringInProof_362 z w hw :=
  ⟨⟨a, ha⟩, by
    change w (z.φ ⟨a, ha⟩) ≤ 1
    rw [← unfoldPointEq_2]; exact h, rfl⟩

private theorem oneBound_295 (z : PointImpl L F) {w : AbsoluteValue F ℝ}
    (hw : IsNonarchimedean w) {a : L} (ha : a ∈ subringInProof_362 z w hw) : w (z.val a) ≤ 1 := by
  obtain ⟨b, hb, rfl⟩ := ha
  change w (z.val (b : L)) ≤ 1
  rw [unfoldPointEq_2]
  exact hb

end Point

section Flow
variable {F K : Type} [Field F] [Field K] [Algebra F K] {𝓑 : MatrixIsSymmHermiteHermiteData F K}

private def inlInProof_44 (P : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ Empty)) : Set P.L :=
  {a | ∃ j b, ∃ k : ℕ, a = P.x (.inl j) (𝓑.D^[k] (𝓑.s b))} ∪ {a | ∃ j, a = P.x (.inl j) 𝓑.t}

private def inlCard (P : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ Empty)) (L : ℕ) : Set P.L :=
  inlInProof_44 P ∪ {a | ∃ j, ∃ e ≤ Fintype.card 𝓑.CardCarrier, a = ((e : P.L) - P.x (.inl j) 𝓑.t)⁻¹} ∪
    {((Matrix.of fun j b => inlIdentity P (.inl j) b).det)⁻¹} ∪
      {a | ∃ n ≤ L, a = ((n.factorial : ℕ) : P.L)⁻¹}

private theorem inlIdentity_101 (P : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ Empty)) (i j : 𝓑.CardCarrier) (f : K) :
    P.pd (.inl i) (P.x (.inl j) f) = if i = j then P.x (.inl i) (𝓑.D f) else 0 := by
  rw [P.hEqInProof]
  simp only [Sum.inl.injEq]

private theorem inlMemSubring (P : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ Empty)) (i : 𝓑.CardCarrier) :
    ∀ a ∈ Subring.closure (inlInProof_44 P), P.pd (.inl i) a ∈ Subring.closure (inlInProof_44 P) := by
  refine subringMembership_114 _ _ fun a ha => ?_
  rcases ha with ⟨j, b, k, rfl⟩ | ⟨j, rfl⟩
  · rw [inlIdentity_101]
    split_ifs
    · rw [← Function.iterate_succ_apply' 𝓑.D]
      exact Subring.subset_closure (Or.inl ⟨i, b, k + 1, rfl⟩)
    · exact zero_mem _
  · rw [inlIdentity_101]
    split_ifs
    · rw [𝓑.hOneIdentity, map_one]
      exact one_mem _
    · exact zero_mem _

private theorem matrixMemSubring_3 (P : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ Empty)) :
    (Matrix.of fun j b => inlIdentity P (.inl j) b).det ∈ Subring.closure (inlInProof_44 P) :=
  detMemS_2 _ _ fun j b => Subring.subset_closure (Or.inl ⟨j, b, 0, rfl⟩)

private theorem inlMemSubring_2 (P : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ Empty)) (L : ℕ) (i : 𝓑.CardCarrier) :
    ∀ a ∈ Subring.closure (inlCard P L),
      P.pd (.inl i) a ∈ Subring.closure (inlCard P L) := by
  have hsub : Subring.closure (inlInProof_44 P) ≤ Subring.closure (inlCard P L) :=
    Subring.closure_mono fun a ha => Or.inl (Or.inl (Or.inl ha))
  refine subringMembership_114 _ _ fun a ha => ?_
  rcases ha with ((ha | ⟨j, e, he, rfl⟩) | rfl) | ⟨n, -, rfl⟩
  · exact hsub (inlMemSubring P i a (Subring.subset_closure ha))
  · have hu : ((e : P.L) - P.x (.inl j) 𝓑.t)⁻¹ ∈ Subring.closure (inlCard P L) :=
      Subring.subset_closure (Or.inl (Or.inl (Or.inr ⟨j, e, he, rfl⟩)))
    have hx : P.pd (.inl i) (P.x (.inl j) 𝓑.t) ∈ Subring.closure (inlCard P L) :=
      hsub (inlMemSubring P i _ (Subring.subset_closure (Or.inr ⟨j, rfl⟩)))
    rw [Derivation.leibniz_inv, map_sub, Derivation.map_natCast, zero_sub, smul_eq_mul]
    exact mul_mem (neg_mem (pow_mem hu 2)) (neg_mem hx)
  · have hu : ((Matrix.of fun j b => inlIdentity P (.inl j) b).det)⁻¹ ∈ Subring.closure (inlCard P L) :=
      Subring.subset_closure (Or.inl (Or.inr rfl))
    rw [Derivation.leibniz_inv, smul_eq_mul]
    exact mul_mem (neg_mem (pow_mem hu 2)) (hsub (inlMemSubring P i _ (matrixMemSubring_3 P)))
  · rw [Derivation.leibniz_inv, Derivation.map_natCast, smul_zero]
    exact zero_mem _

end Flow

section Main
variable {F K : Type} [Field F] [Field K] [Algebra F K] {𝓑 : MatrixIsSymmHermiteHermiteData F K}

private theorem aevalIffMemSubring (P : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ Empty)) (L : ℕ) (a : 𝓑.CardCarrier) {r : P.L}
    (hr : r ∈ Subring.closure (inlCard P L)) : aevalIff_8 P a r ∈ Subring.closure (inlCard P L) := by
  have hsub : Subring.closure (inlInProof_44 P) ≤ Subring.closure (inlCard P L) :=
    Subring.closure_mono fun a ha => Or.inl (Or.inl (Or.inl ha))
  unfold aevalIff_8
  have happ : ∀ (s : Finset 𝓑.CardCarrier) (f : 𝓑.CardCarrier → Derivation F P.L P.L),
      (∑ j ∈ s, f j) r = ∑ j ∈ s, f j r := fun s f => by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, Derivation.add_apply, ih]
  rw [happ]
  refine Subring.sum_mem _ fun j _ => ?_
  rw [Derivation.smul_apply, smul_eq_mul, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul,
    Ring.inverse_eq_inv']
  refine mul_mem (mul_mem (Subring.subset_closure (Or.inl (Or.inr rfl))) (hsub ?_))
    (inlMemSubring_2 P L j r hr)
  have hvImpl : ∀ j b, (Matrix.of fun j b => inlIdentity P (.inl j) b) j b ∈ Subring.closure (inlInProof_44 P) :=
    fun j b => Subring.subset_closure (show P.x (.inl j) (𝓑.D^[0] (𝓑.s b)) ∈ inlInProof_44 P from
      Or.inl ⟨j, b, 0, rfl⟩)
  exact adjugateMemS _ _ hvImpl _ _

private theorem mvPolynomialMembership_25 (P : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ Empty)) (L : ℕ)
    {p : MvPolynomial 𝓑.CardCarrier P.L} (hp : p ∈ subringMvPolynomial_14 (Subring.closure (inlCard P L))) :
    mvPolynomialCardCarrier_2 P p ∈ subringMvPolynomial_14 (Subring.closure (inlCard P L)) := by
  unfold mvPolynomialCardCarrier_2
  refine Subring.sum_mem _ fun a _ => mul_mem ?_ (Subring.sum_mem _ fun β _ => ?_)
  · exact mvPolynomialMembership_67 _ _ (one_mem _)
  · exact mvPolynomialMembership_67 _ _ (aevalIffMemSubring P L a ((coeffIff_28 _ _).1 hp β))

private theorem coeffMemMvPolynomial (P : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ Empty)) (L : ℕ) {f : P.L}
    (hf : f ∈ Subring.closure (inlCard P L)) {m : ℕ} (hm : m ≤ L) :
    coeffImpl P f m ∈ subringMvPolynomial_14 (Subring.closure (inlCard P L)) := by
  unfold coeffImpl
  rw [MvPolynomial.smul_eq_C_mul]
  refine mul_mem ?_ ?_
  · rw [MvPolynomial.C_apply]
    exact mvPolynomialMembership_67 _ _ (Subring.subset_closure (Or.inr ⟨m, hm, rfl⟩))
  · induction m with
    | zero =>
      rw [Function.iterate_zero_apply, MvPolynomial.C_apply]
      exact mvPolynomialMembership_67 _ _ hf
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact mvPolynomialMembership_25 P L (ih (by omega))

private theorem subringMembership_80 (P : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ Empty)) (L : ℕ) (e : ℕ) :
    formallyUnramifiedIdeal P e / formallyUnramifiedIdeal P 0 ∈ Subring.closure (inlCard P L) := by
  have hx : ∀ j, P.x (.inl j) 𝓑.t ∈ Subring.closure (inlCard P L) := fun j =>
    Subring.subset_closure (Or.inl (Or.inl (Or.inl (Or.inr ⟨j, rfl⟩))))
  unfold formallyUnramifiedIdeal
  rw [div_eq_mul_inv, ← Finset.prod_inv_distrib]
  refine mul_mem (Subring.prod_mem _ fun j _ => sub_mem (natCast_mem _ _) (hx j))
    (Subring.prod_mem _ fun j _ => Subring.subset_closure ?_)
  exact Or.inl (Or.inl (Or.inr ⟨j, 0, Nat.zero_le _, rfl⟩))

private theorem coeffMemSubring_2 (P : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ Empty)) (L e : ℕ) {D : ℕ}
    (hD : 4 * D ≤ L) (β : 𝓑.CardCarrier →₀ ℕ) :
    (mvPolynomialCardCarrier P e D).coeff β ∈ Subring.closure (inlCard P L) := by
  refine (coeffIff_28 _ _).1 ?_ β
  unfold mvPolynomialCardCarrier matrixDet_7
  refine detMemS_2 _ _ fun i j => ?_
  simp only [Matrix.of_apply]
  exact coeffMemMvPolynomial P L (subringMembership_80 P L e) (by have := i.isLt; have := j.isLt; omega)

end Main

private theorem powMembership_69 {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]
    {𝓑 : MatrixIsSymmHermiteHermiteData F K} {y : K} {H : ℝ} {O : pointsImpl F K} (hO : MvPolynomialLenData 𝓑 y H O) (b : 𝓑.CardCarrier)
    (k : ℕ) : 𝓑.D^[k] (𝓑.s b) ∈ O.1 := by
  induction k with
  | zero =>
    have ht := (hO.2.2 𝓑.t (Or.inl rfl)).1
    have hd := (hO.2.2 (𝓑.dual b.1) (Or.inr (Or.inr (Or.inr ⟨b.1, rfl⟩)))).1
    rw [Function.iterate_zero_apply]
    exact mul_mem (pow_mem ht _) hd
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact hO.1 _ ih

theorem inlValue : NumberFieldCardCarrierCondition_15 := by
  intro F K _ _ _ _ 𝓑 y H q P z w L hPl hN hE hw hL hderImpl hvt hinv hdetImpl e he D β hD
  have hmem : ∀ j f, f ∈ (q j).1 →
      P.x (.inl j) f ∈ z.A ∧ z.val (P.x (.inl j) f) = valueImpl (q j) f :=
    fun j f hf => hE.mem (.inl j) f hf
  have htm : ∀ j, 𝓑.t ∈ (q j).1 := fun j => ((hPl j).2.2 𝓑.t (Or.inl rfl)).1
  have hsmImpl : ∀ j b, 𝓑.s b ∈ (q j).1 := fun j b => powMembership_69 (hPl j) b 0
  have hgen : inlCard P L ⊆ subringInProof_362 z w hw := by
    rintro a ((((⟨j, b, k, rfl⟩ | ⟨j, rfl⟩) | ⟨j, c, hc, rfl⟩) | rfl) | ⟨n, hn, rfl⟩)
    · obtain ⟨h1, h2⟩ := hmem j _ (powMembership_69 (hPl j) b k)
      exact aMemSubring_4 z hw h1 (h2 ▸ hderImpl j b k)
    · obtain ⟨h1, h2⟩ := hmem j _ (htm j)
      exact aMemSubring_4 z hw h1 (h2 ▸ hvt j)
    · obtain ⟨h1, h2⟩ := hmem j _ (htm j)
      have hs : (c : P.L) - P.x (.inl j) 𝓑.t ∈ z.A := sub_mem (natCast_mem _ _) h1
      have hvImpl : z.val ((c : P.L) - P.x (.inl j) 𝓑.t) = (c : F) - valueImpl (q j) 𝓑.t := by
        rw [valuationEqMax z (natCast_mem _ _) h1, nIdentity_55, h2]
      have h0 : z.val ((c : P.L) - P.x (.inl j) 𝓑.t) ≠ 0 := by
        rw [hvImpl]
        exact sub_ne_zero.2 (hN.2.1 j c hc).symm
      obtain ⟨h3, h4⟩ := mapOneSubtypeMem z hE.inv hs h0
      exact aMemSubring_4 z hw h3 (by rw [h4, hvImpl]; exact hinv j c hc)
    · have hNormLeX : ∀ j b, (Matrix.of fun j b => inlIdentity P (.inl j) b) j b ∈ z.A :=
        fun j b => (hmem j _ (hsmImpl j b)).1
      obtain ⟨hd1Impl, hd2Impl⟩ := detIdentity_79 z _ hNormLeX
      have hmapImpl : (Matrix.of fun j b => inlIdentity P (.inl j) b).map z.val =
          Matrix.of fun j b => valueImpl (q j) (𝓑.s b) := by
        ext j b
        simp only [Matrix.map_apply, Matrix.of_apply, inlIdentity]
        exact (hmem j _ (hsmImpl j b)).2
      rw [hmapImpl] at hd2Impl
      have h0 : z.val (Matrix.of fun j b => inlIdentity P (.inl j) b).det ≠ 0 := by
        rw [hd2Impl]; exact hN.2.2
      obtain ⟨h3, h4⟩ := mapOneSubtypeMem z hE.inv hd1Impl h0
      exact aMemSubring_4 z hw h3 (by rw [h4, hd2Impl]; exact hdetImpl)
    · have h1 : ((n.factorial : ℕ) : P.L) ∈ z.A := natCast_mem _ _
      have h0 : z.val ((n.factorial : ℕ) : P.L) ≠ 0 := by
        rw [nIdentity_55]
        exact Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
      obtain ⟨h3, h4⟩ := mapOneSubtypeMem z hE.inv h1 h0
      refine aMemSubring_4 z hw h3 ?_
      rw [h4, nIdentity_55, map_inv₀, factorialEqOne_8 w hw hL hn, inv_one]
  rw [coeffIdentity_86]
  exact oneBound_295 z hw
    ((Subring.closure_le.2 hgen) (coeffMemSubring_2 P L e hD β))

end Corollaries.Curves
