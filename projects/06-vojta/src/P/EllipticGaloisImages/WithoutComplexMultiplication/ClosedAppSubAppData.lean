module
public import P.EllipticGaloisImages.WithoutComplexMultiplication.Small
public import P.EllipticGaloisImages.WithoutComplexMultiplication.AevalIdentitySubfield
public import P.EllipticGaloisImages.WithoutComplexMultiplication.SubmoduleEquivMapOfInjective
public import P.EllipticGaloisImages.TorsionQExpansions.PowNeZeroMulNeZero
public import P.EllipticGaloisImages.WithoutComplexMultiplication.MaxLeLogHeight

@[expose] public section

open Corollaries AbcStatement UpperHalfPlane Matrix Real NumberField IsDedekindDomain Module
open scoped MatrixGroups Classical

namespace LargeGaloisImage.G
noncomputable section

variable {τ τ' τ'' : ℍ} {X X' : subringInProof_33} {p : ℕ}

theorem existsFrame_10 (τ : ℍ) : ∃ P : frameInProof, P.τ = τ :=
  let ⟨u, h⟩ := IsAlgClosed.exists_pow_nat_eq (periodPair_5 τ) (n := 6) (by norm_num)
  ⟨⟨τ, u, h⟩, rfl⟩

theorem powIdentity_577 (P : frameInProof) : modularFormDiscriminant P.τ = P.c₄ ^ 3 := by
  rw [← powNeZeroMulNeZero, periodPair_7, frameInProof.c₄, div_pow, ← pow_mul, P.metricStrictBound]

theorem withoutComplexMultiplication_5 (c : WithoutComplexMultiplicationImpl τ) (h : NullCondition X τ τ') : WithoutComplexMultiplicationImpl τ' := by
  intro Y hY
  obtain ⟨k, hk⟩ := c _ (H.nullCondition_3 (H.nullConditionAdjugate h) (H.nullCondition_3 hY h))
  have d := h.1.ne'
  have e := congrArg (fun A ↦ X * A * X.adjugate) hk
  simp only [← mul_assoc, mul_adjugate, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul] at e
  simp only [mul_assoc, mul_adjugate, Matrix.mul_smul, mul_one] at e
  have f (i j) : X.det * (X.det * Y i j) = k * (X.det * (1 : subringInProof_33) i j) := congrFun₂ e i j
  have a := f 0 0
  have b := f 1 1
  have a' := f 0 1
  have b' := f 1 0
  simp [d] at a b a' b'
  have : Y 1 1 = Y 0 0 := mul_left_cancel₀ d (mul_left_cancel₀ d (b.trans a.symm))
  refine ⟨Y 0 0, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [*]

theorem nullConditionEqL (hp : p.Prime) (B : Option (Fin p)) (τ : ℍ) :
    NullCondition (matrixInProof_134 p B) τ (ofComplexInProof p B τ) ∧ (matrixInProof_134 p B).det = p := by
  have p0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have p1 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have := τ.im_pos
  cases B with
  | none =>
    refine ⟨⟨by simpa [matrixInProof_134] using hp.pos, ?_⟩, by simp [matrixInProof_134]⟩
    rw [ofComplexInProof, ofComplex_apply_of_im_pos (by simp; positivity)]
    simp [matrixInProof_134]
  | some k =>
    refine ⟨⟨by simpa [matrixInProof_134] using hp.pos, ?_⟩, by simp [matrixInProof_134]⟩
    rw [ofComplexInProof, ofComplex_apply_of_im_pos (by simp; positivity)]
    simp [matrixInProof_134]
    field_simp

theorem ofComplexIdentity_12 (hp : p.Prime) (h : NullCondition X τ τ') (d : X.det = p) : ∃ B, modularFormDiscriminant (ofComplexInProof p B τ) = modularFormDiscriminant τ' := by
  obtain ⟨γ, x, hx, e⟩ := UpperHalfPlaneMatrixGroupsTheory_2.detEqAdd X h.1
  rw [d, Int.toNat_natCast] at hx
  have e1 := e τ
  have n : (X 1 0 * τ + X 1 1 : ℂ) ≠ 0 := fun n ↦ UpperHalfPlane.ne_zero _ (by rw [e1, n, div_zero])
  rw [h.2, mul_div_cancel_left₀ _ n] at e1
  have e2 : modularFormDiscriminant (UpperHalfPlaneMatrixGroupsTheory_2.ofComplexInProof_2 x τ) = modularFormDiscriminant τ' := by
    rw [← UpperHalfPlane.ext e1]
    exact (ModularForm.discriminantIdentity _ _).symm
  have := ofComplexIdentity_6 hp (fun t ↦ modularFormDiscriminant t - modularFormDiscriminant τ') τ
  rw [Finset.prod_eq_zero hx (sub_eq_zero.2 e2), Finset.prod_eq_zero_iff] at this
  obtain ⟨B, -, hB⟩ := this
  exact ⟨B, sub_eq_zero.1 hB⟩

theorem neZeroPolynomialIdentityEq (hp : p.Prime) (h : NullCondition X τ τ') (d : X.det = p) (h' : NullCondition X' τ τ'') (d' : X'.det = p)
    {M : matrixZMod_2 p} (e : polynomialIdentity p X' = M * polynomialIdentity p X) : modularFormDiscriminant τ'' = modularFormDiscriminant τ' := by
  have p0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have z : polynomialIdentity p (X' * X.adjugate) = 0 := by
    rw [H.polynomialIdentityIdentity, H.polynomialIdentityIdentity_9, e, mul_assoc, mul_adjugate, H.polynomialIdentityEqDet, d]
    simp
  have z1Impl (i j) : (p : ℤ) ∣ (X' * X.adjugate) i j := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (congrFun₂ z i j)
  choose g hg using z1Impl
  have z2Impl : X' * X.adjugate = (p : ℤ) • Matrix.of g := by
    ext i j
    exact hg i j
  have powMemAddSubmonoid : (Matrix.of g).det = 1 := by
    have := congrArg det z2Impl
    rw [det_mul, det_adjugate, det_smul, d, d', Fintype.card_fin] at this
    exact mul_left_cancel₀ (pow_ne_zero 2 p0) (by linear_combination -this)
  have c := H.nullCondition_3 h' (H.nullConditionAdjugate h)
  rw [z2Impl, H.nullConditionIff p0] at c
  rw [H.upperHalfPlaneMulLeftCancelEq c (H.nullCondition_4 ⟨_, powMemAddSubmonoid⟩ τ')]
  exact ModularForm.discriminantIdentity _ _

def ClosedAppSubAppData (τ : ℍ) (σ : RingAut ℂ) (M : matrixZMod_2 p) : Prop := ∀ X τ', NullCondition X τ τ' → X.det = p →
  ∃ X' τ'' M', NullCondition X' τ τ'' ∧ X'.det = p ∧ σ (modularFormDiscriminant τ') = modularFormDiscriminant τ'' ∧ polynomialIdentity p X' * M = M' * polynomialIdentity p X

theorem arithmeticActionIdentity_30 {σ : RingAut ℂ} {M : matrixZMod_2 p} (h : ClosedAppSubAppData τ σ M) (n : ℕ) : ClosedAppSubAppData τ (σ ^ n) (M ^ n) := by
  induction n with
  | zero => exact fun X τ' a b ↦ ⟨X, τ', 1, a, b, rfl, by simp⟩
  | succ n ih =>
    intro X τ' a b
    obtain ⟨injectiveNeSubmatrix, t1, M1Impl, a1, b1Impl, c1, d1⟩ := h X τ' a b
    obtain ⟨logLeSubmodule, t2, M2, a2, b2Impl, c2, d2⟩ := ih injectiveNeSubmatrix t1 a1 b1Impl
    refine ⟨logLeSubmodule, t2, M2 * M1Impl, a2, b2Impl, by rw [pow_succ, ← c2, ← c1]; rfl, ?_⟩
    rw [pow_succ, ← mul_assoc, d2, mul_assoc, d1, mul_assoc]

theorem matrixIdentity_107 [Fact p.Prime] (hC : ClosedConditionDimCondition_2) (hI : FrameSubringCondition) {σ : RingAut ℂ} {P P' : frameInProof} {M : matrixZMod_2 p} (c : WithoutComplexMultiplicationImpl P.τ)
    (e : P'.τ = P.τ) (r : ValuationSubmonoidCondition σ P P' p M) : ClosedAppSubAppData P.τ σ M := by
  intro X τ' a b
  have p1 := (Fact.out : p.Prime).one_lt
  obtain ⟨Q, rfl⟩ := existsFrame_10 τ'
  obtain ⟨⟨Q', q1Impl, q2Impl⟩, q⟩ := hC σ Q
  obtain ⟨M', r', -⟩ := (q Q' (withoutComplexMultiplication_5 c a) q1Impl q2Impl).2 p p1
  have matrixSubmodule_3 : σ (modularFormDiscriminant Q.τ) = modularFormDiscriminant Q'.τ := by rw [powIdentity_577, powIdentity_577, map_pow, q1Impl]
  obtain ⟨X', x1, x2Impl, -, powBoundInProof_2⟩ := hI σ P Q P' Q' X c a (by rw [powIdentity_577, powIdentity_577, map_pow, r.1]) matrixSubmodule_3
  rw [e] at x1
  rcases powBoundInProof_2 p M M' p1 r r' with x | x
  · exact ⟨X', _, M', x1, x2Impl.trans b, matrixSubmodule_3, x⟩
  · exact ⟨X', _, -M', x1, x2Impl.trans b, matrixSubmodule_3, by rw [x, neg_mul]⟩

section Field
variable {K : Type} [Field K] [NumberField K]

theorem oneLtValuation_8 {w : HeightOneSpectrum (𝓞 K)} {j : K} (h : vAdd w j < 0) : 1 < w.valuation K j := by
  have n : w.valuation K j ≠ 0 := fun n ↦ by simp [vAdd, n] at h
  rw [← WithZero.exp_log n, ← WithZero.exp_zero, WithZero.exp_lt_exp]
  simpa [vAdd] using h

theorem heightOneSpectrumStrictBound_2 (j : K) : {w : HeightOneSpectrum (𝓞 K) | vAdd w j < 0}.Finite :=
  (HeightOneSpectrum.Support.finite (𝓞 K) j).subset fun _ h ↦ oneLtValuation_8 h

theorem infinitePlaceLeLogHeight (j : K) (s : Finset (HeightOneSpectrum (𝓞 K))) :
    ∑ v ∈ s, ((max (-vAdd v j) 0 : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal) ≤ finrank ℚ K * ht j := by
  have d : (finrank ℚ K : ℝ) ≠ 0 := by exact_mod_cast finrank_pos.ne'
  rw [ht, mul_div_cancel₀ _ d]
  rcases eq_or_ne j 0 with rfl | h
  · simp [vAdd]
  · exact NumberFieldWeierstrassCurveCondition.maxLeLogHeight h s

theorem polynomialLePow (hW : ∀ w : HeightOneSpectrum (𝓞 K), vAddRingChar w ≤ finrank ℚ K) {j j' : K}
    (h : ∀ w : HeightOneSpectrum (𝓞 K), vAdd w j < 0 → vAdd w (6 * p : K) = 0 →
      p ≤ -vAdd w j ∨ p ≤ -vAdd w j') : p * mNePolynomial p j ≤ finrank ℚ K * (ht j + ht j') := by
  have d : (0 : ℝ) < finrank ℚ K := by exact_mod_cast finrank_pos
  rw [mul_add]
  refine le_trans ?_ (add_le_add (infinitePlaceLeLogHeight j (heightOneSpectrumStrictBound_2 j).toFinset) (infinitePlaceLeLogHeight j' (heightOneSpectrumStrictBound_2 j).toFinset))
  rw [mNePolynomial, affineHeightLeAdd, finsum_eq_sum_of_support_subset _ (s := (heightOneSpectrumStrictBound_2 j).toFinset), Finset.sum_div, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  · refine Finset.sum_le_sum fun w _ ↦ ?_
    rw [← add_mul, mul_div_right_comm, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (log_natCast_nonneg _)
    split_ifs with c
    · have a : (vAddRingChar w : ℝ) / finrank ℚ K ≤ 1 := (div_le_one d).2 (by exact_mod_cast hW w)
      refine (mul_le_of_le_one_right p.cast_nonneg a).trans ?_
      have : (p : ℤ) ≤ max (-vAdd w j) 0 + max (-vAdd w j') 0 := by
        have := h w c.1 c.2
        omega
      exact_mod_cast this
    · have : (0 : ℤ) ≤ max (-vAdd w j) 0 + max (-vAdd w j') 0 := by omega
      rw [zero_div, mul_zero]
      exact_mod_cast this
  · intro w hw
    by_contra c
    have c' : ¬vAdd w j < 0 := by simpa using c
    simp [c'] at hw

theorem valuationIdentity_54 {w : HeightOneSpectrum (𝓞 K)} (p0 : p ≠ 0) (h : vAdd w (6 * p : K) = 0) : w.valuation K 2 = 1 := by
  have n : w.valuation K (6 * p) ≠ 0 := by simp [p0]
  have a : w.valuation K (6 * p) = 1 := by
    rw [← WithZero.exp_log n, neg_eq_zero.1 h, WithZero.exp_zero]
  have b (n : ℕ) : w.valuation K n ≤ 1 := by simpa using w.valuation_le_one (K := K) n
  rw [show (6 * p : K) = (2 : ℕ) * (3 * p : ℕ) by push_cast; ring, map_mul] at a
  exact_mod_cast (b 2).antisymm (a.ge.trans (mul_le_of_le_one_right' (b _)))

end Field

theorem polynomialConditionArithmetic_2 (hW : NumberFieldHeightOneSpectrum_7) (hE : Ext) (hC : ClosedConditionDimCondition_2) (hI : FrameSubringCondition) : ArithmeticCardConditionCarrier := by
  intro p hp K _ _ ι τ j hPBound_10 hj
  have pp : p.Prime := hp.out
  have odd : Odd p := pp.odd_of_ne_two (by omega)
  obtain ⟨Ψ, d1, d2, hΨ⟩ := existsMatrixTrace p pp
  obtain ⟨uniformPointsIffValuationSubring, -, -, IdealMvPolynomialCondition_2⟩ := hW K
  have eqv (w : HeightOneSpectrum (𝓞 K)) : ∃ O : ValuationSubring ℂ,
      (O.valuation.comap ι).IsEquiv (w.valuation K) := by
    obtain ⟨O, h⟩ := IdealMvPolynomialCondition_2 ι w
    exact ⟨O, Valuation.isEquiv_iff_val_le_one.2 fun {x} ↦ (O.valuation_le_one_iff _).trans (h x).1⟩
  refine ⟨fun φ s hd ↦ ?_, fun τ' j' X hj' c d ↦ polynomialLePow (fun w ↦ (uniformPointsIffValuationSubring w).2) fun w a b ↦ ?_⟩
  · refine (polynomialLePow (j' := 0) (fun w ↦ (uniformPointsIffValuationSubring w).2) fun w a b ↦ Or.inl ?_).trans_eq (by simp [ht])
    obtain ⟨O, e⟩ := eqv w
    have hx : 1 < O.valuation (modularFormDiscriminant τ) := hj ▸ e.one_lt_iff_one_lt.2 (oneLtValuation_8 a)
    have h2 : O.valuation 2 = 1 := by simpa [map_ofNat] using e.eq_one_iff_eq_one.2 (valuationIdentity_54 pp.ne_zero b)
    obtain ⟨⟨B, hB⟩, hvImpl⟩ := valuationEqOne_116 odd pp.one_lt d1 d2 hx h2 (hΨ τ)
    let Γ : Subgroup (RingAut ℂ) :=
      { carrier := {σ | ∀ x, σ (ι x) = ι x}
        one_mem' := fun _ ↦ rfl
        mul_mem' := fun {a b} h h' x ↦ (congrArg a (h' x)).trans (h x)
        inv_mem' := fun {a} h x ↦ a.symm_apply_eq.2 (h x).symm }
    have act : ∀ σ ∈ Γ, ∃ M : matrixZMod_2 p, ClosedAppSubAppData τ σ M ∧ M ^ (2 * (p ^ 2 - 1)) = 1 := by
      intro σ hσ
      obtain ⟨P, P', M, c, rfl, e', r, m⟩ := s.fix σ hσ
      exact ⟨M, matrixIdentity_107 hC hI s.cm e' r, powEqOne_21 odd r.2.2.1 s.tr hd m⟩
    obtain ⟨F, m, pm, fix, hF⟩ := existsSubmoduleAnalyticAt (O := O) (x := modularFormDiscriminant τ) pp Γ
      (Set.finite_range fun B ↦ modularFormDiscriminant (ofComplexInProof p B τ)) (N := 2 * (p ^ 2 - 1)) (by
        rintro σ hσ _ ⟨B, rfl⟩
        obtain ⟨M, h, -⟩ := act σ hσ
        obtain ⟨X', t, -, x1, x2Impl, powBoundInProof_2, -⟩ := h _ _ (nullConditionEqL pp B τ).1 (nullConditionEqL pp B τ).2
        exact powBoundInProof_2 ▸ ofComplexIdentity_12 pp x1 x2Impl) (by
        rintro σ hσ _ ⟨B, rfl⟩
        obtain ⟨M, h, h1⟩ := act σ hσ
        obtain ⟨X', t, M', x1, x2Impl, powBoundInProof_2, powBoundInProof_8⟩ := arithmeticActionIdentity_30 h _ _ _ (nullConditionEqL pp B τ).1 (nullConditionEqL pp B τ).2
        rw [h1, mul_one] at powBoundInProof_8
        exact powBoundInProof_2.trans (neZeroPolynomialIdentityEq pp (nullConditionEqL pp B τ).1 (nullConditionEqL pp B τ).2 x1 x2Impl powBoundInProof_8)) (by
        intro h
        rcases (Nat.Prime.dvd_mul pp).1 h with h | h
        · exact absurd (Nat.le_of_dvd two_pos h) (by omega)
        · have := (Nat.dvd_sub_iff_right (Nat.one_le_pow _ _ pp.pos) (dvd_pow_self p two_ne_zero)).1 h
          exact absurd (Nat.le_of_dvd one_pos this) (by omega)) ⟨B, rfl⟩ ⟨none, rfl⟩ hB (by
        rintro _ ⟨B, rfl⟩ _ ⟨B', rfl⟩ n
        exact hvImpl B B' fun h ↦ n (by rw [h]))
    obtain ⟨f, rfl⟩ := (hE K ι).2 F fix
    have h1 : w.valuation K (f ^ p * j ^ m) = 1 := e.eq_one_iff_eq_one.1 (by simpa [hj] using hF)
    rw [map_mul, map_pow, map_pow] at h1
    have h3 := congrArg WithZero.log h1
    rw [WithZero.log_mul (left_ne_zero_of_mul_eq_one h1) (right_ne_zero_of_mul_eq_one h1), WithZero.log_pow,
      WithZero.log_pow, WithZero.log_one, nsmul_eq_mul, nsmul_eq_mul] at h3
    have h4 : (p : ℤ) ∣ m * -vAdd w j := ⟨-WithZero.log (w.valuation K f), by rw [vAdd]; linear_combination h3⟩
    exact Int.le_of_dvd (by omega) (((Nat.prime_iff_prime_int.1 pp).dvd_or_dvd h4).resolve_left
      (by exact_mod_cast pm))
  · obtain ⟨O, e⟩ := eqv w
    have hx : 1 < O.valuation (modularFormDiscriminant τ) := hj ▸ e.one_lt_iff_one_lt.2 (oneLtValuation_8 a)
    obtain ⟨B, hB⟩ := ofComplexIdentity_12 pp c d
    have p0 : (0 : ℤ) < p := by omega
    rcases evalEqZero_18 d1 d2 hx ((hΨ τ (modularFormDiscriminant τ')).symm.trans
      (Finset.prod_eq_zero (Finset.mem_univ B) (sub_eq_zero.2 hB.symm))) with h | h
    · have h1 : w.valuation K j' = w.valuation K (j ^ p) := e.eq_iff.1 (by simpa [hj, hj'] using h)
      have h3 : vAdd w j' = p * vAdd w j := by simp [vAdd, h1]
      exact Or.inr (by nlinarith)
    · have h1 : w.valuation K (j' ^ p) = w.valuation K j := e.eq_iff.1 (by simpa [hj, hj'] using small h)
      have h3 : vAdd w j = p * vAdd w j' := by simp [vAdd, ← h1]
      exact Or.inl (Int.le_of_dvd (by omega) ⟨-vAdd w j', by rw [h3, mul_neg]⟩)

end
end LargeGaloisImage.G
