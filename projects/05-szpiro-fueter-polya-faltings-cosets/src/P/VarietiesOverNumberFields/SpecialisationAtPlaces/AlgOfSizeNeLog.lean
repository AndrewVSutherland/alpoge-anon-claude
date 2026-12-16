module
public import P.BombieriLangHeights.IdealSheafHeights.ArithmeticCondition
public import P.VarietiesOverNumberFields.SpecialisationAtPlaces.AlgOfSizeNeLog2

@[expose] public section

noncomputable section
namespace Arithmetic.CompleteVarieties.IdealSheafHeights.LiftCondition_4
open AbcStatement NumberField Height Module Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives Arithmetic.V.EffectiveLogDerivatives.HeightTransferImpl Arithmetic.V.SchemeSetting Variety
open Arithmetic.CompleteVarieties.LiftCondition_4 MvPolynomial

theorem normEqOne_26 (hPL : NumberFieldPlaceCondition) {F : Type} [Field F] [NumberField F] (w : Place F) : w.norm 1 = 1 := by
  obtain ⟨hm, -⟩ := hPL F
  have h := (hm w 1 1).1
  have h0 : w.norm 1 ≠ 0 := fun h0 => one_ne_zero ((hm w 1 1).2.2.2.1.mp h0)
  rw [mul_one] at h
  exact mul_left_cancel₀ h0 (h.symm.trans (mul_one _).symm)

private theorem normIdentity_108 (hPL : NumberFieldPlaceCondition) {F : Type} [Field F] [NumberField F] (w : Place F) (x : F) (n : ℕ) :
    w.norm (x ^ n) = w.norm x ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, normEqOne_26 hPL]
  | succ n ih => rw [pow_succ, pow_succ, ((hPL F).1 w _ _).1, ih]

private theorem diteEqLeftOfEqTrueEqTrueEq {K F : Type} [Field K] [Field F] (z : PointImpl K F) {c : K} (h : c ∈ z.A) :
    z.val c = z.φ ⟨c, h⟩ :=
  dite_eq_left_of_eq_true (eq_true h)

private theorem valueEqZero_112 {K F : Type} [Field K] [Field F] (z : PointImpl K F) : z.val 0 = 0 := by
  rw [diteEqLeftOfEqTrueEqTrueEq z (zero_mem _)]
  exact map_zero z.φ

private theorem powIdentity_272 {K F : Type} [Field K] [Field F] (z : PointImpl K F) {c : K} (h : c ∈ z.A) (n : ℕ) :
    z.val (c ^ n) = z.val c ^ n := by
  rw [diteEqLeftOfEqTrueEqTrueEq z (pow_mem h n), diteEqLeftOfEqTrueEqTrueEq z h, ← map_pow]
  rfl

private theorem boundedDegreeMvPolynomial_62 {σ : Type} {g a b : ℕ} (i j : σ) (h : a + b ≤ g) :
    Bounded g (X i ^ a * X j ^ b : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_mul _ _).trans (by rw [totalDegree_X_pow, totalDegree_X_pow]; exact h), ?_⟩
  classical
  rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul]
  simp only [support_monomial, one_ne_zero, ↓reduceIte, Finset.sum_singleton, coeff_monomial, Int.natAbs_one]
  exact Nat.one_le_two_pow

theorem algOfSize_47 {G : ℕ → ℕ} (hS : SizeCalculus.ModelCondition G) {n : ℕ} {K : Type} [Field K] [CharZero K]
    {y : Fin n → K} (hy : AlgebraicIndependent ℚ y) {g d m : ℕ} (hdm : d + m ≤ g) {κ φ h j : K}
    (hκ : AlgOfSize g y κ) (hφ : AlgOfSize g y φ) (hh : AlgOfSize g y h) (hj : AlgOfSize g y j)
    (hConstantCoeffEqZero : φ ≠ 0) (hj0 : j ≠ 0) :
    AlgOfSize (G (2 * g)) y ((κ / (φ * j)) ^ d * h ^ m) := by
  let E : FieldCharZeroCharZeroQuotData := ⟨K, Fin n, y, hy⟩
  have h2 : g ≤ 2 * g := by omega
  refine ((hS.2.1 E (2 * g) (Fin 4)).1 ![κ, φ, h, j] _ (fun l => ?_) ?_ :)
  · fin_cases l
    exacts [algOfSize h2 hκ, algOfSize h2 hφ, algOfSize h2 hh, algOfSize h2 hj]
  · refine ⟨MvPolynomial.X 0 ^ d * MvPolynomial.X 2 ^ m, MvPolynomial.X 1 ^ d * MvPolynomial.X 3 ^ d,
      boundedDegreeMvPolynomial_62 _ _ (by omega),
      boundedDegreeMvPolynomial_62 _ _ (by omega), ?_, ?_⟩
    · simp [hConstantCoeffEqZero, hj0]
    · simp only [map_mul, map_pow, aeval_X]
      simp only [Matrix.cons_val, div_pow, mul_pow]
      field_simp

private theorem logBound_353 {A j J hi H B : ℝ} {num den : ℕ} (hA : 0 < A) (hj : 0 < j) (hJImpl : 0 ≤ J)
    (hhi : 0 ≤ hi) (hH : hi ≤ H) (hB : 1 ≤ B) (hden : 1 ≤ den)
    (h : 1 ≤ B * ((A * j⁻¹) ^ den * hi ^ num * J ^ den)) :
    -Real.log A - (num / den : ℝ) * Real.log H + Real.log j ≤ Real.log J + Real.log B := by
  have hB0 : 0 < B := by linarith
  have hprodImpl : 0 < (A * j⁻¹) ^ den * hi ^ num * J ^ den := by
    by_contra hle
    have := not_lt.mp hle
    nlinarith
  have hJ0Impl : 0 < J := by
    rcases hJImpl.lt_or_eq with h' | h'
    · exact h'
    · rw [← h', zero_pow (by omega), mul_zero] at hprodImpl
      exact absurd hprodImpl (lt_irrefl 0)
  have hNatDegreeEqNatDegreeComp : 0 < hi ^ num := by
    rcases (pow_nonneg hhi num).lt_or_eq with h' | h'
    · exact h'
    · rw [← h', mul_zero, zero_mul] at hprodImpl
      exact absurd hprodImpl (lt_irrefl 0)
  have hji : 0 < j⁻¹ := inv_pos.2 hj
  have differentiableOnEqExp := Real.log_le_log one_pos h
  rw [Real.log_one, Real.log_mul hB0.ne' hprodImpl.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) hNatDegreeEqNatDegreeComp.ne', Real.log_pow, Real.log_pow, Real.log_pow,
    Real.log_mul hA.ne' hji.ne', Real.log_inv] at differentiableOnEqExp
  have hnum : (num : ℝ) * Real.log hi ≤ num * Real.log H := by
    rcases Nat.eq_zero_or_pos num with h0 | h0
    · simp [h0]
    · have hi0Impl : 0 < hi := by
        rcases hhi.lt_or_eq with h' | h'
        · exact h'
        · rw [← h', zero_pow h0.ne'] at hNatDegreeEqNatDegreeComp
          exact absurd hNatDegreeEqNatDegreeComp (lt_irrefl 0)
      exact mul_le_mul_of_nonneg_left (Real.log_le_log hi0Impl hH) (Nat.cast_nonneg _)
  have hd : (1 : ℝ) ≤ den := by exact_mod_cast hden
  have hd0Impl : (0 : ℝ) < den := by linarith
  have hlB : 0 ≤ Real.log B := Real.log_nonneg hB
  have hdB : Real.log B ≤ den * Real.log B := by nlinarith
  have expand : (Real.log J + Real.log B - (-Real.log A - (num / den : ℝ) * Real.log H + Real.log j)) * den =
      den * Real.log J + den * Real.log B + den * Real.log A + num * Real.log H - den * Real.log j := by
    field_simp
    ring
  have hmainImpl : 0 ≤ (Real.log J + Real.log B - (-Real.log A - (num / den : ℝ) * Real.log H + Real.log j)) * den := by
    rw [expand]
    nlinarith
  have := (mul_nonneg_iff_of_pos_right hd0Impl).1 hmainImpl
  linarith

variable {k : Type} [Field k] [NumberField k] {V : Variety k} {q s : ℕ}

theorem algOfSizeNeLog_3 (hPL : NumberFieldPlaceCondition) (hPCImpl : NumberFieldAffineOpensCondition_4) {G : ℕ → ℕ} (hG : ValuationCondition G)
    (hS : SizeCalculus.ModelCondition G) (absoluteValueInProof_13 : PairAlgOfSizeCondition_2 G) {g : ℕ} (𝒜 : V.Atlas q s) (h𝒜 : 𝒜.CardNatAbsCondition g)
    (aevalEqPolynomial : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K))
    (hderImpl : ∀ a b, aevalEqPolynomial b (𝒜.τ a) = if a = b then 1 else 0) {K : V.Divisor} {φ κ : V.K} {i : Fin (q + 1)}
    (hK : K.RegAtEqnCondition (φ • dimInProof_4 𝒜.τ)) (hφ : AlgOfSize g 𝒜.τ φ) (hκ : 𝒜.GroundMvPolynomialMonicDownData g K i κ)
    (hU : ∃ x, x ∈ (𝒜.U i).1) {Y W : V.X.IdealSheafData} {c : ℚ≥0} {h j : Fin g → V.K}
    (hYW : ValuationSubringIsDivisorial_2 Y c W) (hc : c.num + c.den ≤ g) (hY : RegAtCondition_2 Y (𝒜.U i) h)
    (hW : RegAtCondition_2 W (𝒜.U i) j) (algOfSize_108 : ∀ l, AlgOfSize g 𝒜.τ (h l) ∧ AlgOfSize g 𝒜.τ (j l))
    {F : Type} [Field F] [NumberField F] (z : PointImpl V.K F) (hz : AlgOfSizeCondition (G (arithmeticLiftCondition_2 G g)) 𝒜.τ z)
    (w : Place F) (hb : ∀ l, w.norm (z.val (𝒜.t i l)) ≤ w.bound (factorial (arithmeticLiftCondition_2 G g))) :
    ∃ u : Fin V.dim → V.K, (∀ l, AlgOfSize (G (arithmeticLiftCondition_2 G g)) 𝒜.τ (u l)) ∧
      (pairInProof_4 𝒜 aevalEqPolynomial).matrixDet u ≠ 0 ∧
      -Real.log (w.norm (z.val κ / z.val φ)) - (c : ℝ) * Real.log (⨆ l, w.norm (z.val (h l))) +
          Real.log (⨆ l, w.norm (z.val (j l))) ≤
        Real.log (w.norm (z.val ((pairInProof_4 𝒜 aevalEqPolynomial).matrixDet u))) +
          Real.log (w.bound (factorial (G (arithmeticLiftCondition_2 G g)))) := by
  obtain ⟨hm, hbdImpl, -⟩ := hPL F
  have hpos : ∀ x : F, x ≠ 0 → 0 < w.norm x := fun x hx =>
    lt_of_le_of_ne (hm w x x).2.2.1 (Ne.symm fun h0 => hx ((hm w x x).2.2.2.1.mp h0))
  have hg1 : g ≤ arithmeticLiftCondition_2 G g := by have := (powLeLog hG (fun _ _ => 0) g 0).1; omega
  have hFInProof : G g ≤ G (arithmeticLiftCondition_2 G g) := hG.1 hg1
  have h2g : G (2 * g) ≤ arithmeticLiftCondition_2 G g := by
    have h1 : 2 * g ≤ G (g + 1) := by
      have h3 := hG.2 (g + 1)
      have h4 : (g + 1 + 2) * (g + 1 + 2) ≤ (g + 1 + 2) ^ (g + 1 + 2) := by
        rw [← sq]
        exact Nat.pow_le_pow_right (by omega) (by omega)
      nlinarith
    have h2 := mulLePow_3 hG (G (G (g + 1)))
    have h5 := hG.1 (hG.1 h1)
    show G (2 * g) ≤ G (G (G (g + 1)))
    have h6Impl : G (2 * g) ≤ G (G (g + 1)) := hG.1 h1
    omega
  have hMulIdentity_13 : AlgOfSizeCondition (G g) 𝒜.τ z := liftCondition_20 hFInProof hz
  have hDerivativeIdentity_2 : g ≤ G g := (Nat.le_succ g).trans (mulLePow_3 hG g)
  have hConstantCoeffEqZero : φ ≠ 0 := fun h0 => hK.1 (by rw [h0, zero_smul])
  have hValueNonneg_22 : κ ≠ 0 := fNeZero hU hκ.1
  obtain ⟨hIdealIdentity_9, -, -, hAlgebraMapEqZeroLtIff⟩ := valuationNeZero hG hS 𝒜.independent hMulIdentity_13 hκ.2 hValueNonneg_22
  obtain ⟨-, hIndependent_5, hIndependent_6, incInProof⟩ := valuationNeZero hG hS 𝒜.independent hMulIdentity_13 hφ hConstantCoeffEqZero
  obtain ⟨⟨i₀, hi₀⟩, ⟨l₀, hl₀⟩, hO⟩ := hPCImpl k V (𝒜.U i) s g (𝒜.t i) 𝒜.τ aevalEqPolynomial K φ κ Y W c h j hU
    (𝒜.coordinates i) hderImpl hK hκ.1 hYW hY hW
  have : Nonempty (Fin g) := ⟨l₀⟩
  obtain ⟨l, -, hl⟩ := Finset.exists_max_image Finset.univ (fun l => w.norm (z.val (j l)))
    ⟨l₀, Finset.mem_univ _⟩
  have hNormIdentity_15 : 0 < w.norm (z.val (j l₀)) :=
    hpos _ (valuationNeZero hG hS 𝒜.independent hMulIdentity_13 (algOfSize_108 l₀).2 hl₀).2.2.2
  have hjl : j l ≠ 0 := by
    intro h0
    have := hl l₀ (Finset.mem_univ _)
    rw [h0, valueEqZero_112, ((hm w 0 0).2.2.2.1).mpr rfl] at this
    linarith
  obtain ⟨-, hIndependent_4, hIndependent_7, hOneBound_32⟩ := valuationNeZero hG hS 𝒜.independent hMulIdentity_13 (algOfSize_108 l).2 hjl
  have hNormIdentity_19 : (⨆ l', w.norm (z.val (j l'))) = w.norm (z.val (j l)) :=
    le_antisymm (ciSup_le fun l' => hl l' (Finset.mem_univ _))
      (le_ciSup (f := fun l' => w.norm (z.val (j l'))) (Set.finite_range _).bddAbove l)
  set b : Fin g → V.K := fun i' => (κ / (φ * j l)) ^ c.den * h i' ^ c.num with hBEqMatrix
  have hbs : ∀ i', AlgOfSize (arithmeticLiftCondition_2 G g) 𝒜.τ (b i') := fun i' =>
    algOfSize h2g (algOfSize_47 hS 𝒜.independent (by omega) hκ.2 hφ (algOfSize_108 i').1 (algOfSize_108 l).2 hConstantCoeffEqZero hjl)
  have hb0Impl : b i₀ ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (div_ne_zero hValueNonneg_22 (mul_ne_zero hConstantCoeffEqZero hjl))) (pow_ne_zero _ hi₀)
  obtain ⟨u, i', hu, hJImpl, hle⟩ := absoluteValueInProof_13 (arithmeticLiftCondition_2 G g) (pairInProof_4 𝒜 aevalEqPolynomial) (dimInProof_9 𝒜) s g c.den (𝒜.t i) b
    (pairDim_2 h𝒜 (powLeLog hG (fun _ _ => 0) g 0).1 aevalEqPolynomial) (pairDim 𝒜 aevalEqPolynomial hderImpl)
    (by have := h𝒜.1; omega) hg1 (by omega) (fun l' => algOfSize hg1 (h𝒜.2 i l')) hbs ⟨i₀, hb0Impl⟩
    (fun O hO' hHt'sIdentity => hO l hjl O hO' hHt'sIdentity) F z w hz hb
  refine ⟨u, hu, hJImpl, ?_⟩
  have submoduleSubfield_5 : h i' ∈ z.A := hMulIdentity_13 _ (algOfSize hDerivativeIdentity_2 (algOfSize_108 i').1)
  have hbeqImpl : b i' = (κ * φ⁻¹ * (j l)⁻¹) ^ c.den * h i' ^ c.num := by
    rw [hBEqMatrix, div_eq_mul_inv, mul_inv, ← mul_assoc]
  have hqA : κ * φ⁻¹ * (j l)⁻¹ ∈ z.A := mul_mem (mul_mem hIdealIdentity_9 hIndependent_5) hIndependent_4
  have hbv : z.val (b i') = (z.val κ / z.val φ * (z.val (j l))⁻¹) ^ c.den * z.val (h i') ^ c.num := by
    rw [hbeqImpl, algebraMapInProof_2 z (pow_mem hqA _) (pow_mem submoduleSubfield_5 _), powIdentity_272 z hqA, powIdentity_272 z submoduleSubfield_5,
      algebraMapInProof_2 z (mul_mem hIdealIdentity_9 hIndependent_5) hIndependent_4, algebraMapInProof_2 z hIdealIdentity_9 hIndependent_5, hIndependent_6, hIndependent_7, div_eq_mul_inv]
  have hbnImpl : w.norm (z.val (b i')) =
      (w.norm (z.val κ / z.val φ) * (w.norm (z.val (j l)))⁻¹) ^ c.den * w.norm (z.val (h i')) ^ c.num := by
    rw [hbv, (hm w ((z.val κ / z.val φ * (z.val (j l))⁻¹) ^ c.den) (z.val (h i') ^ c.num)).1,
      normIdentity_108 hPL, normIdentity_108 hPL, (hm w (z.val κ / z.val φ) (z.val (j l))⁻¹).1,
      (hm w (z.val (j l)) (z.val (j l))).2.1]
  have hle' : 1 ≤ w.bound (factorial (G (arithmeticLiftCondition_2 G g))) *
      (w.norm (z.val (b i')) * w.norm (z.val ((pairInProof_4 𝒜 aevalEqPolynomial).matrixDet u)) ^ c.den) := hle
  rw [hbnImpl] at hle'
  have hH : w.norm (z.val (h i')) ≤ ⨆ l', w.norm (z.val (h l')) :=
    le_ciSup (f := fun l' => w.norm (z.val (h l'))) (Set.finite_range _).bddAbove i'
  have key := logBound_353 (hpos _ (div_ne_zero hAlgebraMapEqZeroLtIff incInProof)) (hpos _ hOneBound_32) (hm w _ 0).2.2.1 (hm w _ 0).2.2.1 hH
    (hbdImpl w _ 1).1 c.den_pos hle'
  rw [hNormIdentity_19, NNRat.cast_def]
  exact key

end Arithmetic.CompleteVarieties.IdealSheafHeights.LiftCondition_4
