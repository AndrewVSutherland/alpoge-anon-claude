import P.GermsAndDepth.GermSizeDepth.ArithmeticCondition21
import P.SearchHeights.TowerFactorials.DerivIdealSheafIteratePowLe4
import P.SearchHeights.TowerFactorials.SizeDepth
import P.GermsAndDepth.GermSizeDepth.GermCoeProp
import P.FunctionFieldSchemes.KaehlerLifts.SupportOneDim
import P.FunctionFieldSchemes.KaehlerLifts.AlgebraicIndependentGtSucc

noncomputable section
namespace ArithmeticImpl.ErrSizeTheory
open AbcStatementImpl MvPolynomial Module ArithmeticImpl.V ArithmeticImpl.V.EffectiveFormImpl ArithmeticImpl.V.SchemeSettingImpl ArithmeticImpl.V.depthInProof ArithmeticImpl.SubMonotoneRelRelMapData
open ArithmeticImpl.SubMonotoneRelRelMapData.LiftCondition_4 ArithmeticImpl.QuotOneLeTwoPowTheory

namespace DepthCondition_4

theorem boundedDegreeMvPolynomial_62 {σ : Type} {g a b : ℕ} (i j : σ) (h : a + b ≤ g) :
    BoundedDegreeImpl g (MvPolynomial.X i ^ a * MvPolynomial.X j ^ b : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_mul _ _).trans (by rw [totalDegree_X_pow, totalDegree_X_pow]; exact h), ?_⟩
  classical
  rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul]
  simp only [support_monomial, one_ne_zero, ↓reduceIte, Finset.sum_singleton, coeff_monomial, Int.natAbs_one]
  exact Nat.one_le_two_pow

theorem boundedDegreeMvPolynomial_2 {σ : Type} (g : ℕ) : BoundedDegreeImpl g (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  rw [support_one]
  simpa using Nat.one_le_two_pow

theorem addLePow_106 {m : ℕ} (a : ℕ) (h : m ≤ 4) : m ≤ (a + 2) ^ 2 :=
  h.trans (by simpa using Nat.pow_le_pow_left (show 2 ≤ a + 2 by omega) 2)

variable {a : ℕ} {G : ℕ → ℕ} {K : Type} [Field K] [CharZero K] {n : ℕ} {z : Fin n → K}

theorem algOfSize_47 (hF : MatrixUpdateCondition a G z) {g d m : ℕ} (hdm : d + m ≤ g) {κ φ h j : K}
    (hκ : AlgOfSizeImpl g z κ) (hφ : AlgOfSizeImpl g z φ) (hh : AlgOfSizeImpl g z h) (hj : AlgOfSizeImpl g z j) (hConstantCoeffEqZero : φ ≠ 0)
    (hj0 : j ≠ 0) : AlgOfSizeImpl (G (2 * g + 1)) z ((κ / (φ * j)) ^ d * h ^ m) := by
  have h2 : g ≤ 2 * g + 1 := by omega
  refine hF.quot (2 * g + 1) (Fin 4) ![κ, φ, h, j] _ (addLePow_106 a (by simp)) (fun l => ?_) ?_
  · fin_cases l
    exacts [PairMvPolynomialTheory.LiftLangCondition.algOfSize h2 hκ, PairMvPolynomialTheory.LiftLangCondition.algOfSize h2 hφ,
      PairMvPolynomialTheory.LiftLangCondition.algOfSize h2 hh, PairMvPolynomialTheory.LiftLangCondition.algOfSize h2 hj]
  · refine ⟨MvPolynomial.X 0 ^ d * MvPolynomial.X 2 ^ m, MvPolynomial.X 1 ^ d * MvPolynomial.X 3 ^ d,
      boundedDegreeMvPolynomial_62 _ _ (by omega),
      boundedDegreeMvPolynomial_62 _ _ (by omega), ?_, ?_⟩
    · simp [hConstantCoeffEqZero, hj0]
    · simp only [map_mul, map_pow, aeval_X]
      simp only [Matrix.cons_val, div_pow, mul_pow]
      field_simp

theorem algOfSize_96 (hF : MatrixUpdateCondition a G z) {g d : ℕ} (hd : 1 + d ≤ g) {x y : K} (hx : AlgOfSizeImpl g z x)
    (hy : AlgOfSizeImpl g z y) : AlgOfSizeImpl (G g) z (x * y ^ d) := by
  refine hF.quot g (Fin 2) ![x, y] _ (addLePow_106 a (by simp)) (fun l => ?_)
    ⟨MvPolynomial.X 0 ^ 1 * MvPolynomial.X 1 ^ d, 1, boundedDegreeMvPolynomial_62 _ _ hd, boundedDegreeMvPolynomial_2 g, by simp, by simp⟩
  fin_cases l
  exacts [hx, hy]

theorem powLeSize_4 (g : ℕ) :
    (rankLePow (g + 1))^[99 ^ 2 * (2 * (g + 1) + 1) + 9] (2 * g + 1) ≤ size (existsLogCard g) := by
  have h := SizeDepthCondition_3.powLeSize (f := rankLePow (g + 1)) (s := 10 ^ 5 * (g + 1 + 1) + 1)
    (fun b L hb => SizeDepthCondition_3.logLePow_9 hb) (99 ^ 2 * (2 * (g + 1) + 1) + 9) (SizeDepthCondition_3.addLeSize (2 * g + 1))
  refine le_trans (by omega) (h.trans (sizeBound_2 ?_))
  unfold existsLogCard
  nlinarith [Nat.zero_le g]

theorem matrixIdentity_251 {k : Type} [Field k] [NumberField k] {V : IrredInlCondition k} {q s : ℕ} (𝒜 : V.GenIndexLocRedData q s)
    (aevalEqPolynomial : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K)) (u : Fin V.dim → V.K) :
    matrixDet_2 aevalEqPolynomial u = (pairInProof_4 𝒜 aevalEqPolynomial).matrixDet u := by
  unfold matrixDet_2
  rw [← Matrix.det_transpose]
  rfl

end DepthCondition_4

open DepthCondition_4 in
theorem hboundLam : DepthCondition_4 := by
  intro hPCImpl hLogLeZ hGT hLF g k _ _ V q s 𝒜 aevalEqPolynomial K φ κ i Y W c h j h𝒜 hU hderImpl hK hφ hκ hYW hc hY hW algOfSize_108
  classical
  have hbound := powLeSize_4 g
  have t1 : lamInProof (g + 1) (rankLePow (g + 1)) := by
    have := hGT (g + 1) 1 one_pos
    rwa [Function.iterate_one] at this
  have hQuot_11 := hLF g
  generalize 99 ^ 2 * (2 * (g + 1) + 1) = N at hbound hQuot_11
  have hqs := h𝒜.1
  have hinj : Function.Injective 𝒜.base := 𝒜.independent.injective.of_comp
  have hds : V.dim ≤ s := by simpa using Fintype.card_le_of_injective _ hinj
  have htbImpl : IsTranscendenceBasis ℚ 𝒜.τ :=
    (hLogLeZ V.K V.dim 𝒜.τ).1 g ⟨𝒜.independent, by omega, s, by omega, 𝒜.t 0, fun l => h𝒜.2 0 l, 𝒜.adjoinEqTop_2⟩
  have naturalInProof_44 : IsTranscendenceBasisCondition (g + 1) (pairInProof_4 𝒜 aevalEqPolynomial) (dimInProof_9 𝒜) :=
    ⟨htbImpl, show V.dim ≤ g + 1 by omega, show s + 1 ≤ g + 1 by omega⟩
  have hF1Impl : MatrixUpdateCondition (g + 1) (rankLePow (g + 1)) 𝒜.τ := t1.field V.K V.dim 𝒜.τ htbImpl (by omega)
  have hConstantCoeffEqZero : φ ≠ 0 := fun h0 => hK.1 (by rw [h0, zero_smul])
  have hValueNonneg_22 : κ ≠ 0 := fNeZero hU hκ.1
  obtain ⟨⟨i₀, hi₀⟩, ⟨l₀, hl₀⟩, hO⟩ := hPCImpl k V (𝒜.U i) s g (𝒜.t i) 𝒜.τ aevalEqPolynomial K φ κ Y W c h j hU
    (𝒜.valueIdentity i) hderImpl hK hκ.1 hYW hY hW
  refine ⟨⟨l₀, hl₀⟩, fun l hjl O hHt'sIdentity => ?_⟩
  set x₀ := 2 * g + 1 with hx₀
  have hG1Impl := t1.add_memInProof x₀
  let b : Fin g → V.K := fun i' => (κ / (φ * j l)) ^ c.den * h i' ^ c.num
  have hbs : ∀ i', AlgOfSizeImpl (rankLePow (g + 1) x₀) 𝒜.τ (b i') := fun i' =>
    algOfSize_47 hF1Impl (by omega) hκ.2 hφ (algOfSize_108 i').1 (algOfSize_108 l).2 hConstantCoeffEqZero hjl
  have hb0Impl : b i₀ ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (div_ne_zero hValueNonneg_22 (mul_ne_zero hConstantCoeffEqZero hjl))) (pow_ne_zero _ hi₀)
  have hLog : AlgOfSizeValuationSubringCondition_2 (rankLePow (g + 1) x₀) (pairInProof_4 𝒜 aevalEqPolynomial) (dimInProof_9 𝒜) c.den (𝒜.t i) b :=
    ⟨pairDim_2 h𝒜 (by omega) aevalEqPolynomial, pairDim 𝒜 aevalEqPolynomial hderImpl, by omega,
      fun l' => PairMvPolynomialTheory.LiftLangCondition.algOfSize (by omega) (h𝒜.2 i l'), hbs, ⟨i₀, hb0Impl⟩,
      fun O' hO' hArithmeticConditionIdentity_2 => hO l hjl O' hO' hArithmeticConditionIdentity_2⟩
  obtain ⟨u, i', ⟨hu, -⟩, hvImpl⟩ := hQuot_11 _ _ _ _ _ _ _ _ naturalInProof_44 hLog O hHt'sIdentity
  refine ⟨u, i', ?_⟩
  have hu' : ∀ a, AlgOfSizeImpl ((rankLePow (g + 1))^[N + 1] x₀) 𝒜.τ (u a) := fun a => by
    have := hu a
    rwa [← Function.iterate_succ_apply] at this
  have hJImpl : AlgOfSizeImpl ((rankLePow (g + 1))^[N + 5] x₀) 𝒜.τ ((pairInProof_4 𝒜 aevalEqPolynomial).matrixDet u) := by
    have := t1.algOfSizeGen naturalInProof_44 (pairDim 𝒜 aevalEqPolynomial hderImpl) hu'
    rw [← Function.iterate_add_apply] at this
    exact PairMvPolynomialTheory.LiftLangCondition.algOfSize (t1.powBoundInProof_6 (by omega) le_rfl) this
  have hstart := t1.addLeMax (N + 5) x₀
  -- `rw` rather than `simpa` here: the term `simpa` built made lean4lean compare the two sides by unfolding
  -- `rankLePow (g + 1) x₀ = (x₀ + 2) ^ 2 ^ (10 ^ 5 * (g + 2))`, which it did not finish ("deterministic timeout")
  have hbiImpl : AlgOfSizeImpl ((rankLePow (g + 1))^[N + 5] x₀) 𝒜.τ (b i') := by
    have e1 := t1.powBoundInProof_6 (i := 1) (j := N + 5) (by omega) (le_refl x₀)
    rw [Function.iterate_one] at e1
    exact PairMvPolynomialTheory.LiftLangCondition.algOfSize e1 (hbs i')
  have hprodImpl := algOfSize_96 hF1Impl (d := c.den) (by omega) hbiImpl hJImpl
  have hΦ : ∀ {m : ℕ} {f : V.K}, m ≤ N + 9 → AlgOfSizeImpl ((rankLePow (g + 1))^[m] x₀) 𝒜.τ f →
      AlgOfSizeImpl (size (existsLogCard g)) 𝒜.τ f := fun hm hf =>
    PairMvPolynomialTheory.LiftLangCondition.algOfSize ((t1.powBoundInProof_6 hm le_rfl).trans hbound) hf
  rw [← matrixIdentity_251 𝒜 aevalEqPolynomial u] at hJImpl hprodImpl hvImpl
  have h6Impl : AlgOfSizeImpl ((rankLePow (g + 1))^[N + 6] x₀) 𝒜.τ (b i' * matrixDet_2 aevalEqPolynomial u ^ c.den) :=
    PairMvPolynomialTheory.LiftLangCondition.algOfSize (t1.powBoundInProof_4 le_rfl) hprodImpl
  exact ⟨fun a => hΦ (m := N + 1) (by omega) (hu' a), hΦ (m := N + 5) (by omega) hJImpl,
    hΦ (m := N + 6) (by omega) h6Impl, hvImpl⟩

end ArithmeticImpl.ErrSizeTheory
