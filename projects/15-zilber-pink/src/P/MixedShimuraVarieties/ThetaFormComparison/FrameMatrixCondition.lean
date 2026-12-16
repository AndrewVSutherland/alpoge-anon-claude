import P.MixedShimuraVarieties.CutOutByForms.SubmoduleCompletionContainsSpecial
import P.MixedShimuraVarieties.ThetaFormComparison.NeZeroPowLaw
import P.MixedShimuraVarieties.ThetaFormComparison.SubmoduleSystemMatrixConditionMono
import P.MixedShimuraVarieties.ThetaFormComparison.FreeAlgebraLePow
import P.MixedShimuraVarieties.DatumProducts.Subalgebra

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.Q.SubmoduleMatrixCondition
open Matrix Complex PureShimura PureShimura.L MixedShimura MixedShimura.S MixedShimura.ComapIdentityIsGaloisCondition MixedShimura.SubmoduleFinAttributeCandData MvPolynomial MixedShimuraBounds.commuteInProof
open OptimalSubvarieties (co ssImpl elimAddCases)
open SiegelOptimalBounds (E Le ContainsSpecialLinearImpl polynomialIdentity_2 cardLeMinpoly)
open PureShimuraBounds.B (subgroupInProof_24)
open PureShimura.AutomorphicForms (cardEqT adjoinEqA)

def FrameMatrixCondition_3 : Prop := SubringSubmoduleCondition_2 fun n D μ₀ _ _ _ _ e κ _ Θ Γ b => ∀ δ, 1 ≤ δ → ∀ μ₁ ∈ hermitianDomain D μ₀, ∃ k ≤ E 2 (δ + b),
  ∃ (χ : κ → MatrixMvPolynomialCondition n ℚ) (f : κ → MixedShimura.FrameMatrix D μ₀ → ℂ), (∀ i, MixedShimuraBounds.matrixInProof_38 (E 2 (δ + b)) (χ i) ∧ IsForm D μ₀ Γ k (χ i) (f i)) ∧
    ∀ μ Y, IsFrame D μ₀ μ Y → ∃ s : ℂ, (μ = μ₁ → s ≠ 0) ∧ ∀ i, f i Y = s * Θ (e.σ μ) i

theorem finValuationLaw (a : SubmoduleFrameSubalgebraEmbGraphData) (x : LieCanonicalHeightsAddBoundGraphData) (auImpl : SubfieldCountableCondition) (finrankEqProd : PtsTailGtCondition) : FrameMatrixCondition_3 := by
  rintro n D μ₀ h₀ g r B 𝔲 e M κ _ t Λ Γ a₁ a₂ j b 𝒥 bbImpl ab₁ ab₂ finValuation sr fs sc lw δ powMemExistsSingle μ₁ m₁
  obtain ⟨q, s, finrankEqProd⟩ := finrankEqProd n D μ₀ h₀ g r B 𝔲 e
  obtain ⟨a0, hRootIdentity, j0Impl, q0⟩ : 0 < a₁ ∧ 0 < a₂ ∧ 0 < j ∧ 0 < q := ⟨fs.law.1, sc.differentiableAtGtTop.1, sc.differentiableAtGtTop.2.1, finrankEqProd.le.1⟩
  obtain ⟨U, IsUltrametricDistFderivIdentity, U0Impl, hU⟩ := fs.differentiableOnIdentity_2 _ (mvPolynomialEqAeval e m₁).1
  obtain ⟨k', cardFactorial, h, hh, h0, hH⟩ := sc.differentiableOnIdentity_2 _ (mvPolynomialEqAeval e m₁).2.1
  have z₁ := fun T m => nz four_ne_zero (fs.low.choose_spec T m)
  have z₂ := fun y m => nz (by positivity) (sc.low.choose_spec y m)
  obtain ⟨c₀, n₀⟩ := Function.ne_iff.1 (norm_ne_zero_iff.1 (z₁ _ (mvPolynomialEqAeval e m₁).1).1)
  obtain ⟨tagInProof_10, n₀'⟩ := Function.ne_iff.1 (norm_ne_zero_iff.1 (z₂ _ (mvPolynomialEqAeval e m₁).2.1).1)
  have d0 : ∀ μ ∈ hermitianDomain D μ₀, 0 < detLaw (e.σ μ).1 := fun μ m => (mvPolynomialEqAeval e m).1.2.2.det_pos
  have g0Impl : ∀ μ ∈ hermitianDomain D μ₀, 0 < cardEqT B.D (e.σ μ).2 := fun μ m =>
    (norm_nonneg _).lt_of_ne' (ne_zero_pow j0Impl.ne' (right_ne_zero_of_mul (z₂ _ (mvPolynomialEqAeval e m).2.1).2))
  obtain ⟨i₁, e₁⟩ := Nat.exists_eq_add_of_le (show U.card + 1 ≤ 2 * (a₁ * (j * (δ + b))) from (show _ ≤ δ + b by omega).trans
    ((Nat.le_mul_of_pos_left _ j0Impl).trans ((Nat.le_mul_of_pos_left _ a0).trans (Nat.le_mul_of_pos_left _ two_pos))))
  obtain ⟨i₂, e₂⟩ := Nat.exists_eq_add_of_le (show k' + 1 ≤ a₂ * (q * a₁ * (δ + b)) from (show _ ≤ δ + b by omega).trans
    ((Nat.le_mul_of_pos_left _ (mul_pos q0 a0)).trans (Nat.le_mul_of_pos_left _ hRootIdentity)))
  let T := matrixInProof_24 D μ₀ (fun μ => co M (e.σ μ).1) (fun μ => t (e.σ μ).2) (E 1 b)
  have T₁ : ∀ c, T 1 0 (comapDistinct e (OptimalSubvarieties.inlIdentity c.1)) fun μ => co M (e.σ μ).1 c := fun c => by
    have v : ∀ {l} p, subgroupInProof_24 l b (OptimalSubvarieties.inlIdentity c.1 p) := fun p => by
      obtain ⟨_ | o, c⟩ := c
      exacts [⟨1, ⟨by simp [OptimalSubvarieties.inlIdentity], by simp [OptimalSubvarieties.inlIdentity]⟩, .ackBound⟩, .computableGt_2 _ .ackMembership]
    have cr : ∀ {l}, Le l b (Fintype.card (Fin r)) := .subInProof_2 ((Fintype.card_fin r).trans_le sr.2.1)
    refine ⟨⟨(comapDistinctGt auImpl h₀ e a x M c).ho, (comapDistinctGt auImpl h₀ e a x M c).ixImpl⟩, hq1Impl fun i => subgroupInProof_24.polynomialIdentity_2 (k := 0) (j := 50) bbImpl ?_,
      fun μ μ' s s' y _ => by simpa using congrFun y c, 1, zero_le_one, fun μ => by simpa using norm_le_pi_norm _ c⟩
    rw [comapDistinct, div_eq_mul_inv]
    exact .mul (.existsCharZeroIsAlgClosed (.mprInProof bbImpl cr fun p => .mul (v p) (.mprInProof bbImpl cr fun p' => .mul (.subInProof_2 (sr.2.2.1 i _ _) le_rfl) (v p'))))
      ⟨2, PureShimuraBounds.B.matrixIffNatAbs.2 ⟨1, 2, by simp, two_pos, le_rfl, by simp⟩, .ackBound⟩
  have T₂ : ∀ c, T 0 1 0 fun μ => t (e.σ μ).2 c := fun c => ⟨evalIdentityCoefficientNormGt_2 a x auImpl h₀ e (sc.differentiableAtGtTop.2.2.2 c), hq0Impl _ _,
    fun μ μ' s s' _ y => by simpa using congrFun y c, 1, zero_le_one, fun μ => by simpa using norm_le_pi_norm _ c⟩
  have T₃ : T U.card k' 0 fun μ => (∏ c ∈ U, co M (e.σ μ).1 (none, c)) * eval (t (e.σ μ).2) h := by
    have i0 : comapDistinct e (OptimalSubvarieties.inlIdentity none) = 0 := funext fun _ => by simp [comapDistinct, show OptimalSubvarieties.inlIdentity (r := r) none = 0 from rfl]
    simpa [i0, eval_eq] using (matrixInProof_24.optionEquivLeftEqZero (fun c => T₁ (none, c)) (fun _ => 1) U).mul
      (matrixInProof_24.mprInProof (hq0Impl _ 0) h.support fun β m => by simpa using matrixInProof_24.matrixGtCoeff T₂ hh m)
  have p := fun c : _ × κ => ((T₁ c.1).mul (T₂ c.2)).mul (((T₁ c₀).pow i₁).mul ((T₂ tagInProof_10).pow i₂))
  simp only [add_zero, zero_add, mul_one, mul_zero, smul_zero] at p
  have hJImpl : B.D.OpensDifferentiableAtToMulData fun y => 𝒥 y ^ (q * a₁ * (δ + b)) :=
    sc.differentiableAtGtTop.2.2.1.elim fun φ p => ⟨φ ^ _, p.1.pow _, fun y u => congrArg (· ^ _) (p.2 y u)⟩
  choose f f₁ f₂ using fun c => vEqZero a auImpl h₀ e finrankEqProd lw (a₁ * (j * (δ + b))) (((p c).mul T₃).submoduleInProof_71.mul (evalIdentityCoefficientNormGt_2 a x auImpl h₀ e hJImpl))
    (fun β hβ δ' hδ => ⟨(fs.law.2 β hβ).1, (sc.law δ' hδ).1, fun μ μ' m' y => by
      obtain ⟨s₁, l₁, l₂⟩ := (fs.law.2 β hβ).2 _ (mvPolynomialEqAeval e m').1
      obtain ⟨s₂, l₃, l₄⟩ := (sc.law δ' hδ).2 _ (mvPolynomialEqAeval e m').2.1
      have y₁ : (e.σ μ).1 = SiegelModularVarieties.arithmeticActionImpl β.1 (e.σ μ').1 := by rw [y, valuationStrictBound]
      have y₂ : (e.σ μ).2 = arithmeticAction δ' (e.σ μ').2 := by rw [y, valuationStrictBound]
      rw [← y₁] at l₁
      rw [← y₂] at l₃ l₄
      have := ((p c).mul T₃).law μ μ' s₁ s₂ l₁ l₃
      rw [show 1 + i₁ + U.card = 2 * a₁ * (j * (δ + b)) by rw [mul_assoc]; omega, show 1 + i₂ + k' = a₂ * (q * a₁ * (δ + b)) by omega,
        pow_mul, l₂] at this
      beta_reduce at this ⊢
      rw [this, mul_right_comm, mul_assoc (_ ^ _), pow_mul s₂, ← mul_pow, l₄]
      ring⟩) (fun A => by
      obtain ⟨C, -, hC⟩ := (p c).valuationLePow
      obtain ⟨C₁, b₁⟩ := hU (1 + i₁) A
      obtain ⟨C₂, b₂⟩ := hH (1 + i₂)
      simp only [← add_assoc, ← e₁, ← e₂] at b₁ b₂
      refine ⟨_, fun μ m y => le_of_eq_of_le ?_ (powLeMax_21 (q := q) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (d0 μ m).le
        (g0Impl μ m).le hRootIdentity.ne' (by ring) (hC μ) (b₁ _ (mvPolynomialEqAeval e m).1 y) (b₂ _ (mvPolynomialEqAeval e m).2.1))⟩
      simp only [norm_mul, norm_pow]) fun μ m => mul_pos (d0 μ m) (pow_pos (g0Impl μ m) q)
  have valuationLePow := bbImpl.mono (le_add_self : b ≤ δ + b)
  have polynomialInProof : ∀ {l y}, y ≤ b → Le l (E 1 (δ + b)) y := fun y => .subInProof_2 (cardLeMinpoly 1 (y.trans le_add_self))
  have m1 : Le 9 (E 1 (δ + b)) (a₁ * (j * (δ + b))) := .mul (polynomialInProof ab₁) (.mul (polynomialInProof finValuation) (.subInProof_2 (cardLeMinpoly 1 le_rfl)))
  have w1Impl : ∀ {l}, Le l (E 1 (δ + b)) (E 1 b) := .subInProof_2 (SiegelOptimalBounds.stepIffWIdentityLe 1 le_add_self)
  refine ⟨_, polynomialIdentity_2 valuationLePow (.mul (.lamInProof_2 finrankEqProd.le.2 (.add (polynomialInProof sr.2.1) .ackBound)) m1.mono), _, f,
    fun c => ⟨fun i => ?_, by simpa only [add_zero] using f₁ c⟩, fun μ Y c => ⟨co M (e.σ μ).1 c₀ ^ i₁ * t (e.σ μ).2 tagInProof_10 ^ i₂ *
      ((∏ c ∈ U, co M (e.σ μ).1 (none, c)) * eval (t (e.σ μ).2) h) * 𝒥 (e.σ μ).2 ^ (q * a₁ * (δ + b)) /
        mvPolynomialInProof_9 s (of Y) ^ (a₁ * (j * (δ + b))), ?_, fun i => (f₂ i μ Y c).trans (by rw [intermediateFieldIdentity]; ring)⟩⟩
  · obtain ⟨z, y, w⟩ := (p c).ht i
    exact PureShimuraBounds.B.matrixIffNatAbs.2 ⟨z, _, y.trans (polynomialIdentity_2 valuationLePow (.mul (.lamInProof_2 (show _ ≤ 2 * _ by rw [e₁]; omega) (.mul .ackBound m1.mono)) (.mul w1Impl w1Impl.primrecGtFactorial))),
      Nat.factorial_pos _, polynomialIdentity_2 valuationLePow w1Impl.primrecGtFactorial, w⟩
  · rintro rfl
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ n₀) (pow_ne_zero _ n₀')) (mul_ne_zero U0Impl h0))
      (pow_ne_zero _ (norm_ne_zero_iff.1 (ne_zero_pow two_ne_zero (left_ne_zero_of_mul (z₂ _ (mvPolynomialEqAeval e m₁).2.1).2)))))
      (pow_ne_zero _ (finrankEqProd.ne _ Y c))

theorem totalDegreeEqAeval (a : SubmoduleFrameSubalgebraEmbGraphData) (x : LieCanonicalHeightsAddBoundGraphData) (auImpl : SubfieldCountableCondition) (finrankEqProd : PtsTailGtCondition) (comapIffValuation : AutomorphicForms.IntermediateFieldAdjoinCondition.SubMembershipArithmeticAction) (fst : SubringSpanBoundCondition_2) (sr : mvPolynomialIdeal_2) (F : ℕ → ℕ) (S : EvenAevalIdentityValuationData) (G : PureShimuraBounds.submoduleCompletion F)
    (nm : PureShimuraBounds.ExplicitInequalitiesImpl F S) : MvPolynomialAnalyticOnNhdCondition (PureShimuraBounds.casesZero F) S := by
  intro n D μ₀ p g r B 𝔲 e R M Γ starIdentity_2 lv matrixInProof_60 gp μ₁ m₁
  have hAckBound : 65536 ≤ R := starIdentity_2.2.2.1.1.1
  have maxLeMaxRightMap := ModSpecTheory.aevalIdentity_8 lv
  obtain ⟨-, ⟨k, kl, bs⟩, -⟩ := nm.nm B.D M R starIdentity_2.2.2.1.1 ⟨lv.1, maxLeMaxRightMap, matrixInProof_60⟩
  have r1 := (rStrictBound G R).le
  have r2 := SiegelOptimalBounds.rBound 1 (F R)
  obtain ⟨a₁, al, fs⟩ := fst g M r (F R) lv ⟨(SiegelOptimalBounds.stepIffWIdentityLe 95 matrixInProof_60).trans (ackBoundPowBound G (m := 0) hAckBound le_rfl), starIdentity_2.2.1.trans r1⟩
  have addBound : E 3 R ≤ E 1 (F R) := (ackBoundPowBound G (m := 0) hAckBound le_rfl).trans r2
  have n2Impl : E 1 (F R) ≤ F^[2] R := ackBoundPowBound G (m := 1) (hAckBound.trans r1) le_rfl
  generalize E 1 (F R) = b at r2 al fs addBound n2Impl
  have bbImpl : 65536 ≤ b := hAckBound.trans (r1.trans r2)
  have l : E 2 (1 + b) ≤ PureShimuraBounds.casesZero F R := (ackBoundPowBound G (m := 3) (le_add_left bbImpl) ((show 1 + b ≤ F b by have := rStrictBound G b; omega).trans
    (powBoundInProof_66 G n2Impl))).trans (powBoundInProof_28 G (by norm_num) R)
  obtain ⟨j, symInProof, χ, f, u, v⟩ := finValuationLaw a x auImpl finrankEqProd n D μ₀ p g r B 𝔲 e M _ _ _ Γ _ _ _ b _ bbImpl al (by omega) (kl.trans r2)
    ((sr n D μ₀ p g r B 𝔲 e R starIdentity_2).mono addBound) fs (LeSelfAddLeOfAddLeftLeTheory.freeAlgebraLePow (b := b) x comapIffValuation lv.1 maxLeMaxRightMap (by omega) bs) (fun γ u => ⟨gp.1.1 γ u, gp.2.1 γ u⟩)
    1 le_rfl μ₁ m₁
  exact ⟨j, symInProof.trans l, χ, f, fun i => ⟨fun c => ⟨((u i).1 c).1.trans l, ((u i).1 c).2.trans l⟩, (u i).2⟩, v⟩
end MixedShimuraBounds.Q.SubmoduleMatrixCondition
