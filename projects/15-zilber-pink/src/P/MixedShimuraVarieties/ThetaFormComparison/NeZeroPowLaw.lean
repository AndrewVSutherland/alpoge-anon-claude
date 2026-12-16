import P.MixedShimuraVarieties.ThetaFormComparison.VEqZero

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.commuteInProof
open Matrix Complex PureShimura PureShimura.L MixedShimura MixedShimura.S MixedShimura.ComapIdentityIsGaloisCondition MixedShimura.SubmoduleFinAttributeCandData MvPolynomial
open OptimalSubvarieties (co ssImpl elimAddCases)
open SiegelOptimalBounds (E Le ContainsSpecialLinearImpl polynomialIdentity_2 cardLeMinpoly)
open PureShimuraBounds.B (subgroupInProof_24)
open PureShimura.AutomorphicForms (cardEqT adjoinEqA)

theorem rtImpl {X C : ℝ} {a : ℕ} (a0 : a ≠ 0) (h : X ^ a ≤ C) : X ≤ max 1 C :=
  (le_total X 1).elim le_max_of_le_left fun c => le_max_of_le_right ((le_self_pow₀ c a0).trans h)
theorem powLeMax_21 {ψ p η J X Y d γ C C₁ C₂ : ℝ} {m N q j a : ℕ} (castAddEqEval : 0 ≤ ψ) (p0 : 0 ≤ p) (hValuePos_3 : 0 ≤ η) (J0Impl : 0 ≤ J) (d0 : 0 ≤ d) (hValuePos_30 : 0 ≤ γ)
    (a0 : a ≠ 0) (e : q * m = j * N) (h : ψ ≤ C * X * Y) (h₁ : (p * X) ^ 4 * d ^ (2 * m) ≤ C₁)
    (h₂ : (η * Y) ^ (2 * a) * (J ^ 2 * γ ^ j) ^ (a * N) ≤ C₂) :
    (ψ * (p * η) * J ^ N) ^ 2 * (d * γ ^ q) ^ m ≤ C ^ 2 * (max 1 C₁ * max 1 C₂) :=
  calc _ ≤ (C * X * Y * (p * η) * J ^ N) ^ 2 * (d * γ ^ q) ^ m := by gcongr
    _ = C ^ 2 * (((p * X) ^ 2 * d ^ m) * ((η * Y) ^ 2 * (J ^ 2 * γ ^ j) ^ N)) := by
      rw [mul_pow d, ← pow_mul γ, e, mul_pow (J ^ 2), ← pow_mul γ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul (rtImpl two_ne_zero (le_of_eq_of_le (by ring) h₁))
      (rtImpl a0 (le_of_eq_of_le (by rw [mul_pow (_ ^ 2) (_ ^ N), ← pow_mul, ← pow_mul _ N, mul_comm N]) h₂)) (by positivity)
      (zero_le_one.trans (le_max_left _ _))) (sq_nonneg C)
theorem nz {C x y : ℝ} {k : ℕ} (mvPolynomialInProof : k ≠ 0) (h : 1 ≤ C * (x ^ k * y)) : x ≠ 0 ∧ y ≠ 0 :=
  have : x ^ k * y ≠ 0 := right_ne_zero_of_mul (one_pos.trans_le h).ne'
  ⟨ne_zero_pow mvPolynomialInProof (left_ne_zero_of_mul this), right_ne_zero_of_mul this⟩

theorem adjoinEqIntermediateField (a : SubmoduleFrameSubalgebraEmbGraphData) (x : LieCanonicalHeightsAddBoundGraphData) (auImpl : SubfieldCountableCondition) (finrankEqProd : PtsTailGtCondition) : MvPolynomialUnivCondition_3 := by
  rintro n D μ₀ h₀ g r B 𝔲 e M κ _ t Λ Γ a₁ a₂ j b 𝒥 bbImpl ab₁ ab₂ finValuation sr fs sc lw δ P ⟨⟨k, powMemExistsSingle, hP⟩, -⟩
  obtain ⟨q, s, finrankEqProd⟩ := finrankEqProd n D μ₀ h₀ g r B 𝔲 e
  refine univInProof_3 (D := D.numberFieldEqOne) (fun _ => And.left) fun μ₁ m₁ c₁ => ?_
  replace m₁ : μ₁ ∈ hermitianDomain D μ₀ := m₁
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
  obtain ⟨i₁, e₁⟩ := Nat.exists_eq_add_of_le (show U.card + k ≤ 2 * (a₁ * (j * (δ + b))) from (show _ ≤ δ + b by omega).trans
    ((Nat.le_mul_of_pos_left _ j0Impl).trans ((Nat.le_mul_of_pos_left _ a0).trans (Nat.le_mul_of_pos_left _ two_pos))))
  obtain ⟨i₂, e₂⟩ := Nat.exists_eq_add_of_le (show k' + k ≤ a₂ * (q * a₁ * (δ + b)) from (show _ ≤ δ + b by omega).trans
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
  obtain ⟨S, ψ, p, eq⟩ := matrixInProof_24.ringHomBound (fun c : _ × κ => (T₁ c.1).mul (T₂ c.2)) hP (((T₁ c₀).pow i₁).mul ((T₂ tagInProof_10).pow i₂))
  simp only [add_zero, zero_add, mul_one, mul_zero] at p
  have hJImpl : B.D.OpensDifferentiableAtToMulData fun y => 𝒥 y ^ (q * a₁ * (δ + b)) :=
    sc.differentiableAtGtTop.2.2.1.elim fun φ p => ⟨φ ^ _, p.1.pow _, fun y u => congrArg (· ^ _) (p.2 y u)⟩
  choose! f f₁ f₂ using fun c (m : c ∈ S) => vEqZero a auImpl h₀ e finrankEqProd lw (a₁ * (j * (δ + b))) (((p c m).mul T₃).submoduleInProof_71.mul (evalIdentityCoefficientNormGt_2 a x auImpl h₀ e hJImpl))
    (fun β hβ δ' hδ => ⟨(fs.law.2 β hβ).1, (sc.law δ' hδ).1, fun μ μ' m' y => by
      obtain ⟨s₁, l₁, l₂⟩ := (fs.law.2 β hβ).2 _ (mvPolynomialEqAeval e m').1
      obtain ⟨s₂, l₃, l₄⟩ := (sc.law δ' hδ).2 _ (mvPolynomialEqAeval e m').2.1
      have y₁ : (e.σ μ).1 = SiegelModularVarieties.arithmeticActionImpl β.1 (e.σ μ').1 := by rw [y, valuationStrictBound]
      have y₂ : (e.σ μ).2 = arithmeticAction δ' (e.σ μ').2 := by rw [y, valuationStrictBound]
      rw [← y₁] at l₁
      rw [← y₂] at l₃ l₄
      have := ((p c m).mul T₃).law μ μ' s₁ s₂ l₁ l₃
      rw [show k + i₁ + U.card = 2 * a₁ * (j * (δ + b)) by rw [mul_assoc]; omega, show k + i₂ + k' = a₂ * (q * a₁ * (δ + b)) by omega,
        pow_mul, l₂] at this
      beta_reduce at this ⊢
      rw [this, mul_right_comm, mul_assoc (_ ^ _), pow_mul s₂, ← mul_pow, l₄]
      ring⟩) (fun A => by
      obtain ⟨C, -, hC⟩ := (p c m).valuationLePow
      obtain ⟨C₁, b₁⟩ := hU (k + i₁) A
      obtain ⟨C₂, b₂⟩ := hH (k + i₂)
      simp only [← add_assoc, ← e₁, ← e₂] at b₁ b₂
      refine ⟨_, fun μ m y => le_of_eq_of_le ?_ (powLeMax_21 (q := q) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (d0 μ m).le
        (g0Impl μ m).le hRootIdentity.ne' (by ring) (hC μ) (b₁ _ (mvPolynomialEqAeval e m).1 y) (b₂ _ (mvPolynomialEqAeval e m).2.1))⟩
      simp only [norm_mul, norm_pow]) fun μ m => mul_pos (d0 μ m) (pow_pos (g0Impl μ m) q)
  have valuationLePow := bbImpl.mono (le_add_self : b ≤ δ + b)
  have polynomialInProof : ∀ {l y}, y ≤ b → Le l (E 1 (δ + b)) y := fun y => .subInProof_2 (cardLeMinpoly 1 (y.trans le_add_self))
  have m1 : Le 9 (E 1 (δ + b)) (a₁ * (j * (δ + b))) := .mul (polynomialInProof ab₁) (.mul (polynomialInProof finValuation) (.subInProof_2 (cardLeMinpoly 1 le_rfl)))
  have w1Impl : ∀ {l}, Le l (E 1 (δ + b)) (E 1 b) := .subInProof_2 (SiegelOptimalBounds.stepIffWIdentityLe 1 le_add_self)
  refine ⟨fun μ => (∑ c ∈ S, ψ c μ) * ((∏ c ∈ U, co M (e.σ μ).1 (none, c)) * eval (t (e.σ μ).2) h) * 𝒥 (e.σ μ).2 ^ (q * a₁ * (δ + b)),
    ⟨_, polynomialIdentity_2 valuationLePow (.mul (.lamInProof_2 finrankEqProd.le.2 (.add (polynomialInProof sr.2.1) .ackBound)) m1.mono), S, f, fun c m => ⟨fun i => ?_, isForm_5 (by simpa only [add_zero] using f₁ c m),
      fun _ _ y z => by rw [show y = 0 from z, dotProduct_zero, dotProduct_zero]⟩, fun μ F c => ?_⟩, ?_, fun ν m => ?_⟩
  · obtain ⟨z, y, w⟩ := (p c m).ht i
    exact PureShimuraBounds.B.matrixIffNatAbs.2 ⟨z, _, y.trans (polynomialIdentity_2 valuationLePow (.mul (.lamInProof_2 (show _ ≤ 2 * _ by rw [e₁]; omega) (.mul .ackBound m1.mono)) (.mul w1Impl w1Impl.primrecGtFactorial))),
      Nat.factorial_pos _, polynomialIdentity_2 valuationLePow w1Impl.primrecGtFactorial, w⟩
  · rw [Finset.sum_congr rfl fun y m => f₂ y m μ F c, ← Finset.sum_div, ← Finset.sum_mul, ← Finset.sum_mul, div_eq_zero_iff,
      or_iff_left (pow_ne_zero _ (finrankEqProd.ne μ F c))]
  · exact mul_ne_zero (mul_ne_zero ((eq μ₁).trans_ne (mul_ne_zero (fun z => c₁ ⟨m₁, z⟩) (mul_ne_zero (pow_ne_zero _ n₀) (pow_ne_zero _ n₀'))))
      (mul_ne_zero U0Impl h0))
      (pow_ne_zero _ (norm_ne_zero_iff.1 (ne_zero_pow two_ne_zero (left_ne_zero_of_mul (z₂ _ (mvPolynomialEqAeval e m₁).2.1).2))))
  · exact mul_eq_zero_of_left (mul_eq_zero_of_left ((eq ν).trans (mul_eq_zero_of_left m.2 _)) _) _

end MixedShimuraBounds.commuteInProof
