import P.PureShimuraVarieties.SiegelSets.BijAnalyticAt
import P.PureShimuraVarieties.DerivativeEstimates.ArithmeticActionIdentity

set_option autoImplicit false
noncomputable section
namespace PureShimura.Z.valuationSubringInProof
open Matrix Complex MvPolynomial Filter Topology Metric PureShimura.Dt PureShimura.H PureShimura.Z.subringInProof
open SiegelModularVarieties.F (totalDegreeEqAeval)
open PureShimura.MonodromyFramework (MatrixIsOpenConvexIsConnectedData)
open PureShimura.AutomorphicForms (StarCastGtCondition cardEqT BasisAevalIdentityCondition)
variable {s : ℕ} {w : CsImpl s} {D : Dt} {c : MatrixIsOpenConvexIsConnectedData D} {z : CsImpl s → CsImpl c.N} {κ : Type} [Fintype κ] {θ : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ}
  {𝒯 : Finset (Finset κ)} {k i ρ ρ' : ℕ} {g : Fin ρ → FlipCondition D.n ℂ} {P : Fin ρ' → MvPolynomial (Fin c.N) ℂ} {σ : ColDetAbsoluteValueColData s i ≃ Fin ρ ⊕ Fin ρ'}
  {T : Finset κ} {c₁ : κ} {p y : MatrixMvPolynomialCondition D.n ℝ} {W : Set (MatrixMvPolynomialCondition D.n ℝ)}

lemma instConjActToConjAct {a t x g E V C C' X X' : ℝ} {τ k e₀ e e' : ℕ} (t0 : 0 ≤ t) (ta : t ≤ a) (x0 : 0 ≤ x) (rangeMeasure : x ≤ E * a ^ τ) (g0Impl : 0 ≤ g)
    (g1 : g ≤ 1) (subalgebraInProof_4 : 0 ≤ E) (xNeZeroIsHomogeneousXNotMem : 0 ≤ X) (injectiveNeSubmatrix : 0 ≤ X') (b1Impl : V ^ 2 ≤ C * g * X' ^ e)
    (b2Impl : E * X' ^ (e * (k * (1 + 2 * τ) + e₀)) ≤ C' * X ^ e') : t * x ^ 2 * V ^ (2 * (k * (1 + 2 * τ) + e₀)) ≤
      |C| ^ (k * (1 + 2 * τ) + e₀) * |C'| * X ^ e' * (E * (1 + a ^ 2 * g ^ k) ^ (1 + 2 * τ)) * g ^ e₀ := by
  have a0 := t0.trans ta
  have h1 : V ^ (2 * (k * (1 + 2 * τ) + e₀)) ≤ (|C| * g * X' ^ e) ^ (k * (1 + 2 * τ) + e₀) := by
    rw [pow_mul]; exact pow_le_pow_left₀ (sq_nonneg V) (b1Impl.trans (by gcongr; exact le_abs_self C)) _
  have h2 : a * g ^ k ≤ 1 + a ^ 2 * g ^ k := by
    nlinarith [pow_le_one₀ (n := k) g0Impl g1, mul_nonneg (pow_nonneg g0Impl k) (sq_nonneg (a - 1)), mul_nonneg (pow_nonneg g0Impl k) a0]
  have h3 := b2Impl.trans (mul_le_mul_of_nonneg_right (le_abs_self C') (pow_nonneg xNeZeroIsHomogeneousXNotMem e'))
  calc _ ≤ a * (E * a ^ τ) ^ 2 * (|C| * g * X' ^ e) ^ (k * (1 + 2 * τ) + e₀) :=
        mul_le_mul (by gcongr) h1 (by rw [pow_mul]; positivity) (by positivity)
    _ = |C| ^ (k * (1 + 2 * τ) + e₀) * (E * X' ^ (e * (k * (1 + 2 * τ) + e₀))) * (E * (a * g ^ k) ^ (1 + 2 * τ)) * g ^ e₀ := by ring
    _ ≤ |C| ^ (k * (1 + 2 * τ) + e₀) * (|C'| * X ^ e') * (E * (1 + a ^ 2 * g ^ k) ^ (1 + 2 * τ)) * g ^ e₀ := by gcongr
    _ = _ := by ring
variable (θ g P σ T c₁) in
def hcoordEachInl (n : ℕ) (z : CsImpl s → CsImpl c.N) (w : CsImpl s) : ℂ :=
  θ (c.pt (z w)) c₁ * (∏ j ∈ T, θ (c.pt (z w)) j) ^ 2 * pderivDivisibility (hasFDerivAtIdentity s) (mvPolynomialIffEval c g P σ z) w ^ n
variable (θ 𝒯 k) in
def polynomialMvPolynomial_6 (n : ℕ) (y : MatrixMvPolynomialCondition D.n ℝ) : ℝ := castSubsemiringDep D θ 𝒯 y * (1 + ‖θ y‖ ^ 2 * cardEqT D y ^ k) ^ n
lemma valueNonneg_162 (n : ℕ) : 0 ≤ polynomialMvPolynomial_6 θ 𝒯 k n y := mul_nonneg idealMvPolynomial_2.mvPolynomialNonneg (by unfold AutomorphicForms.cardEqT; positivity)
lemma arithmeticActionIdentity_66 (cn : BasisAevalIdentityCondition) (b : D.Base 3 θ 𝒯) (isHomogeneousIdentity : ∀ i, D.subringInProof_4 3 k fun y => θ y i) {γ} (h : γ ∈ D.subMembership 3) (m : y ∈ D.X) (n : ℕ) :
    polynomialMvPolynomial_6 θ 𝒯 k n (arithmeticAction γ y) = polynomialMvPolynomial_6 θ 𝒯 k n y := by
  rw [polynomialMvPolynomial_6, polynomialMvPolynomial_6, submonoidCondition.arithmeticActionIdentity_31 b m h, idealMvPolynomial_2.arithmeticActionDistinct isHomogeneousIdentity h m, ← (AutomorphicForms.P.valuationSubringValuation cn (idealMvPolynomial_2.subgroupEquiv_2 h) m).2.2, norm_smul, norm_pow]
  congr 3; ring
lemma selfOfNhdsMonoEq (n : ℕ) (z z' : CsImpl s → CsImpl c.N) (w : CsImpl s) (e : z =ᶠ[𝓝 w] z') : hcoordEachInl θ g P σ T c₁ n z w = hcoordEachInl θ g P σ T c₁ n z' w := by
  rw [hcoordEachInl, hcoordEachInl, e.self_of_nhds, pderivDivisibilityIdentity fun μ => e.mono fun w' h => ?_]
  unfold mvPolynomialIffEval
  cases σ μ <;> simp only [Sum.elim_inl, Sum.elim_inr, h]
lemma analyticAtGt_24 (minpolyIdentity : MonodromyFramework.CharZeroCardCondition) {f : MatrixMvPolynomialCondition D.n ℝ → ℂ} (h : f ∈ D.castGtDet) (a : AnalyticAt ℂ z w) (m : z w ∈ c.Ω) :
    AnalyticAt ℂ (fun w => f (c.pt (z w))) w := (minpolyIdentity D c).elim fun _ q => ((q.2.2.2 f).1 h.1 _ m).comp a
lemma analyticAtInProof_20 (minpolyIdentity : MonodromyFramework.CharZeroCardCondition) (cn : BasisAevalIdentityCondition) (a : AnalyticAt ℂ z w) (m : z w ∈ c.Ω) (μ : ColDetAbsoluteValueColData s i) : AnalyticAt ℂ (mvPolynomialIffEval c g P σ z μ) w := by
  unfold mvPolynomialIffEval
  cases σ μ
  exacts [analyticAtGt_24 minpolyIdentity (AutomorphicForms.P.castGtMembership cn _) a m, AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.1 a) _]
lemma analyticAtInProof_28 (minpolyIdentity : MonodromyFramework.CharZeroCardCondition) (cn : BasisAevalIdentityCondition) (b : D.Base 3 θ 𝒯) (n : ℕ) (z : CsImpl s → CsImpl c.N) (w : CsImpl s) (a : AnalyticAt ℂ z w)
    (m : z w ∈ c.Ω) : AnalyticAt ℂ (hcoordEachInl θ g P σ T c₁ n z) w :=
  ((analyticAtGt_24 minpolyIdentity (b.differentiableAtGtTop c₁) a m).mul ((Finset.analyticAt_fun_prod T fun j _ => analyticAtGt_24 minpolyIdentity (b.differentiableAtGtTop j) a m).pow 2)).mul
    ((analyticAtPderivDivisibility analyticAt_const (analyticAtInProof_20 minpolyIdentity cn a m)).pow n)
variable (θ i c₁ W) in
def existsSingle_2 (F : (CsImpl s → CsImpl c.N) → CsImpl s → ℂ) (q m e : ℕ) (Ψ : MatrixMvPolynomialCondition D.n ℝ → ℝ) : Prop := ∀ z w, AnalyticAt ℂ z w → z w ∈ c.Ω →
  (∀ᶠ w' in 𝓝 w, c.pt (z w') ∈ W) → ∃ α i₀, SubalgebraEndFilterRelData D q α ∧ (∀ j, ‖totalDegreeEqAeval θ i₀ (valuationStrictBound D α (c.pt (z w))) j‖ ≤ 1) ∧ ∀ A (x : ℝ),
    AnalyticAt ℂ A w → 1 ≤ x → (∀ j, FrameValuationCondition A i (fun w' => totalDegreeEqAeval θ i₀ (valuationStrictBound D α (c.pt (z w'))) j) w x) →
      ∀ j, ‖(of (A w)).det ^ m * F z w * totalDegreeEqAeval θ c₁ (c.pt (z w)) j‖ ≤ x ^ e * Ψ (c.pt (z w))
lemma cardFactorial (impSym : SubmoduleIsConnectedCondition) (minpolyIdentity : MonodromyFramework.CharZeroCardCondition) (cn : BasisAevalIdentityCondition) (mulCommLinearMap : AnalyticAtFderivCondition_4) (jt : SubmoduleInrInlCondition) (b : D.Base 3 θ 𝒯) (isHomogeneousIdentity : ∀ i, D.subringInProof_4 3 k fun y => θ y i)
    (hp : p ∈ D.X) (hT : T ∈ 𝒯) {C : ℝ} {e : ℕ} (tb : ∀ y ∈ W, ∃ t, StarCastGtCondition D t ∧ t * t = 1 ∧ t *ᵥ p = y ∧ ∀ z w A (x : ℝ),
      AnalyticAt ℂ z w → AnalyticAt ℂ A w → z w = c.cd y → (∀ᶠ w' in 𝓝 w, c.pt (z w') ∈ W) → 1 ≤ x →
      (∀ j, FrameValuationCondition A i (fun w' => c.cd (t *ᵥ c.pt (z w')) j - c.cd p j) w x) → ‖pderivDivisibility A (mvPolynomialIffEval c g P σ z) w‖ ^ 2 ≤ C * cardEqT D y * x ^ e)
    (e₀ : ℕ) : ∃ (n q m e' : ℕ) (C₀ : ℝ), 0 < q ∧ 0 ≤ C₀ ∧
      existsSingle_2 θ i c₁ W (hcoordEachInl θ g P σ T c₁ n) q m e' fun y => C₀ * polynomialMvPolynomial_6 θ 𝒯 k (1 + 2 * T.card) y * cardEqT D y ^ e₀ := by
  obtain ⟨m, hm⟩ := impSym s i
  obtain ⟨p1, p2, -⟩ := c.bij.2 p hp
  obtain ⟨q, e', C', q0, hj⟩ := jt D κ θ 𝒯 k b isHomogeneousIdentity c _ p1 i (e * (k * (1 + 2 * T.card) + e₀))
  obtain ⟨_, _, grImpl, -⟩ := (cn D).2.2.2.2
  refine ⟨2 * (k * (1 + 2 * T.card) + e₀), q, m * (2 * (k * (1 + 2 * T.card) + e₀)), e',
    |C| ^ (k * (1 + 2 * T.card) + e₀) * |C'|, q0, by positivity, fun z w a h v => ?_⟩
  obtain ⟨t, r, tt, ty, tb⟩ := tb _ v.self_of_nhds
  obtain ⟨α, i₀, dq, le, hj⟩ := hj t r
  rw [p2, ty] at le hj
  refine ⟨α, i₀, dq, le, fun A x monotoneIterateOfIdLeAckLe x1 finValuation j => ?_⟩
  obtain ⟨x', analyticAtToAffine, hAnalyticAt_8, valuationLePow⟩ := hj s A (fun w' => c.cd (t *ᵥ c.pt (z w'))) w x monotoneIterateOfIdLeAckLe ((mulCommLinearMap D c t r _ h).1.comp a)
    (by rw [← ty, mulVec_mulVec, tt, one_mulVec]) x1 fun j => (finValuation j).congr
      ((a.continuousAt.eventually (c.op.1.mem_nhds h)).mono fun w' h' => by
        simp only [(c.bij.2 _ (r.2 _ (bijSubMembershipMem h'))).2.1, mulVec_mulVec, tt, one_mulVec])
  have e1 := hm A (fun _ => 1) _ w monotoneIterateOfIdLeAckLe analyticAt_const (analyticAtInProof_20 (g := g) (P := P) (σ := σ) minpolyIdentity cn a h)
  simp only [one_mul, one_pow, mul_one] at e1
  have n0 := pow_pos (norm_pos_iff.2 (b.model.ne _ (bijSubMembershipMem h))) T.card
  have := instConjActToConjAct (a := ‖θ (c.pt (z w))‖) (norm_nonneg (θ (c.pt (z w)) c₁ * totalDegreeEqAeval θ c₁ (c.pt (z w)) j)) (by
      by_cases c : θ (c.pt (z w)) c₁ = 0
      · simp [c]
      · rw [totalDegreeEqAeval, mul_div_cancel₀ _ c]; exact norm_le_pi_norm _ j)
    (norm_nonneg (∏ j ∈ T, θ (c.pt (z w)) j)) ((div_le_iff₀ n0).1 ((Finset.single_le_sum (f := fun T =>
      ‖∏ j ∈ T, θ (c.pt (z w)) j‖ / ‖θ (c.pt (z w))‖ ^ T.card) (fun _ _ => by positivity) hT).trans_eq idealMvPolynomial_2.mvPolynomialEqEval_5.symm))
    (grImpl _ (bijSubMembershipMem h)).1.le (grImpl _ (bijSubMembershipMem h)).2.1 idealMvPolynomial_2.mvPolynomialNonneg (zero_le_one.trans x1) (zero_le_one.trans analyticAtToAffine)
    (tb z w A x' a monotoneIterateOfIdLeAckLe (c.bij.1 _ h).2.symm v analyticAtToAffine hAnalyticAt_8) valuationLePow
  refine (Eq.trans_le ?_ this).trans_eq (by unfold polynomialMvPolynomial_6; change _ * (castSubsemiringDep D θ 𝒯 _ * _) * _ = _; ring)
  rw [← norm_pow, ← norm_pow, ← norm_mul, ← norm_mul, show pderivDivisibility A (mvPolynomialIffEval c g P σ z) w = _ from e1, hcoordEachInl, mul_pow, ← pow_mul]
  congr 1; ring

variable {C : D.BaseBaseIsAlgebraicYData} {M a : ℕ} {𝒜 : Fin (a + 1) → FlipCondition D.n ℚ} {c₀ : Fin (C.r M)}
  {β : CsImpl s → Fin (C.r M) ⊕ Fin (a + 1) × Fin (C.r 3) × Fin (C.r 3) → ℂ}
lemma subringMembershipIdentity_2 (h : 𝒜 0 = 1) (c₁ : Fin (C.r 3)) (y : MatrixMvPolynomialCondition D.n ℝ) :
    (subringMembership C M 𝒜 c₀ y ∘ fun j => .inr (0, c₁, j)) = totalDegreeEqAeval (C.θ 3) c₁ y :=
  congrArg (totalDegreeEqAeval (C.θ 3) c₁) ((congrArg (valuationStrictBound D · y) h).trans (nIdentity_2 y))
lemma toLinearMapToAddMonoidHom {c₁ : Fin (C.r 3)} {F : (CsImpl s → CsImpl c.N) → CsImpl s → ℂ} {q m e : ℕ} {Ψ : MatrixMvPolynomialCondition D.n ℝ → ℝ} (K : existsSingle_2 (C.θ 3) i c₁ W F q m e Ψ)
    (hValueNonneg_93 : ∀ y, 0 ≤ Ψ y) (L : MatrixZModCondition M 𝒜) (A0Impl : 𝒜 0 = 1) (evalEqFderiv : ∀ α, SubalgebraEndFilterRelData D q α → ∃ i, ∃ δ ∈ D.subMembership 3, α = algebraMapIffMul δ * 𝒜 i)
    (h : KInProof c z 𝒜 c₀ β w) {A} {x : ℝ} (monotoneIterateOfIdLeAckLe : AnalyticAt ℂ A w) (x1 : 1 ≤ x) (finValuation : ∀ j, ‖β w j‖ ≤ 1 → FrameValuationCondition A i (fun w => β w j) w x)
    (j : Fin (C.r 3)) {γ} (hγ : γ ∈ D.subMembership M) :
    ‖(of (A w)).det ^ m * matrixGtCoeff c W F (arithmeticActionBij c γ z) w * β w (.inr (0, c₁, j))‖ ≤ x ^ e * Ψ (arithmeticAction γ (c.pt (z w))) := by
  rw [← (arithmeticActionIdentity_55 hγ h.self_of_nhds.2.1).2]
  replace h := h.valuationStrictBound L hγ
  generalize arithmeticActionBij c γ z = z at h ⊢
  obtain ⟨a1, a2, -, a4Impl⟩ := h.self_of_nhds
  unfold matrixGtCoeff
  split_ifs with v
  · obtain ⟨α, i₀, dq, le, valuationLePow⟩ := K z w a1 a2 v
    obtain ⟨l, δ, d, rfl⟩ := evalEqFderiv α dq
    have e := fun j => h.mono fun w' k => (congrFun k.2.2.2 (.inr (l, i₀, j))).symm.trans (mulIdentity_769 (topEqAlg L l) d (bijSubMembershipMem k.2.1) i₀ j).symm
    rw [← a4Impl, show subringMembership C M 𝒜 c₀ _ _ = _ from congrFun (subringMembershipIdentity_2 A0Impl c₁ _) j]
    exact valuationLePow A x monotoneIterateOfIdLeAckLe x1 (fun j => (finValuation _ ((congrArg norm (e j).self_of_nhds).trans_le (le j))).congr (e j)) j
  · rw [mul_zero, zero_mul, norm_zero]
    exact mul_nonneg (by positivity) (hValueNonneg_93 _)
variable (c c₁ θ p) in
def endInProof (I : Fin s → κ) (z : CsImpl s → CsImpl c.N) : Prop := AnalyticAt ℂ z (totalDegreeEqAeval θ c₁ p ∘ I) ∧ z (totalDegreeEqAeval θ c₁ p ∘ I) = c.cd p ∧
  mvPowerSeries_2 (totalDegreeEqAeval θ c₁ p) I (fun w => totalDegreeEqAeval θ c₁ (c.pt (z w))) (totalDegreeEqAeval θ c₁ p ∘ I)
lemma pairIdentitySecEq (sec : ValuationConditionSubCondition) (mvPolynomialEqT : CardAlgOfSizeCondition) (b : D.Base 3 θ 𝒯) (hp : p ∈ D.X) (n : θ p c₁ ≠ 0) {I : Fin s → κ} (bas : MvPolynomialMemEvalIsPrimeData (totalDegreeEqAeval θ c₁ p) I)
    {z' : CsImpl s → CsImpl c.N} (h : endInProof c θ c₁ p I z) (h' : endInProof c θ c₁ p I z') : z' =ᶠ[𝓝 (totalDegreeEqAeval θ c₁ p ∘ I)] z := by
  obtain ⟨f, pairIdentity, hf⟩ := sec s κ _ I bas
  obtain ⟨β, -, u, -⟩ := hf _ artinLSeriesLocalResolutionDataEq pairIdentity
  obtain ⟨p1, p2, -⟩ := c.bij.2 p hp
  exact toPIdentity mvPolynomialEqT three_pos dvd_rfl b h.1 h'.1 (h.2.1 ▸ p1) (by rwa [h.2.1, p2]) (h'.2.1.trans h.2.1.symm)
    ((h'.2.2.toPIdentity (β' := β) (by simpa only [h'.2.1, p2] using u)).trans (h.2.2.toPIdentity (by simpa only [h.2.1, p2] using u)).symm)
lemma injectiveFderiv (minpolyIdentity : MonodromyFramework.CharZeroCardCondition) (b : D.Base 3 θ 𝒯) (hp : p ∈ D.X) (n : θ p c₁ ≠ 0) {I : Fin s → κ} (h : endInProof c θ c₁ p I z) :
    Function.Injective (fderiv ℂ z (totalDegreeEqAeval θ c₁ p ∘ I)) := by
  obtain ⟨p1, p2, -⟩ := c.bij.2 p hp
  have a : AnalyticAt ℂ (fun v => totalDegreeEqAeval θ c₁ (c.pt v) ∘ I) (z (totalDegreeEqAeval θ c₁ p ∘ I)) := by
    rw [h.2.1]
    exact analyticAt_pi_iff.2 fun j => (analyticAtGt_24 minpolyIdentity (b.differentiableAtGtTop _) analyticAt_id p1).div (analyticAtGt_24 minpolyIdentity (b.differentiableAtGtTop _) analyticAt_id p1)
      (p2.symm ▸ n :)
  have := (a.differentiableAt.hasFDerivAt.comp _ h.1.differentiableAt.hasFDerivAt).unique
    ((hasFDerivAt_id _).congr_of_eventuallyEq (h.2.2.2.mono fun _ k => k.2))
  exact Function.LeftInverse.injective (g := fderiv ℂ (fun v => totalDegreeEqAeval θ c₁ (c.pt v) ∘ I) _) fun v => DFunLike.congr_fun this v
lemma uniformBounds_33 (mvPolynomialEqT : CardAlgOfSizeCondition) (subMembership : SubringSubCondition) (L : MatrixZModCondition M 𝒜) (A0Impl : 𝒜 0 = 1) (hp : p ∈ D.X) (p0 : C.θ M p c₀ ≠ 0) {c₁ : Fin (C.r 3)}
    {I : Fin s → Fin (C.r 3)} (h : mvPowerSeries_2 (subringMembership C M 𝒜 c₀ p) (fun b => .inr (0, c₁, I b)) β w) (e : β w = subringMembership C M 𝒜 c₀ p) :
    w = totalDegreeEqAeval (C.θ 3) c₁ p ∘ I ∧ ∃ z, KInProof c z 𝒜 c₀ β w ∧ endInProof c (C.θ 3) c₁ p I z := by
  obtain rfl : w = totalDegreeEqAeval (C.θ 3) c₁ p ∘ I := by rw [← h.2.self_of_nhds.2, e, ← subringMembershipIdentity_2 (c₀ := c₀) A0Impl]; rfl
  obtain ⟨T, hT, t0⟩ := (baseInProof_5 L C).model.aevalIdentity_3 p hp
  obtain ⟨z, l, z0⟩ := lift (c := c) L mvPolynomialEqT subMembership hp p0 hT h (e ▸ Finset.prod_ne_zero_iff.2 fun j hj =>
    div_ne_zero (Finset.prod_ne_zero_iff.1 t0 j hj) p0) hp p0 e.symm
  have := mvPowerSeries_2.comp (fun j => Sum.inr (0, c₁, j)) (I' := I) h
  rw [subringMembershipIdentity_2 A0Impl] at this
  exact ⟨rfl, z, l, l.self_of_nhds.1, z0, this.congr (l.mono fun w' k => by simp only [← k.2.2.2, subringMembershipIdentity_2 A0Impl])⟩

end PureShimura.Z.valuationSubringInProof
