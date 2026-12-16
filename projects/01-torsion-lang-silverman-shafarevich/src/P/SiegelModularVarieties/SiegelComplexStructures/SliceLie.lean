import P.SiegelModularVarieties.ThetaCharacteristicMaps.GeneralPosition

set_option autoImplicit false
noncomputable section
namespace SiegelModularVarieties
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def FromBlocksMetricCondition (g M : ℕ) : Prop := ∀ (σ : ℂ ≃+* ℂ), ∀ τ ∈ pNeEval g, ∃ τ' u, SrcTgtCoreConditionToRData σ τ τ' u ∧
  ∃ k : ℤ, u (2 * M ^ 2) = fromBlocks (k • 1) 0 0 1 ∧ σ (ex (1 / (2 * M ^ 2))) = ex (k / (2 * M ^ 2))
def MetricBallCondition_5 (g M : ℕ) : Prop := ∀ (τ : ℂ → Pt g) (c₀ : toLexInProof g M), MetricBallCondition τ →
  (∀ t ∈ Metric.ball (0 : ℂ) 1, spanBound M (τ t) c₀ ≠ 0) → ∃ 𝔩 : Lie g, SubSubmoduleCondition 𝔩 (τ 0) ∧
    (∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ submoduleSubmodule 𝔩 (τ 0)) ∧
    ∀ a b, MvPolynomialMetricCondition a (existsNeZeroInjective τ) → MvPolynomialMetricCondition b (fun t => matrixIdentity_3 M c₀ (τ t)) → minpolyIdentity 𝔩 (τ 0) + 1 ≤ a + b
def ClosedCastCondition_2 (g M : ℕ) (c : ℝ) : Prop := ∀ (V : Set (Pt g)) (ε : ℝ), ClosedImpl (univSubgroup M) V → 0 < ε →
  ∃ C : ℝ, ∀ (T : ℝ) (S : Finset (Pt g)) (v : Pt g → DerivationConstLinOrdCases g ℤ), 1 ≤ T →
    (∀ p ∈ S, p ∈ V ∧ MatrixIsSymmHermiteHermiteData c p ∧ DifferentiableOnIccCondition ((v p).map (Int.cast : ℤ → ℂ)) p ∧ ∀ a b, |(v p a b : ℝ)| ≤ T) →
    C * T ^ ε < S.card → ∃ p ∈ S, ∃ p' ∈ S, ∃ (τ : ℂ → Pt g) (w : ℂ → DerivationConstLinOrdCases g ℂ),
      MetricBallCondition τ ∧ OpensDifferentiableAtToMulData (existsNeZeroInjective w) ∧ τ 0 = p ∧ w 0 = (v p').map (Int.cast : ℤ → ℂ) ∧ MvPolynomialMetricCondition 1 (existsNeZeroInjective w) ∧
        ∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ V ∧ DifferentiableOnIccCondition (w t) (τ t)
def LieSubDepCondition : Prop := ∀ g (c : ℝ), 0 < c → PrimesPminLogPminData fun M => ClosedCastCondition_2 g M c
theorem lieInProof_71 (h : IsAlgClosedIdealCondition) : LieSubDepCondition := fun g c hc =>
  let ⟨M₀, h₀, h₁⟩ := h g
  ⟨M₀, h₀, fun M a b V ε hV hε => h₁ M a b V c ε hV hc hε⟩
def lieMvPolynomial (M : ℕ) (p : Pt g) : Set (Pt g) := fixedFieldMemIcc (adjoinLeSubmodule g M) (existsSurjectiveMapRingHom (subDep p))
def LieMvPolynomialCondition (M : ℕ) (S : Set (Pt g)) (N : ℕ) : Prop :=
  ∃ (𝔥 : Lie g) (τ : Pt g), IntegralIdentityLogCondition 𝔥 τ ∧ MatrixSubmoduleCondition (𝔥 : Set (matrixSymplecticGroup g ℚ)) N ∧ S = fixedFieldMemIcc (adjoinLeSubmodule g M) (existsSurjectiveMapRingHom 𝔥)
def mvPolynomialInProof_7 (M : ℕ) : ℂ := ex (1 / (2 * M ^ 2))
def evalGtIdentity (τ : Pt g) : matrixSymplecticGroup g ℂ := (-I) • toC (ofRealIdentity τ)
def Over (Γ : Subgroup (submoduleAddSubmonoid g)) (M : ℕ) : Prop := ∀ γ : submoduleAddSubmonoid g, CoreCondition M γ.1 1 → γ ∈ Γ

def powerSeries : Prop := ∀ g M, 0 < M → FromBlocksMetricCondition g M →
  (∀ σ : ℂ ≃+* ℂ, σ (mvPolynomialInProof_7 M) = mvPolynomialInProof_7 M → ∀ p ∈ pNeEval g, ∃ p' u, SrcTgtCoreConditionToRData σ p p' u ∧ F.ClosedConditionDimCondition_2 (pNeEval g) (spanBound M) σ p p') ∧
  ∀ p : Pt g, FiniteDimensionalStarCondition p → ∀ c₀ c, matrixIdentity_3 M c₀ p c ∈ F.AlgebraicNumbersImpl
def LieArithmeticActionCondition : Prop := ∀ g M 𝒯, MatrixZModCondition g M 𝒯 →
  (∀ S, ArithmeticActionCondition (adjoinLeSubmodule g M) S ↔ ∃ (𝔥 : Lie g) (τ : Pt g), IntegralIdentityLogCondition 𝔥 τ ∧ S = fixedFieldMemIcc (adjoinLeSubmodule g M) (submoduleSubmodule 𝔥 τ)) ∧
  (∀ S, ArithmeticActionCondition (adjoinLeSubmodule g M) S → ∀ γ : submoduleAddSubmonoid g, ArithmeticActionCondition (adjoinLeSubmodule g M) (arithmeticActionImpl γ.1 '' S)) ∧
  ∀ p ∈ pNeEval g, IsLeast {S | ArithmeticActionCondition (adjoinLeSubmodule g M) S ∧ p ∈ S} (lieMvPolynomial M p) ∧ dim (univSubgroup M) (lieMvPolynomial M p) = sd p ∧
    ∀ N, LieMvPolynomialCondition M (lieMvPolynomial M p) N ↔ ∃ 𝔥 : Lie g, IntegralIdentityLogCondition 𝔥 p ∧ minpolyIdentity 𝔥 p = sd p ∧ MatrixSubmoduleCondition (𝔥 : Set (matrixSymplecticGroup g ℚ)) N
def subalgebraPowerSeries : Prop := ∀ g M 𝒯, MatrixZModCondition g M 𝒯 → FromBlocksMetricCondition g M →
  F.Spec (pNeEval g) (spanBound M) (ArithmeticActionCondition (adjoinLeSubmodule g M)) (lieMvPolynomial M) (LieMvPolynomialCondition M) (mvPolynomialInProof_7 M)
def CharZeroMvPolynomialCondition_3 : Prop := ∀ (E Ω : Type) [Field E] [Field Ω] [Algebra E Ω] [CharZero E] (n : ℕ) (s : Fin n → Ω)
  (P : Fin n → MvPolynomial (Fin n) E), (∀ i, aeval s (P i) = 0) →
    (Matrix.of fun i j => aeval s (pderiv j (P i))).det ≠ 0 → ∀ i, IsAlgebraic E (s i)
def ElimPolynomialCondition : Prop := ∀ (κ κ' : Type) [Fintype κ] (r : ℕ) (s : ℂ → κ → ℂ) (f : ℂ → κ' → ℂ), OpensDifferentiableAtToMulData s → OpensDifferentiableAtToMulData f → MvPolynomialMetricCondition r s →
  (∀ n, (κ' ≃ Fin n) → MvPolynomialMetricCondition (r + n) fun t => Sum.elim (s t) (f t)) ∧
  ((∀ j, ∃ P : Polynomial (MvPolynomial κ ℂ), (∃ t ∈ Metric.ball (0 : ℂ) 1, P.map (eval (s t)) ≠ 0) ∧
    ∀ t ∈ Metric.ball (0 : ℂ) 1, (P.map (eval (s t))).eval (f t j) = 0) → MvPolynomialMetricCondition r f)
def MvPolynomialSubmoduleCondition : Prop := ∀ (κ ι : Type) [Fintype κ] (m r : ℕ) (w : ℂ → κ → ℂ) (s : ℂ → Fin m → ℂ)
  (E : ι → MvPolynomial (κ ⊕ Fin m) ℂ) (U : Submodule ℂ (Fin m → ℂ)), OpensDifferentiableAtToMulData w → OpensDifferentiableAtToMulData s → MvPolynomialMetricCondition r w →
  (∀ i, ∀ t ∈ Metric.ball (0 : ℂ) 1, eval (Sum.elim (w t) (s t)) (E i) = 0) →
  (∀ y, (∀ i, deriv (fun e : ℂ => eval (Sum.elim (w 0) (s 0 + e • y)) (E i)) 0 = 0) → y ∈ U) →
    MvPolynomialMetricCondition (r + Module.finrank ℂ U) s
def comapIdentityEqU : Prop := ∀ g, ∀ τ₀ ∈ pNeEval g, (∀ s, xiImpl τ₀ s * evalGtIdentity τ₀ = xiImpl τ₀ s ∧ evalGtIdentity τ₀ * xiImpl τ₀ s = -xiImpl τ₀ s) ∧
  (∀ s ∈ metricStrictBound τ₀, ∀ w, DifferentiableOnIccCondition w (grpOverComplexOrder τ₀ s) →
    matrixInProof_36 τ₀ * (1 - xiImpl τ₀ s) * eNNRealIdentity w (evalGtIdentity τ₀ + (2 : ℂ) • xiImpl τ₀ s) * (1 + xiImpl τ₀ s) * matrixInProof_37 τ₀ = 0) ∧
  ∀ (𝔥 : Lie g) N v, IntegralIdentityLogCondition 𝔥 τ₀ → AddSubmonoidFormIsHomogeneousData 𝔥 N v → eNNRealIdentity (v.map (Int.cast : ℤ → ℂ)) (evalGtIdentity τ₀) = (N : ℂ) • evalGtIdentity τ₀ ∧
    ∀ s : Pt g, s.IsSymm →
      matrixInProof_36 τ₀ * (eNNRealIdentity (v.map (Int.cast : ℤ → ℂ)) (xiImpl τ₀ s) - (N : ℂ) • xiImpl τ₀ s) * matrixInProof_37 τ₀ = 0 → s ∈ slice 𝔥 τ₀
def LieCastCondition : Prop := ∀ g (𝔥 𝔩 : Lie g) N (v : DerivationConstLinOrdCases g ℤ) (τ : ℂ → Pt g) (w : ℂ → DerivationConstLinOrdCases g ℂ), OpensDifferentiableAtToMulData (existsNeZeroInjective τ) → OpensDifferentiableAtToMulData (existsNeZeroInjective w) →
  MvPolynomialMetricCondition 1 (existsNeZeroInjective w) → w 0 = v.map (Int.cast : ℤ → ℂ) → AddSubmonoidFormIsHomogeneousData 𝔥 N v → IntegralIdentityLogCondition 𝔥 (τ 0) → SubSubmoduleCondition 𝔩 (τ 0) →
  (∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ submoduleSubmodule 𝔩 (τ 0) ∧ DifferentiableOnIccCondition (w t) (τ t)) →
    MvPolynomialMetricCondition (1 + Module.finrank ℂ ↥(slice 𝔩 (τ 0) ⊓ slice 𝔥 (τ 0))) (existsNeZeroInjective τ)
def T2Impl : Prop := ∀ g M 𝒯, MatrixZModCondition g M 𝒯 → MetricBallCondition_5 g M → ∀ (V : Set (Pt g)) (𝔥 : Lie g) N (v : DerivationConstLinOrdCases g ℤ) (τ : ℂ → Pt g)
  (w : ℂ → DerivationConstLinOrdCases g ℂ), ClosedImpl (univSubgroup M) V → MetricBallCondition τ → OpensDifferentiableAtToMulData (existsNeZeroInjective w) → MvPolynomialMetricCondition 1 (existsNeZeroInjective w) →
  w 0 = v.map (Int.cast : ℤ → ℂ) → AddSubmonoidFormIsHomogeneousData 𝔥 N v → IntegralIdentityLogCondition 𝔥 (τ 0) → minpolyIdentity 𝔥 (τ 0) = sd (τ 0) →
  (∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ V ∧ DifferentiableOnIccCondition (w t) (τ t)) → F.ClosedConditionDimCondition (pNeEval g) (spanBound M) (lieMvPolynomial M) V (τ 0)
def SpanBoundArithmeticActionCondition : Prop := ∀ g M 𝒯, MatrixZModCondition g M 𝒯 → ∀ (γ : submoduleAddSubmonoid g) (V : Set (Pt g)) p, V ⊆ pNeEval g → p ∈ pNeEval g →
  F.ClosedConditionDimCondition (pNeEval g) (spanBound M) (lieMvPolynomial M) (arithmeticActionImpl γ.1 '' V) (arithmeticActionImpl γ.1 p) → F.ClosedConditionDimCondition (pNeEval g) (spanBound M) (lieMvPolynomial M) V p
def ArithmeticActionSpanBoundCondition : Prop := ∀ g M 𝒯 (c : ℝ), MatrixZModCondition g M 𝒯 → MetricBallCondition_5 g M → 0 < c →
  (∀ τ ∈ pNeEval g, ∃ γ : submoduleAddSubmonoid g, MatrixIsSymmHermiteHermiteData c (arithmeticActionImpl γ.1 τ)) → ClosedCastCondition_2 g M c →
  F.ClosedDimCondition (pNeEval g) (spanBound M) (lieMvPolynomial M) (LieMvPolynomialCondition M)

def MatrixPosSemidefCondition : Prop := ∀ g (y : idealMvPowerSeries_2 g → ℚ) (c : ℝ), 0 < c → ∃ C : ℝ, ∀ τ ∈ pNeEval g,
  (τ.map im - c • (1 : Matrix (Fin g) (Fin g) ℝ)).PosSemidef → ‖polynomialMvPolynomial τ y‖ ≤ C
def SubgroupOverCondition : Prop := ∀ g M 𝒯, MatrixZModCondition g M 𝒯 → ∃ e : ℕ, 0 < e ∧
  (∀ (Γ : Subgroup (submoduleAddSubmonoid g)) k f, Over Γ M → IsFormImpl Γ k f → SpanBoundBddAevalIdentityData M (2 * e * k) fun τ => f τ ^ e) ∧
  ∀ k (P : MvPolynomial (toLexInProof g M) ℂ), P.IsHomogeneous k →
    IsFormImpl (adjoinLeSubmodule g M) (e * k) fun τ => eval (spanBound M τ) P ^ (2 * e)
def ClosedSubgroupCondition : Prop := ∀ g M 𝒯, MatrixZModCondition g M 𝒯 → ∀ b (u : Pt g → ℂ), SpanBoundBddAevalIdentityData M b u →
  ClosedImpl (univSubgroup M) {τ ∈ pNeEval g | u τ = 0}
def SubgroupFiniteIndexCondition : Prop := ∀ g (Γ Γ' : Subgroup (submoduleAddSubmonoid g)) k h, Γ'.FiniteIndex → IsFormImpl Γ' k h →
  ∃ f ∈ formsImpl Γ, ∀ τ ∈ pNeEval g, f τ = 0 ↔ ∃ γ ∈ Γ, h (arithmeticActionImpl γ.1 τ) = 0
def SubgroupOverCondition_2 : Prop := ∀ g M 𝒯, MatrixZModCondition g M 𝒯 → ∀ Γ : Subgroup (submoduleAddSubmonoid g), Over Γ M →
  ∀ W, ClosedImpl (formsImpl Γ) W ↔ ClosedImpl (univSubgroup M) W ∧ fixedFieldMemIcc Γ W = W
def SubgroupOverCondition_3 : Prop := ∀ g M 𝒯, MatrixZModCondition g M 𝒯 → ∀ Γ : Subgroup (submoduleAddSubmonoid g), Over Γ M →
  F.ClosedConditionIsLeastCondition (pNeEval g) (univSubgroup M) (ArithmeticActionCondition (adjoinLeSubmodule g M)) → ClosedConditionCondition_2 (univSubgroup M) (adjoinLeSubmodule g M) →
    ClosedConditionArithmeticAction (formsImpl Γ) Γ ∧ ClosedConditionCondition_2 (formsImpl Γ) Γ ∧ ClosedConditionCondition_3 (formsImpl Γ) Γ

theorem PrimesPminLogPminData.depGt {P Q : ℕ → Prop} (h : PrimesPminLogPminData P) (h' : PrimesPminLogPminData Q) : PrimesPminLogPminData fun M => P M ∧ Q M :=
  let ⟨a, ha, h₁⟩ := h
  let ⟨b, hb, h₂⟩ := h'
  ⟨a * b, Nat.mul_pos ha hb, fun M hM hd =>
    ⟨h₁ M hM ((Dvd.intro b rfl).trans hd), h₂ M hM ((Dvd.intro_left a rfl).trans hd)⟩⟩

theorem adjoinEqTop_3 (hR : SubmoduleIsHomogeneousCondition) (hL : EtaleCoordinatesIsOpenCondition) (hG : FromBlocksUCondition) (hA : SequenceOfBlowupsCondition) (hC : LieSubDepCondition) (hX : ToRCondition) (mod : CharZeroCardCondition) (mulIdentityAndCongrRight : LieArithmeticActionCondition)
    (existsSubalgebraIsAlgebraic : subalgebraPowerSeries) (univPiFinset : ArithmeticActionSpanBoundCondition) (p3Impl : F.subIff) (dualNumberDirEq : F.ModelSpecCondition_4) (sliceInProof_19 : SubgroupOverCondition_3) : SubgroupFormsCondition := by
  intro g Γ ⟨N, hN, hΓ⟩
  obtain ⟨c, hc, hred⟩ := hR g
  obtain ⟨M₀, h₀, h⟩ := ((((hL g).depGt (hG g)).depGt (hA g)).depGt (hC g c hc)).depGt (hX g)
  obtain ⟨⟨⟨⟨⟨𝒯, l⟩, ga⟩, as⟩, co⟩, ofRealIdentity⟩ := h (M₀ * N) (Nat.mul_pos h₀ hN) (Dvd.intro N rfl)
  have hs := existsSubalgebraIsAlgebraic g _ 𝒯 l ga
  have hm := mod g _ 𝒯 l
  refine sliceInProof_19 g _ 𝒯 l Γ (fun γ hγ => hΓ γ fun i j => dvd_trans ?_ (hγ i j)) (p3Impl _ _ _ _ _ _ _ _ _ hm hs).1
    (dualNumberDirEq _ _ _ _ _ _ _ _ _ hm hs ?_ (univPiFinset g _ 𝒯 c l as hc hred co))
  · exact Int.natCast_dvd_natCast.2 (Dvd.intro_left M₀ rfl)
  · obtain ⟨c', k, hk⟩ := ofRealIdentity
    refine ⟨c', k, fun d p hp hd => ?_⟩
    obtain ⟨𝔥, n, h1, h2, h3, h4⟩ := hk d p hp hd
    exact ⟨n, h4, (((mulIdentityAndCongrRight g _ 𝒯 l).2.2 p hp).2.2 n).2 ⟨𝔥, h1, h2, h3⟩⟩

end SiegelModularVarieties
