import P.TranscendenceValuations.ErgodicHeights.ErgodicMeasurableSpace

set_option autoImplicit false
noncomputable section
namespace ErgodicHeights.G
open MeasureTheory ProbabilityTheory Filter Topology Metric Set
open scoped Matrix.Norms.Elementwise
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def ex (X : matrixSymplecticGroup ι) : matrixSymplecticGroup ι := ∑ i ∈ Finset.range (Fintype.card ι + 1), ((i.factorial : ℝ)⁻¹) • X ^ i
def logLeNatAbs (g : matrixSymplecticGroup ι) : matrixSymplecticGroup ι := ∑ i ∈ Finset.range (Fintype.card ι), ((-1) ^ i / (i + 1) : ℝ) • (g - 1) ^ (i + 1)
def AlgImpl (w : ι → ℝ) (l : Submodule ℝ (matrixSymplecticGroup ι)) : Prop :=
  ∀ X ∈ l, idealMvPolynomial_2 w X ∧ (∀ t, linearEquivDilatransvection w t * X * linearEquivDilatransvection w (-t) ∈ l) ∧ ∀ X' ∈ l, X * X' - X' * X ∈ l
def mulMembership (l : Submodule ℝ (matrixSymplecticGroup ι)) : Set (matrixSymplecticGroup ι) := ex '' l
def cjImpl (A : matrixSymplecticGroup ι) (l : Submodule ℝ (matrixSymplecticGroup ι)) : Submodule ℝ (matrixSymplecticGroup ι) := l.map (LinearMap.mulLeftRight ℝ (A, A⁻¹))
def continuousAtGt (A g : matrixSymplecticGroup ι) : matrixSymplecticGroup ι := A * g * A⁻¹
def euclideanSpace_2 : EuclideanSpace ℝ (ι × ι) →ₗ[ℝ] matrixSymplecticGroup ι where
  toFun u := Matrix.of fun i j => u (i, j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def measureInProof_14 (l : Submodule ℝ (matrixSymplecticGroup ι)) : Measure (matrixSymplecticGroup ι) :=
  (volume.withDensity fun u => ENNReal.ofReal (Real.exp (-Real.pi * ‖u - (l.comap euclideanSpace_2).starProjection u‖ ^ 2))).map
    fun u => euclideanSpace_2 ((l.comap euclideanSpace_2).starProjection u)
def avImpl (l : Submodule ℝ (matrixSymplecticGroup ι)) (φ : matrixSymplecticGroup ι → ENNReal) (g : matrixSymplecticGroup ι) : ENNReal := ∫⁻ X, φ (g * ex X) ∂measureInProof_14 l
def optionEquivLeftEqPolynomial (k h : Submodule ℝ (matrixSymplecticGroup ι)) : Submodule ℝ (matrixSymplecticGroup ι) := k ⊓ ((h.comap euclideanSpace_2)ᗮ).map euclideanSpace_2
def lo (w : ι → ℝ) : Submodule ℝ (matrixSymplecticGroup ι) := Submodule.span ℝ {X | idealMvPolynomial_2 w X}
def continuousLinearMapProj (l : Submodule ℝ (matrixSymplecticGroup ι)) (X : matrixSymplecticGroup ι) : matrixSymplecticGroup ι := euclideanSpace_2 ((l.comap euclideanSpace_2).starProjection (WithLp.toLp 2 fun a => X a.1 a.2))
def rankLeMinpoly (w : ι → ℝ) (l : Submodule ℝ (matrixSymplecticGroup ι)) (g : matrixSymplecticGroup ι) : matrixSymplecticGroup ι := Classical.epsilon fun t => t ∈ optionEquivLeftEqPolynomial (lo w) l ∧ ∃ X ∈ l, g = ex t * ex X
def ExpSymCondition (f : matrixSymplecticGroup ι → ℝ) : Prop := ∃ p : MvPolynomial (ι × ι) ℝ, ∀ g, f g = MvPolynomial.eval (fun i => g i.1 i.2) p
def TendstoAtTopCondition_6 (l : ℕ → Submodule ℝ (matrixSymplecticGroup ι)) (l' : Submodule ℝ (matrixSymplecticGroup ι)) : Prop := ∀ X, Tendsto (fun n => continuousLinearMapProj (l n) X) atTop (𝓝 (continuousLinearMapProj l' X))
def Cc (φ : matrixSymplecticGroup ι → ℝ) : Prop := Continuous φ ∧ HasCompactSupport φ
def TendstoAtTopCondition_3 (μ : ℕ → Measure (matrixSymplecticGroup ι)) (μ' : Measure (matrixSymplecticGroup ι)) : Prop := ∀ φ, Cc φ → Tendsto (fun n => ∫ g, φ g ∂μ n) atTop (𝓝 (∫ g, φ g ∂μ'))
def WithTopCondition (w : ι → ℝ) (a : ℝ) (X : matrixSymplecticGroup ι) : Prop := ∀ i j, X i j ≠ 0 → a ≤ w i - w j
def SubalgebraEndIdemSupportIdentityData (w : ι → ℝ) (l : Submodule ℝ (matrixSymplecticGroup ι)) : Prop := ∀ X ∈ l, ∀ t, linearEquivDilatransvection w t * X * linearEquivDilatransvection w (-t) ∈ l
def SubmoduleCondition_10 (l : Submodule ℝ (matrixSymplecticGroup ι)) (m : Measure (matrixSymplecticGroup ι)) : Prop := m (mulMembership l)ᶜ = 0 ∧ ∀ φ : matrixSymplecticGroup ι → ℝ, AnalyticAt ℝ φ 1 →
  (∃ O ∈ 𝓝 (1 : matrixSymplecticGroup ι), ∀ᵐ g ∂m, g ∈ O → φ g = 0) → ∀ᶠ g in 𝓝[mulMembership l] 1, φ g = 0

def AlgCardCondition_2 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ), (∀ X, X ∈ lo w ↔ idealMvPolynomial_2 w X) ∧ AlgImpl w (lo w) ∧
  (∀ X, idealMvPolynomial_2 w X → X ^ Fintype.card ι * X = 0 ∧ idealMvPolynomial_2 w (ex X - 1) ∧ logLeNatAbs (ex X) = X ∧ (ex X)⁻¹ = ex (-X) ∧ (∀ s t : ℝ, ex ((s + t) • X) = ex (s • X) * ex (t • X)) ∧
    ∀ t : ℝ, HasDerivAt (fun s : ℝ => ex (s • X)) (ex (t • X) * X) t) ∧
  (∀ g, idealMvPolynomial_2 w (g - 1) → IsUnit g ∧ idealMvPolynomial_2 w (logLeNatAbs g) ∧ ex (logLeNatAbs g) = g ∧ ∀ g', idealMvPolynomial_2 w (g' - 1) → idealMvPolynomial_2 w (g * g' - 1)) ∧
  (∀ A X : matrixSymplecticGroup ι, IsUnit A → continuousAtGt A (ex X) = ex (continuousAtGt A X) ∧ continuousAtGt A (logLeNatAbs X) = logLeNatAbs (continuousAtGt A X)) ∧ (∀ i j : ι, ExpSymCondition (ex · i j) ∧ ExpSymCondition (logLeNatAbs · i j)) ∧
  (∀ A l, matrixInProof_16 w A → matrixInProof_16 w A⁻¹ ∧ (∀ t, A * linearEquivDilatransvection w t = linearEquivDilatransvection w t * A) ∧ (AlgImpl w l → AlgImpl w (cjImpl A l)))
def UltrafilterFilterCondition_3 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ), ∃ c > (0 : ℝ), (∀ X, idealMvPolynomial_2 w X ↔ WithTopCondition w c X) ∧
  (∀ a X X' Z Z', idealMvPolynomial_2 w X → idealMvPolynomial_2 w X' → idealMvPolynomial_2 w Z → idealMvPolynomial_2 w Z' → WithTopCondition w a (X - X') → WithTopCondition w a (Z - Z') →
    WithTopCondition w (a + c) (logLeNatAbs (ex X * ex Z) - X - Z - (logLeNatAbs (ex X' * ex Z') - X' - Z'))) ∧
  ∀ l, SubalgebraEndIdemSupportIdentityData w l → (∀ X ∈ l, ∀ a, (Matrix.of fun i j => if w i - w j = a then X i j else 0) ∈ l) ∧ (∀ a X, WithTopCondition w a X → WithTopCondition w a (continuousLinearMapProj l X)) ∧
    (∀ X t, continuousLinearMapProj l (linearEquivDilatransvection w t * X * linearEquivDilatransvection w (-t)) = linearEquivDilatransvection w t * continuousLinearMapProj l X * linearEquivDilatransvection w (-t)) ∧ ∀ k, SubalgebraEndIdemSupportIdentityData w k → SubalgebraEndIdemSupportIdentityData w (optionEquivLeftEqPolynomial k l)
def NormedAddCommGroupNormedSpace_16 : Prop := ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  (μ : Measure F) [μ.IsAddHaarMeasure] (k : ℕ) (V : ℕ → Submodule ℝ F) (N : F → F), V 0 = ⊤ → V k = ⊥ → Antitone V →
    (∀ i x y, x - y ∈ V i → N x - N y ∈ V (i + 1)) → (∀ x y, x + N x = y ↔ x = (fun z => y - N z)^[k] 0) ∧
      (Measurable N → MeasurePreserving (fun x => x + N x) μ μ)
def SubmoduleMeasureCondition_2 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], (∀ l : Submodule ℝ (matrixSymplecticGroup ι), measureInProof_14 l = (volume : Measure (l.comap euclideanSpace_2)).map fun u => euclideanSpace_2 u.1) ∧
  (∀ h k : Submodule ℝ (matrixSymplecticGroup ι), h ≤ k → ((measureInProof_14 (optionEquivLeftEqPolynomial k h)).prod (measureInProof_14 h)).map (fun z => z.1 + z.2) = measureInProof_14 k ∧ ∀ X, continuousLinearMapProj (optionEquivLeftEqPolynomial k h) X = continuousLinearMapProj k X - continuousLinearMapProj h X) ∧
  ∀ (Y : Type) [MeasurableSpace Y] (l : Y → Submodule ℝ (matrixSymplecticGroup ι)), (MeasurableInfDistCondition l ↔ ∀ X, Measurable fun y => continuousLinearMapProj (l y) X) ∧
    (MeasurableInfDistCondition l → (∃ K : Kernel Y (matrixSymplecticGroup ι), IsSFiniteKernel K ∧ ∀ y, K y = measureInProof_14 (l y)) ∧ Measurable fun y => Module.finrank ℝ (l y))
def SubmonoidAlgCondition : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (S : Set (matrixSymplecticGroup ι → ℝ)) (V : Submonoid (matrixSymplecticGroup ι)), (∀ f ∈ S, ExpSymCondition f) →
  (∀ g, g ∈ V ↔ idealMvPolynomial_2 w (g - 1) ∧ ∀ f ∈ S, f g = 0) → (∀ g ∈ V, ∀ t, linearEquivDilatransvection w t * g * linearEquivDilatransvection w (-t) ∈ V) → ∃ l, AlgImpl w l ∧ mulMembership l = V
def AddSubgroupMatrixCondition : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (l : Submodule ℝ (matrixSymplecticGroup ι)), AlgImpl w l →
  IsClosed (mulMembership l) ∧ ∀ g ∈ mulMembership l, cjImpl g l = l ∧ ∀ g' ∈ mulMembership l, g * g' ∈ mulMembership l
def SubmoduleAlgCondition : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (l : Submodule ℝ (matrixSymplecticGroup ι)), AlgImpl w l → (measureInProof_14 l).map Neg.neg = measureInProof_14 l ∧
  ∀ g ∈ mulMembership l, ((measureInProof_14 l).map ex).map (g * ·) = (measureInProof_14 l).map ex ∧ ((measureInProof_14 l).map ex).map (· * g) = (measureInProof_14 l).map ex
def MeasurableMultisetCondition : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (h k : Submodule ℝ (matrixSymplecticGroup ι)), AlgImpl w h → AlgImpl w k → h ≤ k →
  ((measureInProof_14 (optionEquivLeftEqPolynomial k h)).prod (measureInProof_14 h)).map (fun z => ex z.1 * ex z.2) = (measureInProof_14 k).map ex ∧ ∀ c, SubalgebraEndIdemSupportIdentityData w c → c ⊓ h = ⊥ → c ⊔ h = k →
    ∃ θ : matrixSymplecticGroup ι → matrixSymplecticGroup ι, (∀ i j, ExpSymCondition (θ · i j)) ∧ (∀ g ∈ mulMembership k, θ g ∈ c ∧ ex (-θ g) * g ∈ mulMembership h) ∧ ∀ v ∈ c, ∀ g ∈ mulMembership h, θ (ex v * g) = v
def ContinuousUncurryCondition : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ), ∃ θ : (matrixSymplecticGroup ι →L[ℝ] matrixSymplecticGroup ι) → matrixSymplecticGroup ι → matrixSymplecticGroup ι,
  Continuous (Function.uncurry θ) ∧ (∀ i j, ∃ D, ∀ P, ∃ p : MvPolynomial (ι × ι) ℝ, p.totalDegree ≤ D ∧ ∀ g, θ P g i j = MvPolynomial.eval (fun a => g a.1 a.2) p) ∧
  ∀ l (P : matrixSymplecticGroup ι →L[ℝ] matrixSymplecticGroup ι), AlgImpl w l → (∀ X, P X = continuousLinearMapProj l X) →
    ∀ g, idealMvPolynomial_2 w (g - 1) → rankLeMinpoly w l g = θ P g ∧ rankLeMinpoly w l g ∈ optionEquivLeftEqPolynomial (lo w) l ∧ ex (-rankLeMinpoly w l g) * g ∈ mulMembership l ∧ (∀ k ∈ mulMembership l, rankLeMinpoly w l (g * k) = rankLeMinpoly w l g) ∧
      (∀ t, rankLeMinpoly w l (linearEquivDilatransvection w t * g * linearEquivDilatransvection w (-t)) = linearEquivDilatransvection w t * rankLeMinpoly w l g * linearEquivDilatransvection w (-t)) ∧ (logLeNatAbs g ∈ optionEquivLeftEqPolynomial (lo w) l → rankLeMinpoly w l g = logLeNatAbs g) ∧
      ∀ m, AlgImpl w m → l ≤ m → g ∈ mulMembership m → rankLeMinpoly w l g ∈ m
def CharZeroMvPolynomialCondition_3 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ j : matrixSymplecticGroup ι → Submodule ℝ (matrixSymplecticGroup ι) → NNReal,
  (∀ B l, IsUnit B → 0 < j B l ∧ (measureInProof_14 l).map (continuousAtGt B) = j B l • measureInProof_14 (cjImpl B l)) ∧
  ∀ (Y : Type) [MeasurableSpace Y] (B : Y → matrixSymplecticGroup ι) l, Measurable B → (∀ y, IsUnit (B y)) → MeasurableInfDistCondition l → MeasurableInfDistCondition (fun y => cjImpl (B y) (l y)) ∧ Measurable fun y => j (B y) (l y)
def BallEvalCondition_2 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ),
  (∀ R : ℝ, ∃ C : NNReal, ∀ l, AlgImpl w l → ∀ g, idealMvPolynomial_2 w (g - 1) → avImpl l ((ball 0 R).indicator 1) g ≤ C) ∧
  (∀ l l' φ, (∀ n, AlgImpl w (l n)) → AlgImpl w l' → TendstoAtTopCondition_6 l l' → Cc φ → ContinuousOn (fun g => ∫ X, φ (g * ex X) ∂measureInProof_14 l') (mulMembership (lo w)) ∧
    TendstoLocallyUniformlyOn (fun n g => ∫ X, φ (g * ex X) ∂measureInProof_14 (l n)) (fun g => ∫ X, φ (g * ex X) ∂measureInProof_14 l') atTop (mulMembership (lo w))) ∧
  ∀ l, AlgImpl w l → (∃ ρ : matrixSymplecticGroup ι → NNReal, Continuous ρ ∧ (∀ g, 0 < ρ g) ∧ ∀ g, idealMvPolynomial_2 w (g - 1) → avImpl l (ρ ·) g = 1) ∧
    ∀ (μ : Measure (matrixSymplecticGroup ι)) [SFinite μ] F φ, (∀ X ∈ l, μ.map (· * ex X) = μ) → Measurable F → Measurable φ →
      ∫⁻ g, F g * avImpl l φ g ∂μ = ∫⁻ g, avImpl l F g * φ g ∂μ
def IsOpenAnalyticOnNhdCondition_4 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ), ∃ (O : Set (matrixSymplecticGroup ι)) (l d : matrixSymplecticGroup ι → matrixSymplecticGroup ι), IsOpen O ∧
  AnalyticOnNhd ℝ l O ∧ AnalyticOnNhd ℝ d O ∧ (∀ g : matrixSymplecticGroup ι, g.PosDef → g ∈ O) ∧
  (∀ g ∈ O, ∃ u, idealMvPolynomial_2 w (l g - 1) ∧ matrixInProof_16 w (d g) ∧ idealMvPolynomial_2 (-w) (u - 1) ∧ g = l g * d g * u) ∧
  ∀ a b u, idealMvPolynomial_2 w (a - 1) → matrixInProof_16 w b → idealMvPolynomial_2 (-w) (u - 1) → a * b * u ∈ O ∧ l (a * b * u) = a ∧ d (a * b * u) = b
def MeasureIsLocallyFiniteMeasure : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ φ : ℕ → matrixSymplecticGroup ι → ℝ, (∀ i, Cc (φ i) ∧ 0 ≤ φ i) ∧
  (∀ ψ, Cc ψ → 0 ≤ ψ → ∃ j, ∀ ε > (0 : ℝ), ∃ i, ∀ g, |ψ g - φ i g| ≤ ε * φ j g) ∧
  (∀ (μ : ℕ → Measure (matrixSymplecticGroup ι)) μ', (∀ n, IsLocallyFiniteMeasure (μ n)) → IsLocallyFiniteMeasure μ' →
    (∀ i, Tendsto (fun n => ∫ g, φ i g ∂μ n) atTop (𝓝 (∫ g, φ i g ∂μ'))) → TendstoAtTopCondition_3 μ μ') ∧
  ∀ μ μ' : Measure (matrixSymplecticGroup ι), IsLocallyFiniteMeasure μ' → (∀ i, ∫⁻ g, ENNReal.ofReal (φ i g) ∂μ ≤ ∫⁻ g, ENNReal.ofReal (φ i g) ∂μ') → μ ≤ μ'
def UltrafilterSubfieldCondition : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ φ : ℕ → matrixSymplecticGroup ι → ℝ, (∀ i, ContDiff ℝ 1 (φ i) ∧ HasCompactSupport (φ i)) ∧
  ∀ μ : Measure (matrixSymplecticGroup ι), IsLocallyFiniteMeasure μ → (∀ ξ : matrixSymplecticGroup ι → matrixSymplecticGroup ι, Continuous ξ → (∀ i, ∫ g, fderiv ℝ (φ i) g (ξ g) ∂μ = 0) →
      ∀ ψ : matrixSymplecticGroup ι → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → ∫ g, fderiv ℝ ψ g (ξ g) ∂μ = 0) ∧
    ∀ (w : ι → ℝ) X, idealMvPolynomial_2 w X → ((∀ t : ℝ, μ.map (· * ex (t • X)) = μ) ↔ ∀ i, ∫ g, fderiv ℝ (φ i) g (g * X) ∂μ = 0)

def SubringDerivationMvPowerSeriesData {𝕜 κ : Type} [RCLike 𝕜] [Fintype κ] (f : (κ → 𝕜) → 𝕜) (D : ℕ) (p : MvPolynomial κ 𝕜) : Prop :=
  p.totalDegree ≤ D ∧ (fun x => f x - MvPolynomial.eval x p) =O[𝓝 0] fun x => ‖x‖ ^ (D + 1)
def AlgebrCondition : Prop := ∀ (𝕜 κ : Type) [RCLike 𝕜] [Fintype κ] (f : (κ → 𝕜) → 𝕜), (∀ D p q, SubringDerivationMvPowerSeriesData f D p → SubringDerivationMvPowerSeriesData f D q → p = q) ∧
  (AnalyticAt 𝕜 f 0 → (∀ D, ∃ p, SubringDerivationMvPowerSeriesData f D p) ∧ ((∀ D, SubringDerivationMvPowerSeriesData f D 0) → f =ᶠ[𝓝 0] 0)) ∧
  ∀ D D' p q m, SubringDerivationMvPowerSeriesData f D p → SubringDerivationMvPowerSeriesData f D' q → m.degree ≤ D → m.degree ≤ D' → p.coeff m = q.coeff m
def RCLikeAnalyticAtCondition : Prop := ∀ (𝕜 κ : Type) [RCLike 𝕜] [Fintype κ] (u : κ → ℝ) (f : (κ → 𝕜) → 𝕜) (χ : ℝ), (∀ i, 0 < u i) → AnalyticAt 𝕜 f 0 →
  List.TFAE [∀ x : κ → 𝕜, Tendsto (fun t : ℝ => Real.exp (χ * t) • f fun i => Real.exp (-(u i * t)) • x i) atTop (𝓝 0),
    TendstoLocallyUniformly (fun (t : ℝ) (x : κ → 𝕜) => Real.exp (χ * t) • f fun i => Real.exp (-(u i * t)) • x i) 0 atTop,
    ∀ D p, SubringDerivationMvPowerSeriesData f D p → ∀ m ∈ p.support, χ < m.sum fun i k => k * u i]
def SubmoduleMeasureCondition : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (l : Submodule ℝ (matrixSymplecticGroup ι)) (m : Measure (matrixSymplecticGroup ι)), AlgImpl w l → SubmoduleCondition_10 l m →
  (∀ O ∈ 𝓝 (1 : matrixSymplecticGroup ι), m O ≠ 0) ∧ (∀ f, ExpSymCondition f → (∀ᶠ g in 𝓝[mulMembership l] 1, f g = 0) → ∀ g ∈ mulMembership l, f g = 0) ∧
  (∀ O ∈ 𝓝 (1 : matrixSymplecticGroup ι), ∀ᶠ g in 𝓝[mulMembership l] 1, ∀ φ : matrixSymplecticGroup ι → ℝ, AnalyticOnNhd ℝ φ O → (∀ᵐ g ∂m, g ∈ O → φ g = 0) → φ g = 0) ∧
  ∀ A, matrixInProof_16 w A → SubmoduleCondition_10 (cjImpl A l) (m.map (continuousAtGt A))

end ErgodicHeights.G
