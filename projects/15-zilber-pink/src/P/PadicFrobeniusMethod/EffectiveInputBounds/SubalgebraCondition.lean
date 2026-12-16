import P.PadicFrobeniusMethod.WeightSupportedMatrices.MvPowerSeriesTop
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.EffectiveInputBounds.SubmoduleMatrixCondition
import P.PadicFrobeniusMethod.EffectiveInputBounds.MatrixDepGtCondition
import P.PadicFrobeniusMethod.EffectiveSizeLevels.SubgroupZModModelCondition
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.PowerSeriesExpansions
open Matrix PureShimura.PadicFrobenius Filter Topology
open SubgroupZModCondition (MatrixSubmoduleArithmeticAction subringInProof)
open W (PowLePowRightOneLeTwoCondition)
def MvPolynomialTopCondition_122 : Prop := SubgroupTopCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 16)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun {D _ p _} e _ => ∀ (P : Pt e) b γ η j (t : MatrixMvPolynomialCondition D.n ℤ), BsImpl P b γ → PpImpl P γ η j → AdelicGaloisAction.HdImpl D P.y (zeroLocusGt t) →
  η *ᵥ isAdicCompleteIdeal_2 p (zeroLocusGt t) = isAdicCompleteIdeal_2 p (zeroLocusGt t) → ∀ a, ad e.H.L ℂ (P.E *ᵥ fun i => (t i : ℂ)) *ᵥ a = 0 ↔
    ad e.H.L ℂ (P.E *ᵥ fun i => (t i : ℂ)) *ᵥ e.C j *ᵥ a = 0
def MvPolynomialTopCondition_132 : Prop := SubgroupTopCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 15)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun {_ C p _} e _ => ∀ (P : Pt e) h, KInProof P h → ∃ (i : _) (G : Fin (C.r 3) → MvPowerSeries (Fin e.s.m) e.w.V),
  Function.Injective (of fun a k => (MvPowerSeries.coeff (Finsupp.single k 1) (G a)).1).mulVec ∧
  ∀ (ev : MvPowerSeries (Fin e.s.m) e.w.V →ₐ[e.w.V] e.w.V) Q y E,
    ElimInrCondition_2 P h (∑ k, ((p : ℂ) * (ev (.X k)).1) • Pi.single (e.s.low k).1 1) Q → subsemiringMvPolynomial 3 1 Q y E →
      C.θ 3 y i ≠ 0 ∧ ∀ a, SiegelModularVarieties.F.totalDegreeEqAeval (C.θ 3) i y a = (ev (G a)).1
def MvPolynomialTopCondition_175 : Prop := SubgroupTopCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 17)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun {D _ p _} e _ => ∀ U t Λ (P : Pt e) b γ η j, GeneralPositionImpl D U t P.y → MvPolynomialTotalDegreeCondition_22 U t Λ P → BsImpl P b γ → PpImpl P γ η j →
  η *ᵥ isAdicCompleteIdeal_2 p (zeroLocusGt t) = isAdicCompleteIdeal_2 p (zeroLocusGt t) → (∀ a ∈ U, η *ᵥ isAdicCompleteIdeal_2 p a ∈ Submodule.span (expAevalIdentity p) (isAdicCompleteIdeal_2 p '' (U : Set (MatrixMvPolynomialCondition D.n ℚ)))) →
  ∃ n : ℕ, 0 < n ∧ ∀ a, e.C j ^ n *ᵥ a ∈ continuousLinearMapProj_3 e.tosubmoduleInProof_7 Λ → Tn e.tosubmoduleInProof_7 Λ a
def MvPolynomialTopCondition_159 : Prop := MvPolynomialTopCondition_7 → MvPolynomialTopCondition_20 → MvPolynomialTopCondition_11 → MvPolynomialTopCondition_6 → MatrixLieCondition_2 → FrameSubmoduleSubmoduleCondition → MvPolynomialTotalDegreeCondition_11 → LocMvPowerSeriesCondition → MvPolynomialTopCondition_66 → MvPolynomialTopCondition_142 → MvPolynomialTopCondition_132 → NontriviallyNormedFieldComplete → SubmoduleLieCondition → MvPolynomialTopCondition_175
def MvPolynomialTopCondition_131 : Prop := SubmoduleMatrixCondition_5 (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 3)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun e _ => ∀ Λ b j ϱ (n : ℕ), 0 < n → (∃ k ∈ ChevalleyGroups.G e.H ⊤ e.W.toSubring, b = k * e.H.finrankEqSubmodule e.μ e.ϖ) → e.DimFinrankCondition ⊤ ϱ →
  e.DetTopCondition ϱ b → e.DetTopCondition ϱ j → (∀ i, e.H.wt i ≠ 0 → (ϱ⁻¹ * e.C j * ϱ) i i ≠ 1) → (∀ i i', e.v.ν (((j - 1) ^ e.s.N) i i').1 < 1) →
  (∀ a, e.C j ^ n *ᵥ a ∈ continuousLinearMapProj_3 e.tosubmoduleInProof_7 Λ → a ∈ continuousLinearMapProj_3 e.tosubmoduleInProof_7 Λ) →
  (∃ k ∈ ChevalleyGroups.G e.H Λ e.W.toSubring, b = k * e.H.finrankEqSubmodule e.μ e.ϖ) ∧ ∃ realInProof_38, e.DimFinrankCondition Λ realInProof_38 ∧ ∀ g, e.DetTopCondition ϱ g → e.DetTopCondition realInProof_38 g
def SubalgebraMatrixCondition_4 : Prop := ChevalleyGroups.MvPolynomialTopCondition_23 → MvPolynomialTopCondition_66 → FrameSubmoduleCondition_2 → MvPolynomialTopCondition_122 → MvPolynomialTopCondition_175 → MvPolynomialTopCondition_131 → MvPolynomialTopCondition_91
def MatrixSubringCondition_22 : Prop := ∀ d J : ℕ, PureShimuraBounds.Y.matrixInProof_7 ((PureShimuraBounds.Y.subringInProof_5 d).depGt (PureShimuraBounds.Y.subringInProof_5 J)) (PureShimuraBounds.Y.mvPolynomialInProof_3 1) PureShimuraBounds.Y.subringInProof_5 fun (c : ℕ) => ∀ (X : ℝ) (τ : Fin d → ℂ) (φ : MvPowerSeries (Fin d) ℂ) (P : MvPolynomial (Option (Fin d)) ℂ),
  2 ≤ X → P ≠ 0 → (P.totalDegree : ℝ) ≤ X → (∀ μ, PowLePowRightOneLeTwoCondition X (P.coeff μ)) → (∀ i, TrdegGeneralTypeCondition X (τ i)) →
  MvPolynomial.aeval (fun o : Option _ => o.elim φ fun i => .C (τ i) + .X i) P = 0 →
  ∀ ν : _ →₀ ℕ, ν.degree ≤ J → TrdegGeneralTypeCondition (X ^ c) (φ.coeff ν)
def SubmoduleMatrixCondition_10 : Prop := ∀ (D : Dt) (C : D.BaseBaseIsAlgebraicYData) (s : submoduleInProof_7) K N (g : matrixInProof_3.DomIsDomainIsUnitSubringData C s.s K N) (d J : ℕ), FiniteDimensional ℚ K → PureShimuraBounds.Y.matrixInProof_7 ((PureShimuraBounds.Y.subringInProof_5 C).depGt ((PureShimuraBounds.Y.subringInProof_5 s).depGt ((PureShimuraBounds.Y.subringInProof_5 g).depGt ((PureShimuraBounds.Y.subringInProof_5 d).depGt (PureShimuraBounds.Y.subringInProof_5 J))))) (PureShimuraBounds.Y.mvPolynomialInProof_3 1) PureShimuraBounds.Y.subringInProof_5 fun (c : ℕ) =>
  ∀ (X : ℝ) (x : g.R →+* ℂ) (ψ : g.R →+* MvPowerSeries (Fin d) ℂ) (W : MatrixMvPolynomialCondition s.s.N (MvPowerSeries (Fin d) ℂ)), 2 ≤ X →
    (∀ a, x (g.o a) = (a : K)) → BaseIntNotPairCases (d := d) s g x ψ W →
    (∀ j (ν : _ →₀ ℕ), ν.degree ≤ J → TrdegGeneralTypeCondition X ((ψ (g.f j)).coeff ν)) → ∀ i (ν : _ →₀ ℕ), ν.degree ≤ J → TrdegGeneralTypeCondition (X ^ c) ((W i).coeff ν)
def SubmoduleMatrixCondition_13 : Prop := ∀ s : submoduleInProof_7, (∀ a : MatrixMvPolynomialCondition s.s.N ℂ, (∀ Z, SubmoduleCondition s.H s.μ ⊤ Z → ∀ i, s.H.wt i ⬝ᵥ s.μ = -1 → (ex s.H Z *ᵥ a) i = 0) → a = 0) →
  PureShimuraBounds.Y.matrixInProof_7 (PureShimuraBounds.Y.subringInProof_5 s) (PureShimuraBounds.Y.mvPolynomialInProof_3 1) PureShimuraBounds.Y.subringInProof_5 fun (c : ℕ) => ∀ (X : ℝ) Λ (q : FlipCondition s.s.N ℂ) (W Z : MatrixMvPolynomialCondition s.s.N (MvPowerSeries (Fin (matrixIdentity_10 s Λ)) ℂ)), 2 ≤ X → Lie.IsUnitCondition s.H.L q → SubmoduleCondition s.H s.μ ⊤ W →
    SubmoduleCondition s.H s.μ Λ Z → (∀ i, (W i).constantCoeff = 0 ∧ (Z i).constantCoeff = 0) →
    Function.Injective (of fun a k => MvPowerSeries.coeff (Finsupp.single k 1) (Z a)).mulVec →
    AddSubgroupMonoEqZeroOfNegEqZeroOf s.H s.μ (ex s.H (-Z) * q.map MvPowerSeries.C * ex s.H W) → (∀ i (ν : _ →₀ ℕ), ν.degree ≤ 3 → TrdegGeneralTypeCondition X ((W i).coeff ν)) →
    (∃ L : FlipCondition s.s.N ℂ, (∀ i j, TrdegGeneralTypeCondition (X ^ c) (L i j)) ∧ ∀ a, Tn s Λ (q *ᵥ a) ↔ L *ᵥ a = 0) ∧
      (Λ = ⊤ → (∀ i (ν : _ →₀ ℕ), ν.degree ≤ 3 → TrdegGeneralTypeCondition X ((Z i).coeff ν)) → ∀ i j, TrdegGeneralTypeCondition (X ^ c) (q i j))
def SubgroupTopCondition_6 (S : EvenAevalIdentityValuationData) : Prop := ∀ D (g : subgroupInProof_12 D (S.C D)), Top.CastAddCondition D → InvariantKernel.PlaceValuationIdentityCondition D → PureShimuraBounds.Y.matrixInProof_7 ((PureShimuraBounds.EffectiveWitnesses.IsOpenIsConnectedCondition S D).depGt ((PureShimuraBounds.Y.subringInProof_5 D).depGt (PureShimuraBounds.Y.subringInProof_5 g))) (PureShimuraBounds.Y.mvPolynomialInProof_3 3) PureShimuraBounds.Y.subringInProof_5 fun (c : ℕ) => ∀ a ∈ g.𝒢, ∀ x y E k η U t (B : ℕ), a.subringInProof_3 x y E →
  (S.C D).subalgebraInProof k y → (S.C D).DerivationMvPolynomialCondition k y η → GeneralPositionImpl D U t y → D.MatrixSubmoduleCondition U B → (∀ i, |t i| ≤ B) → ∃ L : Fin 2 → FlipCondition g.s.N ℂ,
    (∀ l i j, TrdegGeneralTypeCondition ((Module.finrank ℚ k + η + B + 2) ^ c) (L l i j)) ∧ ∀ z, z ∈ E.mulVec '' subInProof_11 D U t y ↔ ∀ l, L l *ᵥ z = 0
def SubmoduleMatrixCondition_18 : Prop := ∀ S, SpecialClosureComplexity.MatrixDepGtCondition_2 S → SpecialClosureComplexity.MatrixSubringCondition_20 → MatrixSubringCondition_17 → MatrixLieCondition_2 → FrameSubmoduleSubmoduleCondition → GeneralPositionSubalgebraCondition → FrameSubmoduleCondition_2 → MatrixSubringCondition_22 → SubmoduleMatrixCondition_7 → SubmoduleMatrixCondition_10 → SubmoduleMatrixCondition_13 → SubgroupTopCondition_6 S
def SubmoduleMatrixCondition_14 : Prop := ∀ s : submoduleInProof_7, PureShimuraBounds.Y.matrixInProof_7 (PureShimuraBounds.Y.subringInProof_5 s) (PureShimuraBounds.Y.mvPolynomialInProof_3 1) PureShimuraBounds.Y.subringInProof_5 fun (c : ℕ) => PureShimuraBounds.Y.matrixInProof_7 (PureShimuraBounds.Y.subringInProof_5 s) (PureShimuraBounds.Y.mvPolynomialInProof_3 1) PureShimuraBounds.Y.subringInProof_5 fun (r : ℕ) => ∀ (k : H.snocLast) (X : ℝ) (L : Fin 2 → FlipCondition s.s.N ℂ) Λ, ∀ q ∈ ChevalleyGroups.G s.H ⊤ (⊤ : Subring ℂ), FiniteDimensional ℚ k →
  2 ≤ X → (∀ l i j, TrdegGeneralTypeCondition X (L l i j)) → (∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → ∀ z, (∀ l, L l *ᵥ z = 0) → ∀ l, L l *ᵥ (σ ∘ z) = 0) →
  AddSubgroupMonoEqZeroOfNegEqZeroOf s.H s.μ q → (∀ z, q *ᵥ z ∈ continuousLinearMapProj_3 s Λ ↔ ∀ l, L l *ᵥ z = 0) → ∃ (k' : H.snocLast) (b : Fin r → ℂ), k ≤ k' ∧ FiniteDimensional ℚ k' ∧
    Module.finrank ℚ k' ≤ c * Module.finrank ℚ k ∧ (∀ i, b i ∈ k' ∧ TrdegGeneralTypeCondition ((Module.finrank ℚ k + X) ^ c) (b i)) ∧
    ∃ q' ∈ ChevalleyGroups.G s.H ⊤ (Subring.closure (Set.range b)), AddSubgroupMonoEqZeroOfNegEqZeroOf s.H s.μ q' ∧ ∀ z, q' *ᵥ z ∈ continuousLinearMapProj_3 s Λ ↔ ∀ l, L l *ᵥ z = 0
def MatrixSubringCondition_38 : Prop := ∀ n : ℕ, PureShimuraBounds.Y.matrixInProof_7 (PureShimuraBounds.Y.subringInProof_5 n) (PureShimuraBounds.Y.mvPolynomialInProof_3 1) PureShimuraBounds.Y.subringInProof_5 fun (c : ℕ) => ∀ (k : H.snocLast) (X : ℝ) (b : Fin n → ℂ), FiniteDimensional ℚ k → 2 ≤ X → (∀ i, b i ∈ k ∧ TrdegGeneralTypeCondition X (b i)) →
  ∃ (r : ℕ) (_ : NumberField (IntermediateField.adjoin ℚ (Set.range b))), 0 < r ∧ Real.log r ≤ (Module.finrank ℚ k + X) ^ c ∧
    (∀ q : ℕ, q.Prime → (q : ℤ) ∣ NumberField.discr (IntermediateField.adjoin ℚ (Set.range b)) → q ∣ r) ∧
    ∀ p (v : MatrixSubmoduleArithmeticAction p), ¬ p ∣ r → (∀ i, v.ν (b i) ≤ 1) ∧ ((∀ i, v.σ (b i) = b i) →
      ∀ a ∈ IntermediateField.adjoin ℚ (Set.range b), ∀ ε : ℝ, 0 < ε → ∃ q : ℚ, v.ν (a - q) < ε)
def SubalgebraCondition_9 : Prop := ∀ S, PureShimuraBounds.EffectiveWitnesses.SubmoduleMatrixCondition_15 → ChevalleyGroups.MvPolynomialTopCondition_23 → SubringCountableCondition → MvPolynomialTopCondition_12 → MvPolynomialTopCondition_2 → PadicFrobenius.MvPolynomialTopCondition_5 → MvPolynomialTopCondition_11 → MvPolynomialTopCondition_18 → ColIdentityCardCondition → GeneralPositionSubalgebraCondition → SubgroupTopCondition_5 S → SubgroupTopCondition_6 S → SubmoduleMatrixCondition_14 → MatrixSubringCondition_38 → TopLieCondition_2 S
end PureShimura.PowerSeriesExpansions
