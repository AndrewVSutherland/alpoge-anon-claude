import P.IntegralShimuraModels.AutomorphicGradedModel.SubgroupZModModelCondition
import P.IntegralShimuraModels.AutomorphicGradedModel.DomSubgroup
import P.IntegralShimuraModels.AutomorphicGradedModel.ContainsSpecialLinearRationalPoint

set_option autoImplicit false
noncomputable section
namespace PureShimura.MulSemiringActionCarrier
open Matrix PureShimura.GradedRingModels PureShimura.matrixInProof_3 PureShimura.HeckeFrobenius

def ProjectiveVarietiesCondition_3 {D : Dt} (C : D.BaseBaseIsAlgebraicYData) {T : subgroupInProof} (o : SubgroupMatRangeMatData T D) (m : T.AlgebraicNumbersMatrixIntermediate) (ε : m.κ ≃ Fin (C.r 3)) : Prop :=
  mvPolynomialInProof_2.submoduleInProof_3 D 3 (C.θ 3) T.k ∧ ∃ a : ℂ, ∀ y ∈ D.X, ∀ i, T.ev (o.sec y) (m.z i) = a * C.θ 3 y (ε i)
def SubalgebraStdCondition_2 (s : DepTauCardDepData) {l : ℕ} (H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData s.N l) (μ : Fin l → ℤ) : Prop := s.L = H.L ∧ ChevalleyGroups.Std H ∧ ∀ i, H.wt i ⬝ᵥ μ + 1 = (s.w i : ℕ)
structure SubgroupValuationSubringCoprimePhi {D : Dt} (C : D.BaseBaseIsAlgebraicYData) (𝔱 : CoeffConstantZeroCondition D.n) {T : subgroupInProof} (o : SubgroupMatRangeMatData T D) (m : T.AlgebraicNumbersMatrixIntermediate) (x : T.X) {p : ℕ} (v : valuationSubringInProof p) (K : dualNumber) (r m₀ : ℕ)
    (δ : T.G) : Prop where
  one : ValuationSubalgebraCarrierCondition v K
  isAdicCompleteIdeal : PosLinMonLinData v
  isRelPrimeBind : r.Coprime p ∧ m₀.Coprime p
  oneLtLog : SubMembershipCoprimeRedUData v C r (3 * m₀) (o.pr x) 𝔱 (o.mat δ)
  finiteDimensionalEqFinrank : SubalgebraCarrier o m v.V p δ x
  submoduleEqM : LieSubmoduleSubmoduleCondition_2.DenArithmeticActionCondition v C o m δ
def MvPolynomialSubgroupCondition_3 (S : EvenAevalIdentityValuationData) : Prop := SubalgebraEndCondition S fun D 𝔱 _ o m x => ∀ ε, ProjectiveVarietiesCondition_3 (S.C D) o m ε → ∀ (N : ℕ) (K₁ : dualNumber), 0 < N → FiniteDimensional ℚ K₁ →
  ∃ (s : DepTauCardDepData) (l : ℕ) (H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData s.N l) (μ : Fin l → ℤ) (N₀ : ℕ) (K : dualNumber) (𝒢 : Set (DomIsDomainIsUnitSubringData (S.C D) s K N₀)), SubalgebraStdCondition_2 s H μ ∧ 0 < N₀ ∧
    N ∣ N₀ ∧ K₁ ≤ K ∧ placeMax (S.C D) s 𝒢 ∧ ∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ N₀ → ∀ (v : valuationSubringInProof p) r m₀ δ, SubgroupValuationSubringCoprimePhi (S.C D) 𝔱 o m x v K r m₀ δ →
      ∃ 𝒜, FamImpl v (S.C D) s H 𝒜 𝒢 r (3 * m₀) (o.pr x) 𝔱 o m ε.symm
def MvPolynomialAevalCondition_5 (S : EvenAevalIdentityValuationData) : Prop := SubalgebraEndCondition S fun D 𝔱 _ o m x => ∀ ε, ProjectiveVarietiesCondition_3 (S.C D) o m ε → ∀ (s : DepTauCardDepData) l (H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData s.N l) μ N₀ K
  (𝒢 : Set (DomIsDomainIsUnitSubringData (S.C D) s K N₀)), SubalgebraStdCondition_2 s H μ → 0 < N₀ → placeMax (S.C D) s 𝒢 → ∃ N₁ : ℕ, 0 < N₁ ∧ ∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ N₁ →
    ∀ (v : valuationSubringInProof p) r m₀ δ, SubgroupValuationSubringCoprimePhi (S.C D) 𝔱 o m x v K r m₀ δ → ∀ 𝒜, FamImpl v (S.C D) s H 𝒜 𝒢 r (3 * m₀) (o.pr x) 𝔱 o m ε.symm →
      ∃ Φ, BoundMaxOfFnData v (S.C D) s H 𝒜 Φ (o.pr x) (o.mat δ)

theorem subfieldIffThreePos (S : EvenAevalIdentityValuationData) (all : PrimeValuationSubringCondition_2 S) (subfieldIff : AutomorphicModel.SubgroupMvPolynomialCondition) (rat : ContainsSpecialLinearRationalPoint S) (sp : MeasurableSpaceMeasureCondition_3 S) (submoduleEqM : LieSubmoduleSubmoduleCondition_2.QuotientSetoidCarrier) (evalEqZero_3 : MvPolynomialSubgroupCondition_3 S) (phi : MvPolynomialAevalCondition_5 S) :
    ContainsSpecialLinearIntermediate S := fun D c 𝔱 b m₀ h₀ => by
  obtain ⟨T, o, m, hm, wt, ε, a, ha⟩ := subfieldIff D (S.C D) 3 three_pos dvd_rfl
  obtain ⟨x, rfl, hx⟩ := rat D c 𝔱 T o m b hm
  obtain ⟨r, N, K₁, r1, r2, n0, fd, h1⟩ := sp D 𝔱 T o m x b hm hx m₀ h₀
  obtain ⟨K₂, hDvdMul_2, N₂, n2Impl, h3⟩ := submoduleEqM S all D _ 𝔱 3 T o m b three_pos dvd_rfl hm rfl
  obtain ⟨s, l, H, μ, N₀, K, 𝒢, sh, a4Impl, ackBound_2, ackBound_3, a7, h2⟩ := evalEqZero_3 D 𝔱 T o m x b hm hx ε ⟨wt, a, ha⟩ (3 * m₀ * r) (K₁ ⊔ K₂)
    (by have := r1.pos; positivity) inferInstance
  obtain ⟨N₁, n1, h4⟩ := phi D 𝔱 T o m x b hm hx ε ⟨wt, a, ha⟩ s l H μ N₀ K 𝒢 sh a4Impl a7
  refine ⟨s, l, H, μ, r, N₀, K, 𝒢, sh.1, sh.2.1, sh.2.2, r1, r2, a4Impl, ackBound_2, a7, N * N₂ * (N₀ * N₁), by positivity, fun p hp n v => ?_⟩
  simp only [hp.out.dvd_mul, not_or] at n
  have h1 := h1 p hp.out n.1.1 v
  refine ⟨h1.1, fun k => ?_⟩
  obtain ⟨δ, s2, mapDomainEqDegree⟩ := h1.2 fun a ha => k a (ackBound_3 (le_sup_left (a := K₁) ha))
  refine ⟨_, s2, fun isAdicCompleteIdeal => ?_⟩
  obtain ⟨j, A, e⟩ := s2.mulEqPow_2.2.2.1
  have g : SubgroupValuationSubringCoprimePhi (S.C D) 𝔱 o m x v K r m₀ δ := ⟨k, isAdicCompleteIdeal, ⟨(hp.out.coprime_iff_not_dvd.mpr fun d => n.2.1 ((d.mul_left _).trans ackBound_2)).symm,
    (hp.out.coprime_iff_not_dvd.mpr fun d => n.2.1 (((d.mul_left 3).mul_right _).trans ackBound_2)).symm⟩, s2, mapDomainEqDegree,
    h3 p hp.out n.1.2 v.V v.lt v.lt (fun a ha => k a (ackBound_3 (le_sup_right (a := K₁) ha))) δ ⟨s2.mulEqPow_2.1, s2.mulEqPow_2.2.1,
      ⟨j, of fun i i' => m₀ * A i i', e.trans (by ext; simp [mul_assoc])⟩, s2.mulEqPow_2.2.2.2⟩⟩
  obtain ⟨𝒜, F⟩ := h2 p n.2.1 v r m₀ δ g
  obtain ⟨Φ, G⟩ := h4 p n.2.2 v r m₀ δ g 𝒜 F
  exact ⟨𝒜, Φ, phiDom F G⟩

end PureShimura.MulSemiringActionCarrier
