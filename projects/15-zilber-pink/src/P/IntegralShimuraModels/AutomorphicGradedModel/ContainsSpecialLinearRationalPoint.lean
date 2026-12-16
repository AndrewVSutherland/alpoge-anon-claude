import P.PadicFrobeniusMethod.LocalFrobeniusData.ContainsSpecialLinearIntermediate2
import P.IntegralShimuraModels.HeckeFrobenius.MvPowerSeriesValuation

set_option autoImplicit false
noncomputable section
namespace PureShimura.MulSemiringActionCarrier
open Matrix PureShimura.GradedRingModels PureShimura.GradedRingModels.subgroupInProof PureShimura.IntegralExpansions PureShimura.HeckeFrobenius
open matrixInProof_3 (valuationSubringInProof DenEqvCondition Eqv ContainsSpecialLinearImpl isAlgebraicIff)

def ValuationSubalgebraCarrierCondition {p : ℕ} (v : valuationSubringInProof p) (K : IntermediateField ℚ ℂ) : Prop := ∀ a ∈ K, a ∈ v.V → v.V.valuation (a ^ p - a) < 1
structure SubalgebraCarrier {T : subgroupInProof} {D : Dt} (o : SubgroupMatRangeMatData T D) (m : T.AlgebraicNumbersMatrixIntermediate) (V : ValuationSubring ℂ) (p : ℕ) (δ : T.G) (x : T.X) : Prop where
  valuationLtOne : TwoFamGenSymData m V p
  etaleLam : ∀ (M : ℕ) A, M.Coprime p → A ≤ m.Γ → (∀ g, ∀ γ ∈ D.subMembership M, o.mat g = isAlgebraicIff γ.1 → g ∈ A) → m.Et V A
  iso : ∀ (d : ℕ) g, d.Coprime p → DenEqvCondition D D d (o.mat g) → m.subsemiringDep V m g
  valuationLePow : ∀ (g : T.G) y, m.Pt V y → ∃ s : ℂˣ, m.Pt V (s • g • y)
  colIdentity : ∃ s Φ I τ, endInProof m V p s δ Φ x I τ
  totalDegreeIffEval : ∃ Δ : Subgroup T.G, (∀ g ∈ Δ, ∃ d : ℕ, d.Coprime p ∧ DenEqvCondition D D d (o.mat g) ∧ Eqv d 3 (o.mat g) 1) ∧ MvPolynomialIsHomogeneousCondition_2 m V Δ x
def SubalgebraEndCondition (S : EvenAevalIdentityValuationData) (P : ∀ (D : Dt) (_ : CoeffConstantZeroCondition D.n) (T : subgroupInProof), SubgroupMatRangeMatData T D → T.AlgebraicNumbersMatrixIntermediate → T.X → Prop) : Prop :=
  ∀ D 𝔱 T o m x, ContainsSpecialLinearImpl D (SubgroupMatRangeMatData.pr o x) 𝔱 → Is o 1 (S.C D) 3 m → m.RationalPointInProof AlgebraicNumbersImpl x → P D 𝔱 T o m x
def MeasurableSpaceMeasureCondition_3 (S : EvenAevalIdentityValuationData) : Prop := SubalgebraEndCondition S fun D 𝔱 _ o m x => ∀ m₀ : ℕ, 0 < m₀ → ∃ (r N : ℕ) (K : IntermediateField ℚ ℂ), r.Prime ∧
  ¬ r ∣ 3 * m₀ ∧ 0 < N ∧ FiniteDimensional ℚ K ∧ ∀ p, p.Prime → ¬ p ∣ N → ∀ v : valuationSubringInProof p, (∀ M ∈ matrixInProof_3.ActValidCondition D.n p, matrixInProof_3.ValuationSubringIdealCondition v (S.C D) M 0) ∧
    (ValuationSubalgebraCarrierCondition v K → ∃ δ, matrixInProof_3.SubMembershipCoprimeRedUData v (S.C D) r (3 * m₀) (o.pr x) 𝔱 (o.mat δ) ∧ SubalgebraCarrier o m v.V p δ x)
def IntermediateFieldFiniteDimensional_19 (S : EvenAevalIdentityValuationData) : Prop := SubalgebraEndCondition S fun D 𝔱 _ o m x => ∀ (N : ℕ) (K₁ : IntermediateField ℚ ℂ), 0 < N → FiniteDimensional ℚ K₁ →
  ∃ (s : matrixInProof_3.DepTauCardDepData) (l : ℕ) (H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData s.N l) (μ : Fin l → ℤ) (N₀ : ℕ) (K : IntermediateField ℚ ℂ)
    (𝒢 : Set (matrixInProof_3.DomIsDomainIsUnitSubringData (S.C D) s K N₀)), s.L = H.L ∧ ChevalleyGroups.Std H ∧ (∀ i, H.wt i ⬝ᵥ μ + 1 = (s.w i : ℕ)) ∧ 0 < N₀ ∧ N ∣ N₀ ∧ K₁ ≤ K ∧
    matrixInProof_3.placeMax (S.C D) s 𝒢 ∧ ∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ N₀ → ∀ v : valuationSubringInProof p, ValuationSubalgebraCarrierCondition v K → ∀ r m₀ δ,
      matrixInProof_3.SubMembershipCoprimeRedUData v (S.C D) r (3 * m₀) (o.pr x) 𝔱 (o.mat δ) → SubalgebraCarrier o m v.V p δ x → IsAdicComplete (Ideal.span {(p : v.V)}) v.V →
        ∃ 𝒜 Φ, matrixInProof_3.IntermediateFieldLiftCoprimeData v (S.C D) s H 𝒜 Φ 𝒢 (o.pr x) (o.mat δ)
def ContainsSpecialLinearRationalPoint (S : EvenAevalIdentityValuationData) : Prop := ∀ D c 𝔱 T (o : SubgroupMatRangeMatData T D) m, ContainsSpecialLinearImpl D c 𝔱 → Is o 1 (S.C D) 3 m → ∃ x, o.pr x = c ∧ m.RationalPointInProof AlgebraicNumbersImpl x

theorem botLtIdentity (D : Dt) : DenEqvCondition D D 1 1 := by
  have h : D.Hom D 1 := ⟨by simp, fun y hy => by simpa using hy⟩
  exact ⟨one_pos, h, 1, h, one_mul _, one_mul _, fun i j => by
    simp only [one_apply]; split_ifs <;> simp⟩

theorem matrixInProof_848 (S : EvenAevalIdentityValuationData) (subfieldIff : MatrixMatrixCondition_3) (rat : ContainsSpecialLinearRationalPoint S) (sp : MeasurableSpaceMeasureCondition_3 S) (cr : IntermediateFieldFiniteDimensional_19 S) : matrixInProof_3.ContainsSpecialLinearIntermediate_3 S := fun D c 𝔱 b m₀ h₀ => by
  obtain ⟨T, o, h⟩ := subfieldIff D 1 (fun _ => D) (fun _ => S.C D) (fun _ => 1) (fun _ => 3) one_pos
    fun _ => ⟨⟨1, botLtIdentity D⟩, three_pos, dvd_rfl⟩
  obtain ⟨m, hm⟩ := h 0
  obtain ⟨x, rfl, hx⟩ := rat D c 𝔱 T o m b hm
  obtain ⟨r, N, K₁, r1, r2, n0, fd, h1⟩ := sp D 𝔱 T o m x b hm hx m₀ h₀
  obtain ⟨s, l, H, μ, N₀, K, 𝒢, a1, a2, a3, a4Impl, ackBound_2, ackBound_3, a7, h2⟩ := cr D 𝔱 T o m x b hm hx (3 * m₀ * r * N) K₁
    (by have := r1.pos; positivity) fd
  refine ⟨s, l, H, μ, r, N₀, K, 𝒢, a1, a2, a3, r1, r2, a4Impl, (dvd_mul_right _ N).trans ackBound_2, a7, fun p hp n v => ?_⟩
  have h1 := h1 p hp.out (fun e => n ((e.mul_left _).trans ackBound_2)) v
  refine ⟨h1.1, fun k => ?_⟩
  obtain ⟨δ, s2, mapDomainEqDegree⟩ := h1.2 fun a ha => k a (ackBound_3 ha)
  exact ⟨_, s2, h2 p n v k r m₀ δ s2 mapDomainEqDegree⟩

end PureShimura.MulSemiringActionCarrier
