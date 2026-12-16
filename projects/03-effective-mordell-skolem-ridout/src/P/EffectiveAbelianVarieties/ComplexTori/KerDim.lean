import P.EffectiveAbelianVarieties.ComplexTori.AlgebraMapIdentity
import P.EffectiveAbelianVarieties.ComplexTori.LawMvPolynomialIsWeightedData
import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.AddMonoidEnd

open AlgebraicNumberSetting AllData ComplexTori.T ThetaCharacteristics.K ChartsAndUniformization subgroupInProof_3 Matrix CategoryTheory AlgebraicGeometry
noncomputable section
namespace ThetaConstants.repEqZero

variable {K M : snocLast} {e : AlgebraicNumbers →+* ℂ} {ε : ℚ → AlgebraicNumbers} {g : ℕ}

abbrev EncArrTopEncData (A : OverSpecGrpGaloisData K) (e : AlgebraicNumbers →+* ℂ) := Pt A (e.comp (algebraMap K AlgebraicNumbers))

abbrev cjImpl (A : OverSpecGrpGaloisData K) {σ : RingAut ℂ} (h : ∀ z ∈ K, σ (e z) = e z) : EncArrTopEncData A e →+ EncArrTopEncData A e :=
  Pt.map A (σ : ℂ →+* ℂ) (algebraMapIdentity_24 h)

structure subringInProof_7 (A : OverSpecGrpGaloisData K) (Ω : Matrix (Fin g) (Fin g) ℂ) (j : V (Fin g) →+ EncArrTopEncData A e) : Prop where
  dim : AllData.dim A = g
  sg : subringMvPolynomial Ω
  ker : j.ker ≤ addSubgroupInProof g ∧ ∃ m : ℕ, m ≠ 0 ∧ ∀ l ∈ addSubgroupInProof g, j (m • l) = 0
  exp : ∃ (U : A.X.left.Opens) (t : Fin g → Γ(A.X.left, U)) (u : _) (N : Matrix (Fin g) (Fin g) ℂ),
    OpensSurjSurjectiveData t u ∧ N.det ≠ 0 ∧ ∀ a, j a = u (N *ᵥ mapsToIdentity Ω a)

structure KerIsOfFinAddOrderRangeKerData (A : OverSpecGrpGaloisData K) (X : Ab M e ε (Fin g)) (π : ZmultiplesCarrier (Fin g) →+ AllData.MatrixMvPolynomialMatrixZeroLocus A) : Prop where
  le : K ≤ M
  ker : π.ker ≤ submoduleInProof_19 _ ∧ ∃ m : ℕ, m ≠ 0 ∧ ∀ l ∈ submoduleInProof_19 _, π (m • l) = 0
  gEqInl : ∀ P, IsOfFinAddOrder P → P ∈ π.range
  overSpec : ∀ (γ : DualCondition M) (σ : DualCondition K), σ.1 = γ.1 → ∀ a a' : ZmultiplesCarrier (Fin g), σ • π a = π a' → X.Φ γ a = a'
  analyticAtGtPolynomial : ∃ j, subringInProof_7 A X.Ω j ∧ ∀ a, Pt.map A e rfl (π a) = j (existsEncArr a)

end ThetaConstants.repEqZero

end
