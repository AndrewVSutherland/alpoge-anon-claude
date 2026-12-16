import P.ExplicitAbelianVarieties.GoodReduction.XIdentityAlgebraicNumbersCondition
import P.ExplicitAbelianVarieties.GoodReduction.LocalRing
import P.ExplicitAbelianVarieties.ThetaHeightBounds.EncardCondition

open ExplicitBounds.DimCondition ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open NumberField CategoryTheory AlgebraicGeometry MvPolynomial Matrix TensorProduct

def GrpOverCondition_4 {K : intermediateFieldInProof_5} [NumberField K] (A : OverSpecGrpData K) (w : heightOneSpectrum_2 K) :
    Prop :=
  ∃ G : Grp (Over (Spec (.of (localRingImpl w)))), IsProper G.X.hom ∧ Smooth G.X.hom ∧
    Nonempty (Grp.mk A.X ≅ (Over.pullback (specInProof_5 (localRingImpl w).subtype)).mapGrp.obj G)

def NumberFieldCondition_26 (S : ℕ → Prop) : Prop :=
  ∀ (K : intermediateFieldInProof_5) [NumberField K] (A : OverSpecGrpData K) (w : heightOneSpectrum_2 K) (E : CharZeroIsAlgClosedCondition_7 w),
  S E.p → RangePointsCondition A w → GrpOverCondition_4 A w

def GeneratesInProof {F ι : Type} [Field F] (R : Subring F) (x : ι → F) (ν : F) : Prop :=
  ν ≠ 0 ∧ (∀ i, x i / ν ∈ R) ∧ ∃ j, x j ≠ 0 ∧ ν / x j ∈ R

structure SubringGeneratesReducedActionData {K : intermediateFieldInProof_5} {A : OverSpecGrpData K} {ι F : Type} [Field F]
    (c : MatrixLinearIndependentCondition A.X ι) (O : Subring K) (π : O)
    (i : K →+* F) (R : Subring F) : Prop where
  sub : ∀ (P Q : AdditiveOverSpecCarrier A i) x y, c.AevalIdentityCondition P.specInProof_2 x →
    c.AevalIdentityCondition Q.specInProof_2 y → GeneratesInProof R x 1 →
    GeneratesInProof R y 1 → ∃ z, c.AevalIdentityCondition (P - Q).specInProof_2 z ∧ GeneratesInProof R z 1
  reduced : ∀ (Φ Ψ : MvPolynomial ι O) n m, Φ.IsHomogeneous n → Ψ.IsHomogeneous (n * m) →
    (∀ (P : AlgebraMapCarrier_2 A) y, c.AevalIdentityCondition P.specInProof_2 y →
      aeval y (map O.subtype (Φ ^ m - C π * Ψ)) = 0) →
    ∀ (P : AdditiveOverSpecCarrier A i) x, c.AevalIdentityCondition P.specInProof_2 x → GeneratesInProof R x 1 →
      eval₂ (i.comp O.subtype) x Φ / i π ∈ R

def CountableIsDomainCondition {K : intermediateFieldInProof_5} {A : OverSpecGrpData K} {ι : Type} (c : MatrixLinearIndependentCondition A.X ι)
    (O : Subring K) (π : O) : Prop :=
  ∀ (F : Type) [Field F] [Algebra K F] [Countable F] [IsDomain (F ⊗[K] AlgebraicClosureCarrier)] (R : Subring F)
    [IsLocalRing R],
    R.comap (algebraMap K F) = O → SubringGeneratesReducedActionData c O π (algebraMap K F) R

def NumberFieldIrreducibleCondition : Prop :=
  ∀ (K : intermediateFieldInProof_5) [NumberField K] (A : OverSpecGrpData K) (w : heightOneSpectrum_2 K) (ι : Type)
  [Fintype ι]
  (c : MatrixLinearIndependentCondition A.X ι) π, Irreducible π → CountableIsDomainCondition c (localRingImpl w).toSubring π → GrpOverCondition_4 A w

def NumberFieldAlgebraicNumbersCondition_9 : Prop :=
  ∀ (K : intermediateFieldInProof_5) [NumberField K] (A : OverSpecGrpData K) (w : heightOneSpectrum_2 K) (E : CharZeroIsAlgClosedCondition_7 w)
  (e : AlgebraicClosureCarrier →+* ℂ)
  (ι : Type) (c : MatrixLinearIndependentCondition A.X ι) π, (∀ (R : Subring ℂ) [IsLocalRing R],
    R.comap e = (abc_and_logarithmicRadicalBound E.e).toSubring →
    SubringGeneratesReducedActionData c (localRingImpl w).toSubring π (e.comp (algebraMap K AlgebraicClosureCarrier)) R) →
      CountableIsDomainCondition c (localRingImpl w).toSubring π

def NumberFieldIsomorphicCondition : Prop :=
  ∀ (K : intermediateFieldInProof_5) [NumberField K] (A B : OverSpecGrpData K) (w : heightOneSpectrum_2 K), IsomorphicImpl A B →
  GrpOverCondition_4 B w → GrpOverCondition_4 A w

section
variable {g h k : ℕ} {Γ : Subgroup (RingAut ℂ)}

def MatrixCondition_35 (Ω : Matrix (Fin g) (Fin g) ℂ) (W : Matrix (Fin h) (Fin h) ℂ)
    (T : FinInProof (Fin g) →ₗ[ℝ] FinInProof (Fin h)) :
    Prop := (∃ M : Matrix _ _ ℂ, ∀ a, explicitBounds_3 W (T a) = M *ᵥ explicitBounds_3 Ω a) ∧ ∀ a, ∃ b,
      T (explicitBounds_6 a) = explicitBounds_6 b

structure SubgroupRingAutMatrixActionData.MatrixMatrixConditionRetractAction (X : SubgroupRingAutMatrixActionData g k Γ) (W : Matrix (Fin h) (Fin h) ℂ)
    (N Q' : FinInProof (Fin g) →ₗ[ℝ] FinInProof (Fin h)) (Q : FinInProof (Fin h) →ₗ[ℝ] FinInProof
      (Fin g)) (q n : ℕ) : Prop where
  pNeEval : IsSymmPosDefCondition W
  mvPolynomialDistinct : MatrixCondition_35 X.Ω W N ∧ MatrixCondition_35 X.Ω W Q' ∧ MatrixCondition_35 W X.Ω Q
  retract : ∀ a, Q (N a) = a
  finrankBound_4 : ∀ l ∈ X.lattice, ∃ m, N (explicitBounds_6 l) = explicitBounds_2 m
  gEqInl : ∀ m, ∃ l ∈ X.lattice, Q (explicitBounds_2 m) = explicitBounds_6 l
  ne_zero : q ≠ 0
  pullback : ∀ a b, explicitBounds (N a) (N b) = q * explicitBounds a b
  adjoint : ∀ a b, explicitBounds (Q' a) b = q * explicitBounds a (Q b)
  square : ∀ a, Q (Q' a) = n • a

def GeneratesIntermediateFieldCondition (r : ℕ) (W : Matrix (Fin h) (Fin h) ℂ) (κ : ℂ) (R : Subring ℂ) : Prop :=
  (r : ℂ)⁻¹ ∈ R ∧ (∀ t : ℚ, expInProof_3 t ∈ R) ∧ ∀ a : ExplicitBoundsCarrier (Fin h),
    GeneratesInProof R (fun b : FactorialCarrier (Fin h) r =>
      κ * expInProof_6 W (explicitBounds_6 (a + explicitBounds_9 b))) 1

def SubgroupRingAutMatrixActionData.IntegralAtImpl (X : SubgroupRingAutMatrixActionData g k Γ) (r : ℕ) (R : Subring ℂ) (F : FinInProof (Fin g) →
    ℂ) : Prop :=
  ∀ (j : ℕ) a, r ^ j • a ∈ X.lattice → F (explicitBounds_6 a) ∈ R

structure SubgroupRingAutMatrixActionData.SubringFormLatticeActionData (X : SubgroupRingAutMatrixActionData g k Γ) (r d : ℕ) (R : Subring ℂ) {ι : Type}
    [Fintype ι]
    (ψ : ι → FinInProof (Fin g) → ℂ) : Prop where
  form : ∀ i, ActionCondition X.Ω X.lattice d (ψ i)
  integral : ∀ i, X.IntegralAtImpl r R (ψ i)
  genInProof : ∀ F, ActionCondition X.Ω X.lattice d F → ∃ c : ι → ℂ, F = ∑ i, c i • ψ i ∧
    (X.IntegralAtImpl r R F → ∀ i, c i ∈ R)

def SubgroupRingAutMatrixActionData.RingAutAlgebraicNumbersCondition (X : SubgroupRingAutMatrixActionData g k Γ) (r : ℕ) (e : AlgebraicClosureCarrier →+* ℂ) {p : ℕ} [Fact p.Prime]
    (ι : AlgebraicClosureCarrier →+* PadicAlgCl p) : Prop :=
      ∀ (σ : Γ) (s : RingAut AlgebraicClosureCarrier), (∀ z, σ.1 (e z) = e (s z)) → ExplicitBoundsDimConditionCondition ι 1 s →
      ∀ (j : ℕ) y, r ^ j • y = 0 → X.action σ y = y

def SubgroupRingAutMatrixActionData.AlgebraicNumbersActionCondition (X : SubgroupRingAutMatrixActionData g k Γ) (e : AlgebraicClosureCarrier →+* ℂ) : Prop :=
  ∀ n : ℕ, n ≠ 0 → ∃ S : Finset AlgebraicClosureCarrier, ∀ σ : Γ,
  (∀ z ∈ S, σ.1 (e z) = e z) → ∀ y, n • y = 0 → X.action σ y = y

end

def MatrixSubringCondition_11 (r : ℕ) : Prop :=
  ∀ g h k Γ (X : SubgroupRingAutMatrixActionData g k Γ) (W : Matrix (Fin h) (Fin h) ℂ) N Q' Q q n κ
  (R₀ R : Subring ℂ) [IsLocalRing R] (m : ℕ) (ψ : Fin m → FinInProof (Fin g) → ℂ),
    X.MatrixMatrixConditionRetractAction W N Q' Q q n →
  GeneratesIntermediateFieldCondition r W κ R₀ → R₀ ≤ R → X.SubringFormLatticeActionData r ((16 * r ^ 2 * q) ^ 2) R₀ ψ → ∀ a μ,
    GeneratesInProof R (ψ · a) μ →
    (∀ b ν, GeneratesInProof R (ψ · b) ν → ∃ ξ, GeneratesInProof R (ψ · (a - b)) ξ) ∧ ∀ d F,
      ActionCondition X.Ω X.lattice (d * (16 * r ^ 2 * q) ^ 2) F → X.IntegralAtImpl r R₀ F → F a / μ ^ d ∈ R

def NumberFieldAlgebraicNumbersCondition_7 (r : ℕ) : Prop := ∀ (K : intermediateFieldInProof_5) [NumberField K] (e : AlgebraicClosureCarrier →+* ℂ) g k
  (X : SubgroupRingAutMatrixActionData g k (subgroupRingAut_2 (e '' K))) (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosureCarrier →+* PadicAlgCl p),
    ¬ p ∣ r →
  X.RingAutAlgebraicNumbersCondition r e ι → X.AlgebraicNumbersActionCondition e →
  ∃ (W : Matrix (Fin (8 * g)) _ ℂ) (N Q' Q q n κ : _), X.MatrixMatrixConditionRetractAction W N Q' Q q n ∧
    GeneratesIntermediateFieldCondition r W κ ((abc_and_logarithmicRadicalBound ι).toSubring.map e)

def NumberFieldAlgebraicNumbersCondition_11 : Prop :=
  ∀ (K : intermediateFieldInProof_5) [NumberField K] (e : AlgebraicClosureCarrier →+* ℂ) g k
  (X : SubgroupRingAutMatrixActionData g k (subgroupRingAut_2 (e '' K)))
  (w : heightOneSpectrum_2 K) (E : CharZeroIsAlgClosedCondition_7 w) (r s : ℕ) (π : (localRingImpl w).toSubring), 2 ≤ r → s ≠ 0 →
    Even s → Irreducible π →
  X.RingAutAlgebraicNumbersCondition r e E.e → X.AlgebraicNumbersActionCondition e →
  (∃ κ ≠ 0, ∀ a, κ * expInProof_6 X.Ω (explicitBounds_6 a) ∈ (abc_and_logarithmicRadicalBound E.e).toSubring.map e) →
  (∃ (m : ℕ) (ψ : Fin m → FinInProof (Fin g) → ℂ),
    X.SubringFormLatticeActionData r (s ^ 2) ((abc_and_logarithmicRadicalBound E.e).toSubring.map e) ψ ∧
    ∀ σ i, ActionCondition_2 σ.1 (X.action σ) (ψ i) (ψ i)) ∧ ∀ d F, Even d →
      ActionCondition X.Ω X.lattice d F →
      (∀ σ, ActionCondition_2 σ.1 (X.action σ) F F) → ∀ (j : ℕ) a, r ^ j • a ∈ X.lattice → ∀ z,
        F (explicitBounds_6 a) = e z →
        ‖E.e z‖ < 1 → F (explicitBounds_6 a) / e (π : K) ∈ (abc_and_logarithmicRadicalBound E.e).toSubring.map e

def NumberFieldAlgebraicNumbersCondition_12 (r : ℕ) : Prop := ∀ (K : intermediateFieldInProof_5) [NumberField K] (e : AlgebraicClosureCarrier →+* ℂ) g k
  (X : SubgroupRingAutMatrixActionData g k (subgroupRingAut_2 (e '' K))) (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosureCarrier →+* PadicAlgCl p),
    ¬ p ∣ r →
  X.RingAutAlgebraicNumbersCondition r e ι → X.AlgebraicNumbersActionCondition e → ∃ κ, GeneratesIntermediateFieldCondition r X.Ω κ ((abc_and_logarithmicRadicalBound ι).toSubring.map e)

def NumberFieldAlgebraicNumbersCondition_8 : Prop :=
  ∀ (K : intermediateFieldInProof_5) [NumberField K] (A : OverSpecGrpData K) (e : AlgebraicClosureCarrier →+* ℂ),
  ∃ (k : ℕ) (X : SubgroupRingAutMatrixActionData (topologicalKrullDimUnbotD A) k (subgroupRingAut_2 (e '' K))), X.AlgebraicNumbersActionCondition e ∧
    (∀ (w : heightOneSpectrum_2 K) (E : CharZeroIsAlgClosedCondition_7 w) (r : ℕ), r.Prime → r ≠ E.p → RangePointsCondition A w →
      X.RingAutAlgebraicNumbersCondition r e E.e) ∧
    ∀ (s m : ℕ) (ψ : Fin m → FinInProof (Fin (topologicalKrullDimUnbotD A)) → ℂ), s ≠ 0 → 16 ∣ s →
      (∀ i, ActionCondition X.Ω X.lattice (s ^ 2) (ψ i)) →
      (∀ F, ActionCondition X.Ω X.lattice (s ^ 2) F → F ∈ Submodule.span ℂ (Set.range ψ)) →
      (∀ σ i, ActionCondition_2 σ.1 (X.action σ) (ψ i) (ψ i)) →
      ∃ (B : OverSpecGrpData K) (c : MatrixLinearIndependentCondition B.X (Fin m))
        (u : FinInProof (Fin (topologicalKrullDimUnbotD A)) →+ AdditiveOverSpecCarrier B (e.comp (algebraMap K AlgebraicClosureCarrier))),
        IsomorphicImpl A B ∧ Function.Surjective u ∧ ∀ a, c.AevalIdentityCondition (u a).specInProof_2 (ψ · a)

end ExplicitAbelianVarieties
