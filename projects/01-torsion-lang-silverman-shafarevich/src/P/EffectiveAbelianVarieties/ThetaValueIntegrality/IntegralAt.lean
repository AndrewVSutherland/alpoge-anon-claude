import P.EffectiveAbelianVarieties.ThetaValueIntegrality.LocalRing
import P.EffectiveAbelianVarieties.CoordinateChartHeights.ValuationCondition
import P.EffectiveAbelianVarieties.RiemannForms.ComputableNumberFieldCondition
import P.EffectiveAbelianVarieties.RationalPeriodLattices.Submodule

namespace ExplicitAbelianVarieties

open GaloisIsCommMonObjOfIsProperOfTheory NumberField CategoryTheory AlgebraicGeometry MvPolynomial ThetaCharacteristics.K ChartsAndUniformization Matrix TensorProduct

def GrpOverCondition_4 {K : snocLast} [NumberField K] (A : OverSpecGrpGaloisData K) (w : MatrixSubmoduleArithmeticAction K) : Prop :=
  ∃ G : Grp (Over (Spec (.of (localRingImpl w)))), IsProper G.X.hom ∧ Smooth G.X.hom ∧
    Nonempty (Grp.mk A.X ≅ (Over.pullback (specMapImpl (localRingImpl w).subtype)).mapGrp.obj G)

def NumberFieldCondition_26 (S : ℕ → Prop) : Prop := ∀ (K : snocLast) [NumberField K] (A : OverSpecGrpGaloisData K) (w : MatrixSubmoduleArithmeticAction K) (E : RankMatrixCondition w),
  S E.p → MvPolynomialSubtypeCondition A w → GrpOverCondition_4 A w

def GeneratesInProof {F ι : Type} [Field F] (R : Subring F) (x : ι → F) (ν : F) : Prop :=
  ν ≠ 0 ∧ (∀ i, x i / ν ∈ R) ∧ ∃ j, x j ≠ 0 ∧ ν / x j ∈ R

structure SubringGeneratesReducedActionData {K : snocLast} {A : OverSpecGrpGaloisData K} {ι F : Type} [Field F] (c : MatrixLinearIndependentCondition A.X ι) (O : Subring K) (π : O)
    (i : K →+* F) (R : Subring F) : Prop where
  sub : ∀ (P Q : Pt A i) x y, c.AevalIdentityCondition P.xIdentity_2 x → c.AevalIdentityCondition Q.xIdentity_2 y → GeneratesInProof R x 1 →
    GeneratesInProof R y 1 → ∃ z, c.AevalIdentityCondition (P - Q).xIdentity_2 z ∧ GeneratesInProof R z 1
  reduced : ∀ (Φ Ψ : MvPolynomial ι O) n m, Φ.IsHomogeneous n → Ψ.IsHomogeneous (n * m) →
    (∀ (P : MatrixMvPolynomialMatrixZeroLocus A) y, c.AevalIdentityCondition P.xIdentity_2 y → aeval y (map O.subtype (Φ ^ m - C π * Ψ)) = 0) →
    ∀ (P : Pt A i) x, c.AevalIdentityCondition P.xIdentity_2 x → GeneratesInProof R x 1 → eval₂ (i.comp O.subtype) x Φ / i π ∈ R

def CountableIsDomainCondition {K : snocLast} {A : OverSpecGrpGaloisData K} {ι : Type} (c : MatrixLinearIndependentCondition A.X ι) (O : Subring K) (π : O) : Prop :=
  ∀ (F : Type) [Field F] [Algebra K F] [Countable F] [IsDomain (F ⊗[K] AlgebraicNumbers)] (R : Subring F) [IsLocalRing R],
    R.comap (algebraMap K F) = O → SubringGeneratesReducedActionData c O π (algebraMap K F) R

def NumberFieldIrreducibleCondition : Prop := ∀ (K : snocLast) [NumberField K] (A : OverSpecGrpGaloisData K) (w : MatrixSubmoduleArithmeticAction K) (ι : Type) [Fintype ι]
  (c : MatrixLinearIndependentCondition A.X ι) π, Irreducible π → CountableIsDomainCondition c (localRingImpl w).toSubring π → GrpOverCondition_4 A w

def NumberFieldAlgebraicNumbersCondition_9 : Prop := ∀ (K : snocLast) [NumberField K] (A : OverSpecGrpGaloisData K) (w : MatrixSubmoduleArithmeticAction K) (E : RankMatrixCondition w) (e : AlgebraicNumbers →+* ℂ)
  (ι : Type) (c : MatrixLinearIndependentCondition A.X ι) π, (∀ (R : Subring ℂ) [IsLocalRing R], R.comap e = (abc_and_logarithmicRadicalBound E.e).toSubring →
    SubringGeneratesReducedActionData c (localRingImpl w).toSubring π (e.comp (algebraMap K AlgebraicNumbers)) R) → CountableIsDomainCondition c (localRingImpl w).toSubring π

def NumberFieldIsomorphicCondition : Prop := ∀ (K : snocLast) [NumberField K] (A B : OverSpecGrpGaloisData K) (w : MatrixSubmoduleArithmeticAction K), IsomorphicImpl A B →
  GrpOverCondition_4 B w → GrpOverCondition_4 A w

section
variable {g h k : ℕ} {Γ : Subgroup (RingAut ℂ)}

def MatrixCondition_35 (Ω : Matrix (Fin g) (Fin g) ℂ) (W : Matrix (Fin h) (Fin h) ℂ) (T : V (Fin g) →ₗ[ℝ] V (Fin h)) :
    Prop := (∃ M : Matrix _ _ ℂ, ∀ a, mapsToIdentity W (T a) = M *ᵥ mapsToIdentity Ω a) ∧ ∀ a, ∃ b, T (existsEncArr a) = existsEncArr b

structure SubgroupRingAutMatrixActionData.MatrixMatrixConditionRetractAction (X : SubgroupRingAutMatrixActionData g k Γ) (W : Matrix (Fin h) (Fin h) ℂ)
    (N Q' : V (Fin g) →ₗ[ℝ] V (Fin h)) (Q : V (Fin h) →ₗ[ℝ] V (Fin g)) (q n : ℕ) : Prop where
  pNeEval : subringMvPolynomial W
  mvPolynomialDistinct : MatrixCondition_35 X.Ω W N ∧ MatrixCondition_35 X.Ω W Q' ∧ MatrixCondition_35 W X.Ω Q
  retract : ∀ a, Q (N a) = a
  finrankBound_4 : ∀ l ∈ X.lattice, ∃ m, N (existsEncArr l) = weierstrassPIdentity m
  gEqInl : ∀ m, ∃ l ∈ X.lattice, Q (weierstrassPIdentity m) = existsEncArr l
  ne_zero : q ≠ 0
  pullback : ∀ a b, sym (N a) (N b) = q * sym a b
  adjoint : ∀ a b, sym (Q' a) b = q * sym a (Q b)
  square : ∀ a, Q (Q' a) = n • a

def GeneratesIntermediateFieldCondition (r : ℕ) (W : Matrix (Fin h) (Fin h) ℂ) (κ : ℂ) (R : Subring ℂ) : Prop :=
  (r : ℂ)⁻¹ ∈ R ∧ (∀ t : ℚ, ex t ∈ R) ∧ ∀ a : ZmultiplesCarrier (Fin h),
    GeneratesInProof R (fun b : toLexInProof (Fin h) r => κ * intermediateFieldInProof W (existsEncArr (a + natDegreeEqEval b))) 1

def SubgroupRingAutMatrixActionData.IntegralAtImpl (X : SubgroupRingAutMatrixActionData g k Γ) (r : ℕ) (R : Subring ℂ) (F : V (Fin g) → ℂ) : Prop :=
  ∀ (j : ℕ) a, r ^ j • a ∈ X.lattice → F (existsEncArr a) ∈ R

structure SubgroupRingAutMatrixActionData.SubringFormLatticeActionData (X : SubgroupRingAutMatrixActionData g k Γ) (r d : ℕ) (R : Subring ℂ) {ι : Type} [Fintype ι]
    (ψ : ι → V (Fin g) → ℂ) : Prop where
  form : ∀ i, ActionCondition X.Ω X.lattice d (ψ i)
  integral : ∀ i, X.IntegralAtImpl r R (ψ i)
  genInProof : ∀ F, ActionCondition X.Ω X.lattice d F → ∃ c : ι → ℂ, F = ∑ i, c i • ψ i ∧ (X.IntegralAtImpl r R F → ∀ i, c i ∈ R)

def SubgroupRingAutMatrixActionData.RingAutAlgebraicNumbersCondition (X : SubgroupRingAutMatrixActionData g k Γ) (r : ℕ) (e : AlgebraicNumbers →+* ℂ) {p : ℕ} [Fact p.Prime]
    (ι : AlgebraicNumbers →+* PadicAlgCl p) : Prop := ∀ (σ : Γ) (s : RingAut AlgebraicNumbers), (∀ z, σ.1 (e z) = e (s z)) → SubalgebraMatrixCondition ι 1 s →
      ∀ (j : ℕ) y, r ^ j • y = 0 → X.action σ y = y

def SubgroupRingAutMatrixActionData.AlgebraicNumbersActionCondition (X : SubgroupRingAutMatrixActionData g k Γ) (e : AlgebraicNumbers →+* ℂ) : Prop := ∀ n : ℕ, n ≠ 0 → ∃ S : Finset AlgebraicNumbers, ∀ σ : Γ,
  (∀ z ∈ S, σ.1 (e z) = e z) → ∀ y, n • y = 0 → X.action σ y = y

end

def MatrixSubringCondition_11 (r : ℕ) : Prop := ∀ g h k Γ (X : SubgroupRingAutMatrixActionData g k Γ) (W : Matrix (Fin h) (Fin h) ℂ) N Q' Q q n κ
  (R₀ R : Subring ℂ) [IsLocalRing R] (m : ℕ) (ψ : Fin m → V (Fin g) → ℂ), X.MatrixMatrixConditionRetractAction W N Q' Q q n →
  GeneratesIntermediateFieldCondition r W κ R₀ → R₀ ≤ R → X.SubringFormLatticeActionData r ((16 * r ^ 2 * q) ^ 2) R₀ ψ → ∀ a μ, GeneratesInProof R (ψ · a) μ →
    (∀ b ν, GeneratesInProof R (ψ · b) ν → ∃ ξ, GeneratesInProof R (ψ · (a - b)) ξ) ∧ ∀ d F,
      ActionCondition X.Ω X.lattice (d * (16 * r ^ 2 * q) ^ 2) F → X.IntegralAtImpl r R₀ F → F a / μ ^ d ∈ R

def NumberFieldAlgebraicNumbersCondition_7 (r : ℕ) : Prop := ∀ (K : snocLast) [NumberField K] (e : AlgebraicNumbers →+* ℂ) g k
  (X : SubgroupRingAutMatrixActionData g k (submoduleMatrix_2 (e '' K))) (p : ℕ) [Fact p.Prime] (ι : AlgebraicNumbers →+* PadicAlgCl p), ¬ p ∣ r →
  X.RingAutAlgebraicNumbersCondition r e ι → X.AlgebraicNumbersActionCondition e →
  ∃ (W : Matrix (Fin (8 * g)) _ ℂ) (N Q' Q q n κ : _), X.MatrixMatrixConditionRetractAction W N Q' Q q n ∧
    GeneratesIntermediateFieldCondition r W κ ((abc_and_logarithmicRadicalBound ι).toSubring.map e)

def NumberFieldAlgebraicNumbersCondition_11 : Prop := ∀ (K : snocLast) [NumberField K] (e : AlgebraicNumbers →+* ℂ) g k (X : SubgroupRingAutMatrixActionData g k (submoduleMatrix_2 (e '' K)))
  (w : MatrixSubmoduleArithmeticAction K) (E : RankMatrixCondition w) (r s : ℕ) (π : (localRingImpl w).toSubring), 2 ≤ r → s ≠ 0 → Even s → Irreducible π →
  X.RingAutAlgebraicNumbersCondition r e E.e → X.AlgebraicNumbersActionCondition e →
  (∃ κ ≠ 0, ∀ a, κ * intermediateFieldInProof X.Ω (existsEncArr a) ∈ (abc_and_logarithmicRadicalBound E.e).toSubring.map e) →
  (∃ (m : ℕ) (ψ : Fin m → V (Fin g) → ℂ), X.SubringFormLatticeActionData r (s ^ 2) ((abc_and_logarithmicRadicalBound E.e).toSubring.map e) ψ ∧
    ∀ σ i, ActionCondition_2 σ.1 (X.action σ) (ψ i) (ψ i)) ∧ ∀ d F, Even d → ActionCondition X.Ω X.lattice d F →
      (∀ σ, ActionCondition_2 σ.1 (X.action σ) F F) → ∀ (j : ℕ) a, r ^ j • a ∈ X.lattice → ∀ z, F (existsEncArr a) = e z →
        ‖E.e z‖ < 1 → F (existsEncArr a) / e (π : K) ∈ (abc_and_logarithmicRadicalBound E.e).toSubring.map e

def NumberFieldAlgebraicNumbersCondition_12 (r : ℕ) : Prop := ∀ (K : snocLast) [NumberField K] (e : AlgebraicNumbers →+* ℂ) g k
  (X : SubgroupRingAutMatrixActionData g k (submoduleMatrix_2 (e '' K))) (p : ℕ) [Fact p.Prime] (ι : AlgebraicNumbers →+* PadicAlgCl p), ¬ p ∣ r →
  X.RingAutAlgebraicNumbersCondition r e ι → X.AlgebraicNumbersActionCondition e → ∃ κ, GeneratesIntermediateFieldCondition r X.Ω κ ((abc_and_logarithmicRadicalBound ι).toSubring.map e)

def NumberFieldAlgebraicNumbersCondition_8 : Prop := ∀ (K : snocLast) [NumberField K] (A : OverSpecGrpGaloisData K) (e : AlgebraicNumbers →+* ℂ),
  ∃ (k : ℕ) (X : SubgroupRingAutMatrixActionData (dim A) k (submoduleMatrix_2 (e '' K))), X.AlgebraicNumbersActionCondition e ∧
    (∀ (w : MatrixSubmoduleArithmeticAction K) (E : RankMatrixCondition w) (r : ℕ), r.Prime → r ≠ E.p → MvPolynomialSubtypeCondition A w → X.RingAutAlgebraicNumbersCondition r e E.e) ∧
    ∀ (s m : ℕ) (ψ : Fin m → V (Fin (dim A)) → ℂ), s ≠ 0 → 16 ∣ s → (∀ i, ActionCondition X.Ω X.lattice (s ^ 2) (ψ i)) →
      (∀ F, ActionCondition X.Ω X.lattice (s ^ 2) F → F ∈ Submodule.span ℂ (Set.range ψ)) →
      (∀ σ i, ActionCondition_2 σ.1 (X.action σ) (ψ i) (ψ i)) →
      ∃ (B : OverSpecGrpGaloisData K) (c : MatrixLinearIndependentCondition B.X (Fin m)) (u : V (Fin (dim A)) →+ Pt B (e.comp (algebraMap K AlgebraicNumbers))),
        IsomorphicImpl A B ∧ Function.Surjective u ∧ ∀ a, c.AevalIdentityCondition (u a).xIdentity_2 (ψ · a)

end ExplicitAbelianVarieties
