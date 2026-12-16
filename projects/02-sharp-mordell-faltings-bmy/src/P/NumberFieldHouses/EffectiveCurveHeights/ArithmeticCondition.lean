import P.NumberFieldHouses.EffectiveCurveHeights.DerivativeAdjoinRoot

noncomputable section
namespace Arithmetic.D
open NumberField Polynomial ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

def supportCoeffAbcStatement {F : Type} [Field F] [NumberField F] (G : (subringInProof_4 F)[X]) (α β : F) (lam : subringInProof_4 F) : ℝ :=
  1 + supportCoeff_3 G + AbcStatement.ht α + AbcStatement.ht β + hP lam + Real.log |(discr F : ℝ)|

abbrev subringInProof_40 {F : Type} [Field F] [NumberField F] (matrixSubmoduleZMod : (MvPolynomial (Fin 2) (𝓞 F))[X]) : (subringInProof_4 F)[X] :=
  matrixSubmoduleZMod.map (MvPolynomial.map (algebraMap (𝓞 F) F))

abbrev subringSubfield {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (PrimeFieldClosure p))
    (matrixSubmoduleZMod : (MvPolynomial (Fin 2) (𝓞 F))[X]) : (subringInProof_4 (PrimeFieldClosure p))[X] :=
  (matrixSubmoduleZMod.map (MvPolynomial.map σ)).map (MvPolynomial.map isReducedIdeal)

def NumberFieldFinrankCondition_57 (c1 : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (G : (subringInProof_4 F)[X]) (α β : F) (lam : subringInProof_4 F), DataImpl a N G α β lam →
  ∀ s t : F, G.eval₂ (MvPolynomial.eval ![1, t]) s = 0 →
    1 ≤ d ∧ 1 ≤ supportCoeffAbcStatement G α β lam ∧ 1 + Real.log |(discr F : ℝ)| ≤ supportCoeffAbcStatement G α β lam ∧
    (AbcStatement.ht t ≤ c1 a N d * supportCoeffAbcStatement G α β lam ∨
     ∃ (matrixSubmoduleZMod : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α₁ β₁ : 𝓞 F) (mvPolynomialInProof_1024 : MvPolynomial (Fin 2) (𝓞 F)) (m0 : 𝓞 F)
       (z : Fin 5 → 𝓞 F),
      MvPolynomialMonicMonicWittVectorData a N matrixSubmoduleZMod ∧ DataImpl a N (subringInProof_40 matrixSubmoduleZMod) (α₁ : F) (β₁ : F) (mvPolynomialInProof_1024.map (algebraMap (𝓞 F) F)) ∧
      (∀ i m, Real.log (max 1 (house (((matrixSubmoduleZMod.coeff i).coeff m : 𝓞 F) : F))) ≤ c1 a N d * supportCoeffAbcStatement G α β lam) ∧
      Real.log (max 1 (house ((α₁ : 𝓞 F) : F))) ≤ c1 a N d * supportCoeffAbcStatement G α β lam ∧
      Real.log (max 1 (house ((β₁ : 𝓞 F) : F))) ≤ c1 a N d * supportCoeffAbcStatement G α β lam ∧
      (∀ m, Real.log (max 1 (house ((mvPolynomialInProof_1024.coeff m : 𝓞 F) : F))) ≤ c1 a N d * supportCoeffAbcStatement G α β lam) ∧
      Real.log (max 1 (house ((m0 : 𝓞 F) : F))) ≤ c1 a N d * supportCoeffAbcStatement G α β lam ∧
      (∀ i, (matrixZMod matrixSubmoduleZMod m0 i).totalDegree ≤ primeWittVector a N d ∧
        (∀ m, Real.log (max 1 (house (((matrixZMod matrixSubmoduleZMod m0 i).coeff m : 𝓞 F) : F))) ≤ c1 a N d * supportCoeffAbcStatement G α β lam) ∧
        MvPolynomial.eval z (matrixZMod matrixSubmoduleZMod m0 i) = 0) ∧
      (∀ l, Real.log (max 1 (house ((z l : 𝓞 F) : F))) ≤ wt a l * (AbcStatement.ht t + c1 a N d * supportCoeffAbcStatement G α β lam)) ∧
      (d : ℝ) * (AbcStatement.ht t - c1 a N d * supportCoeffAbcStatement G α β lam) ≤ intLogHeight (Algebra.norm ℤ (z 0)) ∧
      intLogHeight (Algebra.norm ℤ (z 0)) ≤ (d : ℝ) * (AbcStatement.ht t + c1 a N d * supportCoeffAbcStatement G α β lam) ∧
      m0 ≠ 0 ∧ z 0 ≠ 0 ∧
      MvPolynomial.eval ![0, 1] (finrankBound (subringInProof_40 matrixSubmoduleZMod) (derivative (subringInProof_40 matrixSubmoduleZMod))) ≠ 0 ∧
      MvPolynomial.eval ![((z 0 : 𝓞 F) : F), ((z 2 : 𝓞 F) : F)] (finrankBound (subringInProof_40 matrixSubmoduleZMod) (derivative (subringInProof_40 matrixSubmoduleZMod))) ≠ 0)

def NumberFieldFinrankCondition_82 : Prop :=
  ∀ (d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) (𝓞 F)) (l : ℝ), 0 ≤ l →
    (∀ i j, Real.log (max 1 (house ((A i j : 𝓞 F) : F))) ≤ l) →
    ∃ E : ℤ, E ≠ 0 ∧ intLogHeight E ≤ (d : ℝ) * (m + n) * (l + Real.log (m + n + 1)) ∧
      ∀ (K : Type) [Field K] (φ : 𝓞 F →+* K), (E : K) ≠ 0 →
        (A.map (algebraMap (𝓞 F) F)).rank ≤ (A.map φ).rank

def NumberFieldFinrankCondition_212 (c3Impl : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (matrixSubmoduleZMod : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α₁ β₁ : 𝓞 F) (mvPolynomialInProof_1024 : MvPolynomial (Fin 2) (𝓞 F)) (Λ : ℝ), 0 ≤ Λ →
    MvPolynomialMonicMonicWittVectorData a N matrixSubmoduleZMod → DataImpl a N (subringInProof_40 matrixSubmoduleZMod) (α₁ : F) (β₁ : F) (mvPolynomialInProof_1024.map (algebraMap (𝓞 F) F)) →
    MvPolynomial.eval ![0, 1] (finrankBound (subringInProof_40 matrixSubmoduleZMod) (derivative (subringInProof_40 matrixSubmoduleZMod))) ≠ 0 →
    (∀ i m, Real.log (max 1 (house (((matrixSubmoduleZMod.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) →
    Real.log (max 1 (house ((α₁ : 𝓞 F) : F))) ≤ Λ → Real.log (max 1 (house ((β₁ : 𝓞 F) : F))) ≤ Λ →
    (∀ m, Real.log (max 1 (house ((mvPolynomialInProof_1024.coeff m : 𝓞 F) : F))) ≤ Λ) →
    ∃ E : ℤ, E ≠ 0 ∧ intLogHeight E ≤ c3Impl a N d * (1 + Λ) ∧
      ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (PrimeFieldClosure p)), ¬ (p : ℤ) ∣ E → primeWittVector a N d < p →
        SubringLamFormWittVectorData a N (subringSubfield σ matrixSubmoduleZMod) (isReducedIdeal (σ α₁)) (isReducedIdeal (σ β₁)) (mvPolynomialInProof_1024.map (isReducedIdeal.comp σ))

def NumberFieldFinrankCondition_77 (ofNatCond_2 : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (matrixSubmoduleZMod : (MvPolynomial (Fin 2) (𝓞 F))[X]) (m0 : 𝓞 F) (z : Fin 5 → 𝓞 F) (E₃ : ℤ) (Λ L : ℝ), 0 ≤ Λ → 0 ≤ L → E₃ ≠ 0 →
    MvPolynomialMonicMonicWittVectorData a N matrixSubmoduleZMod → (∀ i m, Real.log (max 1 (house (((matrixSubmoduleZMod.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) →
    Real.log (max 1 (house ((m0 : 𝓞 F) : F))) ≤ Λ →
    Real.log (max 1 (house ((z 0 : 𝓞 F) : F))) ≤ L → Real.log (max 1 (house ((z 2 : 𝓞 F) : F))) ≤ L →
    m0 ≠ 0 → z 0 ≠ 0 →
    MvPolynomial.eval ![0, 1] (finrankBound (subringInProof_40 matrixSubmoduleZMod) (derivative (subringInProof_40 matrixSubmoduleZMod))) ≠ 0 →
    MvPolynomial.eval ![((z 0 : 𝓞 F) : F), ((z 2 : 𝓞 F) : F)] (finrankBound (subringInProof_40 matrixSubmoduleZMod) (derivative (subringInProof_40 matrixSubmoduleZMod))) ≠ 0 →
    (∀ q, MvPolynomial.eval z (matrixZMod matrixSubmoduleZMod m0 q) = 0) →
    ∃ E : ℤ, E ≠ 0 ∧ E₃ ∣ E ∧ intLogHeight E ≤ intLogHeight E₃ + ofNatCond_2 a N d * (1 + Λ) + 2 * d * (a * N ^ 2 + 1) * L ∧
      ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (PrimeFieldClosure p)), ¬ (p : ℤ) ∣ E →
        MvPolynomialMonicMonicWittVectorData a N (matrixSubmoduleZMod.map (MvPolynomial.map σ)) ∧
        MvPolynomial.eval ![0, 1] (finrankBound (subringSubfield σ matrixSubmoduleZMod) (derivative (subringSubfield σ matrixSubmoduleZMod))) ≠ 0 ∧
        MvPolynomial.eval ![isReducedIdeal (σ (z 0)), isReducedIdeal (σ (z 2))] (finrankBound (subringSubfield σ matrixSubmoduleZMod) (derivative (subringSubfield σ matrixSubmoduleZMod))) ≠ 0 ∧
        isReducedIdeal (σ (z 0)) ≠ 0 ∧ isReducedIdeal (σ m0) ≠ 0 ∧
        ∀ q, MvPolynomial.eval (fun l => σ (z l)) (matrixZMod (matrixSubmoduleZMod.map (MvPolynomial.map σ)) (σ m0) q) = 0


def mvPolynomialInProof_112 {R : Type} [CommRing R] (G H : (MvPolynomial (Fin 2) R)[X]) : MvPolynomial (Fin 2) R :=
  Algebra.norm (MvPolynomial (Fin 2) R) (AdjoinRoot.mk G H)

def MvPolynomialMonicCondition_3 : Prop :=
  ∀ (R S : Type) [CommRing R] [CommRing S] (φ : R →+* S) (G H : (MvPolynomial (Fin 2) R)[X]), G.Monic →
    MvPolynomial.map φ (mvPolynomialInProof_112 G H) = mvPolynomialInProof_112 (G.map (MvPolynomial.map φ)) (H.map (MvPolynomial.map φ))

def NumberFieldFinrankCondition_35 (cr : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (G H : (MvPolynomial (Fin 2) (𝓞 F))[X]) (L : ℝ), 0 ≤ L → MvPolynomialMonicMonicWittVectorData a N G → H.natDegree ≤ N →
    (∀ i, (H.coeff i).totalDegree ≤ a * N) →
    (∀ i m, Real.log (max 1 (house (((G.coeff i).coeff m : 𝓞 F) : F))) ≤ L) →
    (∀ i m, Real.log (max 1 (house (((H.coeff i).coeff m : 𝓞 F) : F))) ≤ L) →
    ∀ m, Real.log (max 1 (house (((mvPolynomialInProof_112 G H).coeff m : 𝓞 F) : F))) ≤ cr a N d * (1 + L)

def natDegreeLeIffCoeffEqZeroCoeffEq {K : Type} [Field K] (u : K[X][X]) : K[X][X] := ∑ j ∈ u.support, monomial j (derivative (u.coeff j))

def submoduleEqZero_4 {K : Type} [Field K] (G u : K[X][X]) : K[X][X] := derivative G * natDegreeLeIffCoeffEqZeroCoeffEq u - natDegreeLeIffCoeffEqZeroCoeffEq G * derivative u

def IsAlgClosedCharZeroCondition_12 : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K] (G u : K[X][X]), G.Monic → Irreducible G →
    G ∣ derivative G * submoduleEqZero_4 G u - u * submoduleEqZero_4 G (derivative G) → ∃ c : K, G ∣ u - C (C c) * derivative G

def NumberFieldFinrankCondition_113 (ci : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (matrixSubmoduleZMod : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α₁ β₁ : 𝓞 F) (mvPolynomialInProof_1024 : MvPolynomial (Fin 2) (𝓞 F)) (Λ : ℝ), 0 ≤ Λ →
    MvPolynomialMonicMonicWittVectorData a N matrixSubmoduleZMod → DataImpl a N (subringInProof_40 matrixSubmoduleZMod) (α₁ : F) (β₁ : F) (mvPolynomialInProof_1024.map (algebraMap (𝓞 F) F)) →
    MvPolynomial.eval ![0, 1] (finrankBound (subringInProof_40 matrixSubmoduleZMod) (derivative (subringInProof_40 matrixSubmoduleZMod))) ≠ 0 →
    (∀ i m, Real.log (max 1 (house (((matrixSubmoduleZMod.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) →
    ∃ E : ℤ, E ≠ 0 ∧ intLogHeight E ≤ ci a N d * (1 + Λ) ∧
      ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (PrimeFieldClosure p)), ¬ (p : ℤ) ∣ E → primeWittVector a N d < p →
        Irreducible (subringSubfield σ matrixSubmoduleZMod)

def NumberFieldFinrankCondition_160 (cg : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (matrixSubmoduleZMod : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α₁ β₁ : 𝓞 F) (mvPolynomialInProof_1024 : MvPolynomial (Fin 2) (𝓞 F)) (Λ : ℝ), 0 ≤ Λ →
    MvPolynomialMonicMonicWittVectorData a N matrixSubmoduleZMod → DataImpl a N (subringInProof_40 matrixSubmoduleZMod) (α₁ : F) (β₁ : F) (mvPolynomialInProof_1024.map (algebraMap (𝓞 F) F)) →
    MvPolynomial.eval ![0, 1] (finrankBound (subringInProof_40 matrixSubmoduleZMod) (derivative (subringInProof_40 matrixSubmoduleZMod))) ≠ 0 →
    (∀ i m, Real.log (max 1 (house (((matrixSubmoduleZMod.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) →
    Real.log (max 1 (house ((α₁ : 𝓞 F) : F))) ≤ Λ → Real.log (max 1 (house ((β₁ : 𝓞 F) : F))) ≤ Λ →
    (∀ m, Real.log (max 1 (house ((mvPolynomialInProof_1024.coeff m : 𝓞 F) : F))) ≤ Λ) →
    ∃ E : ℤ, E ≠ 0 ∧ intLogHeight E ≤ cg a N d * (1 + Λ) ∧
      ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (PrimeFieldClosure p)), ¬ (p : ℤ) ∣ E → primeWittVector a N d < p →
        ∀ h : subringInProof_4 (PrimeFieldClosure p), h ∣ finrankBound (subringSubfield σ matrixSubmoduleZMod) (derivative (subringSubfield σ matrixSubmoduleZMod)) →
          h ∣ finrankBound (subringSubfield σ matrixSubmoduleZMod) (mvPolynomialLam (subringSubfield σ matrixSubmoduleZMod) (isReducedIdeal (σ α₁)) (isReducedIdeal (σ β₁)) (mvPolynomialInProof_1024.map (isReducedIdeal.comp σ))) →
          h.totalDegree + 2 * N < a * N * (N - 1)

def NumberFieldFinrankCondition_132 (cm : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (G : (subringInProof_4 F)[X]) (α β : F) (lam : subringInProof_4 F), DataImpl a N G α β lam →
  ∀ s t : F, G.eval₂ (MvPolynomial.eval ![1, t]) s = 0 →
    AbcStatement.ht t ≤ cm a N d * supportCoeffAbcStatement G α β lam ∨
    ∃ (matrixSubmoduleZMod : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α₁ β₁ : 𝓞 F) (mvPolynomialInProof_1024 : MvPolynomial (Fin 2) (𝓞 F)) (s' t' : F),
      MvPolynomialMonicMonicWittVectorData a N matrixSubmoduleZMod ∧ DataImpl a N (subringInProof_40 matrixSubmoduleZMod) (α₁ : F) (β₁ : F) (mvPolynomialInProof_1024.map (algebraMap (𝓞 F) F)) ∧
      (∀ i m, Real.log (max 1 (house (((matrixSubmoduleZMod.coeff i).coeff m : 𝓞 F) : F))) ≤ cm a N d * supportCoeffAbcStatement G α β lam) ∧
      Real.log (max 1 (house ((α₁ : 𝓞 F) : F))) ≤ cm a N d * supportCoeffAbcStatement G α β lam ∧
      Real.log (max 1 (house ((β₁ : 𝓞 F) : F))) ≤ cm a N d * supportCoeffAbcStatement G α β lam ∧
      (∀ m, Real.log (max 1 (house ((mvPolynomialInProof_1024.coeff m : 𝓞 F) : F))) ≤ cm a N d * supportCoeffAbcStatement G α β lam) ∧
      MvPolynomial.eval ![0, 1] (finrankBound (subringInProof_40 matrixSubmoduleZMod) (derivative (subringInProof_40 matrixSubmoduleZMod))) ≠ 0 ∧
      MvPolynomial.eval ![1, t'] (finrankBound (subringInProof_40 matrixSubmoduleZMod) (derivative (subringInProof_40 matrixSubmoduleZMod))) ≠ 0 ∧
      (subringInProof_40 matrixSubmoduleZMod).eval₂ (MvPolynomial.eval ![1, t']) s' = 0 ∧
      AbcStatement.ht t ≤ AbcStatement.ht t' + cm a N d * supportCoeffAbcStatement G α β lam ∧
      AbcStatement.ht t' ≤ AbcStatement.ht t + cm a N d * supportCoeffAbcStatement G α β lam ∧
      ∀ w : InfinitePlace F, w t' ≤ 2

def NumberFieldFinrankCondition_70 (isAdicCompleteIdeal : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (matrixSubmoduleZMod : (MvPolynomial (Fin 2) (𝓞 F))[X]) (s' t' : F) (Λ : ℝ), 0 ≤ Λ → 1 ≤ a → 2 ≤ N → MvPolynomialMonicMonicWittVectorData a N matrixSubmoduleZMod →
    (∀ i m, Real.log (max 1 (house (((matrixSubmoduleZMod.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) →
    MvPolynomial.eval ![0, 1] (finrankBound (subringInProof_40 matrixSubmoduleZMod) (derivative (subringInProof_40 matrixSubmoduleZMod))) ≠ 0 →
    MvPolynomial.eval ![1, t'] (finrankBound (subringInProof_40 matrixSubmoduleZMod) (derivative (subringInProof_40 matrixSubmoduleZMod))) ≠ 0 →
    (subringInProof_40 matrixSubmoduleZMod).eval₂ (MvPolynomial.eval ![1, t']) s' = 0 → (∀ w : InfinitePlace F, w t' ≤ 2) →
    ∃ (m0 : 𝓞 F) (z : Fin 5 → 𝓞 F),
      (∀ i, (matrixZMod matrixSubmoduleZMod m0 i).totalDegree ≤ primeWittVector a N d ∧
        (∀ m, Real.log (max 1 (house (((matrixZMod matrixSubmoduleZMod m0 i).coeff m : 𝓞 F) : F))) ≤
          isAdicCompleteIdeal a N d * (1 + Λ + Real.log |(discr F : ℝ)|)) ∧
        MvPolynomial.eval z (matrixZMod matrixSubmoduleZMod m0 i) = 0) ∧
      Real.log (max 1 (house ((m0 : 𝓞 F) : F))) ≤ isAdicCompleteIdeal a N d * (1 + Λ + Real.log |(discr F : ℝ)|) ∧
      (∀ l, Real.log (max 1 (house ((z l : 𝓞 F) : F))) ≤
        wt a l * (AbcStatement.ht t' + isAdicCompleteIdeal a N d * (1 + Λ + Real.log |(discr F : ℝ)|))) ∧
      (d : ℝ) * (AbcStatement.ht t' - isAdicCompleteIdeal a N d * (1 + Λ + Real.log |(discr F : ℝ)|)) ≤ intLogHeight (Algebra.norm ℤ (z 0)) ∧
      intLogHeight (Algebra.norm ℤ (z 0)) ≤ (d : ℝ) * (AbcStatement.ht t' + isAdicCompleteIdeal a N d * (1 + Λ + Real.log |(discr F : ℝ)|)) ∧
      m0 ≠ 0 ∧ z 0 ≠ 0 ∧
      MvPolynomial.eval ![((z 0 : 𝓞 F) : F), ((z 2 : 𝓞 F) : F)] (finrankBound (subringInProof_40 matrixSubmoduleZMod) (derivative (subringInProof_40 matrixSubmoduleZMod))) ≠ 0

def arithmeticInProof_8 (c1 c3Impl ofNatCond_2 : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ := (c1 a N d + 1) * (c3Impl a N d + ofNatCond_2 a N d + 1) * (4 * algebraMapNeZero a N + 4)

def ArithmeticCondition_308 (c1 c3Impl ofNatCond_2 : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d J₀ Q : ℕ), 1 ≤ a → 2 ≤ N → 1 ≤ d → ∀ (X h lx lE : ℝ), 1 ≤ X →
    ((arithmeticInProof_8 c1 c3Impl ofNatCond_2 a N d * (J₀ + Q + 1) : ℕ) : ℝ) * X < h →
    (d : ℝ) * (h - c1 a N d * X) ≤ lx → lx ≤ (d : ℝ) * (h + c1 a N d * X) →
    lE ≤ (c3Impl a N d : ℝ) * (1 + c1 a N d * X) + ofNatCond_2 a N d * (1 + c1 a N d * X) +
      2 * d * (a * N ^ 2 + 1) * (h + c1 a N d * X) →
    0 < (10 * max a d : ℕ) * h ∧ (J₀ : ℝ) ≤ (10 * max a d : ℕ) * h ∧ (Q : ℝ) * X ≤ (10 * max a d : ℕ) * h ∧
    (Q : ℝ) * (c1 a N d * X) ≤ (10 * max a d : ℕ) * h ∧
    0 ≤ (h + c1 a N d * X) / ((10 * max a d : ℕ) * h) ∧
    (h + c1 a N d * X) / ((10 * max a d : ℕ) * h) * ((10 * max a d : ℕ) * h) = h + c1 a N d * X ∧
    (h + c1 a N d * X) / ((10 * max a d : ℕ) * h) ≤ 1 / 5 ∧
    (h + c1 a N d * X) / ((10 * max a d : ℕ) * h) * a ≤ 1 / 5 ∧
    lx ≤ (10 * max a d : ℕ) * h / 5 ∧
    (d * algebraMapNeZero a N * ((h + c1 a N d * X) / ((10 * max a d : ℕ) * h)) : ℝ) + 1 / primeWittVector a N d ≤
      (algebraMapNeZero a N + 1 : ℕ) * (lx / ((10 * max a d : ℕ) * h)) ∧
    lE ≤ primeWittVector a N d * ((10 * max a d : ℕ) * h)


theorem h1H3_2 {cm isAdicCompleteIdeal cr cg ci c1 c3Impl ofNatCond_2 : ℕ → ℕ → ℕ → ℕ} (hm : NumberFieldFinrankCondition_132 cm) (hq : NumberFieldFinrankCondition_70 isAdicCompleteIdeal) (hr : MvPolynomialMonicCondition_3)
    (hs : NumberFieldFinrankCondition_35 cr)
    (h1Impl : NumberFieldFinrankCondition_132 cm → NumberFieldFinrankCondition_70 isAdicCompleteIdeal → NumberFieldFinrankCondition_57 c1) (h2 : NumberFieldFinrankCondition_82) (hk : IsAlgClosedCharZeroCondition_12)
    (hg : NumberFieldFinrankCondition_82 → MvPolynomialMonicCondition_3 → NumberFieldFinrankCondition_35 cr → NumberFieldFinrankCondition_160 cg) (hw : MonicNatDegreeCondition_4)
    (hi : NumberFieldFinrankCondition_82 → MvPolynomialMonicCondition_3 → NumberFieldFinrankCondition_35 cr → IsAlgClosedCharZeroCondition_12 → MonicNatDegreeCondition_4 → NumberFieldFinrankCondition_113 ci)
    (h3Impl : NumberFieldFinrankCondition_160 cg → NumberFieldFinrankCondition_113 ci → NumberFieldFinrankCondition_212 c3Impl) (h4 : ArithmeticCondition_308 c1 c3Impl ofNatCond_2)
    (h5' : MvPolynomialMonicCondition_3 → NumberFieldFinrankCondition_35 cr → NumberFieldFinrankCondition_77 ofNatCond_2) :
    NumberFieldFinrankCondition_56 (arithmeticInProof_8 c1 c3Impl ofNatCond_2) := by
  have h1 := h1Impl hm hq
  have h3 := h3Impl (hg h2 hr hs) (hi h2 hr hs hk hw)
  have h5 := h5' hr hs
  intro a N d J₀ Q F _ _ hd G α β lam hD s t hst hbig
  obtain ⟨hd1Impl, hX1, hXD, hsmImpl⟩ := h1 a N d F hd G α β lam hD s t hst
  have hCardEqBy_7 : ((arithmeticInProof_8 c1 c3Impl ofNatCond_2 a N d * (J₀ + Q + 1) : ℕ) : ℝ) * supportCoeffAbcStatement G α β lam < AbcStatement.ht t := hbig
  have cardInProof_126 : c1 a N d ≤ arithmeticInProof_8 c1 c3Impl ofNatCond_2 a N d * (J₀ + Q + 1) := by
    unfold arithmeticInProof_8
    calc c1 a N d ≤ c1 a N d + 1 := Nat.le_succ _
      _ ≤ (c1 a N d + 1) * ((c3Impl a N d + ofNatCond_2 a N d + 1) * (4 * algebraMapNeZero a N + 4) * (J₀ + Q + 1)) :=
          Nat.le_mul_of_pos_right _ (by positivity)
      _ = _ := by ring
  have hcR : (c1 a N d : ℝ) * supportCoeffAbcStatement G α β lam ≤ ((arithmeticInProof_8 c1 c3Impl ofNatCond_2 a N d * (J₀ + Q + 1) : ℕ) : ℝ) * supportCoeffAbcStatement G α β lam :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast cardInProof_126) (by linarith)
  rcases hsmImpl with finsuppSingle_53 | ⟨matrixSubmoduleZMod, α₁, β₁, mvPolynomialInProof_1024, m0, z, hSubMemIdeal, hstrictPullback, rangeConst, hValueEqZero_28, hSumIdentity_3, hclImpl, hcmImpl, hInrIdentity_3, hz, hlo, hupImpl, hm0, hz0Impl,
    h01Impl, hxz⟩
  · exfalso
    linarith
  have hΛ : 0 ≤ (c1 a N d : ℝ) * supportCoeffAbcStatement G α β lam := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hL : 0 ≤ AbcStatement.ht t + c1 a N d * supportCoeffAbcStatement G α β lam := by linarith
  obtain ⟨E₃, hMap_3, hHstrictPullbackRangeConst, hHstrictPullbackRangeConst_2⟩ := h3 a N d F hd matrixSubmoduleZMod α₁ β₁ mvPolynomialInProof_1024 _ hΛ hSubMemIdeal hstrictPullback h01Impl rangeConst hValueEqZero_28 hSumIdentity_3 hclImpl
  have hLogEqBy_6 : Real.log (max 1 (house ((z 0 : 𝓞 F) : F))) ≤ AbcStatement.ht t + c1 a N d * supportCoeffAbcStatement G α β lam := by
    simpa [wt] using hz 0
  have hLogEqBy_12 : Real.log (max 1 (house ((z 2 : 𝓞 F) : F))) ≤ AbcStatement.ht t + c1 a N d * supportCoeffAbcStatement G α β lam := by
    simpa [wt] using hz 2
  obtain ⟨E, hE0, hRangeConst_3, hLENeZero, hMaxEqBy⟩ := h5 a N d F hd matrixSubmoduleZMod m0 z E₃ _ _ hΛ hL hMap_3 hSubMemIdeal rangeConst hcmImpl hLogEqBy_6 hLogEqBy_12 hm0 hz0Impl h01Impl hxz
    (fun q => (hInrIdentity_3 q).2.2)
  obtain ⟨hIdealEqBy, hJ0Impl, hQLeX, hQc, inlInProof_57, hMulEqDivMulCancel, hLogIdentity_50, valuationInProof_89, hLogLeLx, hCastNonnegIdentity, hHouse_13⟩ :=
    h4 a N d J₀ Q hD.a1 hD.N2 hd1Impl (supportCoeffAbcStatement G α β lam) (AbcStatement.ht t) (intLogHeight (Algebra.norm ℤ (z 0))) (intLogHeight E) hX1 hCardEqBy_7 hlo hupImpl
      (by linarith)
  generalize ((10 * max a d : ℕ) : ℝ) * AbcStatement.ht t = J at *
  generalize (AbcStatement.ht t + c1 a N d * supportCoeffAbcStatement G α β lam) / J = τ at *
  refine ⟨J, matrixSubmoduleZMod, m0, z, τ, E, hJ0Impl, ?_, inlInProof_57, ?_, ?_, hLogLeLx, hCastNonnegIdentity, hE0, hHouse_13, ?_⟩
  · exact le_trans (mul_le_mul_of_nonneg_left hXD (Nat.cast_nonneg Q)) hQLeX
  · intro l
    constructor
    · calc Real.log (max 1 (house ((z l : 𝓞 F) : F))) ≤ wt a l * (AbcStatement.ht t + c1 a N d * supportCoeffAbcStatement G α β lam) := hz l
        _ = _ := by linear_combination (-(wt a l)) * hMulEqDivMulCancel
    · fin_cases l <;> simp [wt] <;> linarith
  · intro i
    refine ⟨(hInrIdentity_3 i).1, fun m => ?_, (hInrIdentity_3 i).2.2⟩
    exact le_trans (mul_le_mul_of_nonneg_left ((hInrIdentity_3 i).2.1 m) (Nat.cast_nonneg Q)) hQc
  · intro p _ σ hPDvdM hkp
    obtain ⟨hFinrankBoundEqNormIdentity, hMapDivIdentity, hSubNeSubNeZero_5, hx', hm', hEvalIdentity_2⟩ := hMaxEqBy p σ hPDvdM
    have hp3 : ¬ (p : ℤ) ∣ E₃ := fun h => hPDvdM (dvd_trans h hRangeConst_3)
    exact ⟨_, _, _, hFinrankBoundEqNormIdentity, hHstrictPullbackRangeConst_2 p σ hp3 hkp, hMapDivIdentity, hSubNeSubNeZero_5, hx', hm', hEvalIdentity_2⟩

end Arithmetic.D
