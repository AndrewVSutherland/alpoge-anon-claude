module
public import P.SmallPlaneModels.SectionLatticeNorms.SizeSizeZero
public import P.SmallPlaneModels.AdmissibleFamilies.AdmissibleSizeLe

@[expose] public section

noncomputable section

namespace Arithmetic.CurveReduction
open NumberField Polynomial AlgebraicFunctionFields.V FunctionFieldDifferentials
open scoped Polynomial.Bivariate

def SizeMaxSizeCondition (F : Type) [Field F] [NumberField F] {K : Type} [Field K] [Algebra F K] (J : ℝ) (x y : K)
    (n : ℕ) (w : K) : Prop :=
  ∃ P Q : F[X][Y], (sizeMax F J).finsuppEqAdd.size P ≤ n ∧ (sizeMax F J).finsuppEqAdd.size Q ≤ n ∧
    aevalAeval x y Q ≠ 0 ∧ w * aevalAeval x y Q = aevalAeval x y P

structure BaseRedAlgebraMapOnFunData.MemBijectiveKerSmallAevalAevalData {g d c : ℕ} (X : BaseRedAlgebraMapOnFunData g d) (J : ℝ) (e : Fin (corollariesLogCotangent g d) → X.K)
    (la : Fin 3 → Fin (corollariesLogCotangent g d) → Fin (c + 1)) (k n : ℕ) (t : X.K) : Prop where
  mem : t ∈ X.bijectiveKer k
  small : SizeMaxSizeCondition X.F J (arithmeticInProof_6 (arithmeticInProof_11 e la)) (arithmeticInProof_10 (arithmeticInProof_11 e la)) n
    (t / derivationRatFunc X.F X.x (arithmeticInProof_6 (arithmeticInProof_11 e la)) ^ k)

variable {s : BasisBranchData} {d : ℕ} {Ω Ω' : Type}

structure SizeLeSizeAdmissibleAdmissibleData.SizePolyCentreClassesData (V : SizeLeSizeAdmissibleAdmissibleData s d Ω) (n : ℕ) : Prop where
  poly : ∀ o, (sizeMax (V.X o).F (V.J o)).starRingEndEqPadicAlgCl.size (V.C o).π ≤ n
  value : ∀ o a, (sizeMax (V.X o).F (V.J o)).size ((V.C o).a a) ≤ n

structure LamLogCardBoundAdmissibleData.SizePolyCentreClassesData {hT : LogConditionLeafData} (V : LamLogCardBoundAdmissibleData hT s d Ω) (n : ℕ) : Prop where
  aevalAevalInProof : V.toSizeLeSizeAdmissibleAdmissibleData.SizePolyCentreClassesData n
  basis : ∀ o a, (V.X o).MemBijectiveKerSmallAevalAevalData (V.J o) (V.e o) (V.normLePow s.σ.chartSize) a.1.1 n (V.f o a)
  logInProof : V.logInProof ≤ n
  cardBound : V.cardBound ≤ n

variable {m n : ℕ}

theorem SizeMaxSizeCondition.mono {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [Algebra F K] {J : ℝ}
    {x y w : K} (h : SizeMaxSizeCondition F J x y m w) (hm : m ≤ n) : SizeMaxSizeCondition F J x y n w :=
  let ⟨P, Q, hP, hQ, h⟩ := h
  ⟨P, Q, hP.trans hm, hQ.trans hm, h⟩

theorem BaseRedAlgebraMapOnFunData.MemBijectiveKerSmallAevalAevalData.mono {g c k : ℕ} {X : BaseRedAlgebraMapOnFunData g d} {J : ℝ} {e : Fin (corollariesLogCotangent g d) → X.K}
    {la : Fin 3 → Fin (corollariesLogCotangent g d) → Fin (c + 1)} {t : X.K} (h : X.MemBijectiveKerSmallAevalAevalData J e la k m t) (hm : m ≤ n) :
    X.MemBijectiveKerSmallAevalAevalData J e la k n t :=
  ⟨h.mem, h.small.mono hm⟩

theorem SizeLeSizeAdmissibleAdmissibleData.SizePolyCentreClassesData.mono {V : SizeLeSizeAdmissibleAdmissibleData s d Ω} (h : V.SizePolyCentreClassesData m) (hm : m ≤ n) : V.SizePolyCentreClassesData n :=
  ⟨fun o => (h.poly o).trans hm, fun o a => (h.value o a).trans hm⟩

theorem LamLogCardBoundAdmissibleData.SizePolyCentreClassesData.mono {hT : LogConditionLeafData} {V : LamLogCardBoundAdmissibleData hT s d Ω} (h : V.SizePolyCentreClassesData m) (hm : m ≤ n) :
    V.SizePolyCentreClassesData n :=
  ⟨h.aevalAevalInProof.mono hm, fun o a => (h.basis o a).mono hm, h.logInProof.trans hm, h.cardBound.trans (Nat.cast_le.2 hm)⟩

def SizeCondition_3 (Γ : ℕ → ℕ) : Prop :=
  ∀ g d m b : ℕ, 2 ≤ g → 0 < m → g ≤ b → d ≤ b → m ≤ b → ∀ X : BaseRedAlgebraMapOnFunData g d, X.AsIdealCondition_2 (laInProof g) →
    ∀ (J : ℝ) (e : Fin (corollariesLogCotangent g d) → X.K), X.SubmoduleReductionData J e → Γ b * X.size ≤ J → X.GeneratesIntermediateFieldCondition (J / m)

end Arithmetic.CurveReduction
