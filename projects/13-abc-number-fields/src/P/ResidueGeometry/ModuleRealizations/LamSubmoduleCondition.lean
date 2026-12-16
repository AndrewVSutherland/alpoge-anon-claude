import P.ResidueGeometry.ModuleRealizations.ArithmeticAllDegreesFormCondition5
import P.ResidueGeometry.ModuleRealizations.PrimeNeZeroCondition
import P.ResidueGeometry.ModuleRealizations.PrimeSubfieldCondition

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules Arithmetic.AllDegreesForm
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure VectorModPow stableGLModPow basisVec ResidueGaussianGeometry PrimeDigitModel Core)

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} {n : ℕ}

def matrixFinrank (y : WittVectorSubfieldCarrier p) : Matrix Unit Bool (WittVectorSubfieldCarrier p) := Matrix.of fun _ b => if b then y else 1

def submoduleZMod_20 (Z X : MixedSampleSpace → ZMod (p ^ n)) (z : ZMod (p ^ n)) : Bool → MixedSampleSpace → ZMod (p ^ n) :=
  fun b ω => if b then X ω else Z ω + z * X ω

def ZModTorCondition (ξ : SubmoduleZModCarrier W n) (V : Bool → MixedSampleSpace → ZMod (p ^ n))
    (L : ZMod (p ^ n) → MatrixZModCondition W.M) : Prop :=
  ∀ (z : ZMod (p ^ n)) (t : (PrimeFieldClosure p)ˣ) (y : WittVectorSubfieldCarrier p) (a : Unit × Fin n → ℝ≥0),
    AtTopCondition_2 p (fun D => subgroupSub ((L z).tor p D (adjoinRoot D t)) • ξ V (matrixFinrank y) a)
      (ξ V (matrixFinrank ((z.val : WittVectorSubfieldCarrier p) + WittVector.teichmuller p ((t⁻¹ : (PrimeFieldClosure p)ˣ) : PrimeFieldClosure p) *
          (y - (z.val : WittVectorSubfieldCarrier p)))) a)

def ZModMatrixFinrankCondition (ξ : SubmoduleZModCarrier W n) (V : Bool → MixedSampleSpace → ZMod (p ^ n))
    (L : ZMod (p ^ n) → MatrixZModCondition W.M) : Prop :=
  ∀ (w : ZMod (p ^ n)) (t : PrimeFieldClosure p) (y : WittVectorSubfieldCarrier p) (a : Unit × Fin n → ℝ≥0),
    AtTopCondition_2 p (fun D => subgroupSub (torUnits L D w (subfieldInProof_7 D t)) • ξ V (matrixFinrank y) a)
      (ξ V (matrixFinrank (y + WittVector.teichmuller p t * (w.val : WittVectorSubfieldCarrier p))) a)

def GamLamCondition {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) (U : Set ℝ) (lam : ℝ≥0) : Prop :=
  ∀ (o : ℕ) (ξ : SubmoduleZModCarrier W (o + 1)) (ι : ℕ ↪ ℕ) (Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p))
      (X : SubfieldActSubgroupZModModulesData o Ω (weightInner p (gam U) (gam U)))
    (φ : Ω.toSubmoduleSystem.Hom W.M.toSubmoduleSystem) (hφ : FiniteMassSubmoduleSystem.SubAppCondition φ), LamGamCondition S U lam o ξ →
    (∀ N, ModulesCondition N → FiniteMassSubmoduleSystem.mapFiltration φ (hφ Unit) (X.ζ N) = S.wittVectorLow (gam U) lam ι N) → ∀ z : WittVectorSubfieldCarrier p, ∃ c : ℝ,
        ∀ᶠ D in atTop,
      ∀ x : WittVectorSubfieldCarrier p, (WittVector.frobenius)^[D + o] x = z →
        CondSuccCondition (subgroupSub (ofFnTorUnits (fun y => (X.finsuppEqAdd y).map hφ) D x) • ((X.finsuppEqAdd 0).map hφ).up)
          (ξ (submoduleZMod_20 (isHomogeneousIdentity ι (basisVec 0 : VectorModPow p o)) (isHomogeneousIdentity ι (basisVec 1 : VectorModPow p o)) 0) (matrixFinrank z)
              (Pi.single ((), Fin.last o) 1))
          (c / (p : ℝ) ^ D)

end Arithmetic.AllDegreesForm.ModFibreTransportBotData

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules Arithmetic.AllDegreesForm
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure VectorModPow stableGLModPow basisVec ResidueGaussianGeometry PrimeDigitModel Core)

def LamSubmoduleCondition_9 : Prop := PrimeNeZeroCondition_3 fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ) (ho : o < m + 1) (ξ : SubmoduleZModCarrier W (m + 1)) (finiteIndexInProof : SubmoduleZModCarrier W (o + 1)),
      LamGamCondition S U lam m ξ →
    LamGamCondition S U lam o finiteIndexInProof → ∀ {A : Type} [Fintype A] [DecidableEq A]
        (Z : A → MixedSampleSpace → ZMod (p ^ (m + 1)))
      (w : Matrix Unit A (WittVectorSubfieldCarrier p)), IsUniformLocal (fun ω α => Z α ω) → OrthonormalCondition w →
      (∀ k, ∃ r : ℤ, (p : WittVectorSubfieldCarrier p) ^ (o + 1) ∣ w () k - r) →
      finiteIndexInProof (fun α ω => ResidueGeometry.lowDigits p (o + 1) (Z α ω)) w (Pi.single ((), Fin.last o) 1) =
        ξ Z w (Pi.single ((), ⟨o, ho⟩) 1)

def LamSubfieldCondition_4 : Prop := PrimeNeZeroCondition_3 fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ), o < m + 1 → ∀ (ι : ℕ ↪ ℕ) (c : ℕ) (t : (PrimeFieldClosure p)ˣ) (Za : MixedSampleSpace → ZMod (p ^ (m + 1)))
      (N N' : MatrixZModCondition W.M), c ≤ o →
    (fun ω => ResidueGeometry.lowDigits p (o + 1) (Za ω)) = isHomogeneousIdentity ι (basisVec 0 : VectorModPow p o) →
    IsUniformLocal (fun ω b => submoduleZMod_20 Za (isHomogeneousIdentity ι (basisVec 1 : VectorModPow p m)) 0 b ω) →
    N.up = S.wittVectorLow (gam U) lam ι (aevalIdentity_2 (basisVec 1 : VectorModPow p m)) → N.totalDegreeIffEval =
        S.wittVectorLow (gam U) lam ι (hyp (1 : stableGLModPow p m) 1) →
    N'.up = S.wittVectorLow (gam U) lam ι (aevalIdentity_2 (basisVec 0 : VectorModPow p o)) → N'.totalDegreeIffEval =
        S.wittVectorLow (gam U) lam ι (hyp (1 : stableGLModPow p o) 0) →
    ∃ C : ℝ, ∀ᶠ D in atTop,
      CondSuccCondition (subgroupSub (N'.tor p D (adjoinRoot D t⁻¹)) •
          S.G (gam U) (o + 1) (o + 1) (fun ω =>
              ResidueGeometry.lowDigits p (o + 1) (Za ω + (p : ZMod (p ^ (m + 1))) ^ c *
            isHomogeneousIdentity ι (basisVec 1 : VectorModPow p m) ω)))
        (subgroupSub (N.tor p D (adjoinRoot D t)) •
          S.G (gam U) (o + 1) (o + 1) (fun ω =>
              ResidueGeometry.lowDigits p (o + 1) (Za ω + (p : ZMod (p ^ (m + 1))) ^ c *
            isHomogeneousIdentity ι (basisVec 1 : VectorModPow p m) ω)))
        (C / (p : ℝ) ^ D)

end Arithmetic.AllDegreesForm.ModFibreTransportBotData

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules Arithmetic.AllDegreesForm
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure VectorModPow stableGLModPow basisVec ResidueGaussianGeometry PrimeDigitModel Core)

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} {n : ℕ}

def matrixInProof_289 {A : Type} (r : A → WittVectorSubfieldCarrier p) : Matrix Unit A (WittVectorSubfieldCarrier p) := Matrix.of fun _ => r

def singleWittVector {A L : Type} [Fintype L] [DecidableEq A] (k : L → A) (c : L → ℕ) (t : L → PrimeFieldClosure p) : A →
    WittVectorSubfieldCarrier p :=
  ∑ l, Pi.single (k l) ((p : WittVectorSubfieldCarrier p) ^ c l * WittVector.teichmuller p (t l))

def elimMatrix_3 (ξ : SubmoduleZModCarrier W n) {A L N : Type} [Fintype A] [Fintype L] [Fintype N] [DecidableEq A]
    [DecidableEq L]
    [DecidableEq N] (Z : A → MixedSampleSpace → ZMod (p ^ n)) (V : N × L → MixedSampleSpace → ZMod (p ^ n)) (k : L → A)
        (c : L → ℕ)
    (t : L → PrimeFieldClosure p) (j : Fin n) (i : N) : W.M.F :=
  ξ (Sum.elim Z V) (matrixInProof_289 (Sum.elim 0 fun q => if q.1 = i then 1 else 0))
      (Pi.single ((), j) 1) ⊞₂
    ResidueGeometry.boxSum Finset.univ fun l => ξ (Sum.elim Z V)
      (matrixInProof_289 (Sum.elim (Pi.single (k l) ((p : WittVectorSubfieldCarrier p) ^ c l * WittVector.teichmuller p (t l)))
          (Pi.single (i, l) 1)))
      (Pi.single ((), j) 1)

def PrimeNeZeroCondition_41 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueGaussianGeometry p) (n : ℕ) (ζ : BotStepLinesCases W n) (ξ : SubmoduleZModCarrier W n)
      (κ : ℝ),
    BaseSubmoduleZModBotData ζ ξ κ → ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → MixedSampleSpace → ZMod (p ^ n))
        (N L : ℕ)
      (V : Fin (N + 1) × Fin L → MixedSampleSpace → ZMod (p ^ n)) (k : Fin L → A) (c : Fin L → ℕ)
      (t : Fin L → PrimeFieldClosure p) (j : Fin n),
      IsUniformLocal (fun ω α => Sum.elim Z V α ω) → OrthonormalCondition (matrixInProof_289 (singleWittVector k c t)) →
      dist (ξ Z (matrixInProof_289 (singleWittVector k c t)) (Pi.single ((), j) 1))
          (ResidueGeometry.boxSum Finset.univ fun i =>
              ((N + 1 : ℕ) : ℝ≥0)⁻¹ • elimMatrix_3 ξ Z V k c t j i) ^ 2 ≤
        L * ((j : ℝ) + 1) * κ / (N + 1)

end Arithmetic.AllDegreesForm.ModFibreTransportBotData

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules Arithmetic.AllDegreesForm
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure VectorModPow stableGLModPow basisVec ResidueGaussianGeometry PrimeDigitModel Core)

def LamSubmoduleCondition_14 : Prop := PrimeNeZeroCondition_3 fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ), o < m + 1 → ∀ (ξ : SubmoduleZModCarrier W (m + 1)) (finiteIndexInProof : SubmoduleZModCarrier W (o + 1)) (ι : ℕ ↪ ℕ)
    (Za : MixedSampleSpace → ZMod (p ^ (m + 1))), LamGamCondition S U lam m ξ → LamGamCondition S U lam o finiteIndexInProof →
    (fun ω => ResidueGeometry.lowDigits p (o + 1) (Za ω)) = isHomogeneousIdentity ι (basisVec 0 : VectorModPow p o) →
    (∃ I : Finset MixedAlphabetIndex, elimBind p m ι 1 ∉ I ∧ DependsOn Za (I : Set MixedAlphabetIndex)) →
    IsUniformLocal (fun ω b => submoduleZMod_20 Za (isHomogeneousIdentity ι (basisVec 1 : VectorModPow p m)) 0 b ω) →
    (∃ N : MatrixZModCondition W.M, MatrixSubfieldCondition (S.gramEqDet (gam U) (m + 1)) ξ
        (submoduleZMod_20 Za (isHomogeneousIdentity ι (basisVec 1 : VectorModPow p m)) 0) true N ∧
      N.up = S.wittVectorLow (gam U) lam ι (aevalIdentity_2 (basisVec 1 : VectorModPow p m)) ∧ N.totalDegreeIffEval =
          S.wittVectorLow (gam U) lam ι (hyp (1 : stableGLModPow p m) 1)) ∧
    ∃ N' : MatrixZModCondition W.M, MatrixSubfieldCondition (S.gramEqDet (gam U) (o + 1)) finiteIndexInProof
        (fun b ω => ResidueGeometry.lowDigits p (o + 1) (submoduleZMod_20 Za (isHomogeneousIdentity ι (basisVec 1 : VectorModPow p m)) 0 b ω)) false N' ∧
      N'.up = S.wittVectorLow (gam U) lam ι (aevalIdentity_2 (basisVec 0 : VectorModPow p o)) ∧ N'.totalDegreeIffEval =
          S.wittVectorLow (gam U) lam ι (hyp (1 : stableGLModPow p o) 0)

def ArithmeticAllDegreesFormCondition_53 : Prop := PrimeNeZeroCondition_7 → PrimeNeZeroCondition_4 → LamSubmoduleCondition_14

def LamSubmoduleCondition_13 : Prop := PrimeNeZeroCondition_3 fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ) (ho : o < m + 1) (ξ : SubmoduleZModCarrier W (m + 1)) (finiteIndexInProof : SubmoduleZModCarrier W (o + 1)) (ι : ℕ ↪ ℕ)
    (Za : MixedSampleSpace → ZMod (p ^ (m + 1))) (c : ℕ) (t : PrimeFieldClosure p), LamGamCondition S U lam m ξ →
             LamGamCondition S U lam o finiteIndexInProof →
    (fun ω => ResidueGeometry.lowDigits p (o + 1) (Za ω)) = isHomogeneousIdentity ι (basisVec 0 : VectorModPow p o) →
    (∃ I : Finset MixedAlphabetIndex, elimBind p m ι 1 ∉ I ∧ DependsOn Za (I : Set MixedAlphabetIndex)) →
    IsUniformLocal (fun ω b => submoduleZMod_20 Za (isHomogeneousIdentity ι (basisVec 1 : VectorModPow p m)) 0 b ω) →
    finiteIndexInProof (fun b ω => ResidueGeometry.lowDigits p (o + 1) (submoduleZMod_20 Za (isHomogeneousIdentity ι (basisVec 1 : VectorModPow p m)) 0 b ω))
             (matrixFinrank ((p : WittVectorSubfieldCarrier p) ^ c * WittVector.teichmuller p t)) (Pi.single ((), Fin.last o) 1) =
      ξ (submoduleZMod_20 Za (isHomogeneousIdentity ι (basisVec 1 : VectorModPow p m)) 0)
          (matrixFinrank ((p : WittVectorSubfieldCarrier p) ^ c * WittVector.teichmuller p t))
        (Pi.single ((), ⟨o, ho⟩) 1)

def ArithmeticAllDegreesFormCondition_58 : Prop := PrimeSubfieldCondition_2 → LamSubmoduleCondition_9 → LamSubmoduleCondition_14 → LamSubfieldCondition_4 →
    LamSubmoduleCondition_13

def LamCondition_12 : Prop := LamSubmoduleCondition_13 → PrimeNeZeroCondition_3 fun S U lam m =>
    LamSubmoduleCondition_2 S U lam m DerivationMatrixPosValuationData

end Arithmetic.AllDegreesForm.ModFibreTransportBotData

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules Arithmetic.AllDegreesForm
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure VectorModPow stableGLModPow basisVec ResidueGaussianGeometry PrimeDigitModel Core)

def LamGamCondition_3 : Prop := PrimeNeZeroCondition_3 fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ), o < m + 1 → ∀ (ι : ℕ ↪ ℕ) (N N' : MatrixZModCondition W.M),
    N.up = S.wittVectorLow (gam U) lam ι (aevalIdentity_2 (basisVec 1 : VectorModPow p m)) → N.totalDegreeIffEval =
        S.wittVectorLow (gam U) lam ι (hyp (1 : stableGLModPow p m) 1) →
    N'.up = S.wittVectorLow (gam U) lam ι (aevalIdentity_2 (basisVec 0 : VectorModPow p o)) → N'.totalDegreeIffEval =
        S.wittVectorLow (gam U) lam ι (hyp (1 : stableGLModPow p o) 0) →
    L2Filtration.TopComapBoundConstData (fun b : Bool => if b then N.up else N'.up) (fun b => if b then N.totalDegreeIffEval else N'.totalDegreeIffEval)

def LamSubmoduleCondition_12 : Prop := PrimeNeZeroCondition_3 fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ), o < m + 1 → ∀ (ι : ℕ ↪ ℕ) (c : ℕ) (Za : MixedSampleSpace → ZMod (p ^ (m + 1)))
      (N N' : MatrixZModCondition W.M), c ≤ o →
    (fun ω => ResidueGeometry.lowDigits p (o + 1) (Za ω)) = isHomogeneousIdentity ι (basisVec 0 : VectorModPow p o) →
    IsUniformLocal (fun ω b => submoduleZMod_20 Za (isHomogeneousIdentity ι (basisVec 1 : VectorModPow p m)) 0 b ω) →
    N.up = S.wittVectorLow (gam U) lam ι (aevalIdentity_2 (basisVec 1 : VectorModPow p m)) → N.totalDegreeIffEval =
        S.wittVectorLow (gam U) lam ι (hyp (1 : stableGLModPow p m) 1) →
    N'.up = S.wittVectorLow (gam U) lam ι (aevalIdentity_2 (basisVec 0 : VectorModPow p o)) → N'.totalDegreeIffEval =
        S.wittVectorLow (gam U) lam ι (hyp (1 : stableGLModPow p o) 0) →
    L2Filtration.PairingsCancelOnSteps (N'.up ⊞₂ N.up) (N'.totalDegreeIffEval ⊞₂ N.totalDegreeIffEval)
      (S.G (gam U) (o + 1) (o + 1) (fun ω =>
          ResidueGeometry.lowDigits p (o + 1) (Za ω + (p : ZMod (p ^ (m + 1))) ^ c *
        isHomogeneousIdentity ι (basisVec 1 : VectorModPow p m) ω)))

def LamSubmoduleCondition_11 : Prop := PrimeNeZeroCondition_3 fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ), o < m + 1 → ∀ (ι : ℕ ↪ ℕ) (c : ℕ) (Za : MixedSampleSpace → ZMod (p ^ (m + 1)))
      (N' : MatrixZModCondition W.M), c ≤ o →
    (fun ω => ResidueGeometry.lowDigits p (o + 1) (Za ω)) = isHomogeneousIdentity ι (basisVec 0 : VectorModPow p o) →
    IsUniformLocal (fun ω b => submoduleZMod_20 Za (isHomogeneousIdentity ι (basisVec 1 : VectorModPow p m)) 0 b ω) →
    N'.up = S.wittVectorLow (gam U) lam ι (aevalIdentity_2 (basisVec 0 : VectorModPow p o)) → N'.totalDegreeIffEval =
        S.wittVectorLow (gam U) lam ι (hyp (1 : stableGLModPow p o) 0) →
    ∃ c' : ℝ, ∀ᶠ D in atTop, N'.TorCondition p D c'
      (S.G (gam U) (o + 1) (o + 1) (fun ω =>
          ResidueGeometry.lowDigits p (o + 1) (Za ω + (p : ZMod (p ^ (m + 1))) ^ c *
        isHomogeneousIdentity ι (basisVec 1 : VectorModPow p m) ω)))

end Arithmetic.AllDegreesForm.ModFibreTransportBotData

end

end

section

open MeasureTheory Filter
open scoped NNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules Arithmetic.AllDegreesForm

namespace ToLpAddSubAddEqSubSubTheory
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

theorem torInProof_5 {p D : ℕ} (hp : p ≠ 0) {N₁ N₂ : MatrixZModCondition M}
    (hC : L2Filtration.TopComapBoundConstData (fun b : Bool => if b then N₂.up else N₁.up)
        (fun b => if b then N₂.totalDegreeIffEval else N₁.totalDegreeIffEval))
    {y : M.F} (hk : L2Filtration.PairingsCancelOnSteps (N₁.up ⊞₂ N₂.up) (N₁.totalDegreeIffEval ⊞₂ N₂.totalDegreeIffEval) y) {c : ℝ} (hF : N₁.TorCondition p D c y)
    (t : Kˣ) :
    CondSuccCondition (subgroupSub (N₁.tor p D t⁻¹) • y) (subgroupSub (N₂.tor p D t) • y) ((c + c) / (p : ℝ) ^ D) := by
  obtain ⟨C, coord, -⟩ := hC.cellIff
  have H₁ : SubMeasurableMemCellData C fun q => q false :=
    ⟨measurable_pi_apply _, MeasurableSetIciMeasureRealComplTheory.memLpInProof_3 C (measurable_pi_apply _) fun a =>
        (coord false a).1⟩
  have H₂ : SubMeasurableMemCellData C fun q => q true :=
    ⟨measurable_pi_apply _, MeasurableSetIciMeasureRealComplTheory.memLpInProof_3 C (measurable_pi_apply _) fun a =>
        (coord true a).1⟩
  have e₁ : subMembershipMem H₁ = N₁ := nIdentity_8 H₁ (fun a => (coord false a).1) fun a => (coord false a).2
  have e₂ : subMembershipMem H₂ = N₂ := nIdentity_8 H₂ (fun a => (coord true a).1) fun a => (coord true a).2
  have eL : (H₁.add H₂).mem.toLp (fun q => q false + q true) = H₁.mem.toLp _ + H₂.mem.toLp _ :=
    H₁.mem.toLp_add H₂.mem
  have up : (subMembershipMem (H₁.add H₂)).up = N₁.up ⊞₂ N₂.up := by
    rw [← e₁, ← e₂]
    show C.subMembership _ = C.subMembership _ ⊞₂ C.subMembership _
    rw [← C.subMembershipIdentity]
    exact congrArg C.subMembership eL
  have totalDegreeIffEval : (subMembershipMem (H₁.add H₂)).totalDegreeIffEval = N₁.totalDegreeIffEval ⊞₂ N₂.totalDegreeIffEval := by
    rw [← e₁, ← e₂]
    show C.subMembership _ = C.subMembership _ ⊞₂ C.subMembership _
    rw [← C.subMembershipIdentity, ← neg_add]
    exact congrArg (fun f => C.subMembership (-f)) eL
  have comapBound : (subMembershipMem (H₁.add H₂)).DifferentiableOnIccCondition y := by
    show L2Filtration.PairingsCancelOnSteps _ _ y
    rw [up, totalDegreeIffEval]
    exact hk
  have F₀ : (subMembershipMem (H₁.add H₂)).TorCondition p D 0 y := MatrixZModCondition.TorCondition.zeroDivStab comapBound
  have F₁ : (subMembershipMem H₁).TorCondition p D c y := e₁ ▸ hF
  have F₂ : (subMembershipMem H₂).TorCondition p D c y := by
    intro f hf hper
    have back : ∀ a, f (a - 1 / (p : ℝ) ^ D) = f a := fun a => by
      rw [← hper (a - 1 / (p : ℝ) ^ D), sub_add_cancel]
    have sh := powGt_18 H₁ (H₁.add H₂) F₁ F₀ (φ := fun q : ℝ × ℝ => f (q.2 - q.1))
      (hf.comp (measurable_snd.sub measurable_fst))
      (fun b a => by simp only; rw [sub_add_eq_sub_sub, back])
      (fun a b => by simp only; rw [add_sub_right_comm, hper])
    rw [add_zero] at sh
    rw [comapSubmoduleCellEq H₂ hf]
    convert sh using 2
    funext q
    simp
  have fix : subgroupSub ((subMembershipMem (H₁.add H₂)).tor p D t) • y = y :=
    subgroupSubEqX fun a => by rw [MatrixZModCondition.torEqPow]; exact MatrixZModCondition.stabInProof (comapBound a) _
  have isOpenMemTarget := torInProof H₁ H₂ hp F₁ F₂ t
  rw [fix, e₁, e₂, map_mul, mul_smul] at isOpenMemTarget
  have := isOpenMemTarget.symm.smul (subgroupSub (N₁.tor p D t))⁻¹
  rw [inv_smul_smul, ← map_inv, ← map_inv] at this
  exact this.symm

end ToLpAddSubAddEqSubSubTheory
end Arithmetic.AllDegreesForm.ModFibreTransportBotData

end

end

section

open Filter
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules Arithmetic.AllDegreesForm

theorem lamHunif_3 (comm : LamGamCondition_3) (comapBound : LamSubmoduleCondition_12) (valuationBound_2 : LamSubmoduleCondition_11) :
    LamSubfieldCondition_4 := by
  intro p _ _ W _ Dg S U lam m hU hI ok o ho ι c t Za N N' hc hred hunif hNu hNdImpl hMulEqDivMulLeSelf lamHunif_5
  obtain ⟨c', hc'⟩ := valuationBound_2 p W Dg S U lam m hU hI ok o ho ι c Za N' hc hred hunif hMulEqDivMulLeSelf lamHunif_5
  have hC := comm p W Dg S U lam m hU hI ok o ho ι N N' hNu hNdImpl hMulEqDivMulLeSelf lamHunif_5
  have hk := comapBound p W Dg S U lam m hU hI ok o ho ι c Za N N' hc hred hunif hNu hNdImpl hMulEqDivMulLeSelf lamHunif_5
  refine ⟨c' + c', hc'.mono fun D hD => ?_⟩
  have e : adjoinRoot D t⁻¹ = (adjoinRoot D t)⁻¹ := by simp [adjoinRoot]
  rw [e]
  exact ToLpAddSubAddEqSubSubTheory.torInProof_5 (Fact.out : p.Prime).ne_zero hC hk hD (adjoinRoot D t)

end Arithmetic.AllDegreesForm.ModFibreTransportBotData

end

end

noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData
open Arithmetic.AllDegreesForm

theorem limStandard (mvPolynomialIffEval : LamSubmoduleCondition_9) (levels : ArithmeticAllDegreesFormCondition_53)
    (comm : LamGamCondition_3)
    (comapBound : LamSubmoduleCondition_12) (valuationBound_2 : LamSubmoduleCondition_11) (cardMembership : ArithmeticAllDegreesFormCondition_58)
    (standard : LamCondition_12)
    (move : PrimeNeZeroCondition_7) (lamSubmoduleSubfield : PrimeNeZeroCondition_4) : LamCondition_8 :=
  fun lim => standard (cardMembership lim mvPolynomialIffEval (levels move lamSubmoduleSubfield) (lamHunif_3 comm comapBound valuationBound_2))

end Arithmetic.AllDegreesForm.ModFibreTransportBotData

end
