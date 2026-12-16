module
public import P.SmallPlaneModels.BranchClasses.AevalMonomialCoeff
public import P.SmallPlaneModels.BranchClasses.PrimeSubfieldCarrierCondition
public import P.SmallPlaneModels.BranchClasses.BranchCore
public import P.SmallPlaneModels.BranchClasses.CoordMem
public import P.SmallPlaneModels.BranchClasses.ProdGt

@[expose] public section

noncomputable section

open ArithmeticProofFramework AlgebraicFunctionFields.V FunctionFieldDifferentials Polynomial IntermediateField Module Arithmetic.CurveReduction.TruncatedWittVectorCarrier
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {s : BasisBranchData} {A : Type} [CommRing A] {p : ℕ} [Fact p.Prime]

def IsPointWittVectorCondition.matrixInProof_168 (x : IsPointWittVectorCondition p A) : A →+* TruncatedWittVectorCarrier p (ResidueGeometry.PrimeFieldClosure p) := trunc.comp x

theorem IsPointWittVectorCondition.matrixIdentity_391 (x : IsPointWittVectorCondition p A) : toFunCoeff.comp x.matrixInProof_168 = x.existsPresheafStalk := by
  ext a
  simp [IsPointWittVectorCondition.matrixInProof_168, IsPointWittVectorCondition.existsPresheafStalk, WittVector.constantCoeff_apply]

theorem depthEqMatrix (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] :
    ∃ g : A →+* TruncatedWittVectorCarrier p (SubfieldCarrier p A), (∀ a, toFunCoeff (g a) = depthInProof_2 p a) ∧
      (∀ a, coeffInProof_5 (g a) = depthInProof_5 p a) ∧
      ∀ x : IsPointWittVectorCondition p A, (tagInProof (Pi.evalRingHom (fun _ => ResidueGeometry.PrimeFieldClosure p) x)).comp g = x.matrixInProof_168 := by
  let ev : IsPointWittVectorCondition p A → TruncatedWittVectorCarrier p (SubfieldCarrier p A) →+* TruncatedWittVectorCarrier p (ResidueGeometry.PrimeFieldClosure p) :=
    fun x => tagInProof (Pi.evalRingHom (fun _ => ResidueGeometry.PrimeFieldClosure p) x)
  have key : ∀ u v : TruncatedWittVectorCarrier p (SubfieldCarrier p A), (∀ x, ev x u = ev x v) → u = v := by
    intro u v h
    refine uEqV (funext fun x => ?_) (funext fun x => ?_)
    · simpa [ev] using congrArg toFunCoeff (h x)
    · simpa [ev] using congrArg coeffInProof_5 (h x)
  let f : A → TruncatedWittVectorCarrier p (SubfieldCarrier p A) := fun a => bombieriLangHeightsAbcStatement (depthInProof_2 p a) (depthInProof_5 p a)
  have hf : ∀ x a, ev x (f a) = trunc (x a) := fun x a =>
    uEqV (by simp [ev, f]) (by simp [ev, f, depthInProof_5])
  refine ⟨{ toFun := f
            map_one' := key _ _ fun x => by rw [hf, map_one, map_one, map_one]
            map_mul' := fun a b => key _ _ fun x => by rw [hf, map_mul, map_mul, map_mul, hf, hf]
            map_zero' := key _ _ fun x => by rw [hf, map_zero, map_zero, map_zero]
            map_add' := fun a b => key _ _ fun x => by rw [hf, map_add, map_add, map_add, hf, hf] },
    fun a => by simp [f], fun a => by simp [f], fun x => RingHom.ext fun a => hf x a⟩

structure CoreCommRingAlgebraCoreData (b : CoreBranchComputableGtBranchData s A) (x : IsPointWittVectorCondition p A) : Type 1 where
  aevalEqAlgebraMap : NumberFieldMvPolynomialCondition (b.toFunAdditive x.existsPresheafStalk).core
  B : Type
  [commRing : CommRing B]
  [algebra : Algebra (TruncatedWittVectorCarrier p (ResidueGeometry.PrimeFieldClosure p)) B]
  M : RedCoordAlgebraMapRedData p (ResidueGeometry.PrimeFieldClosure p) aevalEqAlgebraMap.K B
  z : B
  specIdentity_5 : M.algebraMapIdentity = aevalEqAlgebraMap.ξ
  polynomialIdentityIffValuation : M.red z = aevalEqAlgebraMap.υ
  matrixCore : DepTauCardDepData.CoreCoreAevalEqZeroAevalAevalData (b.toFunAdditive x.matrixInProof_168).core M z
  family : LiftValuationSubringLiftIsRegular M (DepTauCardDepData.aevalAevalInProof_3 (b.toFunAdditive x.matrixInProof_168).core M.coord z)

attribute [instance] CoreCommRingAlgebraCoreData.commRing CoreCommRingAlgebraCoreData.algebra

variable {b : CoreBranchComputableGtBranchData s A} {x : IsPointWittVectorCondition p A}

private theorem matrixEqCore_2 (x : IsPointWittVectorCondition p A) :
    DepTauCardDepData.onePointSubfield_2 (b.toFunAdditive x.matrixInProof_168).core = (b.toFunAdditive x.existsPresheafStalk).core :=
  funext fun l => RingHom.congr_fun x.matrixIdentity_391 (b.core l)

theorem CoreBranchComputableGtBranchData.LeadingDenominatorCondition.coreSubfield (hb : b.LeadingDenominatorCondition) (hp : s.σ.irredInProof < p) (x : IsPointWittVectorCondition p A) :
    Nonempty (CoreCommRingAlgebraCoreData b x) := by
  obtain ⟨C⟩ := (hb.map x.existsPresheafStalk).core.coreInProof_65 (charPCastEqZeroIff (ResidueGeometry.PrimeFieldClosure p) hp)
  have hA : DepTauCardDepData.DepConstantFamilyCondition (DepTauCardDepData.onePointSubfield_2 (b.toFunAdditive x.matrixInProof_168).core) C.ξ C.υ := by
    rw [matrixEqCore_2]
    exact C.cardBoundCount
  obtain ⟨B, _, _, M, z, hbase, hred, hw⟩ := (hb.map x.matrixInProof_168).core.redIdentity_19 hA
  obtain ⟨F⟩ := hw.coordInProof_9
  exact ⟨{ aevalEqAlgebraMap := C, B := B, M := M, z := z, specIdentity_5 := hbase, polynomialIdentityIffValuation := hred, matrixCore := hw, family := F }⟩

namespace CoreCommRingAlgebraCoreData

variable (C : CoreCommRingAlgebraCoreData b x)

abbrev bijectiveKer (i : BranchCarrier s.σ.g) : C.aevalEqAlgebraMap.K := (b.toFunAdditive x.existsPresheafStalk).chartSizeCore C.aevalEqAlgebraMap i

def subfieldInProof_25 (i j : BranchCarrier s.σ.g) (m : ℕ) : ResidueGeometry.PrimeFieldClosure p := C.family.valuationSubringInProof_32 (C.bijectiveKer i ^ m * C.bijectiveKer j)

theorem bijectiveKerMemSubfield {i j : BranchCarrier s.σ.g} {m : ℕ} (h : i.1.1 * m + j.1.1 = p + 1) :
    C.bijectiveKer i ^ m * C.bijectiveKer j ∈ submoduleInProof_62 (ResidueGeometry.PrimeFieldClosure p) C.aevalEqAlgebraMap.ξ (p + 1) := by
  have hm := prodMemAdd (k := ResidueGeometry.PrimeFieldClosure p) (f := fun _ : Fin m => C.bijectiveKer i)
    (fun _ => (b.toFunAdditive x.existsPresheafStalk).submoduleMembership_50 C.aevalEqAlgebraMap i) ((b.toFunAdditive x.existsPresheafStalk).submoduleMembership_50 C.aevalEqAlgebraMap j)
  rwa [Fin.prod_const, h] at hm

omit C in
theorem matrixEqCore : DepTauCardDepData.onePointSubfield_2 (b.toFunAdditive x.matrixInProof_168).core = (b.toFunAdditive x.existsPresheafStalk).core :=
  matrixEqCore_2 x

omit C in
theorem matrixEqBranch : DepTauCardDepData.onePointSubfield_2 (b.toFunAdditive x.matrixInProof_168).branch = (b.toFunAdditive x.existsPresheafStalk).branch :=
  funext fun l => RingHom.congr_fun x.matrixIdentity_391 (b.branch l)

theorem subfieldNeZero_5 (hb : b.LeadingDenominatorCondition) (i : BranchCarrier s.σ.g) (w : ValuationSubringNeZeroUnitGermData s.σ.g) {m : ℕ}
    (hp : i.1.1 * (m + 1) + 2 ≤ p) (h : i.1.1 * m + w.1 = p + 1) : ∃ a, C.subfieldInProof_25 i ⟨w, a⟩ m ≠ 0 := by
  have hb' := hb.map x.existsPresheafStalk
  have hx := C.matrixCore.mvPolynomialInProof_17
  have he := (b.toFunAdditive x.existsPresheafStalk).submoduleMembership_50 C.aevalEqAlgebraMap i
  have hη := hb'.submoduleBound_28 C.aevalEqAlgebraMap w
  rw [← C.specIdentity_5] at he hη
  exact (C.family.valuationSubringInProof_83 hx C.matrixCore.aevalAevalCoord).powNeZero_15 hx
    ((b.toFunAdditive x.existsPresheafStalk).genusBound C.aevalEqAlgebraMap) hp h he (hb'.valueNeZero_316 C.aevalEqAlgebraMap i) hη

end CoreCommRingAlgebraCoreData

end Arithmetic.CurveReduction
