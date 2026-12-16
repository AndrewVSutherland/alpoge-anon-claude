module

public import P.WittLinearExtension.ModuleRealization.PrimeSubmoduleSubfieldCondition
public import P.ResidueGeometry.AdaptedBases.SupportedEqSpanSingleCodisjointIff
public import P.WittLinearExtension.WittFrames.CombAddIdentityMatrixCombData
public import P.Framework.PointHyperplaneModels.ModelAxioms.MatrixBound
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.TendstoNhdsUniqueLeAntisymm
public import P.ResidueGeometry.GroupActionModules.Low

@[expose] public section

open Filter
noncomputable section
namespace ArtinLSeries.WittLinearExtension.ModuleRealization.IsAlgClosedCharZeroCondition
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules ArtinLSeries.WittLinearExtension
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure VectorModPow stableGLModPow basisVec)

namespace PrimeSubfieldCondition_10

variable {p m : ℕ}

theorem submoduleSubfieldIdentity_4 {s : stableGLModPow p m} {i a : ℕ} (hs : EquivSwapCondition s i) (ha0 : a ≠ 0) (hai : a ≠ i) : s.1 (basisVec a) = basisVec a := by
  rw [hs, Equiv.swap_apply_of_ne_of_ne ha0 hai]

variable [Fact p.Prime]

theorem mulIdentityMulOneEq {s : stableGLModPow p m} {i a : ℕ} (hs : EquivSwapCondition s i) (ha0 : a ≠ 0) (hai : a ≠ i) :
    valuationStrictBound s (hyp 1 a) = hyp 1 a := by
  have hsa : Equiv.swap 0 i a = a := Equiv.swap_apply_of_ne_of_ne ha0 hai
  have ne : ∀ l, l ≠ a → Equiv.swap 0 i l ≠ a := fun l hl h =>
    hl ((Equiv.swap 0 i).injective (h.trans hsa.symm))
  rw [mulIdentity_72, mul_one, hyp, hyp]
  congr 1
  ext v
  constructor
  · rintro ⟨l, hl, rfl⟩
    exact ⟨Equiv.swap 0 i l, ne l hl, (hs l).symm⟩
  · rintro ⟨l, hl, rfl⟩
    refine ⟨Equiv.swap 0 i l, ne l hl, ?_⟩
    change s.1 (basisVec _) = basisVec l
    rw [hs, Equiv.swap_apply_self]

variable {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {κ : ℝ}

theorem subfieldIdentity_13 (X : SubfieldActSubgroupZModModulesData m Ω κ) {s : stableGLModPow p m} {i a : ℕ} (hs : EquivSwapCondition s i) (ha0 : a ≠ 0) (hai : a ≠ i) :
    X.subfieldInProof_8 s (X.nlImpl a) = X.nlImpl a := by
  refine MatrixZModCondition.ext ?_ ?_
  · change X.act.linearMapIff s (X.nlImpl a).up = (X.nlImpl a).up
    rw [X.aevalIdentityIdentity_2, X.zMod_5 s _ (.inl (Submodule.fg_span_singleton _)), aevalIdentity_2, spanIdentity_21, Set.image_singleton,
      submoduleSubfieldIdentity_4 hs ha0 hai]
  · change X.act.linearMapIff s (X.nlImpl a).totalDegreeIffEval = (X.nlImpl a).totalDegreeIffEval
    rw [X.submoduleIdentityPowBoundEq, X.zMod_5 s _ (.inr (SupportedIUnionMemFrangeTheory.subgroupZMod_11 a)), mulIdentityMulOneEq hs ha0 hai]

end PrimeSubfieldCondition_10

open PrimeSubfieldCondition_10 in
theorem commSubgroupSub : PrimeSubfieldCondition_10 := by
  intro hNlt p _ m Ω κ X s i a t y y' hs ha0 hai hy hT
  have comm : ∀ D, X.a s • subgroupSub ((X.nlImpl a).tor p D (adjoinRoot D t)) • y =
      subgroupSub ((X.nlImpl a).tor p D (adjoinRoot D t)) • y := fun D => by
    rw [smul_smul, X.torEqSubfield, subfieldIdentity_13 X hs ha0 hai, mul_smul, hy]
  have hT' : AtTopCondition_2 p (fun D => subgroupSub ((X.nlImpl a).tor p D (adjoinRoot D t)) • y) (X.a s • y') := by
    obtain ⟨c, hc⟩ := hT
    refine ⟨c, hc.mono fun D hD => ?_⟩
    have h := hD.smul (X.a s)
    rwa [comm D] at h
  exact ((hNlt p Ω _).2.1 _ _ hT hT').symm

end ArtinLSeries.WittLinearExtension.ModuleRealization.IsAlgClosedCharZeroCondition
