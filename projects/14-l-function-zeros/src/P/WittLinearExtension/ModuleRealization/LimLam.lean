module

public import P.WittLinearExtension.ModuleRealization.PrimeNeZeroCondition2
public import P.WittLinearExtension.ModuleRealization.PrimeSubmoduleSubfieldCondition
public import P.WittLinearExtension.WittFrames.CombAddIdentityMatrixCombData
public import P.Framework.PointHyperplaneModels.ModelAxioms.MatrixBound
public import P.Framework.PrimePowerFiltrations.GoodRuleTowers.PrimePowerFiltrationSystem
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.TendstoNhdsUniqueLeAntisymm
public import P.Framework.SubmoduleSystems.FiniteMassSystems.ComapSubmodule2

@[expose] public section

noncomputable section
namespace ArtinLSeries.WittLinearExtension.ModuleRealization.IsAlgClosedCharZeroCondition
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules ArtinLSeries.WittLinearExtension
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure VectorModPow stableGLModPow basisVec ResidueGaussianGeometry PrimeDigitModel Core)

private theorem valueEqZero_428 {p : ℕ} [Fact p.Prime] {v : IsUnitRealZMODConditionCarrier p} {l : ℕ} (c : WittVectorSubfieldCarrier p) (h : v l = 0) :
    (c • v) l = 0 := by
  rw [Finsupp.smul_apply, h, _root_.smul_zero]

private theorem valueNeZero_173 {p : ℕ} [Fact p.Prime] {v : IsUnitRealZMODConditionCarrier p} {l : ℕ} {c : WittVectorSubfieldCarrier p} (h : (c • v) l ≠ 0) :
    v l ≠ 0 := fun e => h (valueEqZero_428 c e)

theorem limLam (signIdentity : PrimeSubfieldCondition_16) (linkInProof_10 : PrimeSubgroupZModCondition_3) (linkInProof_8 : PrimeSubgroupZModCondition_2) (fname : PrimeNeZeroCondition_16)
    (linkInProof_9 : PrimeNeZeroCondition_17) (linkInProof_6 : PrimeNeZeroCondition_45) (uniformMordellCountSharpEqRoot : PrimeSubmoduleSubfieldCondition_3) (linkInProof_5 : PrimeNeZeroCondition_30) (linkInProof_11 : PrimeNeZeroCondition_21)
    (hz : PrimeNeZeroCondition_4) (linkInProof_7 : PrimeNeZeroCondition_18) (linkInProof_13 : PrimeNeZeroCondition_29) (linkInProof_12 : PrimeNeZeroCondition_27) : LamSubfieldCondition := by
  intro lim p _ _ W _ D S U lam m hU hI ok ι Ω κ X φ hφ Λ h g v j link h0 hu hj hg0 hgh algebraMapInProof_147
  obtain ⟨i, hiL, hvar, hfix⟩ := fname p W m ι h
    (insert 0 (v.support ∪ v.support.biUnion fun l => (g.1 (basisVec l)).support))
  have hi0Impl : i ≠ 0 := fun e => hiL (e ▸ Finset.mem_insert_self _ _)
  have hviImpl : v i = 0 := by
    by_contra hNeInProof
    exact hiL (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finsupp.mem_support_iff.2 hNeInProof)))
  have hgi : ∀ l, v l ≠ 0 → g.1 (basisVec l) i = 0 := fun l hl => by
    by_contra hNeInProof
    exact hiL (Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨l, Finsupp.mem_support_iff.2 hl, Finsupp.mem_support_iff.2 hNeInProof⟩)))
  obtain ⟨s, hs⟩ := linkInProof_10 p m i
  obtain ⟨h0Impl, hu', hi', hsmulImpl⟩ := linkInProof_8 p m g v i h0 hg0 hgh hu
  obtain ⟨pMemIdeal, e1⟩ := signIdentity p m Ω κ X Λ s i v j hs h0 hviImpl hu hj
  obtain ⟨hOverIdentity, e2⟩ := signIdentity p m Ω κ X Λ s i (sumMvPolynomial g v) j hs h0Impl (hi' hgi) hu' hj
  have fixedFieldMemIcc := linkInProof_11 lim uniformMordellCountSharpEqRoot linkInProof_5 hz linkInProof_6 p W D S U lam m hU hI ok ι Ω κ X φ hφ link Λ.toWordSubmoduleSubfieldSubfieldRule h g s i
    ((p : WittVectorSubfieldCarrier p) ^ (m + 1 - j) • v) hs hi0Impl (valueEqZero_428 _ h0) (valueEqZero_428 _ hviImpl) hg0 hgh
    (fun l hl => ⟨hgi l (valueNeZero_173 hl), algebraMapInProof_147 l (valueNeZero_173 hl)⟩) hvar hfix
  rw [hsmulImpl] at fixedFieldMemIcc
  have hSubmoduleSubfieldEqInl : ModulesCondition (isHomogeneousMemAlgebraMap (basisVec i : VectorModPow p m) (m + 1 - j)) := .inl (submoduleFgSpanSingleton _ _)
  have hAevalIdentityEqInl : ModulesCondition (aevalIdentity_2 (basisVec i : VectorModPow p m)) := .inl (Submodule.fg_span_singleton _)
  have on := linkInProof_9 p W D S U lam m hU hI ok ι i (m + 1 - j) (Nat.sub_le _ _)
  replace e1 := congrArg (isHomogeneousInProof hφ) e1
  replace e2 := congrArg (isHomogeneousInProof hφ) e2
  simp only [isHomogeneousInProof, FiniteMassSubmoduleSystem.coneIdentity] at e1 e2
  rw [← isHomogeneousInProof, ← isHomogeneousInProof, ← isHomogeneousInProof, ← isHomogeneousInProof, link _ hSubmoduleSubfieldEqInl, link _ hAevalIdentityEqInl] at e1 e2
  replace e1 := congrArg (h • ·) e1
  simp only [(linkInProof_13 p W h).1, hfix _ on.1, hfix _ on.2] at e1
  rw [fixedFieldMemIcc] at e1
  refine linkInProof_12 p W D S U lam m hU hI ok ι i (m + 1 - j) _ _ (Nat.sub_le _ _) (fun n hupImpl hdn => ⟨?_, ?_⟩)
    (e1.trans e2.symm)
  · exact (linkInProof_13 p W h).2 n _ (hfix _ hupImpl) (hfix _ hdn)
      (linkInProof_7 p W D S U lam m hU hI ok ι Ω κ X φ hφ link i _ n pMemIdeal hupImpl hdn)
  · exact linkInProof_7 p W D S U lam m hU hI ok ι Ω κ X φ hφ link i _ n hOverIdentity hupImpl hdn

end ArtinLSeries.WittLinearExtension.ModuleRealization.IsAlgClosedCharZeroCondition
