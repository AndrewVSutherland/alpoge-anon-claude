import P.ResidueGeometry.ModuleRealizations.LamSubmoduleCondition
import P.ResidueGeometry.ModuleRealizations.LamZModCondition
import P.ResidueGeometry.ModuleRealizations.Reduce
import P.ResidueGeometry.ModuleRealizations.SubmoduleSubfieldZMod
import P.ResidueGeometry.ModuleRealizations.YIdentity

section

open scoped NNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules Arithmetic.AllDegreesForm
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure VectorModPow stableGLModPow basisVec ResidueGaussianGeometry PrimeDigitModel Core)

namespace LamGamCondition_3
open ResidueGeometry

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D)
  {U : Set ℝ}
  {lam : ℝ≥0}

omit [NeZero p] in
theorem matrixConditionGam_2 (ok : SubringLamCondition p (gam U) lam) (m : ℕ) (ι : ℕ ↪ ℕ) (l : ℕ) :
    IsPolarToInvariants (S.wittVectorLow (gam U) lam ι (aevalIdentity_2 (basisVec l : VectorModPow p m))) ∧
      RenamingDisjointCondition {elimBind p m ι l} (S.wittVectorLow (gam U) lam ι (aevalIdentity_2 (basisVec l : VectorModPow p m))) := by
  have e : aevalIdentity_2 (basisVec l : VectorModPow p m) = PrimePowerModules.isHomogeneousMemAlgebraMap (basisVec l) (m + 1) := by simp [aevalIdentity_2, PrimePowerModules.isHomogeneousMemAlgebraMap]
  have eqvRefl := S.eqvReflSubmoduleMatrix ok.pf (le_refl (m + 1))
  rw [e, S.lamEqWittVector (submoduleFgSpanSingleton _ _), S.wittVectorEqAdd ok.pf submoduleSubfield_7 le_rfl]
  exact ⟨eqvRefl.isCentered _ submoduleZModSubmoduleSubfield,
    (eqvRefl.eqv.aevalEqU (submoduleZModSubmoduleSubfield (ι := ι) (l := l))).renamingZIdentity
        (dependsOnSubmoduleSubfield (Finset.mem_singleton_self _))⟩

theorem matrixConditionGam (hU : IsOpen U) (hI : U ⊆ windowRange p) (ok : SubringLamCondition p (gam U) lam) (m : ℕ) (ι : ℕ ↪ ℕ)
    (l : ℕ) : IsPolarToInvariants (S.wittVectorLow (gam U) lam ι (hyp (1 : stableGLModPow p m) l)) ∧
      RenamingDisjointCondition {elimBind p m ι l} (S.wittVectorLow (gam U) lam ι (hyp (1 : stableGLModPow p m) l)) :=
  ⟨(S.lamRangeImage ok (.inr (filterUpwardsEventuallyNeAtTop 1 l))).1, (lamSubmoduleSubfield p W D S U lam m ι l hU hI ok).2⟩

omit [NeZero p] in
theorem topHd {I I' : Finset MixedAlphabetIndex} (hd : Disjoint I I') (N : MatrixZModCondition W.M)
    (hu : RenamingDisjointCondition I N.up)
    (hd' : RenamingDisjointCondition I N.totalDegreeIffEval) {z : W.M.F} (hz : IsPolarToInvariants z) (on : RenamingDisjointCondition I' z) :
        L2Filtration.PairingsCancelOnSteps N.up N.totalDegreeIffEval z := by
  rw [N.topInProof.sEqStep, matrixEqZero_6 hd.symm hz on hu, matrixEqZero_6 hd.symm hz on hd', add_zero]

end LamGamCondition_3

open ResidueGeometry LamGamCondition_3 in
theorem lamHu : LamGamCondition_3 := by
  intro p _ _ W _ D S U lam m hU hI ok o _ ι N N' hu hd hu' hd'
  have ne : Disjoint ({elimBind p m ι 1} : Finset MixedAlphabetIndex) {elimBind p o ι 0} := by
    refine Finset.disjoint_singleton.2 fun e => ?_
    have := ι.injective (congrArg Prod.snd e)
    exact one_ne_zero this
  have bu := matrixConditionGam_2 S ok m ι 1
  have valuationLePow := matrixConditionGam S hU hI ok m ι 1
  have hTransLeIdentity_3 := matrixConditionGam_2 S ok o ι 0
  have sumGtNorm := matrixConditionGam S hU hI ok o ι 0
  rw [← hu, ← hd] at *
  rw [← hu', ← hd'] at *
  refine ⟨fun b => ?_, fun i j => ?_⟩
  · cases b
    exacts [N'.topInProof, N.topInProof]
  · cases i <;> cases j <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact ⟨N'.topInProof.constSmul, N'.topInProof.constSmulConst⟩
    · exact ⟨topHd ne.symm N' hTransLeIdentity_3.2 sumGtNorm.2 bu.1 bu.2,
          topHd ne.symm N' hTransLeIdentity_3.2 sumGtNorm.2 valuationLePow.1 valuationLePow.2⟩
    · exact ⟨topHd ne N bu.2 valuationLePow.2 hTransLeIdentity_3.1 hTransLeIdentity_3.2,
          topHd ne N bu.2 valuationLePow.2 sumGtNorm.1 sumGtNorm.2⟩
    · exact ⟨N.topInProof.constSmul, N.topInProof.constSmulConst⟩

end Arithmetic.AllDegreesForm.ModFibreTransportBotData

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules Arithmetic.AllDegreesForm
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure VectorModPow stableGLModPow basisVec ResidueGaussianGeometry PrimeDigitModel Core)

open ResidueGeometry IioEqRangeMapValEmbeddingUnivTheory SupportSingleSubsetIsDenseTheory in
theorem lamHunif_2 : LamSubmoduleCondition_12 := by
  intro p _ _ W _ Dg S U lam m hU hI ok o ho ι c Za N N' _ hred hunif hNu hNdImpl hMulEqDivMulLeSelf lamHunif_5
  have hγ := ok.pf
  have hγ' : IsWindowRangeWeight p (lam • indicatorPrime p - gam U) := (filterIndicatorPrime.smul lam).intermediateFieldGt hγ.1.1
  have hj : o + 1 ≤ m + 1 := ho
  set V := isHomogeneousIdentity ι (basisVec 0 : VectorModPow p o)
  set E := isHomogeneousIdentity ι (basisVec 1 : VectorModPow p m)
  set I₀ := imageInjective (p ^ (o + 1)) ι {0}
  set I₁ := imageInjective (p ^ (m + 1)) ι {1}
  have hd : Disjoint I₀ I₁ := by
    rw [Finset.disjoint_left]
    intro a h₁ h₂
    simp only [I₀, I₁, Finset.image_singleton, Finset.mem_singleton] at h₁ h₂
    rw [h₁, coordIndex, coordIndex] at h₂
    exact absurd (ι.injective (Prod.ext_iff.1 h₂).2) (by decide)
  have mvPolynomialInProof_44 : DependsOn V (I₀ : Set MixedAlphabetIndex) := dependsOnImageInjective ι Finsupp.support_single_subset
  have contDiffAtInProof : DependsOn E (I₁ : Set MixedAlphabetIndex) := dependsOnImageInjective ι Finsupp.support_single_subset
  have hV : IsUniformLocal V := submoduleZModSubmoduleSubfield 0
  have hE : IsUniformLocal E := submoduleZModSubmoduleSubfield 1
  have hIndepEqMvPolynomial_2 : Indep V E := indepInProof mvPolynomialInProof_44 contDiffAtInProof hd
  have zMod_14 : N'.up = S.G (gam U) (o + 1) (o + 1) V := by
    rw [hMulEqDivMulLeSelf, S.lamEqWittVector (Submodule.fg_span_singleton _), ← addEqSpan,
      S.wittVectorEqAdd hγ (show SubgroupZModFinrankIdentityCondition (basisVec 0 : VectorModPow p o) from finrankIdentity_4 1 0) le_rfl]
  have depInProof_51 : N.up = S.G (gam U) (m + 1) (m + 1) E := by
    rw [hNu, S.lamEqWittVector (Submodule.fg_span_singleton _), ← addEqSpan,
      S.wittVectorEqAdd hγ (show SubgroupZModFinrankIdentityCondition (basisVec 1 : VectorModPow p m) from finrankIdentity_4 1 1) le_rfl]
  have hGamIdentity_8 : N'.totalDegreeIffEval = S.co (gam U) lam (o + 1) V ⊞₂ lam • negCoordinateFiltration W I₀ :=
    lamHunif_5.trans (lamSubmoduleSubfield p W Dg S U lam o ι 0 hU hI ok).1
  have hGamIdentity_10 : N.totalDegreeIffEval = S.co (gam U) lam (m + 1) E ⊞₂ lam • negCoordinateFiltration W I₁ :=
    hNdImpl.trans (lamSubmoduleSubfield p W Dg S U lam m ι 1 hU hI ok).1
  have cVImpl := coneLam S hγ hV lam
  have subalgebraMatrixOfReal := coneLam S hγ hE lam
  have gVImpl := coneInProof_11 S hγ hV
  have inlInProof_2 := coneInProof_11 S hγ hE
  have totalDegreeIffEval : N'.totalDegreeIffEval ⊞₂ N.totalDegreeIffEval =
      (S.co (gam U) lam (o + 1) V ⊞₂ S.co (gam U) lam (m + 1) E) ⊞₂ lam • negCoordinateFiltration W (I₀ ∪ I₁) := by
    rw [hGamIdentity_8, hGamIdentity_10, UnionSdiffOfSubsetDisjointSdiffTheory.lamSubmoduleIdentity_2 hd (cVImpl.2.renamingZIdentity mvPolynomialInProof_44) (subalgebraMatrixOfReal.2.renamingZIdentity contDiffAtInProof)]
  have top : (S.G (gam U) (o + 1) (o + 1) V ⊞₂ S.G (gam U) (m + 1) (m + 1) E) ⊞₂
      (S.co (gam U) lam (o + 1) V ⊞₂ S.co (gam U) lam (m + 1) E) = lam • entropyFiltration W (submoduleSize (I₀ ∪ I₁)) := by
    have hLamIdentity_35 := lamInProof_25 S hγ ok.le hV
    rw [(distIdentity_2 hIndepEqMvPolynomial_2 gVImpl.1 cVImpl.1 hLamIdentity_35.box gVImpl.2 cVImpl.2 inlInProof_2.2 subalgebraMatrixOfReal.2).2.2, S.lamIdentity_10 hγ ok.le hV,
      S.lamIdentity_10 hγ ok.le hE, ← boxIdentity, submoduleSubfieldEqSubmoduleSize, submoduleSubfieldEqSubmoduleSize, ← submoduleSizeIdentity_2 hd]
  have hZE : IsUniformLocal (pairVariables Za E) := by
    have e : submoduleZMod_20 Za E 0 false = Za := funext fun ω => by simp [submoduleZMod_20]
    have := SupportSingleSubsetIsDenseTheory.coordGt_2 hunif (a := false) (b := true) (by decide)
    rwa [e] at this
  set κ : ZMod (p ^ (m + 1)) := (p : ZMod (p ^ (m + 1))) ^ c
  set Y : MixedSampleSpace → ZMod (p ^ (m + 1)) := fun ω => Za ω + κ * E ω
  set submoduleZMod_147 : MixedSampleSpace → ZMod (p ^ (o + 1)) := fun ω => lowDigits p (o + 1) (Y ω)
  have hYE : IsUniformLocal (pairVariables Y E) := IsDenseHjTheory.addGt_4 hZE κ
  have hY : IsUniformLocal Y := (indepIff.1 hYE).1
  have hYSubsetMulAction : IsUniformLocal submoduleZMod_147 := PrimeCharPCondition_3.polynomialIdentity_4 hj hY
  have split : ∀ ω, submoduleZMod_147 ω = V ω + lowDigits p (o + 1) κ * lowDigits p (o + 1) (E ω) := fun ω => by
    simp only [submoduleZMod_147, Y]
    rw [polynomialIdentityIdentity_2 hj, polynomialIdentityIdentity hj, ← congrFun hred ω]
  have hIndepIdentity_62 : Indep submoduleZMod_147 E :=
    (indepIff.1 hYE).2.2.mono (fun ω ω' e => congrArg (lowDigits p (o + 1)) e) fun _ _ e => e
  have hGamIdentity_3 : S.G (gam U) (o + 1) (o + 1) submoduleZMod_147 = S.G (gam U) (m + 1) (o + 1) Y := by
    rw [S.addIdentityFilterEq_2]
    rfl
  have low : ∀ γ, S.G γ (m + 1) (o + 1) Za = S.G γ (o + 1) (o + 1) V := fun γ => by
    rw [← S.addIdentityFilterEq le_rfl hj]
    exact congrArg _ hred
  have mvPolynomialDvdAeval : ∀ γ, IsWindowRangeWeight p γ → S.G γ (o + 1) (o + 1) V ⊞₂ S.G γ (m + 1) (m + 1) E =
      S.G γ (m + 1) (o + 1) Y ⊞₂ S.G γ (m + 1) (m + 1) E := fun γ linkInProof_2 => by
    have sh := S.submoduleZMod_25 linkInProof_2 hj le_rfl (by omega : o + 1 ≤ m + 1 + c) 1 Za E hZE
    simp only [mul_one] at sh
    rw [← low γ]
    exact sh.symm
  have hSubmoduleZMod_4 : ∀ n (Z : MixedSampleSpace → ZMod (p ^ n)),
      S.co (gam U) lam n Z = S.G (lam • indicatorPrime p - gam U) n n Z ⊞₂ lam • sumMemSubmodule_2 Dg n Z := fun n Z => by
    rw [S.addIdentityFilterEq_2]
    rfl
  have hValuationBoundIdentity : IsPolarToInvariants (lam • sumMemSubmodule_2 Dg (o + 1) V) ∧ IsFixedByStabilizer V (lam • sumMemSubmodule_2 Dg (o + 1) V) :=
    ⟨((PrimePowerFiltrationSystem.spanRange_18 (D := Dg) _).isCentered _ hV).smul lam,
        (submoduleMatrixIsClosed _).1.smul lam _ ((PrimePowerFiltrationSystem.spanRange_18 (D := Dg) _).eqv.aevalEqU hV)⟩
  have matrixZModEqEval : IsPolarToInvariants (lam • sumMemSubmodule_2 Dg (m + 1) E) ∧ IsFixedByStabilizer E (lam • sumMemSubmodule_2 Dg (m + 1) E) :=
    ⟨((PrimePowerFiltrationSystem.spanRange_18 (D := Dg) _).isCentered _ hE).smul lam,
        (submoduleMatrixIsClosed _).1.smul lam _ ((PrimePowerFiltrationSystem.spanRange_18 (D := Dg) _).eqv.aevalEqU hE)⟩
  have hConeIdentity_6 := coneInProof_11 S hγ' hV
  have hConeIdentity_7 := coneInProof_11 S hγ' hE
  have zMod_8 : S.co (gam U) lam (o + 1) V ⊞₂ S.co (gam U) lam (m + 1) E =
      (S.G (lam • indicatorPrime p - gam U) (o + 1) (o + 1) V ⊞₂ S.G (lam • indicatorPrime p - gam U) (m + 1)
          (m + 1) E) ⊞₂
        (lam • sumMemSubmodule_2 Dg (o + 1) V ⊞₂ lam • sumMemSubmodule_2 Dg (m + 1) E) := by
    rw [hSubmoduleZMod_4, hSubmoduleZMod_4, (distIdentity_2 hIndepEqMvPolynomial_2 hConeIdentity_6.1 hValuationBoundIdentity.1 (hSubmoduleZMod_4 _ V ▸ cVImpl.1) hConeIdentity_6.2 hValuationBoundIdentity.2 hConeIdentity_7.2 matrixZModEqEval.2).2.2]
  have hUnionEqCoeSubset : (I₀ : Set MixedAlphabetIndex) ⊆ (I₀ ∪ I₁ : Finset MixedAlphabetIndex) :=
      Finset.coe_subset.2 Finset.subset_union_left
  have hUnionEqCoeSubset_2 : (I₁ : Set MixedAlphabetIndex) ⊆ (I₀ ∪ I₁ : Finset MixedAlphabetIndex) :=
      Finset.coe_subset.2 Finset.subset_union_right
  have hx : RenamingDisjointCondition (I₀ ∪ I₁) (S.G (gam U) (o + 1) (o + 1) V ⊞₂ S.G (gam U) (m + 1) (m + 1) E) :=
    (isClosedInProof _).1.box _ (gVImpl.2.renamingZIdentity (mvPolynomialInProof_44.mono hUnionEqCoeSubset)) _ (inlInProof_2.2.renamingZIdentity (contDiffAtInProof.mono hUnionEqCoeSubset_2))
  have hxc : IsPolarToInvariants (S.co (gam U) lam (o + 1) V ⊞₂ S.co (gam U) lam (m + 1) E) ∧
      RenamingDisjointCondition (I₀ ∪ I₁) (S.co (gam U) lam (o + 1) V ⊞₂ S.co (gam U) lam (m + 1) E) :=
    ⟨AddEquivToEquivTheory.topEqv (S.lamInProof_15 hγ lam (o + 1)) (S.lamInProof_15 hγ lam (m + 1))
        (indepIff.2 ⟨hV, hE, hIndepEqMvPolynomial_2⟩),
      (isClosedInProof _).1.box _ (cVImpl.2.renamingZIdentity (mvPolynomialInProof_44.mono hUnionEqCoeSubset)) _ (subalgebraMatrixOfReal.2.renamingZIdentity (contDiffAtInProof.mono hUnionEqCoeSubset_2))⟩
  obtain ⟨-, -, -, comapBound⟩ := pointSubmoduleMatrixCondition (B := FamElimInrDepNilData.cardLeMul (I₀ ∪ I₁)) ⟨hxc.1, subringIff_3.2 hxc.2⟩
      (subringIff_3.2 hx)
    (by rw [topEqSubmoduleSize_2]; exact top)
  rw [zMod_14, depInProof_51, totalDegreeIffEval, ← oneSmulSubringEq]
  have hConeIdentity_10 := (coneInProof_11 S hγ hYSubsetMulAction).2
  refine comapBound _ (subringIff_3.2 (hConeIdentity_10.renamingZIdentity fun ω ω' h => ?_)) ?_
  · rw [split, split, mvPolynomialInProof_44 fun n hn => h n (hUnionEqCoeSubset hn), contDiffAtInProof fun n hn => h n (hUnionEqCoeSubset_2 hn)]
  have mass : RadialMetricAction.conePairing (S.G (gam U) (o + 1) (o + 1) submoduleZMod_147) (entropyFiltration W (submoduleSize (I₀ ∪ I₁))) =
      ((o + 1 : ℕ) : ℝ) * weightMass p (gam U) := by
    have eVImpl : entropyFiltration W V = entropyFiltration W (submoduleSize I₀) := submoduleSubfieldEqSubmoduleSize 0
    have cardInProof_2 : entropyFiltration W E = entropyFiltration W (submoduleSize I₁) := submoduleSubfieldEqSubmoduleSize 1
    have e : entropyFiltration W (submoduleSize (I₀ ∪ I₁)) = entropyFiltration W (pairVariables submoduleZMod_147 E) := by
      rw [submoduleSizeIdentity_2 hd, ← eVImpl, ← cardInProof_2, ← (entropyFiltration_pair_and_orthogonal_of_indep hIndepEqMvPolynomial_2).1]
      refine leAntisymmSetoidBoundEq (fun ω ω' e => ?_) (fun ω ω' e => ?_)
      · obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
        refine Prod.ext ?_ e₂
        have h₁ := split ω
        have h₂ := split ω'
        rw [show submoduleZMod_147 ω = submoduleZMod_147 ω' from e₁, show E ω = E ω' from e₂] at h₁
        exact add_right_cancel (h₁.symm.trans h₂)
      · obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
        refine Prod.ext ?_ e₂
        show submoduleZMod_147 ω = submoduleZMod_147 ω'
        rw [split, split, show V ω = V ω' from e₁, show E ω = E ω' from e₂]
    rw [e, (matrixIdentity_19 hIndepIdentity_62 hConeIdentity_10).1, matrixIdentity, S.matrixEqMul_2 hγ le_rfl hYSubsetMulAction]
  rw [topEqSubmoduleSize_2, mass, hGamIdentity_3, mvPolynomialDvdAeval _ hγ, zMod_8, mvPolynomialDvdAeval _ hγ']
  have pos : ∀ u, SubmoduleMatrixSubmoduleSize u → 0 ≤ RadialMetricAction.conePairing (S.G (gam U) (m + 1) (o + 1) Y) u := fun u hu =>
    matrixNonneg (S.eqvReflSubmoduleMatrix hγ hj) (S.diffHj hγ hγ le_rfl le_rfl hj) hY hu
  have n₁ := pos _ ⟨I₁, inlInProof_2.2.mono (submoduleSize_2 contDiffAtInProof)⟩
  have n₂ := pos _ ⟨I₁, hConeIdentity_7.2.mono (submoduleSize_2 contDiffAtInProof)⟩
  have n₃ := pos _ ⟨I₀ ∪ I₁, (submoduleMatrixIsClosed _).1.box _ (hValuationBoundIdentity.2.mono (submoduleSize_2 (mvPolynomialInProof_44.mono hUnionEqCoeSubset))) _
    (matrixZModEqEval.2.mono (submoduleSize_2 (contDiffAtInProof.mono hUnionEqCoeSubset_2)))⟩
  have b₁ := matrixBound (S.G (gam U) (m + 1) (o + 1) Y) (S.G (gam U) (m + 1) (o + 1) Y)
    (S.G (gam U) (m + 1) (m + 1) E)
  have b₂ := matrixBound (S.G (gam U) (m + 1) (o + 1) Y)
    (S.G (lam • indicatorPrime p - gam U) (m + 1) (o + 1) Y ⊞₂ S.G (lam • indicatorPrime p - gam U) (m + 1) (m + 1) E)
    (lam • sumMemSubmodule_2 Dg (o + 1) V ⊞₂ lam • sumMemSubmodule_2 Dg (m + 1) E)
  have b₃ := matrixBound (S.G (gam U) (m + 1) (o + 1) Y) (S.G (lam • indicatorPrime p - gam U) (m + 1) (o + 1) Y)
    (S.G (lam • indicatorPrime p - gam U) (m + 1) (m + 1) E)
  have g₁ := S.gram (gam U) (gam U) (m + 1) (o + 1) (o + 1) Y hγ hγ hj hj hY
  have g₂ := S.gram (gam U) (lam • indicatorPrime p - gam U) (m + 1) (o + 1) (o + 1) Y hγ hγ' hj hj hY
  rw [min_self] at g₁ g₂
  have key : (lam : ℝ) * (((o + 1 : ℕ) : ℝ) * weightMass p (gam U)) =
      ((o + 1 : ℕ) : ℝ) * weightInner p (gam U) (gam U) + ((o + 1 : ℕ) : ℝ) * weightInner p (gam U)
          (lam • indicatorPrime p - gam U) := by
    rw [← mul_add, measurePrimeEqLam hγ ok.le]
    ring
  change (lam : ℝ) * (((o + 1 : ℕ) : ℝ) * weightMass p (gam U)) ≤ _
  linarith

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

namespace LamSubmoduleCondition_11
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {U : Set ℝ}
  {lam : ℝ≥0}

theorem gamIdentity_5 (ok : SubringLamCondition p (gam U) lam) {m : ℕ} (ι : ℕ ↪ ℕ) (g : ResidueGeometry.mixedRenamingGroup) {a : VectorModPow p m}
    (ha : SubgroupZModFinrankIdentityCondition a) {i : ℕ} (hi : i ≤ m + 1) :
    g • S.wittVectorLow (gam U) lam ι (isHomogeneousMemAlgebraMap a i) = S.G (gam U) (m + 1) i (ResidueGeometry.moveVar g (isHomogeneousIdentity ι a)) := by
  rw [S.lamEqWittVector (submoduleFgSpanSingleton a i), S.wittVectorEqAdd ok.pf ha hi, (S.eqvReflSubmoduleMatrix ok.pf hi).eqv g _ (lowDependsOn ha)]

theorem existsAtTopGam (hU : IsOpen U) (hI : U ⊆ windowRange p) (ok : SubringLamCondition p (gam U) lam) {o : ℕ} (ι : ℕ ↪ ℕ)
    {a : VectorModPow p o}
    (ha : a 0 = 1) (N' : MatrixZModCondition W.M) (hu : N'.up = S.wittVectorLow (gam U) lam ι (aevalIdentity_2 (basisVec 0 : VectorModPow p o)))
    (hd : N'.totalDegreeIffEval = S.wittVectorLow (gam U) lam ι (hyp (1 : stableGLModPow p o) 0)) :
    ∃ c : ℝ, ∀ᶠ D in atTop, N'.TorCondition p D c (S.wittVectorLow (gam U) lam ι (aevalIdentity_2 a)) := by
  obtain ⟨Ω, X, φ, hφ, e⟩ := S.gamIdentity_4 hU hI ok o ι
  have hN : N' = (X.nlImpl 0).map hφ := MatrixZModCondition.ext
    (by rw [hu, ← e _ (.inl (Submodule.fg_span_singleton _)), ← X.aevalIdentityIdentity_2]; rfl)
    (by rw [hd, ← e _ (.inr (filterUpwardsEventuallyNeAtTop _ _)), ← X.submoduleIdentityPowBoundEq]; rfl)
  obtain ⟨c, hc⟩ := X.subringConditionFinsupp ha
  refine ⟨c, hc.mono fun D hD => ?_⟩
  rw [hN, ← e _ (.inl (Submodule.fg_span_singleton _))]
  exact (MatrixZModCondition.TorCondition.isHomogeneousIff_2 hφ).2 (hD ())

end LamSubmoduleCondition_11

open LamSubmoduleCondition_11 in
theorem lamElimBind : LamSubmoduleCondition_11 := by
  intro p _ _ W _ Dg S U lam m hU hI ok o ho ι c Za N' _ hred _ hMulEqDivMulLeSelf lamHunif_5
  have hle : o + 1 ≤ m + 1 := ho
  set I := ({elimBind p o ι 1, elimBind p m ι 1} : Finset _)
  have hPolynomialIdentityEqBy_2 : ResidueGeometry.IsUniformLocal fun ω => ResidueGeometry.lowDigits p (o + 1) (isHomogeneousIdentity ι (basisVec 1 : VectorModPow p m) ω) := by
    have := (submoduleZModSubmoduleSubfield (ι := ι) (l := 1) (m := m)).comp
      (ResidueGeometry.cardEqFintypeCardCardSubtype (ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ (o + 1)))).toAddMonoidHom
        (ZMod.castHom_surjective (pow_dvd_pow p hle)))
    simp only [ResidueGeometry.polynomialIdentityEqZMod hle]
    exact this
  obtain ⟨g, hg, hgvImpl⟩ := ResidueGeometry.conj (Z := isHomogeneousIdentity ι (basisVec 1 : VectorModPow p o))
    (Z' := fun ω => ResidueGeometry.lowDigits p (o + 1) (isHomogeneousIdentity ι (basisVec 1 : VectorModPow p m) ω)) (I := I)
    (dependsOnSubmoduleSubfield (by simp [I]))
    (fun _ _ h => congrArg (ResidueGeometry.lowDigits p (o + 1)) (dependsOnSubmoduleSubfield (by simp [I]) h))
    (ResidueGeometry.ExportDependsOnTheory.bothInProof submoduleZModSubmoduleSubfield hPolynomialIdentityEqBy_2)
  have hd : Disjoint {elimBind p o ι 0} I := Finset.disjoint_singleton_left.2 (by
    simp only [I, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun e => zero_ne_one (ι.injective (congrArg Prod.snd e)),
      fun e => zero_ne_one (ι.injective (congrArg Prod.snd e))⟩)
  have hLocIdentity_12 : ResidueGeometry.moveVar g (isHomogeneousIdentity ι (basisVec 0 : VectorModPow p o)) = isHomogeneousIdentity ι (basisVec 0) :=
    IsAlgClosedCharZeroCondition.PrimeNeZeroCondition_16.locEqZ_3 hg hd (dependsOnSubmoduleSubfield (Finset.mem_singleton_self _))
  set a : VectorModPow p o := basisVec 0 + (p : ZMod (p ^ (o + 1))) ^ c • basisVec 1
  have ha : a 0 = 1 := by simp [a]
  have hy : S.G (gam U) (o + 1) (o + 1) (fun ω =>
      ResidueGeometry.lowDigits p (o + 1) (Za ω + (p : ZMod (p ^ (m + 1))) ^ c *
      isHomogeneousIdentity ι (basisVec 1 : VectorModPow p m) ω)) = g • S.wittVectorLow (gam U) lam ι (aevalIdentity_2 a) := by
    rw [show aevalIdentity_2 a = isHomogeneousMemAlgebraMap a (o + 1) from (addEqSpan a).symm,
        gamIdentity_5 S ok ι g (isUnitOneDFunLike ha) le_rfl]
    congr 1
    funext ω
    have e0 := congrFun hLocIdentity_12 ω
    have e1 := congrFun hgvImpl ω
    have ez := congrFun hred ω
    simp only [ResidueGeometry.moveVar, Function.comp_apply] at e0 e1 ez ⊢
    simp only [a, isHomogeneousIdentity, ResidueGeometry.formEqSym, ResidueGeometry.mulEqMvPolynomial] at e0 e1 ⊢
    have hp : ResidueGeometry.lowDigits p (o + 1) ((p : ZMod (p ^ (m + 1))) ^ c) =
        (p : ZMod (p ^ (o + 1))) ^ c := by
      rw [ResidueGeometry.polynomialIdentityEqZMod hle, map_pow, map_natCast]
    rw [ResidueGeometry.polynomialIdentityIdentity_2 hle, ResidueGeometry.polynomialIdentityIdentity hle, ez, e0, e1, hp]
  have up := (IsAlgClosedCharZeroCondition.lamAevalIdentity p W Dg S U lam o hU hI ok ι 0 (o + 1) le_rfl).2 g I hg hd
  have totalDegreeIffEval := (lamSubmoduleSubfield p W Dg S U lam o ι 0 hU hI ok).2 g I hg hd
  have hfix : N'.map (W.rank_act g) = N' := MatrixZModCondition.ext (by show g • N'.up = N'.up; rw [hMulEqDivMulLeSelf]; exact up)
    (by show g • N'.totalDegreeIffEval = N'.totalDegreeIffEval; rw [lamHunif_5]; exact totalDegreeIffEval)
  obtain ⟨c', hc'⟩ := existsAtTopGam S hU hI ok ι ha N' hMulEqDivMulLeSelf lamHunif_5
  refine ⟨c', hc'.mono fun D hD => ?_⟩
  have key := (MatrixZModCondition.TorCondition.isHomogeneousIff_2 (W.rank_act g)).2 hD
  rw [hfix] at key
  rw [hy]
  exact key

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

namespace ArithmeticAllDegreesFormCondition_56
variable {p : ℕ} [Fact p.Prime]

theorem matrixFinrank_2 [NeZero p] (y : WittVectorSubfieldCarrier p) : OrthonormalCondition (matrixFinrank y) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have := congrFun h false
  simp [matrixFinrank] at this

end ArithmeticAllDegreesFormCondition_56

end Arithmetic.AllDegreesForm.ModFibreTransportBotData

end

end
