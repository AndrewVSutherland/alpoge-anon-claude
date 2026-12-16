module

public import P.ResidueBoxFamilies.CoefficientNets.FamMatrix
public import P.ResidueBoxFamilies.FamilyOperations.Restrict
public import P.ResidueBoxFamilies.FamilyOperations.EquivArrowProdEquivProdArrow
public import P.ResidueBoxFamilies.FamilyClosenessBounds.ProductSubmodules
public import P.GaloisPrimeEstimates.ScaleParameters.SpanIdentity
public import P.GaloisReductionEstimates.EquivariantFamilies.SubmoduleMatrix2
public import P.GaloisPrimeEstimates.ModulusChanges.CardStrictBound
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ProjectionToBaseCongr
public import P.Framework.PrimePowerFiltrations.EquivariantRules.SubmoduleMatrix
public import P.Framework.PrimePowerFiltrations.EquivariantRules.Subgroup
public import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2
public import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.MatrixDerivationCondition

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CoefficientNets.NeZeroMeasureTheoryTheory_2.RowMeasureTheoryTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter

def up {κ m k : ℕ} (injRingHom : k ≤ m) (β : matrixInProof_2 κ k) : matrixInProof_2 κ m :=
  (β.1, ⟨β.2, Nat.lt_of_lt_of_le β.2.isLt (Nat.succ_le_succ injRingHom)⟩)

section Helpers

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {κ m k Q q' : ℕ} [NeZero Q] [NeZero q']

private def transitionMapImpl (α : matrixInProof_2 κ m) (h : (α.2 : ℕ) ≤ k) : matrixInProof_2 κ k := (α.1, ⟨α.2, Nat.lt_succ_of_le h⟩)

private theorem injectiveInProof_8 (injRingHom : k ≤ m) : Function.Injective (up (κ := κ) injRingHom) := by
  intro i j hij
  simp only [up, Prod.mk.injEq, Fin.mk.injEq] at hij
  exact Prod.ext hij.1 (Fin.ext hij.2)

private def matrixInProof_752 (injRingHom : k ≤ m) : {α : matrixInProof_2 κ m // (α.2 : ℕ) ≤ k} ≃ matrixInProof_2 κ k where
  toFun a := transitionMapImpl a.1 a.2
  invFun β := ⟨up injRingHom β, Nat.lt_succ_iff.mp β.2.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem posGt (injRingHom : k ≤ m) {R : MixedSampleSpace → (matrixInProof_2 κ m → ZMod q')} (hR : IsUniformLocal R) :
    IsUniformLocal fun o β => R o (up injRingHom β) := by
  have h := submoduleIndep hR ((Equiv.piEquivPiSubtypeProd (fun α : matrixInProof_2 κ m => (α.2 : ℕ) ≤ k)
    fun _ => ZMod q').trans (Equiv.prodCongr (Equiv.arrowCongr (matrixInProof_752 injRingHom) (Equiv.refl _)) (Equiv.refl _)))
  exact submoduleSubmoduleHA (E' := fun o (a : {α : matrixInProof_2 κ m // ¬ (α.2 : ℕ) ≤ k}) => R o a.1) h

private def zMod_158 (n m : ℕ) (p : ZMod n × ZMod m) : ZMod n := p.1 - ((p.2.val : ℕ) : ZMod n)

private theorem zMod_172 (n m : ℕ) [NeZero n] [NeZero m] : SubmoduleCondition_3 (zMod_158 n m) := by
  intro c
  have e : {p : ZMod n × ZMod m // zMod_158 n m p = c} ≃ ZMod m :=
    { toFun := fun p => p.1.2
      invFun := fun x => ⟨(c + ((x.val : ℕ) : ZMod n), x), by simp [zMod_158]⟩
      left_inv := by
        rintro ⟨⟨a, b⟩, h⟩
        simp only [zMod_158] at h
        apply Subtype.ext
        apply Prod.ext
        · show c + ((b.val : ℕ) : ZMod n) = a
          rw [← h]; ring
        · rfl
      right_inv := fun x => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card, ZMod.card, mul_comm]

private def zMod_141 (n m : ℕ) : ZMod n × ZMod m ≃ ZMod n × ZMod m where
  toFun p := (p.1 - ((p.2.val : ℕ) : ZMod n), p.2)
  invFun p := (p.1 + ((p.2.val : ℕ) : ZMod n), p.2)
  left_inv p := Prod.ext (sub_add_cancel _ _) rfl
  right_inv p := Prod.ext (add_sub_cancel_right _ _) rfl

private theorem projIdentitySmulEq {Γ : Type} (Z : MixedSampleSpace → Γ) (c : ℝ≥0) (z : w.A.M.F) : projFixedByStabilizer Z (c • z) = c • projFixedByStabilizer Z z := by
  have hp := projIdentity (submoduleMatrixIsClosed Z).1 (submoduleMatrixIsClosed Z).2 z
  have hp1 : IsFixedByStabilizer Z (projFixedByStabilizer Z z) := hp.1
  have hp2 : conePairing z (projFixedByStabilizer Z z) = radius (projFixedByStabilizer Z z) ^ 2 := hp.2.1
  have hp3 : ∀ u, IsFixedByStabilizer Z u → conePairing z u ≤ conePairing (projFixedByStabilizer Z z) u := fun u hu => hp.2.2.1 u hu
  refine DependsOnIndATheory.projEqU (submoduleMatrixIsClosed Z).1 (submoduleMatrixIsClosed Z).2 ((submoduleMatrixIsClosed Z).1.smul c _ hp1)
    (fun v hvImpl => ?_) ?_
  · rw [RadialMetricAction.matrixIdentity_4, RadialMetricAction.matrixIdentity_4]
    exact mul_le_mul_of_nonneg_left (hp3 v hvImpl) (NNReal.coe_nonneg c)
  · rw [RadialMetricAction.valuationIdentity_3, RadialMetricAction.matrixIdentity_9, hp2]
    exact le_of_eq (by ring)

private theorem matrixConditionMatrixConditionEq {Γ Δ : Type} {L : MixedSampleSpace → Γ} {L' : MixedSampleSpace → Δ} (hCardinalIdentity_2 : Indep L L')
    {x y y' : w.A.M.F} (hx : x.firstMoment = 0) (hxL : IsFixedByStabilizer L x) (hy : IsFixedByStabilizer L' y) (hy' : IsFixedByStabilizer L' y') :
    (x ⊞₂ y) ⊞₂ y' = x ⊞₂ (y ⊞₂ y') := by
  have i0 : IsPolarToInvariants (0 : w.A.M.F) := matrixCondition_2 (by rw [L2Filtration.valueEqZero_6])
  have hMatrixConditionIdentity_12 : IsPolarToInvariants (x ⊞₂ 0) := by rw [boxEqTop]; exact matrixCondition_2 hx
  have h := (distIdentity_2 (W := w.A.toGaussianGeometry) hCardinalIdentity_2 (matrixCondition_2 hx) i0 hMatrixConditionIdentity_12 hxL (ResidueGeometry.MvPolynomialReflMoveIntegerCases.submoduleMatrix_12 L) hy hy').2.2
  simpa only [xIdentity, boxEqTop] using h

private def famZMod_31 (lam c' : ℝ≥0) (F : matrixInProof_2 κ m → FamImpl w (ZMod Q)) (G : matrixInProof_2 κ k → FamImpl w (ZMod q'))
    (α : matrixInProof_2 κ m) : FamImpl w (ZMod Q × ZMod q') :=
  if h : (α.2 : ℕ) ≤ k then
    FamilyOperations.add (FamilyOperations.comapSubmodule (zMod_158 Q q') (zMod_172 Q q') (F α))
      (FamilyOperations.add (FamilyOperations.comapSubmodule Prod.snd FamilyOperations.toFunInvFunMap (FamImpl.filterLocal lam))
        (FamilyOperations.comapSubmodule Prod.snd FamilyOperations.toFunInvFunMap (FamImpl.smul c' (G (transitionMapImpl α h)))))
  else FamilyOperations.comapSubmodule Prod.fst FamilyOperations.toFunInvFunMap_2 (F α)

private theorem pushFamZMod_2 (injRingHom : k ≤ m) (lam c' : ℝ≥0) {F H : matrixInProof_2 κ m → FamImpl w (ZMod Q)}
    {G : matrixInProof_2 κ k → FamImpl w (ZMod q')} {e : matrixInProof_2 κ m → ℝ}
    (hlowImpl : ∀ (β : matrixInProof_2 κ k) (Z : MixedSampleSpace → ZMod Q) (X' : MixedSampleSpace → ZMod q'), IsUniformLocal (fun o => (Z o, X' o)) →
      dist (projFixedByStabilizer Z (((F (up injRingHom β)).Y (fun o => Z o - ((X' o).val : ZMod Q)) ⊞₂ c' • (G β).Y X') ⊞₂
        lam • entropyFiltration w.A.toGaussianGeometry X')) ((H (up injRingHom β)).Y Z) ≤ e (up injRingHom β))
    (hAddBound_17 : ∀ α : matrixInProof_2 κ m, k < (α.2 : ℕ) → FamilyOperations.CondSuccCondition (F α) (H α) (e α)) (α : matrixInProof_2 κ m) :
    FamilyOperations.CondSuccCondition (FamilyOperations.push (famZMod_31 lam c' F G α)) (H α) (e α) := by
  intro Z hZImpl
  obtain ⟨X', hX', overIndep_2⟩ := isRatLeSqrt (ZMod q') hZImpl.1
  have setoidInProof_19 : IsUniformLocal (pairVariables Z X') := indepIff.2 ⟨hZImpl, hX', overIndep_2.symm⟩
  rw [FamilyOperations.pushIdentity _ Z X' setoidInProof_19]
  by_cases h : (α.2 : ℕ) ≤ k
  · have hL : IsUniformLocal (pairVariables (fun o => Z o - ((X' o).val : ZMod Q)) X') := submoduleIndep setoidInProof_19 (zMod_141 Q q')
    obtain ⟨hValueNonneg_33, -, isIntegralInProof_182⟩ := indepIff.1 hL
    have hvalImpl : (famZMod_31 lam c' F G α).Y (pairVariables Z X') =
        ((F α).Y (fun o => Z o - ((X' o).val : ZMod Q)) ⊞₂ c' • (G (transitionMapImpl α h)).Y X') ⊞₂
          lam • entropyFiltration w.A.toGaussianGeometry X' := by
      unfold famZMod_31
      rw [dif_pos h]
      show (F α).Y (fun o => Z o - ((X' o).val : ZMod Q)) ⊞₂
        (lam • entropyFiltration w.A.toGaussianGeometry X' ⊞₂ c' • (G (transitionMapImpl α h)).Y X') = _
      rw [boxMidIdentityEq (lam • _) (c' • _)]
      exact (matrixConditionMatrixConditionEq isIntegralInProof_182 ((F α).mean _ hValueNonneg_33) ((F α).fix _ hValueNonneg_33)
        ((FamImpl.smul c' (G (transitionMapImpl α h))).fix X' hX') ((FamImpl.filterLocal lam).fix X' hX')).symm
    rw [hvalImpl]
    exact hlowImpl (transitionMapImpl α h) Z X' setoidInProof_19
  · have hvalImpl : (famZMod_31 lam c' F G α).Y (pairVariables Z X') = (F α).Y Z := by
      unfold famZMod_31
      rw [dif_neg h]
      rfl
    rw [hvalImpl, InjInjectivePadicValNatData.vIdentity_5 ((F α).fix Z hZImpl)]
    exact hAddBound_17 α (by omega) Z hZImpl

private def zMod_119 (injRingHom : k ≤ m) (F : matrixInProof_2 κ m → FamImpl w (ZMod Q)) (X : MixedSampleSpace → matrixInProof_2 κ m → ZMod Q)
    (R : MixedSampleSpace → matrixInProof_2 κ m → ZMod q') (α : matrixInProof_2 κ m) : w.A.M.F :=
  if (α.2 : ℕ) ≤ k then (F α).Y (fun o => X o α - (((R o α).val : ℕ) : ZMod Q)) else (F α).Y fun o => X o α

private def lamInProof_64 (injRingHom : k ≤ m) (lam c' : ℝ≥0) (G : matrixInProof_2 κ k → FamImpl w (ZMod q')) (R : MixedSampleSpace → matrixInProof_2 κ m → ZMod q')
    (β : matrixInProof_2 κ k) : w.A.M.F :=
  lam • entropyFiltration w.A.toGaussianGeometry (fun o => R o (up injRingHom β)) ⊞₂ c' • (G β).Y fun o => R o (up injRingHom β)

private def lamTransitionMap (injRingHom : k ≤ m) (lam c' : ℝ≥0) (G : matrixInProof_2 κ k → FamImpl w (ZMod q')) (R : MixedSampleSpace → matrixInProof_2 κ m → ZMod q')
    (α : matrixInProof_2 κ m) : w.A.M.F :=
  if h : (α.2 : ℕ) ≤ k then lamInProof_64 injRingHom lam c' G R (transitionMapImpl α h) else 0

private theorem zMod_8 (injRingHom : k ≤ m) (c a b lam c' : ℝ≥0) (ha : a = c * lam) (hb : b = c * c')
    (F : matrixInProof_2 κ m → FamImpl w (ZMod Q)) (G : matrixInProof_2 κ k → FamImpl w (ZMod q'))
    (X : MixedSampleSpace → matrixInProof_2 κ m → ZMod Q) (R : MixedSampleSpace → matrixInProof_2 κ m → ZMod q') (hV : IsUniformLocal fun o α => (X o α, R o α))
    (hU : IsUniformLocal fun o β => R o (up injRingHom β)) :
    (FamilyOperations.comapSubmodule (matrixZMod_24 (κ := κ) (m := m) (k := k) Q q') (FamilyOperations.uniqueApplySymmApply _)
      (famMatrix_4 (FamImpl.smul c (FamImpl.productSubmodules F)) (FamilyOperations.add (FamImpl.filterLocal a) (FamImpl.smul b (FamImpl.productSubmodules G))))).Y
        (pairVariables X fun o β => R o (up injRingHom β)) =
      c • (FamImpl.productSubmodules (famZMod_31 lam c' F G)).Y fun o α => (X o α, R o α) := by
  obtain ⟨hOneIdentity_15, hFilterIdentity⟩ := (iffCardSubmoduleIndep (E := fun α o => (X o α, R o α))).1 hV
  obtain ⟨hUuImpl, hIndepEqAlgebraicIndependent⟩ := (iffCardSubmoduleIndep (E := fun β o => R o (up injRingHom β))).1 hU
  have hC := fun α : matrixInProof_2 κ m => submoduleMatrix_19 w.A (fun o => (X o α, R o α))
  have aevalInProof_82 : ∀ α, IsUniformLocal fun o => R o α := fun α => submoduleHASubmodule (hOneIdentity_15 α)
  have hXLeExp : ∀ α, IsUniformLocal fun o => X o α := fun α => submoduleSubmoduleHA (hOneIdentity_15 α)
  have hembImpl : ∀ α o, ((((matrixInProof_206 (m := m) k fun β => (((R o (up injRingHom β)).val : ℕ) : ℤ)) α : ℤ)) : ZMod Q) =
      if (α.2 : ℕ) ≤ k then (((R o α).val : ℕ) : ZMod Q) else 0 := by
    intro α o
    unfold matrixInProof_206
    split_ifs with h
    · exact Int.cast_natCast _
    · exact Int.cast_zero
  have hf : (fun α => (F α).Y fun o => X o α -
      ((((matrixInProof_206 (m := m) k fun β => (((R o (up injRingHom β)).val : ℕ) : ℤ)) α : ℤ)) : ZMod Q)) = zMod_119 injRingHom F X R := by
    funext α
    unfold zMod_119
    split_ifs with h
    · congr 1; funext o; rw [hembImpl, if_pos h]
    · congr 1; funext o; rw [hembImpl, if_neg h, sub_zero]
  have hSubsetAdjoinIdentity_2 : ∀ α, zMod_119 injRingHom F X R α ∈ submoduleMatrix_14 w.A (fun o => (X o α, R o α)) := by
    intro α
    unfold zMod_119
    split_ifs with h
    · have hS : IsUniformLocal fun o => zMod_158 Q q' (X o α, R o α) :=
        FamilyOperations.comapGt (zMod_172 Q q') _ (hOneIdentity_15 α)
      exact ⟨IsFixedByStabilizer.mono ((F α).fix _ hS) (fun ω ω' h => congrArg (zMod_158 Q q') h), (F α).mean _ hS⟩
    · exact ⟨IsFixedByStabilizer.mono ((F α).fix _ (hXLeExp α)) (fun ω ω' h => congrArg Prod.fst h), (F α).mean _ (hXLeExp α)⟩
  have hLamEqBy_29 : ∀ α, lamTransitionMap injRingHom lam c' G R α ∈ submoduleMatrix_14 w.A (fun o => (X o α, R o α)) := by
    intro α
    unfold lamTransitionMap
    split_ifs with h
    · have logHeightInProof_10 : entropyFiltration w.A.toGaussianGeometry (fun o => R o α) ∈ submoduleMatrix_14 w.A (fun o => (X o α, R o α)) :=
        ⟨IsFixedByStabilizer.mono (submoduleMatrix_3 (aevalInProof_82 α).1) (fun ω ω' h => congrArg Prod.snd h), FamilyOperations.valueEqZero_63 _ (aevalInProof_82 α).1⟩
      have hG : (G (transitionMapImpl α h)).Y (fun o => R o α) ∈ submoduleMatrix_14 w.A (fun o => (X o α, R o α)) :=
        ⟨IsFixedByStabilizer.mono ((G _).fix _ (aevalInProof_82 α)) (fun ω ω' h => congrArg Prod.snd h), (G _).mean _ (aevalInProof_82 α)⟩
      exact (hC α).box _ ((hC α).smul lam _ logHeightInProof_10) _ ((hC α).smul c' _ hG)
    · exact ⟨FamilyOperations.submoduleMatrix_41 _, FamilyOperations.valueEqZero_85⟩
  have h1 : boxSum Finset.univ (lamInProof_64 injRingHom lam c' G R) = boxSum Finset.univ (lamTransitionMap injRingHom lam c' G R) := by
    obtain ⟨K, hK, hmem, -⟩ := matrixConditionMembership hFilterIdentity (x := lamTransitionMap injRingHom lam c' G R)
      fun α => ⟨matrixCondition_2 (hLamEqBy_29 α).2, (hLamEqBy_29 α).1⟩
    have e1 := spanIdentity_42 hK (lamTransitionMap injRingHom lam c' G R) hmem (up injRingHom) Finset.univ
      fun i _ j _ hij => injectiveInProof_8 injRingHom hij
    have e2 := spanIdentity_62 hK (lamTransitionMap injRingHom lam c' G R) hmem _ Finset.univ (Finset.univ.image (up injRingHom)) rfl
      (Finset.subset_univ _) fun α _ hα => by
        unfold lamTransitionMap
        rw [dif_neg]
        intro h
        exact hα (Finset.mem_image.2 ⟨transitionMapImpl α h, Finset.mem_univ _, rfl⟩)
    rw [e2, ← e1]
    congr 1
    funext β
    unfold lamTransitionMap
    rw [dif_pos (show ((up injRingHom β).2 : ℕ) ≤ k from Nat.lt_succ_iff.mp β.2.isLt)]
    rfl
  have h2 : lam • entropyFiltration w.A.toGaussianGeometry (fun o β => R o (up injRingHom β)) ⊞₂
      c' • boxSum Finset.univ (fun β => (G β).Y fun o => R o (up injRingHom β)) = boxSum Finset.univ (lamInProof_64 injRingHom lam c' G R) := by
    have hFUImpl : entropyFiltration w.A.toGaussianGeometry (fun o β => R o (up injRingHom β)) =
        boxSum Finset.univ fun β => entropyFiltration w.A.toGaussianGeometry fun o => R o (up injRingHom β) :=
      (spanIdentity_11 w.A hIndepEqAlgebraicIndependent fun β => (hUuImpl β).1).symm
    rw [hFUImpl, ResidueGeometry.spanIdentity_3, ResidueGeometry.spanIdentity_3]
    exact (distIdentity_18 w.A hIndepEqAlgebraicIndependent
      (fun β => (submoduleMatrix_19 w.A _).smul lam _ ⟨submoduleMatrix_3 (hUuImpl β).1, FamilyOperations.valueEqZero_63 _ (hUuImpl β).1⟩)
      (fun β => (submoduleMatrix_19 w.A _).smul c' _ ⟨(G β).fix _ (hUuImpl β), (G β).mean _ (hUuImpl β)⟩)).2
  have h3 := (distIdentity_18 w.A hFilterIdentity hSubsetAdjoinIdentity_2 hLamEqBy_29).2
  have h4 : (fun α => zMod_119 injRingHom F X R α ⊞₂ lamTransitionMap injRingHom lam c' G R α) =
      fun α => (famZMod_31 lam c' F G α).Y fun o => (X o α, R o α) := by
    funext α
    unfold zMod_119 lamTransitionMap famZMod_31
    split_ifs with h
    · rfl
    · rw [boxEqTop]; rfl
  show c • boxSum Finset.univ (fun α => (F α).Y fun o => X o α -
      ((((matrixInProof_206 (m := m) k fun β => (((R o (up injRingHom β)).val : ℕ) : ℤ)) α : ℤ)) : ZMod Q)) ⊞₂
      (a • entropyFiltration w.A.toGaussianGeometry (fun o β => R o (up injRingHom β)) ⊞₂
        b • boxSum Finset.univ (fun β => (G β).Y fun o => R o (up injRingHom β))) = _
  rw [hf, ha, hb, mul_smul, mul_smul, ← boxIdentity, ← boxIdentity, h2, h1, h3, h4]
  rfl

end Helpers

theorem famMatrixFam {w : ZeroFreeHalfPlane.PairMemDomUpperData} {κ m k Q q' : ℕ} [NeZero Q] [NeZero q'] (injRingHom : k ≤ m)
    (c a b lam c' : ℝ≥0) (ha : a = c * lam) (hb : b = c * c')
    {F H : matrixInProof_2 κ m → FamImpl w (ZMod Q)} {G : matrixInProof_2 κ k → FamImpl w (ZMod q')} {e : matrixInProof_2 κ m → ℝ} (he : ∀ α, 0 ≤ e α)
    (hlowImpl : ∀ (β : matrixInProof_2 κ k) (Z : MixedSampleSpace → ZMod Q) (X' : MixedSampleSpace → ZMod q'), IsUniformLocal (fun o => (Z o, X' o)) →
      dist (projFixedByStabilizer Z (((F (up injRingHom β)).Y (fun o => Z o - ((X' o).val : ZMod Q)) ⊞₂ c' • (G β).Y X') ⊞₂
        lam • entropyFiltration w.A.toGaussianGeometry X')) ((H (up injRingHom β)).Y Z) ≤ e (up injRingHom β))
    (hAddBound_17 : ∀ α : matrixInProof_2 κ m, k < (α.2 : ℕ) → FamilyOperations.CondSuccCondition (F α) (H α) (e α)) :
    FamilyOperations.CondSuccCondition (famMatrix_3 (FamImpl.smul c (FamImpl.productSubmodules F)) (FamilyOperations.add (FamImpl.filterLocal a) (FamImpl.smul b (FamImpl.productSubmodules G))))
      (FamImpl.smul c (FamImpl.productSubmodules H)) (c * √(∑ α, e α ^ 2)) := by
  have hN := FamilyOperations.CondSuccCondition.smul c (FamilyOperations.CondSuccCondition.productSubmodules fun α => pushFamZMod_2 (F := F) (H := H) (G := G) injRingHom lam c' hlowImpl hAddBound_17 α)
  intro X hX
  obtain ⟨R, hR, overIndep_2⟩ := isRatLeSqrt (matrixInProof_2 κ m → ZMod q') hX.1
  have hXR : IsUniformLocal (pairVariables X R) := indepIff.2 ⟨hX, hR, overIndep_2.symm⟩
  have hV : IsUniformLocal fun o α => (X o α, R o α) := submoduleIndep hXR FamilyOperations.equivArrowProdEquivProdArrow
  have hU := posGt injRingHom hR
  have evalInProof_31 : IsUniformLocal (pairVariables X fun o β => R o (up injRingHom β)) :=
    indepIff.2 ⟨hX, hU, Indep.mono overIndep_2.symm (fun _ _ h => h) fun ω ω' h => by simp only [h]⟩
  have hvalImpl : (famMatrix_3 (FamImpl.smul c (FamImpl.productSubmodules F)) (FamilyOperations.add (FamImpl.filterLocal a) (FamImpl.smul b (FamImpl.productSubmodules G)))).Y X =
      ((FamImpl.productSubmodules fun α => FamilyOperations.push (famZMod_31 lam c' F G α)).smul c).Y X := by
    show (FamilyOperations.push _).Y X = c • (FamImpl.productSubmodules fun α => FamilyOperations.push (famZMod_31 lam c' F G α)).Y X
    rw [FamilyOperations.pushIdentity _ X _ evalInProof_31, zMod_8 injRingHom c a b lam c' ha hb F G X R hV hU, projIdentitySmulEq,
      ← FamilyOperations.pushEqFam (famZMod_31 lam c' F G) X hX, FamilyOperations.pushIdentity _ X R hXR]
    rfl
  rw [hvalImpl]
  exact hN X hX

end ArtinLSeries.CoefficientNets.NeZeroMeasureTheoryTheory_2.RowMeasureTheoryTheory
