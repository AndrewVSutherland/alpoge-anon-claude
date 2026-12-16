import P.ResidueGeometry.WittLinearExtensions.LamCondition

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules Arithmetic.AllDegreesForm
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure VectorModPow stableGLModPow basisVec ResidueGaussianGeometry PrimeDigitModel Core)

namespace ArithmeticAllDegreesFormCondition_53

variable {p : ℕ}

def toNatSimpAll : Bool ↪ ℕ := ⟨Bool.toNat, fun a b h => by cases a <;> cases b <;> simp_all⟩

@[simp] theorem valueEqZero_630 : toNatSimpAll false = 0 := rfl

@[simp] theorem oneIdentity_147 : toNatSimpAll true = 1 := rfl

theorem finsuppIdentity_7 {m : ℕ} (l : Bool) :
    (∑ k : Bool, (if k = l then 1 else 0 : ZMod (p ^ (m + 1))) • basisVec (toNatSimpAll k) : VectorModPow p m) = basisVec (toNatSimpAll l) := by
  cases l <;> simp

theorem updateEqSubmoduleZMod {m : ℕ} (ι : ℕ ↪ ℕ) (l : Bool) :
    Function.update (fun k : Bool => isHomogeneousIdentity ι (basisVec (toNatSimpAll k) : VectorModPow p m)) l
      (isHomogeneousIdentity ι (∑ k : Bool, (if k = l then 1 else 0 : ZMod (p ^ (m + 1))) • basisVec (toNatSimpAll k) : VectorModPow p m)) =
      submoduleZMod_20 (isHomogeneousIdentity ι (basisVec 0 : VectorModPow p m)) (isHomogeneousIdentity ι (basisVec 1 : VectorModPow p m)) 0 := by
  funext b ω
  cases l <;> cases b <;> simp [submoduleZMod_20, Function.update]

theorem submoduleZModGt_6 [Fact p.Prime] {m : ℕ} (ι : ℕ ↪ ℕ) :
    IsUniformLocal (fun ω b => submoduleZMod_20 (isHomogeneousIdentity ι (basisVec 0 : VectorModPow p m)) (isHomogeneousIdentity ι (basisVec 1 : VectorModPow p m)) 0 b ω) := by
  have h := (matrixZModZModGt (ι := ι) (1 : stableGLModPow p m) 2).comp
    (ResidueGeometry.uniqueApplySymmApply (Equiv.arrowCongr finTwoEquiv (Equiv.refl (ZMod (p ^ (m + 1))))))
  convert h using 1
  funext ω b
  cases b <;> simp [submoduleZMod_20, ResidueGeometry.column, Equiv.arrowCongr, finTwoEquiv]

variable [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W}

theorem lamEqAdd (S : PrimePowerFiltrationSystem D) {γ : ℝ → ℝ≥0} (hγ : IsWindowRangeWeight p γ) (lam : ℝ≥0) {m : ℕ} (ι : ℕ ↪ ℕ) {u : VectorModPow p m}
    (hu : SubgroupZModFinrankIdentityCondition u) : S.wittVectorLow γ lam ι (aevalIdentity_2 u) = S.G γ (m + 1) (m + 1) (isHomogeneousIdentity ι u) := by
  rw [show aevalIdentity_2 u = isHomogeneousMemAlgebraMap u (m + 1) from (addEqSpan u).symm, S.lamEqWittVector (submoduleFgSpanSingleton _ _), S.wittVectorEqAdd hγ hu le_rfl]

end ArithmeticAllDegreesFormCondition_53

open ArithmeticAllDegreesFormCondition_53 in
theorem lamHunif : ArithmeticAllDegreesFormCondition_53 := by
  intro lamHunif_4 hz p _ _ W _ D S U lam m hU hI ok o ho ξ finiteIndexInProof ι Za hξ hAevalIffEval hred hDepPos_3 hunif
  classical
  have hNeInProof : ∀ a b, elimBind p a ι 1 ≠ elimBind p b ι 0 := fun a b e => by
    have := ι.injective (congrArg Prod.snd e)
    simp at this
  set X := isHomogeneousIdentity ι (basisVec 1 : VectorModPow p m)
  have hAlgebraMapEqBy : ResidueGeometry.IsUniformLocal Za := by
    have := (ResidueGeometry.iffCardSubmoduleIndep.1 hunif).1 false
    convert this using 1
    funext ω
    simp [submoduleZMod_20]
  obtain ⟨I, hI1, hFinTwoEquiv⟩ := hDepPos_3
  obtain ⟨h, hAevalIdentity_4, hh⟩ := ResidueGeometry.conj (Z := isHomogeneousIdentity ι (basisVec 0 : VectorModPow p m)) (Z' := Za) (I := insert (elimBind p m ι 0) I)
    (dependsOnSubmoduleSubfield (Finset.mem_insert_self _ _)) (hFinTwoEquiv.mono (Finset.coe_subset.2 (Finset.subset_insert _ _)))
    (ResidueGeometry.ExportDependsOnTheory.bothInProof (lowDependsOn submoduleSubfield_7) hAlgebraMapEqBy)
  have hd1Impl : Disjoint ({elimBind p m ι 1} : Finset MixedAlphabetIndex) (insert (elimBind p m ι 0) I) := by
    simp [hI1, hNeInProof]
  have hX : ResidueGeometry.moveVar h X = X :=
    ResidueGeometry.Renaming.zIdentity_2 hAevalIdentity_4 hd1Impl.symm (dependsOnSubmoduleSubfield (Finset.mem_singleton_self _))
  obtain ⟨N, hN, hupImpl, hdn⟩ := hξ.1.2 ι toNatSimpAll true (fun k => if k = true then 1 else 0) (by simp)
  rw [updateEqSubmoduleZMod] at hN
  have hM := lamHunif_4 p W (m + 1) (S.gramEqDet (gam U) (m + 1)) ξ _ true N h (submoduleZModGt_6 ι)
    (fun a => (S.lamInProof_3 ok.pf ok.le).zMod_5 _ a h (submoduleZModGt_6 ι)) (fun w a hw => hξ.2.zMod_5 _ w a h (submoduleZModGt_6 ι) hw) hN
  have heq : (fun α => ResidueGeometry.moveVar h (submoduleZMod_20 (isHomogeneousIdentity ι (basisVec 0 : VectorModPow p m)) X 0 α)) = submoduleZMod_20 Za X 0 := by
    funext b ω
    cases b
    · simpa [submoduleZMod_20] using congrFun hh ω
    · simpa [submoduleZMod_20] using congrFun hX ω
  rw [heq] at hM
  refine ⟨⟨MatrixZModCondition.map (W.rank_act h) N, hM, ?_, ?_⟩, ?_⟩
  · change h • N.up = _
    rw [hupImpl, finsuppIdentity_7, oneIdentity_147, lamEqAdd S ok.pf lam ι submoduleSubfield_7,
      (S.eqvReflSubmoduleMatrix ok.pf le_rfl).eqv h _ (lowDependsOn submoduleSubfield_7)]
    exact congrArg _ hX
  · change h • N.totalDegreeIffEval = _
    rw [hdn]
    exact (hz p W D S U lam m ι 1 hU hI ok).2 h _ hAevalIdentity_4 hd1Impl
  have hredX : ResidueGeometry.IsUniformLocal fun ω => ResidueGeometry.lowDigits p (o + 1) (X ω) := by
    have := (ResidueGeometry.iffCardSubmoduleIndep.1 (polynomialIdentityGt hunif (k := fun _ => o + 1) fun _ => by omega)).1 true
    simpa [submoduleZMod_20] using this
  obtain ⟨h', hHhConj, hh'⟩ := ResidueGeometry.conj (Z := isHomogeneousIdentity ι (basisVec 1 : VectorModPow p o)) (Z' := fun ω => ResidueGeometry.lowDigits p (o + 1) (X ω))
    (I := {elimBind p o ι 1, elimBind p m ι 1}) (dependsOnSubmoduleSubfield (by simp))
    (fun x y hxy => congrArg (ResidueGeometry.lowDigits p (o + 1)) (dependsOnSubmoduleSubfield (I := {elimBind p o ι 1, elimBind p m ι 1}) (by simp) hxy))
    (ResidueGeometry.ExportDependsOnTheory.bothInProof (lowDependsOn submoduleSubfield_7) hredX)
  have hd2Impl : Disjoint ({elimBind p o ι 0} : Finset MixedAlphabetIndex) {elimBind p o ι 1, elimBind p m ι 1} := by
    simp [fun a b => (hNeInProof a b).symm]
  have hE0 : ResidueGeometry.moveVar h' (isHomogeneousIdentity ι (basisVec 0 : VectorModPow p o)) = isHomogeneousIdentity ι (basisVec 0 : VectorModPow p o) :=
    ResidueGeometry.Renaming.zIdentity_2 hHhConj hd2Impl.symm (dependsOnSubmoduleSubfield (Finset.mem_singleton_self _))
  obtain ⟨N', hN', hNormIdentity, hDistEqBy_17⟩ := hAevalIffEval.1.2 ι toNatSimpAll false (fun k => if k = false then 1 else 0) (by simp)
  rw [updateEqSubmoduleZMod] at hN'
  have hM' := lamHunif_4 p W (o + 1) (S.gramEqDet (gam U) (o + 1)) finiteIndexInProof _ false N' h' (submoduleZModGt_6 ι)
    (fun a => (S.lamInProof_3 ok.pf ok.le).zMod_5 _ a h' (submoduleZModGt_6 ι))
    (fun w a hw => hAevalIffEval.2.zMod_5 _ w a h' (submoduleZModGt_6 ι) hw) hN'
  have heq' : (fun α => ResidueGeometry.moveVar h' (submoduleZMod_20 (isHomogeneousIdentity ι (basisVec 0 : VectorModPow p o)) (isHomogeneousIdentity ι (basisVec 1 : VectorModPow p o)) 0 α)) =
      fun b ω => ResidueGeometry.lowDigits p (o + 1) (submoduleZMod_20 Za X 0 b ω) := by
    funext b ω
    cases b
    · simpa [submoduleZMod_20] using (congrFun hE0 ω).trans (congrFun hred ω).symm
    · simpa [submoduleZMod_20] using congrFun hh' ω
  rw [heq'] at hM'
  refine ⟨MatrixZModCondition.map (W.rank_act h') N', hM', ?_, ?_⟩
  · change h' • N'.up = _
    rw [hNormIdentity, finsuppIdentity_7, valueEqZero_630, lamEqAdd S ok.pf lam ι submoduleSubfield_7,
      (S.eqvReflSubmoduleMatrix ok.pf le_rfl).eqv h' _ (lowDependsOn submoduleSubfield_7), hE0]
  · change h' • N'.totalDegreeIffEval = _
    rw [hDistEqBy_17]
    exact (hz p W D S U lam o ι 0 hU hI ok).2 h' _ hHhConj hd2Impl

end Arithmetic.AllDegreesForm.ModFibreTransportBotData
