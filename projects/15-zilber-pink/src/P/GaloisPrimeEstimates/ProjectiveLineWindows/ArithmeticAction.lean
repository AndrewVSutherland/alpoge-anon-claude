module

public import P.GaloisReductionEstimates.CoordinateRenamings.KerFormValues

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
export _root_.ArithmeticProofFramework.ResidueGeometry (Action valueEqZero_20 IsNonzeroFinitelySupported eventuallyFixingGL stableGL H)
export _root_.ArithmeticProofFramework.ResidueGeometry (PointHyperplaneModel matrixEqZero_6 uniqueApplySymmApply coordFunctional mulEqMvPolynomial submoduleInProof_34)
export _root_.ArithmeticProofFramework.ResidueGeometry (stableGLToRenaming matrixZModIdentity_2 renamingMatrixZMod signIdentityEquivFinGt indepIff)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.subgroupInProof_9
export _root_.ArithmeticProofFramework.ResidueGeometry.stableGL (ActsBelow atTopSubgroup)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.subgroupInProof_9
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.IsUniformLocal
export _root_.ArithmeticProofFramework.ResidueGeometry.IsUniformLocal (comp)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.IsUniformLocal
namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

set_option linter.dupNamespace false

noncomputable section

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
open _root_.ArithmeticProofFramework _root_.ArithmeticProofFramework.ResidueGeometry

open RadialMetricAction IsCompleteCAT0

namespace DupNamespaceIsDenseTheory

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {ι : ℕ ↪ ℕ}

theorem LowStepFtopData.mono {s t : Finset ℕ} {φ : FpDual p} (h : LowStepFtopData s φ) (hst : s ⊆ t) :
    LowStepFtopData t φ := fun l hl => h l fun hls => hl (hst hls)

theorem atTopRange {φ : FpDual p} (h : IsNonzeroFinitelySupported p φ) :
    ∀ᶠ n in atTop, LowStepFtopData (Finset.range n) φ := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 h.2
  exact Filter.eventually_atTop.2 ⟨N, fun n hn l hl => hN l (by simp at hl; omega)⟩

private theorem existsRange {s : Finset ℕ} {φ : FpDual p} (h : LowStepFtopData s φ) :
    ∃ n, LowStepFtopData (Finset.range n) φ :=
  ⟨s.sup id + 1, h.mono fun _ hl =>
    Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hl))⟩

theorem LowStepFtopData.cofiniteEqAtTopEventuallyCofinite {s : Finset ℕ} {φ : FpDual p} (h : LowStepFtopData s φ) (h₀ : φ ≠ 0) : IsNonzeroFinitelySupported p φ :=
  let ⟨n, hn⟩ := existsRange h
  ⟨h₀, Filter.eventually_atTop.2 ⟨n, fun m hm => hn m (by simpa using hm)⟩⟩

theorem finsuppSingleEqOfNe (l : ℕ) : LowStepFtopData {l} (coordFunctional p l) := fun m hm => by
  simp_all [coordFunctional]

def rangeSInf (W : ResidueGaussianGeometry p) (ι : ℕ ↪ ℕ) (φ : FpDual p) : W.M.F :=
  formsInProof_2 W ι (Finset.range (sInf {n | LowStepFtopData (Finset.range n) φ})) φ

theorem rangeSInfIdentity [W.IsDense] {s : Finset ℕ} {φ : FpDual p} (h : LowStepFtopData s φ) :
    rangeSInf W ι φ = formsInProof_2 W ι s φ := formsIdentity (Nat.sInf_mem (existsRange h)) h

theorem rangeSInfIdentity_5 [W.IsDense] (l : ℕ) : rangeSInf W ι (coordFunctional p l) = negCoordinateFiltration W (cardLeMul p ι {l}) := by
  have h0 : entropyFiltration W (formsImpl ι (hyp {l} (coordFunctional p l))) = entropyFiltration W (fun _ : MixedSampleSpace => ()) := by
    refine leAntisymmSetoidBoundEq (fun ω ω' _ => funext fun d => ?_) fun _ _ _ => rfl
    have hd : d.1 = 0 := Finsupp.ext fun m => by
      by_cases hm : m = l
      · subst hm; simpa [coordFunctional] using d.2.2
      · exact Finsupp.notMem_support_iff.1 fun h => hm (by simpa using d.2.1 h)
    simp [formsImpl, hd, linearForm]
  rw [rangeSInfIdentity (finsuppSingleEqOfNe l), formsInProof_2, h0, valueEqZero_20, xIdentity]

theorem submoduleSizeIdentity_13 (l : ℕ) : entropyFiltration W (linearForm p ι (e p l)) = entropyFiltration W (submoduleSize (cardLeMul p ι {l})) := by
  refine leAntisymmSetoidBoundEq (fun ω ω' h => ?_) fun ω ω' h => (submoduleSizeIffCoord ι).2 fun m hm => ?_
  · simpa [e, finsuppEqCoord] using (submoduleSizeIffCoord ι (s := {l})).1 h l (Finset.mem_singleton_self l)
  · simpa [Finset.mem_singleton.1 hm, e, finsuppEqCoord] using h

def supportEqAlgebraMap (ι : ℕ ↪ ℕ) : eventuallyFixingGL p →* mixedRenamingGroup :=
  (stableGLToRenaming p ι).comp (Subgroup.inclusion (show eventuallyFixingGL p ≤ stableGL (ZMod p) from fun _ h => h))

theorem locIdentity_11 (g : eventuallyFixingGL p) (d : FpSpace p) : moveVar (supportEqAlgebraMap ι g) (linearForm p ι d) = linearForm p ι (g.1 d) :=
  matrixZModIdentity_2 ι logHeightLeLog _ d

def arithmeticActionImpl (W : ResidueGaussianGeometry p) (ι : ℕ ↪ ℕ) : ResidueGeometry.Action (eventuallyFixingGL p) W.M where
  hom := (W.act.comapSubmodule (supportEqAlgebraMap ι)).hom
  one := (W.act.comapSubmodule (supportEqAlgebraMap ι)).one
  mul := (W.act.comapSubmodule (supportEqAlgebraMap ι)).mul
  rank_hom_app g := W.rank_act (supportEqAlgebraMap ι g)

theorem arithmeticActionIdentity_80 (g : eventuallyFixingGL p) (y : W.M.F) : (arithmeticActionImpl W ι).smul g y = supportEqAlgebraMap ι g • y := rfl

theorem sumSingleMapFinsuppSum {g : stableGL (ZMod p)} {n : ℕ} (hg : stableGL.ActsBelow g n) {d : FpSpace p} (hd : IsSupportedBelow p n d) :
    IsSupportedBelow p n (g.1 d) := by
  have hle : Finsupp.supported (ZMod p) (ZMod p) (↑(Finset.range n) : Set ℕ) ≤
      (Finsupp.supported (ZMod p) (ZMod p) (↑(Finset.range n) : Set ℕ)).comap
        ((g : FpSpace p ≃ₗ[ZMod p] FpSpace p) : FpSpace p →ₗ[ZMod p] FpSpace p) := by
    nth_rw 1 [Finsupp.supported_eq_span_single]
    exact Submodule.span_le.2 fun _ ⟨l, hl, e⟩ =>
      e ▸ Finset.coe_subset.2 (hg.2 l (Finset.mem_range.1 hl))
  exact Finset.coe_subset.1 (hle ((Finsupp.mem_supported _ _).2 (Finset.coe_subset.2 hd)))

theorem rangeSInfIdentity_4 [W.IsDense] (g : eventuallyFixingGL p) {φ : FpDual p} (hφ : IsNonzeroFinitelySupported p φ) :
    supportEqAlgebraMap ι g • rangeSInf W ι φ = rangeSInf W ι (φ ∘ₗ g.1.symm.toLinearMap) := by
  let inc := Subgroup.inclusion (show eventuallyFixingGL p ≤ stableGL (ZMod p) from fun _ h => h)
  obtain ⟨n, hg, hg', hn⟩ := ((stableGL.atTopSubgroup (inc g)).and
    ((stableGL.atTopSubgroup (inc g⁻¹)).and (atTopRange hφ))).exists
  have hn' : LowStepFtopData (Finset.range n) (φ ∘ₗ g.1.symm.toLinearMap) := fun l hl => by
    have hfix : g.1.symm (Finsupp.single l 1) = Finsupp.single l 1 := hg'.1 l (by simpa using hl)
    simpa [hfix] using hn l hl
  rw [rangeSInfIdentity hn, rangeSInfIdentity hn', formsEqLoc, formsInProof_2,
    oneSmulEq (g := supportEqAlgebraMap ι g) (I := cardLeMul p ι (Finset.range n)) (renamingMatrixZMod ι logHeightLeLog hg)]
  congr 1
  refine leAntisymmSetoidBoundEq (fun ω ω' h => funext fun d => ?_) (fun ω ω' h => funext fun d => ?_)
  · have key := congrFun h ⟨g.1 d.1, sumSingleMapFinsuppSum hg d.2.1, by simpa using d.2.2⟩
    have e := congrFun (locIdentity_11 (ι := ι) g d.1)
    simp only [formsImpl, moveVar, Function.comp] at key e ⊢
    rwa [e, e]
  · have key := congrFun h ⟨g.1.symm d.1, sumSingleMapFinsuppSum hg' d.2.1, d.2.2⟩
    have e := congrFun (locIdentity_11 (ι := ι) g (g.1.symm d.1))
    simp only [formsImpl, moveVar, Function.comp, LinearEquiv.apply_symm_apply] at key e ⊢
    rwa [← e, ← e]

theorem rangeSInfIdentity_3 {c : ZMod p} (hc : c ≠ 0) (φ : FpDual p) : rangeSInf W ι (c • φ) = rangeSInf W ι φ := by
  have hs : {n | LowStepFtopData (Finset.range n) (c • φ)} = {n | LowStepFtopData (Finset.range n) φ} := by
    ext n; simp [LowStepFtopData, hc]
  have hh : ∀ s, hyp s (c • φ) = hyp s φ := fun s => by ext d; simp [hyp, hc]
  rw [rangeSInf, rangeSInf, hs, formsInProof_2, formsInProof_2, hh]

theorem linearIndependentUniqueIffLinear {d : FpSpace p} (hd : d ≠ 0) : IsUniformLocal (linearForm p ι d) :=
  IsUniformLocal.comp (signIdentityEquivFinGt ι (fun _ : Unit => d) (linearIndependent_unique_iff.2 hd))
    (uniqueApplySymmApply (Equiv.funUnique Unit _))

theorem finTwoArrowEquivLinearIndependent {d d' : FpSpace p} (h : LinearIndependent (ZMod p) ![d, d']) :
    IsUniformLocal (pairVariables (linearForm p ι d) (linearForm p ι d')) :=
  IsUniformLocal.comp (signIdentityEquivFinGt ι ![d, d'] h) (uniqueApplySymmApply (finTwoArrowEquiv _))

theorem linearIndependentZMod_3 : LinearIndependent (ZMod p) ![e p 0, e p 1] :=
  LinearIndependent.pair_iff.2 fun s t hst => by
    simpa [e] using And.intro (congrArg (· 0) hst) (congrArg (· 1) hst)

theorem mulIdentity_214 {c : ZMod p} (hc : c ≠ 0) (E : MixedSampleSpace → ZMod p) : entropyFiltration W (fun ω => c * E ω) = entropyFiltration W E :=
  leAntisymmSetoidBoundEq (fun _ _ h => by simp only [h]) fun _ _ h => mul_left_cancel₀ hc h

theorem addIdentity_276 {d d' : FpSpace p} (h : LinearIndependent (ZMod p) ![d, d']) :
    entropyFiltration W (linearForm p ι (d + d')) ⊞₂ entropyFiltration W (linearForm p ι d') =
      entropyFiltration W (linearForm p ι d) ⊞₂ entropyFiltration W (linearForm p ι d') := by
  have h' := LinearIndependent.pair_add_left_iff.2 h
  rw [← (entropyFiltration_pair_and_orthogonal_of_indep (indepIff.1 (finTwoArrowEquivLinearIndependent (ι := ι) h')).2.2).1,
    ← (entropyFiltration_pair_and_orthogonal_of_indep (indepIff.1 (finTwoArrowEquivLinearIndependent (ι := ι) h)).2.2).1]
  refine leAntisymmSetoidBoundEq (fun ω ω' e => ?_) (fun ω ω' e => ?_) <;>
    simp only [pairVariables, Prod.mk.injEq, formEqSym] at e ⊢
  · exact ⟨by rw [e.1, e.2], e.2⟩
  · exact ⟨add_right_cancel (e.1.trans (by rw [e.2])), e.2⟩

variable [W.IsDense]

theorem rangeSInfIdentity_6 {φ : FpDual p} (hφ : LowStepFtopData {0, 1} φ) {d : FpSpace p} (hd : d ∈ hyp {0, 1} φ)
    (span : ∀ a b : ZMod p, φ (a • e p 0 + b • e p 1) = 0 →
      ∃ c : ZMod p, c • d = a • e p 0 + b • e p 1) :
    rangeSInf W ι φ = entropyFiltration W (linearForm p ι d) ⊞₂ negCoordinateFiltration W (cardLeMul p ι {0, 1}) := by
  have hsub : hyp {0, 1} φ ⊆ Submodule.span (ZMod p) {d} := by
    intro d' hd'
    have hdec : d' = d' 0 • e p 0 + d' 1 • e p 1 := by
      ext (_ | _ | l) <;> simp [e]
      exact Finsupp.notMem_support_iff.1 fun h => by simpa using hd'.1 h
    obtain ⟨c, hc⟩ := span (d' 0) (d' 1) (by rw [← hdec]; exact hd'.2)
    exact Submodule.mem_span_singleton.2 ⟨c, hc.trans hdec.symm⟩
  rw [rangeSInfIdentity hφ, formsInProof_2, formsIdentity_2 hd hsub]

omit [W.IsDense] in
private theorem shiftElimEq {n n' x y : W.M.F} (h : n ⊞₂ n' = 0) (hx : RadialMetricAction.IdealIndRenameBindData n n' x)
    (hy : RadialMetricAction.IdealIndRenameBindData n n' y) :
    (x ⊞₂ n) ⊞₂ (y ⊞₂ n) = ((x ⊞₂ y) ⊞₂ n) ⊞₂ n := by
  rw [← RadialMetricAction.IdealIndRenameBindData.elimInProof h (hx.box h (matrixIdentitySmul h)) hy, boxMidIdentityEq (x ⊞₂ n) y,
    ← RadialMetricAction.IdealIndRenameBindData.elimInProof h hy hx, boxMidIdentityEq y x]

theorem rangeSInfIdentity_2 : rangeSInf W ι (coordFunctional p 0 + coordFunctional p 1) ⊞₂ rangeSInf W ι (coordFunctional p 1) =
    rangeSInf W ι (coordFunctional p 0) ⊞₂ rangeSInf W ι (coordFunctional p 1) := by
  have s0 : (e p 0).support ⊆ {0, 1} := Finsupp.support_single_subset.trans (by simp)
  have s1 : (e p 1).support ⊆ {0, 1} := Finsupp.support_single_subset.trans (by simp)
  have sAImpl : ((-1 : ZMod p) • e p 1 + e p 0).support ⊆ {0, 1} :=
    Finsupp.support_add.trans (Finset.union_subset (Finsupp.support_smul.trans s1) s0)
  have hA := rangeSInfIdentity_6 (W := W) (ι := ι) (φ := coordFunctional p 0 + coordFunctional p 1) (fun l hl => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
      simp [coordFunctional, Ne.symm hl.1, Ne.symm hl.2]) ⟨sAImpl, by simp [coordFunctional, e]⟩ fun a b h => ⟨a, by
      simp [coordFunctional, e] at h
      rw [show b = -a by linear_combination h]
      module⟩
  have hB := rangeSInfIdentity_6 (W := W) (ι := ι) (d := e p 0) ((finsuppSingleEqOfNe 1).mono (by simp))
    ⟨s0, by simp [coordFunctional, e]⟩ fun a b h => ⟨a, by simp [coordFunctional, e] at h; simp [h]⟩
  have hC := rangeSInfIdentity_6 (W := W) (ι := ι) (d := e p 1) ((finsuppSingleEqOfNe 0).mono (by simp))
    ⟨s1, by simp [coordFunctional, e]⟩ fun a b h => ⟨b, by simp [coordFunctional, e] at h; simp [h]⟩
  have hi : LinearIndependent (ZMod p) ![(-1 : ZMod p) • e p 1, e p 0] := by
    rw [neg_one_smul, LinearIndependent.pair_neg_left_iff]
    exact LinearIndependent.pair_symm_iff.1 linearIndependentZMod_3
  have topInProof := submoduleSize_3 (W := W) (cardLeMul p ι {0, 1})
  have h := (boxMidIdentityEq _ _).trans topInProof
  have par := fun {y : W.M.F} (hy : RenamingDisjointCondition (cardLeMul p ι {0, 1}) y) =>
    RadialMetricAction.IdealIndRenameBindData.symm ((topInProof.sEqStep _).1 hy.comapBound)
  rw [hA, hB, hC, shiftElimEq h (par (locRenamingZIdentity sAImpl)) (par (locRenamingZIdentity s0)),
    shiftElimEq h (par (locRenamingZIdentity s1)) (par (locRenamingZIdentity s0)),
    addIdentity_276 hi, mulEqMvPolynomial, mulIdentity_214 (neg_ne_zero.2 one_ne_zero)]

def rootIff_2 (W : ResidueGaussianGeometry p) [W.IsDense] (ι : ℕ ↪ ℕ) : PointHyperplaneModel (arithmeticActionImpl W ι) where
  F d := entropyFiltration W (linearForm p ι d)
  H := rangeSInf W ι
  smul_F g d _ := by rw [arithmeticActionIdentity_80, locIdentity _ (locInProof_8 d), locIdentity_11]
  smul_H g _ hφ := rangeSInfIdentity_4 g hφ
  F_smul c d hc := by rw [mulEqMvPolynomial, mulIdentity_214 hc]
  H_smul _ φ hc := rangeSInfIdentity_3 hc φ
  mean := (matrixCondition (locInProof_8 _)).eNNRealLeBall
  antipodal := by
    rw [submoduleSizeIdentity_13, rangeSInfIdentity_5]
    exact submoduleSize_3 _
  conePairing_F_F_eq_zero := (entropyFiltration_pair_and_orthogonal_of_indep (indepIff.1 (finTwoArrowEquivLinearIndependent linearIndependentZMod_3)).2.2).2
  conePairing_F_H_eq_zero := by
    rw [rangeSInfIdentity_5]
    exact matrixEqZero_6 (disjointInProof_4 ι (by simp)) (matrixCondition (locInProof_8 _))
      (locRenamingZIdentity Finsupp.support_single_subset) (leTopMatrixCondition _)
  conePairing_H_H_eq_zero := by
    rw [rangeSInfIdentity_5, rangeSInfIdentity_5]
    exact matrixEqZero_6 (disjointInProof_4 ι (by simp)) (matrixCondition_11 _) (leTopMatrixCondition _) (leTopMatrixCondition _)
  box_F_add_self_left := addIdentity_276 linearIndependentZMod_3
  box_H_add_self_left := rangeSInfIdentity_2

end DupNamespaceIsDenseTheory

end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
