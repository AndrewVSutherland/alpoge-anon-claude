module
public import P.GaloisPrimeEstimates.ProjectiveLineWindows.ArithmeticAction

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.WeightedProjectiveModel
export _root_.ArithmeticProofFramework.ResidueGeometry.WeightedProjectiveModel (allIdentity rangeIdentity_17 pullIffPullMem matrixEqIntegral measureRealEq univFinsupp)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.WeightedProjectiveModel
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.FamElimInrDepNilData
export _root_.ArithmeticProofFramework.ResidueGeometry.FamElimInrDepNilData (mvPolynomialEqAlgOfSize)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.FamElimInrDepNilData
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.subgroupZMod_2
export _root_.ArithmeticProofFramework.ResidueGeometry.eventuallyFixingGL (derivationIdentity)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.subgroupZMod_2
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
export _root_.ArithmeticProofFramework.ResidueGeometry (valueNeZero_3 measurableSetEqIoc ringHomEqLamSubmodule matrixIdentity_11 setoidIdentity locInProof_3)
export _root_.ArithmeticProofFramework.ResidueGeometry (locIdentity_6 coordGt pointVector valueNeZero_5)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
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
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {ι ι' : ℕ ↪ ℕ}

theorem rangeIdentity_13 {n : ℕ} {d : FpSpace p} (hd : IsSupportedBelow p n d) :
    linearForm p ι d = fun ω => ∑ α : Fin n, d α * coordVar p (ι α) ω := by
  funext ω
  exact (Finsupp.sum_of_support_subset d hd _ (by simp)).trans (Finset.sum_range _)
theorem atTopInProof_20 (d : FpSpace p) : ∀ᶠ n in atTop, IsSupportedBelow p n d :=
  ((eventually_all_finset _).2 fun l _ => eventually_gt_atTop l).mono fun _ h l hl =>
    Finset.mem_range.2 (h l hl)
omit [Fact p.Prime] in
theorem disjointInProof_9 {s : Finset ℕ} {I : Finset MixedAlphabetIndex} (h : ∀ l ∈ s, coordIndex p (ι l) ∉ I) :
    Disjoint (cardLeMul p ι s) I :=
  by simpa [cardLeMul, Finset.disjoint_left] using h
omit [Fact p.Prime] in
theorem iNotMem_3 (ι : ℕ ↪ ℕ) (I : Finset MixedAlphabetIndex) : ∀ᶠ l in atTop, coordIndex p (ι l) ∉ I := by
  rw [← Nat.cofinite_eq_atTop]
  exact Tendsto.eventually (f := fun l => coordIndex p (ι l)) (Function.Injective.tendsto_cofinite
    ((Prod.mk_right_injective _).comp ι.injective)) I.eventually_cofinite_notMem
theorem isUnitLeMul (ι : ℕ ↪ ℕ) {n : ℕ} {B : FamElimInrDepNilData} {E : Fin n → MixedSampleSpace → ZMod p}
    (hE : IsUniformLocal fun ω α => E α ω) (hB : B.Is fun ω α => E α ω) : ∃ g : mixedRenamingGroup,
      (∀ d, IsSupportedBelow p n d → moveVar g (linearForm p ι d) = fun ω => ∑ α : Fin n, d α * E α ω) ∧
        g • negCoordinateFiltration W (cardLeMul p ι (Finset.range n)) = B.existsCharZeroIsAlgClosed W := by
  obtain ⟨g, hg, evalEqFderiv⟩ := FamElimInrDepNilData.mvPolynomialEqAlgOfSize logHeightLeLog hB hE (Fin.valEmbedding.trans ι)
  refine ⟨g, fun d hd => ?_, ?_⟩
  · rw [rangeIdentity_13 hd]
    funext ω
    exact Finset.sum_congr rfl fun α _ => congrArg (d α * ·) (congrFun (hg α) ω)
  · have : cardLeMul p ι (Finset.range n) =
        Finset.univ.image fun α : Fin n => coordIndex p (Fin.valEmbedding.trans ι α) := by
      ext; simp [cardLeMul, Fin.exists_iff]
    rw [this]
    exact FamElimInrDepNilData.subIdentityBackEq evalEqFderiv
theorem dIdentity_5 {d : FpSpace p} (hd : d ≠ 0) : ∃ g : eventuallyFixingGL p, g.1 (e p 0) = d := by
  obtain ⟨φ, hφ, h⟩ := ringHomEqLamSubmodule ![d] (linearIndependent_unique_iff.2 hd)
  obtain ⟨g, hg⟩ := eventuallyFixingGL.derivationIdentity ![d] φ hφ h
  exact ⟨g, by simpa using (hg 0).1⟩
theorem constIndicatorBase : IsBoundedWeight p 1 := IsBoundedWeight.const 1
variable [W.IsDense]
def outPrime (W : ResidueGaussianGeometry p) [W.IsDense] (ι : ℕ ↪ ℕ) : WeightedProjectiveModel p W.M where
  M₀ := W.M
  mass := W.mass
  a := arithmeticActionImpl W ι
  X := rootIff_2 W ι
  B := (measurableSetEqIoc W.mass (rootIff_2 W ι)).some
  φ := SubmoduleSystem.Hom.idImpl _
  rank_app _ _ _ := rfl
theorem outPrimeIdentity_2 {d : FpSpace p} (hd : d ≠ 0) : (outPrime W ι).F 1 d = entropyFiltration W (linearForm p ι d) :=
  WeightedProjectiveModel.allIdentity _ hd
theorem outPrimeEqForms {φ : FpDual p} (h₀ : φ ≠ 0) {s : Finset ℕ} (hs : LowStepFtopData s φ) :
    (outPrime W ι).H 1 φ = formsInProof_2 W ι s φ :=
  (WeightedProjectiveModel.rangeIdentity_17 _ (hs.cofiniteEqAtTopEventuallyCofinite h₀)).trans (rangeSInfIdentity hs)
variable {γ γ' : ℝ → ℝ≥0} (hγ : IsBoundedWeight p γ)
include hγ
theorem outPrimeIdentity_3 (g : eventuallyFixingGL p) {d : FpSpace p} (hd : d ≠ 0) :
    supportEqAlgebraMap ι g • (outPrime W ι).F γ d = (outPrime W ι).F γ (g.1 d) := by
  unfold WeightedProjectiveModel.F
  rw [dif_pos hγ, dif_pos hγ]
  exact ((outPrime W ι).B.ofWeight ⟨γ, hγ⟩).smul_F g d hd
theorem submoduleMatrixOutPrime {d₀ : FpSpace p} (h₀ : d₀ ≠ 0) : IsFixedByStabilizer (linearForm p ι d₀) ((outPrime W ι).F γ d₀) := by
  intro g hg
  obtain ⟨I, hI⟩ := g.2
  obtain ⟨i, hi, signIdentity⟩ :=
    ((atTopInProof_20 d₀).and (eventually_forall_ge_atTop.2 (iNotMem_3 ι I))).exists
  refine WeightedProjectiveModel.pullIffPullMem _ (submoduleSubmoduleMatrixMem {g}) i d₀ h₀ hi (fun c d hd hd' => ?_)
    (fun φ hφ hInjectiveEqMvPolynomial => ?_) hγ g (Set.mem_singleton g)
  · have ne : c • d₀ + d ≠ 0 := by
      obtain ⟨l, hl⟩ := Finsupp.support_nonempty_iff.2 hd
      have h0 : d₀ l = 0 := Finsupp.notMem_support_iff.1 fun h =>
        (Finset.mem_range.1 (hi h)).not_ge (hd' l hl)
      intro h
      exact Finsupp.mem_support_iff.1 hl (by simpa [h0] using DFunLike.congr_fun h l)
    rintro g rfl
    rw [outPrimeIdentity_2 ne, locIdentity _ (locInProof_8 _)]
    have hdd : ∀ ω, linearForm p ι d (g.1.symm ω) = linearForm p ι d ω := fun ω =>
      finsuppSumCongrEq fun l hl => coordIff.2 (congrFun (hI.fderivIdentity.1 ω) ⟨_, signIdentity l (hd' l hl)⟩)
    refine congrArg (entropyFiltration W) (funext fun ω => ?_)
    have h₁ := congrFun hg ω
    simp only [moveVar, Function.comp_apply, formEqSym, mulEqMvPolynomial] at h₁ ⊢
    rw [h₁, hdd]
  · obtain ⟨n, hn⟩ := (atTopRange hφ).exists
    have hs : LowStepFtopData (Finset.Ico i n) φ := fun l hl => (lt_or_ge l i).elim (hInjectiveEqMvPolynomial l) fun h =>
      hn l fun h' => hl (Finset.mem_Ico.2 ⟨h, Finset.mem_range.1 h'⟩)
    rintro g rfl
    rw [outPrimeEqForms hφ.1 hs]
    exact formsInProof_3 _ φ g I hI
      (disjointInProof_9 fun l hl => signIdentity l (Finset.mem_Ico.1 hl).1)
omit hγ in
theorem dNeTendsto (W : ResidueGaussianGeometry p) [W.IsDense] (ι ι' : ℕ ↪ ℕ) : ∃ g : ℕ → mixedRenamingGroup,
    (∀ d, ∀ᶠ n in atTop, moveVar (g n) (linearForm p ι d) = linearForm p ι' d) ∧ ∀ γ, IsBoundedWeight p γ → ∀ d, d ≠ 0 →
      Tendsto (fun n => g n • (outPrime W ι).F γ d) atTop (𝓝 ((outPrime W ι').F γ d)) := by
  have hB : ∀ n, (FamElimInrDepNilData.cardLeMul (cardLeMul p ι' (Finset.range n))).Is
      fun ω (α : Fin n) => coordVar p (ι' α) ω := fun n => by
      show Setoid.ker _ = coordinatePartition (cardLeMul p ι' (Finset.range n))
      rw [← setoidIdentity]
      refine Setoid.ext fun ω ω' => ?_
      rw [Setoid.ker_def, Setoid.ker_def, submoduleSizeIffCoord, funext_iff]
      simp [Fin.forall_iff]
  choose g hg hneg using fun n => isUnitLeMul (W := W) (E := fun α ω => coordVar p (ι' α) ω) ι
    (coordGt logHeightLeLog (Fin.valEmbedding.trans ι')) (hB n)
  have lim : ∀ d, ∀ᶠ n in atTop, moveVar (g n) (linearForm p ι d) = linearForm p ι' d := fun d =>
    (atTopInProof_20 d).mono fun n hn => (hg n d hn).trans (rangeIdentity_13 hn).symm
  refine ⟨g, lim, fun γ hγ d hd => ((outPrime W ι).toLinearMapMembership (outPrime W ι') (tendstoGtAtTop_15 g) 1 0
    (fun d hd => ?_) (fun φ hφ _ => ?_) hγ).1 d hd⟩
  · have hd : d ≠ 0 := fun h => hd (by simp [IsSupportedBelow, h])
    show Tendsto (fun n => g n • (outPrime W ι).F 1 d) atTop (𝓝 ((outPrime W ι').F 1 d))
    rw [outPrimeIdentity_2 hd, outPrimeIdentity_2 hd]
    refine tendsto_const_nhds.congr' ((lim d).mono fun n hn => ?_)
    beta_reduce
    rw [locIdentity _ (locInProof_8 d), hn]
  · show Tendsto (fun n => g n • (outPrime W ι).H 1 φ) atTop (𝓝 ((outPrime W ι').H 1 φ))
    refine tendsto_const_nhds.congr' ((atTopRange hφ).mono fun n hn => ?_)
    beta_reduce
    rw [outPrimeEqForms hφ.1 hn, outPrimeEqForms hφ.1 hn, formsEqLoc, (hneg n).trans (one_smul _ _), formsInProof_2]
    congr 2
    funext ω d
    exact (congrFun ((hg n d.1 d.2.1).trans (rangeIdentity_13 d.2.1).symm) ω).symm
omit hγ in
theorem outPrimeIdentity (W : ResidueGaussianGeometry p) [W.IsDense] (ι ι' : ℕ ↪ ℕ) : (outPrime W ι).m = (outPrime W ι').m := by
  obtain ⟨g, hg, -⟩ := dNeTendsto W ι ι'
  obtain ⟨n, hn, h₀⟩ := ((eventually_all.2 fun v => hg (pointVector v)).and (hg (e p 0))).exists
  have move : ∀ x, x ≠ 0 → moveVar (g n) (linearForm p ι x) = linearForm p ι' x →
      (outPrime W ι').F 1 x = g n • (outPrime W ι).F 1 x := fun x h0 hx => by
    rw [outPrimeIdentity_2 h0, outPrimeIdentity_2 h0, locIdentity _ (locInProof_8 x), hx]
  have line : ∀ v, onePointZMod_9 p (Finsupp.single 0 1) (Finsupp.single 1 1) v = pointVector v := fun v => by
    induction v using OnePoint.rec <;> rfl
  refine WeightedProjectiveModel.measureRealEq _ _ ?_ fun l => le_of_eq ?_
  · have h := (outPrime W ι').matrixEqIntegral constIndicatorBase constIndicatorBase (valueNeZero_3 0)
    rw [move _ (valueNeZero_3 0) h₀, matrixIdentity_11, WeightedProjectiveModel.matrixEqIntegral _ constIndicatorBase constIndicatorBase (valueNeZero_3 0)] at h
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1
      (by simpa [Measure.real] using h)
  · simp only [WeightedProjectiveModel.univFinsupp, line, radius]
    rw [← _root_.dist_smul (g n) _ 0, valueEqZero_4, actSubmoduleGt]
    simp only [move _ (valueNeZero_5 _) (hn _), smul_comm (g n) l]
theorem outPrimeEqLoc (ι ι' : ℕ ↪ ℕ) {d : FpSpace p} (hd : d ≠ 0) :
    (outPrime W ι').F γ d = locInProof_3 (linearForm p ι (e p 0)) ((outPrime W ι).F γ (e p 0)) (linearForm p ι' d) := by
  obtain ⟨h, rfl⟩ := dIdentity_5 hd
  obtain ⟨g, hg, lim⟩ := dNeTendsto W ι ι'
  have fix := submoduleMatrixOutPrime (W := W) (ι := ι) hγ (valueNeZero_3 0)
  obtain ⟨n, hn⟩ := (hg (e p 0)).exists
  have eq : (outPrime W ι').F γ (e p 0) = g n • (outPrime W ι).F γ (e p 0) := by
    refine tendsto_nhds_unique (lim γ hγ _ (valueNeZero_3 0)) (tendsto_const_nhds.congr' ?_)
    filter_upwards [hg (e p 0)] with m hm
    rw [← locIdentity_6 fix, ← locIdentity_6 fix, hm, hn]
  rw [← locIdentity_11 h (e p 0), ← hn, ← outPrimeIdentity_3 hγ h (valueNeZero_3 0), eq, smul_smul]
  exact (locIdentity_6 fix _).symm
end DupNamespaceIsDenseTheory

end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
