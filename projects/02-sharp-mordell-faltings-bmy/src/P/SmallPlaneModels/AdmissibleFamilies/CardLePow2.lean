module
public import P.SmallPlaneModels.AdmissibleFamilies.MvPolynomialEqAeval
public import P.SmallPlaneModels.AdmissibleFamilies.SizeSizeZero
public import P.SmallPlaneModels.AdmissibleFamilies.ValueLeJump
import all P.SmallPlaneModels.AdmissibleFamilies.ValueLeJump

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField AlgebraicFunctionFields.V FunctionFieldDifferentials
open Arithmetic.V.EffectiveForm
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {G : ℕ → ℕ} {hT : LogConditionLeafData} {s : BasisBranchData} {d b : ℕ} {Ω : Type} {ψ φ : Type}

private theorem PivotSecondPowerLcInvData.sizeLePow_40 (hG : ValuationCondition G) {R : Type} [Field R] {ν : ProjectiveVarietiesCondition_2 R} {c : PivotSecondPowerLcInvData s ψ φ}
    (hs : s.SizePolyCentreClassesData b) (hc : c.SizePolyCentreClassesData b) {q : R} (hq : ν.size q ≤ b) (hDegreeOfNeZero : ν.size q⁻¹ ≤ b) (f : φ)
    (j : BranchCarrierCarrier s.σ.g) : ν.size (c.evalIff q q⁻¹ f j) ≤ G^[5] b := by
  rcases j with j | (_ | _)
  · have h8Impl : 8 * (8 * s.σ.g - 8) ≤ G^[4] b :=
      hG.mulLeMax (hG.subalgebraBound (i := 1) (by norm_num)) (mulLePow_19 hG (i := 0) hs.model.genusImpl)
    have he : 8 * (8 * s.σ.g - 8) * c.ε f ≤ G^[4] b :=
      (Nat.mul_le_mul_left _ (c.cardDepLe f)).trans (by rw [mul_one]; exact h8Impl)
    have hA : c.A * c.ε f ≤ G^[4] b :=
      (Nat.mul_le_mul_left _ (c.cardDepLe f)).trans (by rw [mul_one]; exact hG.lamInProof_2 4 hc.toAlgebraSubtype)
    simp only [PivotSecondPowerLcInvData.evalIff]
    exact ν.sizeLePow_10 hG (ν.derivIdealSheafIterate_pow_le hG (hG.lamInProof_2 4 hq) he) (ν.derivIdealSheafIterate_pow_le hG (hG.lamInProof_2 4 hDegreeOfNeZero) hA)
  · exact ν.sizeLePow hG
  · exact ν.logBound_2 hG

private theorem NumData.sizeLePow_45 (hG : ValuationCondition G) {R : Type} [CommRing R] {ν : ProjectiveVarietiesCondition_2 R} {κ : Type}
    {N i : ℕ} {t : NumData κ N R} (ht : t.SizePolyCentreClassesData ν (G^[i] b)) {z : R} (hz : z ∈ t.matrixInProof_74) :
    ν.size z ≤ G^[i + 2] b := by
  rcases hz with hz | hz
  · obtain ⟨c, ⟨k, l⟩, rfl⟩ := Set.mem_iUnion.1 hz
    exact ν.aevalIdentityLeMax hG (ν.starRingEndEqPadicAlgCl.aevalIdentityLeMax hG (ht.eqn c) l) k
  · obtain ⟨γ, k, rfl⟩ := Set.mem_iUnion.1 hz
    exact hG.up (ν.aevalIdentityLeMax hG (ht.trace γ) k) (by omega)

theorem PairHeightOneSpectrumRangeLaData.LamHeightOneSpectrumInfinitePlace.cardLePow {la : s.σ.Γ → TendstoFinsetSumCondition s.σ.g d} {X : BaseRedAlgebraMapOnFunData s.σ.g d}
    {e : Fin (corollariesLogCotangent s.σ.g d) → X.K} {C : PairHeightOneSpectrumRangeLaData la X e} {c : PivotSecondPowerLcInvData s ψ φ} {lam : BranchCarrier s.σ.g → ℝ}
    {B J : ℝ} (F : C.LamHeightOneSpectrumInfinitePlace c lam B) (hB : 0 ≤ B) (hJImpl : B ≤ J) :
    (sizeMax X.F J).size (F.U : X.F) ≤ 1 ∧ (sizeMax X.F J).size (F.q : X.F) ≤ 1 := by
  have hBLeSubmoduleSystem : B ≤ ((1 : ℕ) : ℝ) * max 1 J := by rw [Nat.cast_one, one_mul]; exact hJImpl.trans (le_max_right _ _)
  exact ⟨sizeMaxLeN ((F.logLeB hB).trans hBLeSubmoduleSystem), sizeMaxLeN (F.logBound_14.trans hBLeSubmoduleSystem)⟩

theorem PairHeightOneSpectrumRangeLaData.OriginValueCondition.cardLePow (hG : ValuationCondition G) (hs : s.SizePolyCentreClassesData b) (hd : d ≤ b) {V : LamLogCardBoundAdmissibleData hT s d Ω}
    (hV : V.SizePolyCentreClassesData b) {c : PivotSecondPowerLcInvData s ψ φ} (hc : c.SizePolyCentreClassesData b) {o : Ω} {U q : ℕ} {t : BaseClassesPairLcInvData s ψ φ (V.X o).F}
    (ht : (V.C o).OriginValueCondition c (V.f o) U q t) (hU : (sizeMax (V.X o).F (V.J o)).size (U : (V.X o).F) ≤ b)
    (hq : (sizeMax (V.X o).F (V.J o)).size (q : (V.X o).F) ≤ b) :
    t.classes.SizePolyCentreClassesData (sizeSizeZero _) (jump^[7] G b) ∧
      (∀ f, ∀ z ∈ t.cardLeN c (.inr f), (sizeMax (V.X o).F (V.J o)).size z ≤ jump^[7] G b) ∧
      ∀ f, (sizeMax (V.X o).F (V.J o)).size (t.finInf c f) ≤ jump^[7] G b := by
  set ν := sizeMax (V.X o).F (V.J o) with hν
  have hH : ValuationCondition (jump^[6] G) := hG.valuationConditionEffectiveForm 6
  have hDegreeOfNeZero : ν.size (q : (V.X o).F)⁻¹ ≤ b := by rw [hν, sizeMaxIdentity]; exact hq
  have hBernoulliEqBernoulli'EqZeroOfOdd : b ≤ (jump^[6] G)^[5] b := hH.lamInProof_2 5 le_rfl
  have finiteIndexInProof_17 : ∀ f η, (t.classes.table f η).SizePolyCentreClassesData ν ((jump^[6] G)^[6] b) := fun f η =>
    (LamLogCardBoundAdmissibleData.SizePolyCentreClassesData.mvPolynomialEqAeval_3 hG (hs.mono hBernoulliEqBernoulli'EqZeroOfOdd) (hd.trans hBernoulliEqBernoulli'EqZeroOfOdd) (hV.mono hBernoulliEqBernoulli'EqZeroOfOdd) o η
      (fun j => PivotSecondPowerLcInvData.sizeLePow_40 hH hs hc hq hDegreeOfNeZero f j) (ht.canonical f η)).mono
      (hG.xLeEffectiveForm_4 le_rfl le_rfl)
  have finsuppSingle_53 : ∀ f, ν.size (t.small c f) ≤ (jump^[6] G)^[0] b := fun f => by
    rw [BaseClassesPairLcInvData.small]
    split_ifs
    · rw [ht.U_eq]; exact hU
    · rw [ht.hBaseIdentity_2, hν, sizeMaxIdentity]; exact hU
  have hSizeIdentity_19 : ∀ f, ν.size (t.baseInProof_7 c f) ≤ (jump^[6] G)^[0] b := fun f => by
    rw [BaseClassesPairLcInvData.baseInProof_7]
    split_ifs
    · rw [ht.hBaseIdentity_2, hν, sizeMaxIdentity]; exact hU
    · rw [ht.U_eq]; exact hU
  have hKerSubschemeIsoScheme : ∀ f, ν.size (t.base.computableGt_4 ^ c.ε f) ≤ (jump^[6] G)^[2] b := fun f => by
    rw [ht.hBaseIdentity_3]
    exact ν.derivIdealSheafIterate_pow_le hH (hH.lamInProof_2 1 hDegreeOfNeZero) ((c.cardDepLe f).trans (hH.logBound_2 (i := 0)))
  have ha : ∀ k, ν.size ((V.C o).a k) ≤ (jump^[6] G)^[0] b := fun k => hV.aevalAevalInProof.value o k
  have nonnegativeLeMax : ∀ f j k, ν.size (t.part f j k) ≤ (jump^[6] G)^[3] b := fun f j k => by
    rw [ht.unfoldGt, raiseInProof]
    refine (sizeMaxBound _ _).trans (hH.add_memInProof ?_ ?_)
    · exact ν.mulLeMax hH (ν.coordLeWithZero hH (ha k) (ha j)) (ν.derivIdealSheafIterate_pow_le hH (finsuppSingle_53 f) (hc.raise f j k))
    · exact hH.up (ν.derivIdealSheafIterate_pow_le hH (finsuppSingle_53 f) (hc.lower f j k)) (by omega)
  refine ⟨⟨fun f j => sizeLeN _, fun f η => (finiteIndexInProof_17 f η).transcendentalEqFinrank.mono (hG.xLeEffectiveForm_3 (by norm_num) le_rfl)⟩,
    fun f z hz => hG.xLeEffectiveForm_3 (n := 8) (by norm_num) ?_, fun f => hG.xLeEffectiveForm_3 (n := 8) (by norm_num) ?_⟩
  · rcases hz with rfl | ((((rfl | hz) | ⟨r, hr, rfl⟩) | ⟨⟨j, k⟩, rfl⟩) | ⟨⟨j, k⟩, rfl⟩)
    · exact hH.up (finsuppSingle_53 f) (by omega)
    · exact hH.up (hKerSubschemeIsoScheme f) (by omega)
    · obtain ⟨η, hz⟩ := Set.mem_iUnion.1 hz
      obtain ⟨-, hz⟩ := Set.mem_iUnion.1 hz
      exact NumData.sizeLePow_45 hH (finiteIndexInProof_17 f η) hz
    · have hinv := eq_inv_of_mul_eq_one_right (ht.projSpec_2.fieldIdentityChart.branch.inverse _ _ (c.ne_of_mem f r hr))
      have hvImpl : ∀ k, ν.size (t.base.valueImpl k) ≤ (jump^[6] G)^[0] b := fun k => by
        rw [ht.projSpec_2.value]; exact ha k
      rw [CoreBranchComputableGtBranchData.matrixIdentity_3, hinv]
      refine hH.up (ν.mulLeMax hH (ν.coordLeWithZero hH (hvImpl _) (hvImpl _)) ?_) (by omega)
      rw [hν, sizeMaxIdentity]
      exact ν.coordLeWithZero hH (hvImpl _) (hvImpl _)
    · exact hH.up (nonnegativeLeMax f j k) (by omega)
    · show ν.size (t.hPartEqSmall f j k) ≤ _
      rw [ht.hSmallIdentity]
      exact hH.up ((sizeMaxBound _ _).trans (hH.add_memInProof (hH.up (finsuppSingle_53 f) (by omega)) (nonnegativeLeMax f j k)))
        (by omega)
  · rcases f with p | f
    · show ν.size t.base.hSizeLeN ≤ _
      rw [ht.hBaseIdentity_2, hν, sizeMaxIdentity]
      exact hH.lamInProof_2 8 hU
    · exact hH.up (ν.mulLeMax hH (hH.up (hSizeIdentity_19 f) (by omega)) (hKerSubschemeIsoScheme f)) (by omega)

end Arithmetic.CurveReduction
