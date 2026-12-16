module
public import P.SmallPlaneModels.BranchClasses.AddEqBase2
public import P.SmallPlaneModels.BranchClasses.PrimeEqSubmodule
public import P.SmallPlaneModels.BranchClasses.QuotientIdeal
public import P.SmallPlaneModels.BranchClasses.FinInf5

@[expose] public section

noncomputable section

open ArithmeticProofFramework AlgebraicFunctionFields.V FunctionFieldDifferentials Polynomial IntermediateField Module Arithmetic.CurveReduction.TruncatedWittVectorCarrier Arithmetic.V.EffectiveForm
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic.CurveReduction

theorem BaseClassesPairLcInvData.LeadingDenominatorCondition.finInf_4 {s : BasisBranchData} {ψ φ A : Type} [CommRing A] {t : BaseClassesPairLcInvData s ψ φ A}
    {c : PivotSecondPowerLcInvData s ψ φ} {G : ℕ → ℕ} (hG : ValuationCondition G) {i b : ℕ} (h : t.LeadingDenominatorCondition c) (hT : LogConditionLeafData)
    (hs : s.SizePolyCentreClassesData (G^[i] b)) (hc : c.SizePolyCentreClassesData (G^[i] b)) (hdegImpl : t.SizePolyCentreClassesData (sizeSizeZero A) (G^[i] b)) :
    PrimeSubmoduleCondition_6 (G^[i + 60] b) (t.cardLeN c) (t.finInf c) := by
  classical
  have hP : ∀ f, ∃ k ≤ G^[i + 50] b, ∀ (p : ℕ) [Fact p.Prime] (j j' : BranchCarrier s.σ.g) (m : ℕ),
      j.1.1 * m + j'.1.1 = p + 1 → ∃ r ∈ submoduleInProof_17 p ((t.pair f).cardLeN t.base (c.first f) c.power) (k * p),
        ∀ (x : IsPointWittVectorCondition p A) (C : CoreCommRingAlgebraCoreData t.base x), C.subfieldInProof_25 j j' m = r x := fun f =>
    (h.pair f).primeEqSubmodule hG c.power_pos hc.power hs hdegImpl.base (hdegImpl.pair f)
  choose primeWittVector_2 coreInProof_108 coreInProof using hP
  obtain ⟨traceEqMul_2, hBaseInProof_8, hkT⟩ := h.addEqBase_2 hG hT hs hc hdegImpl
  have hg := s.σ.two_le
  have hIntermediateFieldNonneg : s.σ.irredInProof ≤ G^[i + 60] b := hG.up (hs.model.powBoundInProof_39 hG) (by omega)
  have hKn : 4 * (8 * s.σ.g - 8) + 2 ≤ G^[i + 60] b := by
    have e1 : 4 * (8 * s.σ.g - 8) ≤ G^[i + 4] b :=
      hG.mulLeMax (hG.subalgebraBound (i := i + 1) (by norm_num)) (mulLePow_19 hG hs.model.genusImpl)
    have e2 : 2 ≤ G^[i + 4] b := hG.subalgebraBound (i := i + 2) (by norm_num)
    exact hG.up (hG.add_memInProof e1 e2) (by omega)
  have hOneLeMul_2 : traceEqMul_2 ≤ G^[i + 60] b := hG.up hBaseInProof_8 (by omega)
  have hKP : ∀ f, primeWittVector_2 f + 1 ≤ G^[i + 60] b := fun f => hG.up (hG.succLeCastSucc (coreInProof_108 f)) (by omega)
  intro p _ hp x₀
  have hpd : s.σ.irredInProof < p := lt_of_le_of_lt hIntermediateFieldNonneg hp
  have hpn : 4 * (8 * s.σ.g - 8) + 2 < p := lt_of_le_of_lt hKn hp
  have hpT : traceEqMul_2 < p := lt_of_le_of_lt hOneLeMul_2 hp
  obtain ⟨m, j, h1, h2, h3, h4⟩ :=
    addIdentity_322 (n := 4 * (8 * s.σ.g - 8)) (p := p) (by omega) (by omega)
  let w : ValuationSubringNeZeroUnitGermData s.σ.g := ⟨j, by simp only [Finset.mem_Icc]; omega⟩
  let C : ∀ x : IsPointWittVectorCondition p A, CoreCommRingAlgebraCoreData t.base x := fun x => Classical.choice (h.base.coreSubfield hpd x)
  obtain ⟨a, ha⟩ := (C x₀).subfieldNeZero_5 h.base c.twoLePivot w (m := m) h1 h2
  refine ⟨fun x => (C x).subfieldInProof_25 c.twoLePivot ⟨w, a⟩ m, ha, ?_⟩
  rintro (f | f)
  · obtain ⟨r, hr, hrx⟩ := coreInProof f p c.twoLePivot ⟨w, a⟩ m h2
    refine ⟨depthInProof_2 p t.base.U ^ p * r, ?_, ?_⟩
    · have hU : t.base.U ∈ t.cardLeN c (.inl f) := Set.mem_insert _ _
      have hmem := mulMemAdd (powMemMul (depthMemSubmodule (p := p) hU) p) hr
      refine monotoneInProof_3 subset_rfl ?_ hmem
      calc p * 1 + primeWittVector_2 f * p = (primeWittVector_2 f + 1) * p := by ring
        _ ≤ G^[i + 60] b * p := Nat.mul_le_mul_right          p (hKP f)
    · rw [show t.finInf c (.inl f) = t.base.hSizeLeN from rfl, ← mul_assoc, ← mul_pow, ← map_mul,
        mul_comm t.base.hSizeLeN t.base.U, h.base.hMulEqOne, map_one, one_pow, one_mul]
      funext x
      exact hrx x (C x)
  · obtain ⟨r, hr, hrx⟩ := hkT p hpT f ⟨w, a⟩ m (show 4 * (8 * s.σ.g - 8) < j by omega) h2 C
    exact ⟨r, monotoneInProof_3 subset_rfl (Nat.mul_le_mul_right p hOneLeMul_2) hr, hrx⟩

end Arithmetic.CurveReduction
