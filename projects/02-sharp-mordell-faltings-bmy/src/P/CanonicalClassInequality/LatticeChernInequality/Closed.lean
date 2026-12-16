import P.CanonicalClassInequality.LatticeChernInequality.MapIdMulLeft
import P.CanonicalClassInequality.LatticeChernInequality.StatementEqProofType

noncomputable section

namespace Arithmetic.Parshin.LatticeChernInequality

open Module FunctionFieldCurves IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem readConditionGtImage {L Ω K F W σ : Type} [Field L] [Field Ω] [Field K] [Field F] [Algebra L Ω] [Algebra Ω K]
    [Algebra F K] [IsAlgClosed K] [AddCommGroup W] [Module K W] [Fintype σ] {o : monomialOrder σ} {G : Finset W} {e : Basis σ K W}
    {M : σ → IsPrimeTrdegCondition K} {E : IsPrimeTrdegCondition K} {H : σ → Finset (σ →₀ F)} (h : ValuationValuationSubringIsLocalData L Ω o G e M E H) (S₀ : Finset F) {m : ℕ}
    {α : σ →₀ ℕ} (hα : ∑ i, α i = m) :
    ReadCondition L Ω (mono M α + (isAlgClosedIsLocalRing K S₀ + (m : ℚ) • E)) (subMembership K S₀ (fun i => (H i).image (· i)) α) := fun V hV => by
  rw [add_left_comm, ← hα, ← monoIdentity_2, subMembership, addBound_14, addBound_14, prodLeDegree, prodLeDegree]
  congr 1
  exact Finset.prod_congr rfl fun i _ => by rw [(h i).2.2 V hV]

theorem closedInProof_14 : ConeTangentCondition := by
  intro _ hG withTopInProof_4 clsInProof_10 hTopInProof_4 finrankLog_3 L Ω K _ _ _ _ _ t x ht hx B hB F _ _ _ _ _ y hy W σ _ _ _ o G e M hc hσ E H hH S₀ hW
  have := hx.closed
  obtain ⟨C, hC⟩ := finrankLog_3 L Ω K t x ht hx B hB F y hy σ S₀ _ hW
  refine ⟨C, fun m I hI => ?_⟩
  obtain ⟨-, h⟩ := withTopInProof_4 L Ω K t x ht hx F W σ o G e M hc m I
  obtain ⟨hclImpl, hgr⟩ := h (isAlgClosedIsLocalRing K S₀ + (m : ℚ) • E)
  choose! φ p1 p2 p3Impl using clsInProof_10 L Ω K t x ht hx F W σ o G e M hc E H hH S₀ (hW hσ.some).1 m I hI
  obtain ⟨g1, g2⟩ := expLenGt hG ht hclImpl (I.biUnion fun α => (prodsImpl S₀ (fun i => (H i).image (· i)) α).image (φ α))
    fun V hV s hs => by
      obtain ⟨α, hα, hs⟩ := Finset.mem_biUnion.mp hs
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hs
      exact p1 α hα r hr V hV
  let _ := idealMvPowerSeries_8 o I
  obtain ⟨ν', U', e1, e2, k, -⟩ := hTopInProof_4 L Ω K t x ht hx B hB F y hy _ I _ _ _ _ _ hgr g1
  have key := fun α : I => hC α.1 (ν' α) (U' α) ((k α).1.statement_eq_proof_type (readConditionGtImage hH S₀ (hI α α.2).1)) fun s hs => by
    obtain ⟨q1Impl, q2Impl⟩ := g2 (φ α s) (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨α, α.2, Finset.mem_image_of_mem _ hs⟩))
    obtain ⟨q3Impl, q4Impl⟩ := (k α).2 _ q1Impl fun β hβ => p2 α α.2 s hs β hβ
    have : (lcoeff F α.1).restrictScalars Ω (φ α s) = s := p3Impl α α.2 s hs
    rw [this] at q3Impl q4Impl
    exact ⟨q3Impl, fun b => (q4Impl b).trans (q2Impl b)⟩
  refine ⟨_, _, g1, ?_, ?_⟩
  · rw [e1]
    push_cast
    exact Finset.sum_congr rfl fun α _ => by rw [(key α).1, (readConditionGtImage hH S₀ (hI α α.2).1).natDegreeNeEval.rangeInclusion hB]
  · have : C * (m + 1) * I.card = ∑ _α : I, C * (m + 1) := by simp [mul_comm]
    rw [e2, this, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun α _ => ?_
    have s := (readConditionGtImage hH S₀ (hI α α.2).1).natDegreeNeEval
    have := (key α).2
    rw [s.inlIdentity_2 hB s, ← (hI α α.2).1]
    push_cast
    exact this

end Arithmetic.Parshin.LatticeChernInequality
