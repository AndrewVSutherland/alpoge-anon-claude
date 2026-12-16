import P.CanonicalClassInequality.IntersectionPairing.DisjointUnion

noncomputable section

namespace Arithmetic.Parshin.Inter

open Module FunctionFieldCurves IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

namespace SumAevalIffCondition

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {S : FintFieldAlgRedData L} [IrreducibleSubmoduleCondition Ω F] {t : Ω}
  (k : SchemeBranchSmoothCurveIntegralData) (l : UnderRingsCentreRedData) (ht : ElimInrCondition L t) (X : Frame Ω F) {b : FieldPointAbsoluteValueStrictData L t} {M : EtaleCoordinates Ω F S} (hM : ValuationEtaleCoordinatesSlopePar b.1 M)
include k l ht X hM

theorem prodEqSum_32 {J : Type} (A : Finset J) (G : J → S.endInProof → F) (m : J → ℤ) (hG : ∀ j, TopSizeFinModelData M (G j)) :
    TopSizeFinModelData M (∏ j ∈ A, G j ^ m j) ∧ hdivImpl M (∏ j ∈ A, G j ^ m j) = ∑ j ∈ A, m j • hdivImpl M (G j) := by
  obtain ⟨m1, prodEqMul⟩ := l.mul L Ω F t ht X b S M hM
  induction A using Finset.induction_on with
  | empty =>
    obtain ⟨h1, h2, -⟩ := m1 1 one_ne_zero
    refine ⟨h1, h2.trans ?_⟩
    ext x
    simp [valuationIdentityIdentity_4 k.aevalEqAlgebraMap.ratFunc_4 one_ne_zero, x.valuationIdentityIffExp k.aevalEqAlgebraMap.unfoldVAdd]
  | insert j A hj ih =>
    obtain ⟨p1, p2, -⟩ := (prodEqMul _ (hG j)).1 (m j)
    obtain ⟨q1Impl, q2Impl, -⟩ := (prodEqMul _ p1).2.1 _ ih.1
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact ⟨q1Impl, by rw [q2Impl, p2, ih.2]⟩

theorem leadEqDetLog (hF : FamImpl) (hG : ElimConditionEpsilonRangeCondition) {ι : Type} [Fintype ι] {s : ι → F} {Φ : Finset F} (hs : ElimCondition_2 Φ s)
    (hΦ : SignIdentityWittVectorCondition M Φ) (x : PlaceImpl Ω F) : lead b.1 x (epsilonRange M s (M.sp x)) = logLeNatAbs (detLog s x b.1) := by
  obtain ⟨g1, g2, -, -, decayLog⟩ := hG L Ω F t ht X b S M hM ι s Φ hs hΦ
  have h1 := (l.one L Ω F t ht X b S M hM _ g1).1 x _ (M.overInProof x)
  rw [g2, ((hF L Ω F t ht ι s hs.1).1 x).1, neg_inj] at h1
  rw [decayLog, lead, h1]

end SumAevalIffCondition

theorem hsDerivationIdentity : FamQuantitativeCondition_7 := by
  intro k l hF hG hN hR L Ω F _ _ _ _ _ _ t ht ι _ s hs0 J _ κ _ s' m φ σ Φ E c hs hs' hσ hφ hE hd hc
  obtain ⟨X⟩ := k.derivationIdentity (Ω := Ω) (F := F)
  have hC := k.aevalEqAlgebraMap
  suffices h : ∀ b : FieldPointAbsoluteValueStrictData L t, 0 ≤ E ∧ _ from ⟨(h (k.algebraMapIff_4 ht).some).1, fun b => (h b).2⟩
  intro b
  obtain ⟨S, M, r, hM, hΦ, hr⟩ := hσ.2.2 b
  obtain ⟨g1, g2, -, subgroupInProof_2, -⟩ := hG L Ω F t ht X b S M hM ι s Φ hs hΦ
  have g' := fun j => hG L Ω F t ht X b S M hM (κ j) (s' j) Φ (hs' j) hΦ
  obtain ⟨p1, p2⟩ := SumAevalIffCondition.prodEqSum_32 k l ht X hM Finset.univ (fun j => epsilonRange M (s' j)) m fun j => (g' j).1
  simp only [fun j => (g' j).2.1] at p2
  have hG' : ∀ β, (∏ j, epsilonRange M (s' j) ^ m j) β = ∏ j, epsilonRange M (s' j) β ^ m j := fun β => by simp
  generalize (∏ j, epsilonRange M (s' j) ^ m j) = G' at p1 p2 hG'
  rw [← p2] at hE
  have hz : evalGt Ω s σ = evalLePow Ω σ + hdivImpl M (epsilonRange M s) := by rw [g2, evalGt]
  have hc0 : b.1 (c b) ≠ 0 := (map_ne_zero _).2 (hc b).1
  have hmem : (c b)⁻¹ • φ ∈ arithmeticInProof_51 M G' := fun β => by
    refine (((l.rings L Ω F t ht X b S M hM).2 β).2.2.1 _).2 fun V hV hO => ?_
    choose a ha using fun j => ((g' j).2.2.1 β).1
    have := (hc b).2 V hV a fun j => by
      rw [ha]
      exact ⟨(g' j).1.ne β, fun e => hO _ (((g' j).2.2.1 β).2 e)⟩
    simpa only [ha, hG'] using this
  obtain ⟨-, -, oneBound, mulBoundInProof_4, powBoundInProof_18, -⟩ := l.one L Ω F t ht X b S M hM _ p1
  obtain ⟨n1, n2Impl⟩ := (mulBoundInProof_4 _).1 hmem
  rw [powBoundInProof_18, map_inv₀, inv_mul_le_iff₀ (pos_iff_ne_zero.2 hc0), mul_one] at n2Impl
  refine ⟨fun x => ?_, ?_⟩
  · have := (hC.placeCondition Ω F _ _).1 ((Submodule.smul_mem_iff _ (inv_ne_zero (hc b).1)).1 n1) x
    rw [x.valuationIdentityIff hφ] at this
    rw [hE, Finsupp.add_apply, valuationIdentityIdentity_4 hC.ratFunc_4 hφ, Finsupp.zero_apply]
    omega
  have e := hR L Ω F t ht X b S M hM G' _ φ σ p1 g1 hφ hσ.1 (hE ▸ hz ▸ hd)
  unfold mvPolynomialGtBit at e
  rw [← hE, ← hz] at e
  have e1 : E.sum (fun x j => (j : ℝ) * (logLeNatAbs (b.1 (x.val (σ / x.aevalIff_4 ^ x.valuationIdentity σ))) - logLeNatAbs (detLog s x b.1))) =
      E.sum fun x j => j * logLeNatAbs (b.1 (x.val (σ / epsilonRange M s (M.sp x)))) := Finset.sum_congr rfl fun x hx => by
    have h0 := (hd x).resolve_left (Finsupp.mem_support_iff.1 hx)
    rw [hz, ← ArithmeticInterCondition.valuationIdentityEqToFinset k l ht X hM g1 hσ.1 (M.overInProof x)] at h0
    simp only
    rw [← leadIdentity_5 _ h0, (leadInProof_3 hC b.1 x).evalLePow hσ.1 (g1.ne _), SumAevalIffCondition.leadEqDetLog k l ht X hM hF hG hs hΦ, lead]
  have e2 : (evalGt Ω s σ).sum (fun x j => (j : ℝ) * (logLeNatAbs (b.1 (x.val (φ / x.aevalIff_4 ^ x.valuationIdentity φ))) -
      ∑ j, m j * logLeNatAbs (detLog (s' j) x b.1))) = (evalGt Ω s σ).sum fun x j => j * logLeNatAbs (b.1 (x.val (φ / G' (M.sp x)))) :=
    Finset.sum_congr rfl fun x hx => by
      have h0 := (hd x).resolve_right (Finsupp.mem_support_iff.1 hx)
      rw [hE, ← ArithmeticInterCondition.valuationIdentityEqToFinset k l ht X hM p1 hφ (M.overInProof x)] at h0
      have hA := leadInProof_3 hC b.1 x
      simp only
      rw [← leadIdentity_5 _ h0, hA.evalLePow hφ (p1.ne _), hG', hA.inlMemInr _ _ fun j _ => zpow_ne_zero _ ((g' j).1.ne _),
        Finset.sum_congr rfl fun j _ => (hA.adjoinEqPow_2 ((g' j).1.ne _) (m j)).trans
          (by rw [SumAevalIffCondition.leadEqDetLog k l ht X hM hF hG (hs' j) hΦ]), lead]
  have hr' : ∀ i, M.v i σ / arithmeticInProof_21 M (epsilonRange M s) i = r := fun i => by
    rw [hr i, ← (subgroupInProof_2 i).2, mul_div_cancel_right₀ _ ((l.one L Ω F t ht X b S M hM _ g1).2.2.1 i)]
  have e3Impl : sInfValuationSubring s 1 b.1 σ = r := by
    have := S.pos
    rw [(hN L Ω F t ht X b S M hM ι s Φ hs hΦ 1 σ (by simpa using hσ.2.1)).1]
    simp [univSup_3, hr', Finset.sup_const Finset.univ_nonempty]
  have e4 : (∑ j, m j * (aMemB Ω (s' j)).asIdealEqP : ℤ) = ∑ i, arithmeticInProof_19 M G' i := by
    rw [← (l.deg L Ω F t ht X b S M hM _ p1).1, p2]
    induction (Finset.univ : Finset J) using Finset.induction_on with
    | empty => simp [EqnLocallyOpensToBaseData.asIdealEqP]
    | insert j A hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, EqnLocallyOpensToBaseData.mLeAdd, EqnLocallyOpensToBaseData.minpolyLeNatDegree, ih]
  have e5 : logLeNatAbs (b.1 (c b)) * (aMemB Ω s).asIdealEqP ≤ ∑ i, logLeNatAbs (M.v i φ / arithmeticInProof_21 M G' i) * arithmeticInProof_19 M (epsilonRange M s) i := by
    rw [← g2, (l.deg L Ω F t ht X b S M hM _ g1).1, Int.cast_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (negLeNegIffLogLeLogLe
      (pos_iff_ne_zero.2 (div_ne_zero ((map_ne_zero _).2 hφ) (oneBound i))) (le_trans ?_ n2Impl)) (by exact_mod_cast (subgroupInProof_2 i).1)
    exact Finset.le_sup (f := fun i => M.v i φ / arithmeticInProof_21 M G' i) (Finset.mem_univ i)
  simp only [hr', ← Finset.mul_sum] at e
  rw [e1, e2, e3Impl, e4, Int.cast_sum]
  linarith

end Arithmetic.Parshin.Inter
