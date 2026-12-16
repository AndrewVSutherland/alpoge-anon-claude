import P.CanonicalClassInequality.IntersectionPairing.LeadInter

noncomputable section

namespace Arithmetic.Parshin.Inter

open Module FunctionFieldCurves IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

namespace CharZeroIntermediateFieldCondition

variable {L Ω F ι : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [Fintype ι] {t : Ω}

theorem aevalAevalEqAlgebraMap {k F : Type} [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F] (hC : CardInjectiveSupportMonomialPrimes) (x : PlaceImpl k F)
    (A : Finset ι) (c : ι → k) (a : ι → F) (ha : ∀ i, x.oneLeFinrank 0 (a i)) :
    x.oneLeFinrank 0 (∑ i ∈ A, algebraMap k F (c i) * a i) ∧
      x.val (∑ i ∈ A, algebraMap k F (c i) * a i) = ∑ i ∈ A, c i * x.val (a i) := by
  induction A using Finset.induction_on with
  | empty => exact ⟨Or.inl rfl, by simpa using x.algebraMapEqC hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 0⟩
  | insert j A hj ih =>
    have h1 : x.oneLeFinrank 0 (algebraMap k F (c j) * a j) := by
      simpa using x.algebraMapInProof_3 hC.unfoldVAdd (x.algebraMapInProof_4 hC.ratFunc (c j)) (ha j)
    rw [Finset.sum_insert hj, Finset.sum_insert hj, x.addNePadicValRat hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 h1 ih.1,
      ih.2, ← Algebra.smul_def, x.algebraMapIdentity_12 hC _ (ha j), Algebra.smul_def]
    exact ⟨hC.addValuationWithTop k F x 0 _ _ h1 ih.1, rfl⟩

theorem filterInProof_10 [IrreducibleSubmoduleCondition Ω F] (k : SchemeBranchSmoothCurveIntegralData) (hF : FamImpl) (ht : ElimInrCondition L t) {s : ι → F} (hs : s ≠ 0) (y : PlaceImpl Ω F) :
    ∃ z : ι → L, z ≠ 0 ∧ ∀ l, l ⬝ᵥ z ≠ 0 → powMemSpan Ω s l ≠ 0 ∧ evalGt Ω s (powMemSpan Ω s l) y = 0 := by
  have hC := k.aevalEqAlgebraMap
  obtain ⟨f1, f2, ⟨i, hi, f3Impl⟩, -⟩ := (hF L Ω F t ht ι s hs).1 y
  have hr : ∀ e, y.oneLeFinrank 0 (s e / s i) := fun e => by
    have := y.algebraMapInProof_3 hC.unfoldVAdd (f2 e) (b := (s i)⁻¹) (m := -low s y) (Or.inr (by rw [y.orderIdentity hC.unfoldVAdd hi, f3Impl]))
    rwa [add_neg_cancel, ← div_eq_mul_inv] at this
  obtain ⟨μ, hμ⟩ := Module.Projective.exists_dual_ne_zero L (one_ne_zero : (1 : Ω) ≠ 0)
  refine ⟨fun e => μ (y.val (s e / s i)), Function.ne_iff.2 ⟨i, by rwa [div_self hi, y.valuationEqOne hC]⟩, fun l hl => ?_⟩
  obtain ⟨h1, h2⟩ := aevalAevalEqAlgebraMap hC y Finset.univ (fun e => algebraMap L Ω (l e)) _ hr
  have e : ∑ e, algebraMap Ω F (algebraMap L Ω (l e)) * (s e / s i) = powMemSpan Ω s l / s i := by
    simp only [powMemSpan, Finset.sum_div, mul_div_assoc]
  rw [e] at h1 h2
  have h3 : y.val (powMemSpan Ω s l / s i) ≠ 0 := fun h => hl (by
    have := congrArg μ (h2.symm.trans h)
    simpa only [map_sum, ← Algebra.smul_def, map_smul, map_zero, dotProduct, smul_eq_mul (α := L)] using this)
  have h4 : powMemSpan Ω s l ≠ 0 := fun h => h3 (by
    simpa [h] using y.algebraMapEqC hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 0)
  have h5 := (y.valuationIdentityIff_2 hC (div_ne_zero h4 hi) h1).1 h3
  rw [y.valuationIdentityIdentity_2 hC.unfoldVAdd h4 hi, f3Impl] at h5
  exact ⟨h4, by rw [evalGt, Finsupp.add_apply, valuationIdentityIdentity_4 hC.ratFunc_4 h4, f1, ← sub_eq_add_neg, h5]⟩

end CharZeroIntermediateFieldCondition

theorem derivationIdentityAtlas : CharZeroIdealCondition := by
  intro k prodEqZero hF hG L Ω F _ _ _ _ _ _ t ht ι _ s hs0 Φ Y hs
  have hC := k.aevalEqAlgebraMap
  obtain ⟨X⟩ := k.derivationIdentity (Ω := Ω) (F := F)
  obtain ⟨𝒜, hM, hΦ, -, Z, hZImpl⟩ := prodEqZero.atlas L Ω F t ht X Φ
  choose z z1Impl z2Impl using CharZeroIntermediateFieldCondition.filterInProof_10 k hF ht hs0
  obtain ⟨y₀⟩ := (hC.ratFunc_8 Ω F).nonempty
  refine ⟨((insert y₀ Y).image z ∪ (Z ×ˢ Finset.univ).image fun p e => p.1 (s e / s p.2)).erase 0,
    Finset.notMem_erase _ _, fun l hl => ?_⟩
  have h1 := fun y hy => z2Impl y l (hl _ (Finset.mem_erase.2 ⟨z1Impl y, Finset.mem_union_left _
    (Finset.mem_image_of_mem z (a := y) hy)⟩))
  refine ⟨⟨(h1 y₀ (Finset.mem_insert_self _ _)).1, (hF L Ω F t ht ι s hs0).2.2.1 l, fun b => ?_⟩,
    fun y hy => (h1 y (Finset.mem_insert_of_mem hy)).2⟩
  obtain ⟨g1, -, continuousLinearMapInProof, subgroupInProof_2, -⟩ := hG L Ω F t ht X b _ _ (hM b) ι s Φ hs (hΦ b)
  obtain ⟨-, powBoundInProof, oneBound, -⟩ := prodEqZero.one L Ω F t ht X b _ _ (hM b) _ g1
  rcases hZImpl b with h | ⟨R, r1, -, r2⟩
  · obtain ⟨i⟩ := (𝒜.S b).pos
    refine ⟨_, _, (𝒜.M b).v i (powMemSpan Ω s l) / arithmeticInProof_21 (𝒜.M b) (epsilonRange (𝒜.M b) s) i, hM b, hΦ b, fun i' => ?_⟩
    rw [Subsingleton.elim i' i, ← (subgroupInProof_2 i).2, div_mul_cancel₀ _ (oneBound i)]
  refine ⟨_, _, 1, hM b, hΦ b, fun i => ?_⟩
  obtain ⟨β, hβ, rfl⟩ := r1 i
  obtain ⟨ζ, hζ, addBound⟩ := r2 β hβ
  obtain ⟨⟨a, ha⟩, decayLog⟩ := continuousLinearMapInProof β
  have ha0 : s a ≠ 0 := ha ▸ g1.ne β
  rw [← ha] at decayLog
  have hV := (hM b).toValuationAlgebraMapInjRedData
  have hc : ∀ e, (𝒜.M b).v β.1 (coeffEqSupport Ω (l e)) ≤ 1 := fun e => by rw [hV.ext]; exact b.algebraMapLeOne_2 _
  obtain ⟨e1, e2⟩ := hV.polynomialIdentityEqIsLocalRing (i := β.1) Finset.univ (fun e => coeffEqSupport Ω (l e) * (s e / s a))
    fun e _ => hV.mulLeOne (hc e) (decayLog e).2.1
  have e : ∑ e, coeffEqSupport Ω (l e) * (s e / s a) = powMemSpan Ω s l / s a := by simp only [powMemSpan, Finset.sum_div, mul_div_assoc]
  rw [e] at e1 e2
  simp only [fun e => hV.polynomialIdentityIdentity β.1 _ _ (hc e) (decayLog e).2.1, hV.polynomialIdentityEqAlgebraMap] at e1
  have e3Impl := (CharZeroIntermediateFieldCondition.aevalAevalEqAlgebraMap hC β.2 Finset.univ l _ fun e => ((k.submoduleMembership_2 ht X (hM b)).value β _ (decayLog e)).1).2
  have e4 : l ⬝ᵥ (fun e => ζ (s e / s a)) ≠ 0 := hl _ (Finset.mem_erase.2 ⟨Function.ne_iff.2 ⟨a, by
    rw [← addBound _ (hs.2 a a), div_self ha0, ValuationRedRedData.ev, hV.redEqOne, β.2.valuationEqOne hC]
    exact one_ne_zero⟩, Finset.mem_union_right _ (Finset.mem_image.2 ⟨(ζ, a), by simpa using hζ, rfl⟩)⟩)
  have e5 := (hV.redIff e2).2 fun h => e4 (by
    rw [← e1, h] at e3Impl
    simp only [dotProduct, fun e => (addBound _ (hs.2 e a)).symm, ValuationRedRedData.ev, ← e3Impl]
    simpa using β.2.algebraMapEqC hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 0)
  rw [map_div₀, div_eq_one_iff_eq ((map_ne_zero _).2 ha0)] at e5
  rw [one_mul, ← (subgroupInProof_2 _).2, (powBoundInProof β).2.2.1, e5, ha]

end Arithmetic.Parshin.Inter
