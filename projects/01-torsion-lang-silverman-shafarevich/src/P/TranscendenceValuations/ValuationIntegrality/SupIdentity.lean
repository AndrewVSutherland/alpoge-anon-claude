import P.TranscendenceValuations.ValuationIntegrality.OverValuation
import P.TranscendenceValuations.ValuationIntegrality.PowLePowRightMt

set_option autoImplicit false
namespace UniformPoints.MtCardLtOfInjectiveOfNotMemTheory
open MvPolynomial Set Submodule
theorem supIdentity (matrixInProof_23 : SmoothHypersurfaces.EffectiveFormImpl.PrimrecFactorialCondition) (uniformBounds_3 : UniformBounds.SubringIsAlgebraicCondition) (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) (uniformBounds_2 : UniformBounds.RelativeInequalityAtCardCondition) (uniformPoints_12 : UniformPoints.LinearIndependentMatrixCondition) (jac : UniformPoints.CharZeroMvPolynomialCondition_3) (logLeFinrank : UniformPoints.BinaryPolynomialTopCondition) : UniformPoints.IsAlgClosedAlgCondition := by
  obtain ⟨a, caImpl, ha⟩ := logLeFinrank
  obtain ⟨c', cc, hc⟩ := uniformPoints_12
  have c1 : Computable fun s : ℕ => 2 * s + 1 := Computable.succ.comp ((matrixInProof_23 _ id).2 (Computable.const 2) Computable.id).2.1
  have c2 : Computable fun s : ℕ => a s * (2 * s + 1) := ((matrixInProof_23 _ _).2 caImpl c1).2.1
  have c3Impl : Computable fun s : ℕ => (s * (2 * s + 1)) ^ s := ((matrixInProof_23 _ id).2 ((matrixInProof_23 id _).2 Computable.id c1).2.1 Computable.id).2.2.1
  have ofNatCond : Computable fun s : ℕ => c' (s + a s * (2 * s + 1)) := cc.comp ((matrixInProof_23 id _).2 Computable.id c2).1
  refine ⟨_, ((matrixInProof_23 _ _).2 c3Impl ((matrixInProof_23 _ _).2 ofNatCond ((matrixInProof_23 _ _).2 c3Impl c2).2.1).1).1, fun s => ?_⟩
  intro k K _ _ _ _ fg σ _ _ z D isHomogeneousIdentity ac _ M ModelElimCondition x l u x1 top smImpl rel existsAnalyticAtMulPos normedFieldEqNorm m matrixIdentity_5 c cs
  obtain ⟨b, submoduleInProof_41⟩ := id x1
  have tg := (smImpl b).2
  simp only [submoduleInProof_41, div_one] at tg
  obtain ⟨J, -, -, -, tb⟩ := jac k K fg σ z D isHomogeneousIdentity (Fin M) x top ac tg ⊤ (fun _ => ValuationSubring.mem_top _) fun _ => ValuationSubring.mem_top _
  have lt : Fintype.card σ < Fintype.card (Fin M) := Fintype.card_lt_of_injective_of_notMem J tb.1.injective.of_comp (b := b) fun ⟨i, q⟩ =>
    tb.1.transcendental i (by rw [Function.comp_apply, q, submoduleInProof_41]; exact isAlgebraic_one)
  have nonnegativeLtOne := lt.trans_eq (Fintype.card_fin M)
  obtain ⟨g, g0Impl, hg⟩ := normedFieldEqNorm (l - m) (Nat.sub_pos_of_lt matrixIdentity_5)
  have e0 := mul_ne_zero (pow_ne_zero (2 * s) existsAnalyticAtMulPos.2.1) g0Impl
  have mem : ∀ h ∈ UniformBounds.submoduleInProof_153 D m fun O => UniformBounds.ht x O ^ c, u ^ (2 * s) * g * h ∈ UniformBounds.ratFuncSubmodule D (l * (2 * s + 1)) := fun h q => isKillingDistinct existsAnalyticAtMulPos.2.2.1 matrixIdentity_5 cs hg (UniformBounds.submoduleIff_5.1 q)
  generalize (UniformBounds.submoduleInProof_153 D m fun O => UniformBounds.ht x O ^ c) = V at mem ⊢
  obtain ⟨_, rk⟩ := finrankBound_4 (uniformBounds_3 k K fg σ z D isHomogeneousIdentity _).1 e0 mem
  replace rk := (rk.trans (existsAnalyticAtMulPos.2.2.2 _ (Nat.succ_pos _))).trans (ackBound (nonnegativeLtOne.le.trans ModelElimCondition)).2
  have mu := powMemMul_4 (UniformBounds.IsLowerSetToDegLexTheory.valuationEqOne_2.1 existsAnalyticAtMulPos.2.2.1 none) (2 * s + 1)
  rw [mul_comm (2 * s + 1), Option.elim_none, mul_one] at mu
  have h := ha s k K fg σ z D isHomogeneousIdentity (nonnegativeLtOne.le.trans ModelElimCondition) (Fin M) x l u b J existsAnalyticAtMulPos
  simp only [submoduleInProof_41, div_one] at h
  obtain ⟨U, hU⟩ := spanEqV rk
  choose p p0 pd idealSpan using fun i => h tb.1 _ (Nat.succ_pos _) _ (mem (U i) (hU.le (subset_span (mem_range_self i)))) _ mu
  obtain ⟨D', hUniformBoundsEqBy, -⟩ := (vEqZero k K fg σ _ tb).1
  have hy : ∀ i, (x ∘ J) i ∈ span k (range x) := fun i => subset_span (mem_range_self _)
  obtain ⟨d, d0, hd⟩ := hc (s + a s * (2 * s + 1)) M (le_add_right ModelElimCondition) _ (Nat.le_add_left _ _) k K fg σ _ D' hUniformBoundsEqBy x (range_comp_subset_range J x) top fun θ q =>
    (totalDegreeEqZero_6 rel tb hy lt.le q).imp fun P r => ⟨r.1, le_add_right r.2.1, r.2.2⟩
  rw [insert_eq_of_mem x1] at hd
  obtain ⟨U', hU'⟩ := spanEqV (le_add_right rk)
  refine ⟨(∏ i, aeval (x ∘ J) (p i)) * (d * (u ^ (2 * s) * g / u ^ (2 * s + 1))), mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ q => p0 i (tb.1 (q.trans (map_zero _).symm)))
    (mul_ne_zero d0 (div_ne_zero e0 (pow_ne_zero _ existsAnalyticAtMulPos.2.1))), U', hU', fun i => ?_⟩
  have q : U' i ∈ span k (range U) := hU.ge (hU'.le (subset_span (mem_range_self i)))
  generalize U' i = w at q ⊢
  induction q using span_induction with
  | mem w q =>
    obtain ⟨i, rfl⟩ := q
    rw [mul_assoc]
    refine all (i := i) (subset_span x1) (fun i => evalMembership (subset_span x1) hy (pd i)) ?_
    rw [mul_assoc, mul_left_comm, div_mul_eq_mul_div]
    exact hd _ fun O o => relativeInequalityAt_17 (uniformBounds_2 k K fg σ _ D' hUniformBoundsEqBy O o).1 (range_comp_subset_range J x) nonnegativeLtOne (idealSpan i O o.2)
  | zero => exact (mul_zero (_ : K)).symm ▸ zero_mem _
  | add w w' _ _ q q' => exact (mul_add (_ : K) w w').symm ▸ add_mem q q'
  | smul r w _ q => exact (mul_smul_comm r (_ : K) w).symm ▸ smul_mem _ r q
end UniformPoints.MtCardLtOfInjectiveOfNotMemTheory
