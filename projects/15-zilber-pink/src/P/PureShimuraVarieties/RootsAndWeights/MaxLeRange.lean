import P.PureShimuraVarieties.RootsAndWeights.Nonnegative2
import P.PureShimuraVarieties.RootsAndWeights.HasEigenvalueEnd
import P.PureShimuraVarieties.RootsAndWeights.MaxLeRange2

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.ComplexityBounds.ContainsSpecialLinearCardCondition_8
open PureShimura Matrix Finset AckLeAckLtAckRightTheory K K.P
open PureShimura.MinusculeWeights hiding subringInProof_5 addSubgroupInProof_2 matrixInProof_9 SubmoduleMatrixCondition subringInProof

section
variable {S : K.Sc} {j : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {M N : PrimrecConstCondition ι}
theorem subringMvPolynomial_19 {r : ℕ} {A : ElimZeroCondition r} {ϖ v : submoduleZMod_13 r} {s : Finset (submoduleZMod_13 r)} {col} : subringInProof_5 (S.mvPolynomialInProof_3 j) (submoduleZMod_4 A ϖ s col v) := fun p q => by
  rw [submoduleZMod_4, of_apply]
  split_ifs
  exacts [polynomialMonomial (S.factorialBoundIdentity j) 1 (by omega) (by rw [mvPolynomialPolynomial_3, show ∀ z : ℂ, z ^ 4 = z * z * (z * z) from fun z => by ring, n2Impl]; simp), starIdentitySubEqAddNeg]
omit [Fintype ι] in
theorem intermediateFieldBound : subringInProof_5 (S.mvPolynomialInProof_3 j) (1 : PrimrecConstCondition ι) := fun p q => by rw [one_apply]; split_ifs; exacts [oneMemPow, starIdentitySubEqAddNeg]
theorem mvPolynomialGt_32 {σ : Type} [Fintype σ] (a : Fintype.card σ ≤ S.mvPolynomialInProof_3 1) (b : Fintype.card ι ≤ S.mvPolynomialInProof_3 1) (f : ι → ι → σ) {R : ℕ} (l : S.mvPolynomialInProof_3 4 ≤ R) :
    TotalDegreeCondition R (of fun p q => MvPolynomial.X (f p q) : Matrix ι ι (MvPolynomial σ ℤ)).det := by
  have : PureShimuraBounds.matrixInProof_9 R (of fun p q => MvPolynomial.X (f p q) : Matrix ι ι (MvPolynomial σ ℤ)).det := by
    rw [det_apply']
    refine matrixInProof_46 (matrixMonomial (R := S.mvPolynomialInProof_3 3) ?_ fun e _ => matrixInProof_46 (matrixInProof_99 (R := S.mvPolynomialInProof_3 2) (a.trans S.up) ?_ (matrixInProof_46 (submoduleMemCard a b
      fun i _ => matrixMvPolynomial_2 (starIdentity (S.factorialBoundIdentity 1)) _) (S.mulEqDiagonal 1 8)) (starIdentity (S.factorialBoundIdentity 2))) (S.mulEqDiagonal 2 8)) ((S.mulEqDiagonal 3 4).trans l)
    · rw [card_univ, Fintype.card_perm]
      exact ((Nat.factorial_le b).trans (isUnitFactorial _)).trans ((S.mulEqDiagonal 1 1).trans S.up)
    · rw [← map_intCast (MvPolynomial.C : ℤ →+* MvPolynomial σ ℤ)]
      exact matrixMvPolynomial_4 (subringInProof_14 (by rw [Int.abs_eq_natAbs, Int.units_natAbs]; exact Int.ofNat_le.2 (starIdentity (S.factorialBoundIdentity 2))) (starIdentity (S.factorialBoundIdentity 2)))
  exact ⟨this.1, fun m => by simpa using ((OptMemAlgebraicClosureIffTheory.denIsIntegral R _ (algebraMapIff_2 (Int.castRingHom ℂ) (this.2 m))).2.2.2.2.2.2 _ (Rat.cast_intCast _).symm).2⟩
variable (c : ∀ j, #(univ : Finset ι) ≤ S.mvPolynomialInProof_3 j)
include c
omit [DecidableEq ι] in
theorem subringMvPolynomial_10 (a : subringInProof_5 (S.mvPolynomialInProof_3 j) M) (b : subringInProof_5 (S.mvPolynomialInProof_3 j) N) : subringInProof_5 (S.mvPolynomialInProof_3 (j + 2)) (M * N) := fun p q => smImpl (c _) fun k _ => evalGtIdentity (a p k) (b k q)
theorem subringMvPolynomial_18 {d : ℝ} {u : ℚ} (a : IsAlgebraicSubringCondition (S.mvPolynomialInProof_3 6) (d : ℂ)) (b : IsAlgebraicSubringCondition (S.mvPolynomialInProof_3 6) (u : ℂ)) (y : subringInProof_5 (S.mvPolynomialInProof_3 6) M) : subringInProof_5 (S.mvPolynomialInProof_3 12) (kkImpl d u M) := fun p q =>
  natDegreeNeEval_2 (j := 11) (intermediateFieldBound p q) (evalGtIdentity (j := 10) (evalGtIdentity (j := 9) (up (evalGtIdentity (nonnegativeInProof (c := 2) (starIdentity (S.factorialBoundIdentity _))) b)) (subringFderivIdentity (natDegreeNeEval_2 (j := 8) oneMemPow (evalGtIdentity (j := 7) (up a)
    (mvPolynomialEqX b (starIdentity (S.factorialBoundIdentity _))))))) (natDegreeNeEval_2 (j := 9) (up (y p q)) (evalGtIdentity (j := 8) (up b) (subringMvPolynomial_10 c y y p q))))
end
variable {F G : Sc}
theorem colOfRealNeZero (hG : WithTopCondition F G) : SubringContainsSpecialLinear_5 G := by
  intro r A ϖ s col E η μ w hη _ R b l
  have hValuePos_3 : ∀ i, (η i : ℂ) ≠ 0 := fun i => Complex.ofReal_ne_zero.2 (left_ne_zero_of_mul (hη i).2.ne')
  have c : #s ≤ G R := (card_le_card_of_injOn (t := Fintype.piFinset fun _ => Icc (-1 : ℤ) 1) (wt A ϖ) (fun m a =>
    Fintype.mem_piFinset.2 fun i => mem_Icc.2 (abs_le.1 (w.valuationLePow m a i))) fun m _ m' _ e => sub_eq_zero.1 (by_contra fun d => by
      have := w.pos _ d
      rw [mulVec_sub, ← w.zModMatrix, ← w.zModMatrix, sub_right_injective e, sub_self, dotProduct_zero] at this
      exact this.false)).trans (le_trans (by simp) ((derivIdealSheafIterate_pow_le (a := 3) ((starIdentity b).trans (Nat.le_add_right _ _))
        (l.trans (Nat.le_add_right _ _))).trans (((monoMvPolynomial hG.1 b).mulEqDiagonal 0 1).trans (fin hG b 1))))
  refine ⟨c, fun p a i => ?_, fun I I' β t i => ?_⟩
  · obtain ⟨u, v⟩ := w.adjoinEqTop (P := fun m => (∀ i, 0 ≤ m i) ∧ ∑ i, m i ≤ #{m' ∈ s | ∑ i, m' i < ∑ i, m i}) (by simp) (fun m a i _ k =>
      ⟨fun j => add_nonneg (k.1 j) (by rw [Pi.single_apply]; split_ifs <;> simp), by
        have e : ∑ j, (m + Pi.single i 1 : submoduleZMod_13 r) j = ∑ j, m j + 1 := by simp [sum_add_distrib]
        rw [e]
        exact k.2.trans_lt (Int.ofNat_lt.2 (card_lt_card ⟨monotone_filter_right _ fun _ _ h => by omega,
          fun h => (mem_filter.1 (h (mem_filter.2 ⟨a, by omega⟩))).2.false⟩))⟩) p a
    rw [abs_of_nonneg (u i)]
    exact (single_le_sum (fun j _ => u j) (mem_univ i)).trans (v.trans (Int.ofNat_le.2 ((card_filter_le _ _).trans c)))
  clear c
  obtain ⟨-, cn⟩ := t.sub i
  obtain ⟨_, ⟨σ, rfl⟩, m0, -⟩ := t.nd i
  let g := (I' i).orderEmbOfFin rfl
  have g1 : ∀ a, g a ∈ I' i := orderEmbOfFin_mem _ _
  have g2 : ∀ j ∈ I' i, ∃ a, g a = j := fun j a => (range_orderEmbOfFin _ rfl).ge a
  have re := fun a => w.singleInProof_3 (g1 a)
  refine ⟨_, A.submatrix g g, fun a => submoduleZMod_4 A ϖ s col (Pi.single (g a) 1), fun a => -(η (g a) : ℂ)⁻¹, fun τ a => μ τ (g a),
    fun a => subringMvPolynomial_19 (S := monoMvPolynomial hG.1 b) (j := 0), cn.1,
    by rw [transpose_submatrix, w.sym], (PosDef.of_dotProduct_mulVec_pos w.sym w.pos).submatrix g.injective, fun S ⟨a, b⟩ c => ?_,
    ⟨σ, fun z => ?_⟩, fun a => ⟨w.two _, w.submoduleZModNeZero _, submoduleZModCol E, ?_, fun τ => by rw [submoduleZModIdentity_17, single_dotProduct, one_mul], fun b =>
      ⟨fun n => ⟨w.neg _ _ (g.injective.ne n), ?_⟩, ?_⟩⟩, ⟨w.lieSub, fun a => w.natDegreeEqZeroLocus.1.2 _ (g1 a)⟩,
    fun W h => w.natDegreeEqZeroLocus.2 ⟨h.1, fun j a => let ⟨b, e⟩ := g2 j a; e ▸ h.2 b⟩⟩
  · classical
    have := (cn.2 {j ∈ I' i | ∃ a ∈ S, g a = j} (filter_subset _ _) ⟨_, mem_filter.2 ⟨g1 a, a, b, rfl⟩⟩ fun j u k v z => by
      obtain ⟨-, a, b, rfl⟩ := mem_filter.1 u
      obtain ⟨d, rfl⟩ := g2 k v
      exact mem_filter.2 ⟨v, d, c a b d z, rfl⟩).ge
    exact Set.eq_univ_of_forall fun a => let ⟨_, _, u, e⟩ := mem_filter.1 (this (g1 a)); g.injective e ▸ u
  · obtain ⟨j, a, b⟩ := m0
    obtain ⟨d, rfl⟩ := g2 j a
    exact b (congrFun z d)
  · rw [submoduleZModIdentity_19, diagonalEqSubmoduleZMod_2 hValuePos_3, smul_smul, prod_eq_single (g a) (fun j _ n => by simp [n]) (by simp)]
    simp [hValuePos_3]
  · have := w.neg _ _ (g.injective.ne n)
    have e : Pi.single (g a) 1 ⬝ᵥ A *ᵥ -Pi.single (g b) 1 = -A (g a) (g b) := by simp [mulVec_neg]
    have k := w.colIdentity (re a) (re b).existsCharZeroIsAlgClosed (by omega)
    rw [if_neg (by omega), zero_smul, sub_eq_zero] at k
    simp only [w.submoduleZModEqCol, Matrix.mul_smul, Matrix.smul_mul, k]
  · simp only [w.submoduleZModIdentity_14 (re b), w.submoduleZModIdentity, w.existsFderivContDiff, Int.cast_smul_eq_zsmul]
    simp

theorem aevalIdentity_12 (hG : WithTopCondition F G) : ContainsSpecialLinearSubmodule_7 G := by
  intro r A ϖ s col E η μ w hη valuationLePow R I I' β π hAckBound _ matrixInProof_54 hR t
  classical
  have hValuePos_3 : ∀ i, (η i : ℂ) ≠ 0 := fun i => Complex.ofReal_ne_zero.2 (left_ne_zero_of_mul (hη i).2.ne')
  let c : submoduleZMod_13 r → ℝ := fun b => (∏ i, η i ^ b i)⁻¹
  let Y := fun b => submoduleZMod_4 A ϖ s col b - (c b : ℂ) • (submoduleZMod_4 A ϖ s col b)ᵀ
  have c0 : ∀ b ∈ β, 0 < c b := fun b m => inv_pos.2 (by
    have := prod_pos (s := univ) fun i _ => zpow_pos (hη i).2 (b i)
    simp only [mul_zpow, prod_mul_distrib, ← _root_.zpow_mul] at this
    rwa [MinusculeWeights.prodEqSum_3, show ∑ i, _ = _ from (dotProduct_comm _ _).trans
      ((t.aevalIdentity_12 b m).2.1 _ ⟨_, rfl⟩), zpow_zero, mul_one] at this)
  have x1 := fun b m => w.submoduleZModIdentity_11 (t.aevalIdentity_12 b m).1
  have x2Impl : ∀ b ∈ β, submoduleZMod_4 A ϖ s col b * ((submoduleZMod_4 A ϖ s col b)ᵀ * submoduleZMod_4 A ϖ s col b) = submoduleZMod_4 A ϖ s col b := fun b m => by
    rw [← mul_assoc, (x1 b m).1, inlGtInr, diagonalEqSubmoduleZMod (d' := fun _ => 1) fun p q e => if_pos (by
      simpa using (w.up (t.aevalIdentity_12 b m).1 p.2).1.1 (e ▸ q.2)), diagonal_one, mul_one]
  have powBoundInProof_2 : ∀ b ∈ β, (submoduleZMod_4 A ϖ s col b)ᵀ * (submoduleZMod_4 A ϖ s col b)ᵀ = 0 := fun b m => by rw [← transpose_mul, (x1 b m).2.2, transpose_zero]
  have y2 : ∀ b ∈ β, Y b * Y b = -(c b : ℂ) • ringHomEqSupport fun p : s => (b ⬝ᵥ wt A ϖ p) ^ 2 := fun b m => by
    simp only [Y, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, x1 b m, powBoundInProof_2 b m, smul_zero, zero_sub, sub_zero, neg_smul]
    rw [← neg_add', ← smul_add, inlGtInr, inlGtInr, diagonal_add]
    refine congrArg (fun d => -((c b : ℂ) • diagonal d)) (funext fun p => ?_)
    obtain ⟨-, a, b⟩ := w.up (t.aevalIdentity_12 b m).1 p.2
    simp only [mem_filter, mem_univ, true_and]
    generalize _ ⬝ᵥ wt A ϖ p.1 = x at a b
    interval_cases x <;> simp
  have hRLeY : ∀ b ∈ β, Y b * (Y b * Y b) = -(c b : ℂ) • Y b := fun b m => by
    have a := (x1 b m).2.2
    have d := congrArg transpose (x2Impl b m)
    simp only [transpose_mul, transpose_transpose, mul_assoc] at d
    simp only [Y, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, a, x2Impl b m, powBoundInProof_2 b m, d, ← mul_assoc (submoduleZMod_4 A ϖ s col b) (submoduleZMod_4 A ϖ s col b),
      ← mul_assoc (submoduleZMod_4 A ϖ s col b)ᵀ (submoduleZMod_4 A ϖ s col b)ᵀ, zero_mul, mul_zero]
    module
  have pointSubmodule_2 : ∀ b ∈ β, ∀ b' ∈ β, b ≠ b' → Y b * Y b' = Y b' * Y b := fun b m b' m' n => by
    have k : ∀ u v, MinusculeWeights.SubmoduleMatrixCondition A I u → MinusculeWeights.SubmoduleMatrixCondition A I v → u ⬝ᵥ A *ᵥ v = 0 → Commute (submoduleZMod_4 A ϖ s col u) (submoduleZMod_4 A ϖ s col v) := fun u v a a' e =>
      sub_eq_zero.1 ((w.colIdentity a a' (by omega)).trans (by simp [e]))
    have e := (t.aevalIdentity_12 b m).2.2.2 b' m' n
    have a := (t.aevalIdentity_12 b m).1
    have a' := (t.aevalIdentity_12 b' m').1
    simp only [Y, w.submoduleZModEqCol]
    exact ((k _ _ a a' e).sub_right (((k _ _ a a'.existsCharZeroIsAlgClosed (by simp [mulVec_neg, e])).smul_right _).smul_right _)).sub_left
      ((((k _ _ a.existsCharZeroIsAlgClosed a' (by simp [e])).sub_right (((k _ _ a.existsCharZeroIsAlgClosed a'.existsCharZeroIsAlgClosed (by simp [mulVec_neg, e])).smul_right _).smul_right
        _)).smul_left _).smul_left _)
  have matrixSumApply : ∀ {M N : PrimrecConstCondition s}, DiagonalMvPolynomialCondition E M → DiagonalMvPolynomialCondition E N → DiagonalMvPolynomialCondition E (M * N) := fun a b p q => sum_mem fun k _ => mul_mem (a p k) (b k q)
  have isBigOInProof : DiagonalMvPolynomialCondition E (1 : PrimrecConstCondition s) := fun p q => by rw [one_apply]; split_ifs; exacts [one_mem _, zero_mem _]
  let S := starIdentity_4 0 hAckBound
  have cs : ∀ j, #(univ : Finset s) ≤ S.mvPolynomialInProof_3 j := fun j => (card_univ.trans (Fintype.card_coe s)).trans_le (matrixInProof_54.trans (S.up j.zero_le))
  have : Nonempty s := ⟨⟨0, w.z.1⟩⟩
  choose! pp qq natDegreeEqEval using fun b (m : b ∈ β) => w.valuationStrictBound (t.aevalIdentity_12 b m).1
  have hPowLeG : S.mvPolynomialInProof_3 (12 + 2 * #β) ≤ G R := by
    have a : #β ≤ #((univ : Finset s) ×ˢ (univ : Finset s)) := card_le_card_of_injOn (fun b => (pp b, qq b)) (fun _ _ => by simp)
      fun b m b' m' e => by
        obtain ⟨e1, e2⟩ := Prod.mk.inj e
        exact add_left_cancel ((natDegreeEqEval b m).symm.trans (by rw [e1, e2, natDegreeEqEval b' m']))
    rw [card_product] at a
    have a' := a.trans (mulLeMax (x := R) (cs 0) (cs 0))
    have b1Impl : 65536 ≤ finrankEqSubmodule R := hAckBound.trans (bLePow_2 R)
    have b2Impl := bLePow_2 R
    exact (ackBound_24 4 _ _).trans ((ack_le_ack (by omega) (le_trans (by omega : R + (12 + 2 * #β) ≤ 4 * finrankEqSubmodule R) ((mulLeMax (a := 4) (by omega) le_rfl).trans
      ((monoMvPolynomial hG.1 hAckBound).mulEqDiagonal 0 2)))).trans ((hasDerivAtGtAeval hG.1 _).trans (((monoMvPolynomial hG.1 hAckBound).succImpl 1).ge.trans (fin hG hAckBound 2))))
  have sY : ∀ b ∈ β, ∀ u : ℚ, (∃ k ≤ 80 * (Fintype.card s * Fintype.card s), (u : ℂ) = k) →
      subringInProof_5 (S.mvPolynomialInProof_3 12) (kkImpl (c b) u (Y b)) ∧ subringInProof_5 (S.mvPolynomialInProof_3 12) (kkImpl (c b) u (-Y b)) := fun b m u ⟨k, k1Impl, k2Impl⟩ => by
    have e : (c b : ℂ) = (∏ i, (η i : ℂ) ^ (pp b).1 i) * (∏ i, (η i : ℂ) ^ (qq b).1 i)⁻¹ := by
      simp only [c, natDegreeEqEval b m, Pi.add_apply, zpow_add₀ (hValuePos_3 _), prod_mul_distrib, mul_inv,
        mul_inv_cancel_left₀ (prod_ne_zero_iff.2 fun i _ => zpow_ne_zero ((pp b).1 i) (hValuePos_3 i))]
      push_cast; rfl
    have c1 : IsAlgebraicSubringCondition (S.mvPolynomialInProof_3 1) (c b : ℂ) := by rw [e]; exact evalGtIdentity (j := 0) (hR (pp b)) (subringFderivIdentity (hR (qq b)))
    have u1 : IsAlgebraicSubringCondition (S.mvPolynomialInProof_3 1) (u : ℂ) := k2Impl ▸ nonnegativeInProof (k1Impl.trans ((mulLeMax ((starIdentity hAckBound).trans (bLePow_2 R)) (mulLeMax (cs 0) (cs 0))).trans (S.mulEqDiagonal 0 2)))
    have y1Impl : subringInProof_5 (S.mvPolynomialInProof_3 4) (Y b) := fun p q => constantCoeffEqAdd (subringMvPolynomial_19 p q) (evalGtIdentity c1 (subringMvPolynomial_19 q p))
    exact ⟨subringMvPolynomial_18 cs (up c1) (up u1) fun p q => up (y1Impl p q), subringMvPolynomial_18 cs (up c1) (up u1) fun p q => (congrArg _ (zero_sub _)).mp (constantCoeffEqAdd starIdentitySubEqAddNeg (y1Impl p q))⟩
  clear natDegreeEqEval
  obtain ⟨K, K', flipCondition, ⟨mvPolynomialInProof, k1Impl⟩, k2Impl, k3, k4, k5⟩ : ∃ K K' : PrimrecConstCondition s, (subringInProof_5 (S.mvPolynomialInProof_3 (12 + 2 * #β)) K ∧ subringInProof_5 (S.mvPolynomialInProof_3 (12 + 2 * #β)) K') ∧ (K * K' = 1 ∧ DiagonalMvPolynomialCondition E K ∧ DiagonalMvPolynomialCondition E K' ∧ Kᴴ * diagonal (fun p : s =>
      ∏ i, (η i : ℂ) ^ p.1 i) * K = diagonal fun p : s => ∏ i, (η i : ℂ) ^ p.1 i) ∧
      (∀ I₁, I ⊆ I₁ → MinusculeWeights.matrixInProof_2 (ofRealIdentity_4 A ϖ s col I₁) K K' ∧ MinusculeWeights.matrixInProof_2 (ofRealIdentity_4 A ϖ s col I₁) K' K) ∧
      (∀ T, ((∀ b ∈ β, T * Y b = Y b * T) → T * K = K * T) ∧ ((∀ b ∈ β, T * Y b = -Y b * T) → T * K = K' * T)) ∧
      (∀ Z, K ^ 4 * Z = Z * K ^ 4 → ∀ b ∈ β, Y b * Z = Z * Y b) ∧ ∀ Z : PrimrecConstCondition s, K ^ 4 * Z = Z → K * Z = Z ∧ ∀ b ∈ β, Y b * Z = 0 := by
    have rtImpl := fun b m => (t.aevalIdentity_12 b m).1
    clear y2 hPowLeG
    replace x1 := fun b m => (x1 b m).2.2
    clear t
    induction β using Finset.induction with
    | empty => exact ⟨1, 1, ⟨intermediateFieldBound, intermediateFieldBound⟩, ⟨by simp, isBigOInProof, isBigOInProof, by simp⟩, by simp [MinusculeWeights.matrixInProof_2], by simp⟩
    | insert b β n ih =>
      simp only [forall_mem_insert] at c0 x1 x2Impl powBoundInProof_2 hRLeY rtImpl sY ⊢
      obtain ⟨G, G', valuationLtIsAlgebraic, ⟨g0Impl, g1, g2, continuousLinearMapInProof⟩, subgroupInProof_2, decayLog, liftExistsNatGe, impLieMem⟩ := ih c0.2 x2Impl.2 powBoundInProof_2.2 hRLeY.2
        (fun a m a' m' => pointSubmodule_2 a (mem_insert_of_mem m) a' (mem_insert_of_mem m')) sY.2 rtImpl.2 x1.2
      have cg : Commute (Y b) G := (decayLog _).1 fun a m => pointSubmodule_2 b (mem_insert_self _ _) a (mem_insert_of_mem m) fun e => n (e ▸ m)
      obtain ⟨u, u0, u1, primrecGtUnpair⟩ := mulEqZero_10 c0.1 hRLeY.1 g0Impl cg
      have i := mulEqOne_57 c0.1 hRLeY.1 u
      have subalgebraMatrixOfReal : (c b : ℂ) ∈ E := by simp only [c]; push_cast; exact inv_mem (prod_mem fun i _ => zpow_mem (hη i).1 _)
      have subInProof_14 : (u : ℂ) ∈ E := SubfieldClass.ratCast_mem E u
      have vIdentity_4 : ∀ Y : PrimrecConstCondition s, DiagonalMvPolynomialCondition E Y → DiagonalMvPolynomialCondition E (kkImpl (c b) u Y) := fun Y a p q => add_mem (isBigOInProof p q) (mul_mem (div_mem
        (mul_mem (ofNat_mem E 2) subInProof_14) (add_mem (one_mem _) (mul_mem subalgebraMatrixOfReal (pow_mem subInProof_14 2)))) (add_mem (a p q) (mul_mem subInProof_14 (matrixSumApply a a p q))))
      have normBoundInProof : DiagonalMvPolynomialCondition E (Y b) := fun p q => sub_mem (submoduleZModCol E p q) (mul_mem subalgebraMatrixOfReal (submoduleZModCol E q p))
      have c1 : Commute G (kkImpl (c b) u (Y b)) := mulIdentity_357 u cg.symm
      have c2 : G' * kkImpl (c b) u (-Y b) = kkImpl (c b) u (-Y b) * G' := mulIdentity_357 u (by
        rw [← mul_one (G' * _), ← g0Impl, ← mul_assoc, mul_assoc G', cg.neg_left.eq, ← mul_assoc, mul_eq_one_comm.1 g0Impl, one_mul])
      refine ⟨G * kkImpl (c b) u (Y b), kkImpl (c b) u (-Y b) * G', by
        rw [card_insert_of_notMem n]
        exact ⟨subringMvPolynomial_10 cs valuationLtIsAlgebraic.1 fun p q => up ((sY.1 u u0).1 p q) le_self_add, subringMvPolynomial_10 cs (fun p q => up ((sY.1 u u0).2 p q) le_self_add) valuationLtIsAlgebraic.2⟩,
        ⟨by rw [mul_assoc, ← mul_assoc _ _ G', i, one_mul, g0Impl], matrixSumApply g1 (vIdentity_4 _ normBoundInProof),
        matrixSumApply (vIdentity_4 _ fun p q => neg_mem (normBoundInProof p q)) g2, ?_⟩, fun I₁ l => ?_, fun T => ⟨fun a => ?_, fun a => ?_⟩, fun Z e => ?_, fun Z e => ?_⟩
      · have a := diagonalEqSubmoduleZMod_2 (A := A) (ϖ := ϖ) (s := s) (col := col) (v := b) hValuePos_3
        have a' := congrArg transpose a
        rw [transpose_smul, transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose] at a'
        have z : ∏ i, (η i : ℂ) ^ b i ≠ 0 := prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hValuePos_3 i)
        rw [conjTranspose_mul, mul_assoc _ Gᴴ, mul_assoc, ← mul_assoc _ G, continuousLinearMapInProof, ← mul_assoc,
          show (kkImpl (c b) u (Y b))ᴴ = kkImpl (c b) u (Y b)ᴴ by simp [kkImpl], ← mulIdentity_357 (Y := -Y b) u (by
            simp [Y, c, mul_sub, sub_mul, a, a', smul_smul, z, submoduleZModIdentity_19, show (submoduleZMod_4 A ϖ s col b)ᵀᴴ = submoduleZMod_4 A ϖ s col b by rw [← submoduleZModIdentity_19, conjTranspose_conjTranspose]]), mul_assoc,
          mul_eq_one_comm.1 i, mul_one]
      · have a := matrixInProof_457 c0.1 (w.lieSub _ (idealMembership_3 (rtImpl.1.mono l))) (w.lieSub _ (w.submoduleZModMemCol (rtImpl.1.mono l))) x1.1 powBoundInProof_2.1 x2Impl.1 u
        exact ⟨(subgroupInProof_2 I₁ l).1.mul a.1, a.2.mul (subgroupInProof_2 I₁ l).2⟩
      · rw [← mul_assoc, (decayLog T).1 a.2, mul_assoc, mulIdentity_357 u a.1, mul_assoc]
      · rw [← mul_assoc, (decayLog T).2 a.2, mul_assoc, mulIdentity_357 u a.1, ← mul_assoc, c2]
      · refine ⟨u1 Z e, liftExistsNatGe Z (((IsUnit.of_mul_eq_one _ i).pow 4).mul_right_cancel ?_)⟩
        rwa [mul_assoc, mul_assoc, (Commute.pow_right (mulIdentity_357 u (u1 Z e).symm) 4).eq, ← mul_assoc, ← c1.mul_pow]
      · have a : kkImpl (c b) u (Y b) * Z = Z := by simp [kkImpl, add_mul, mul_assoc, primrecGtUnpair Z e]
        have := impLieMem Z (by simpa only [c1.mul_pow, pow_succ (kkImpl (c b) u (Y b)), pow_zero, one_mul, mul_assoc, a] using e)
        exact ⟨by rw [mul_assoc, a, this.1], primrecGtUnpair Z e, this.2⟩
  have hValuePos_43 := mul_eq_one_comm.1 mvPolynomialInProof
  have idealInProof_2 : ∀ i π, fderivEqAdd (mvPolynomialInProof_6 s (I' i) π) * K = K' * fderivEqAdd (mvPolynomialInProof_6 s (I' i) π) ∧ fderivEqAdd (mvPolynomialInProof_6 s (I' i) π) * K' = K * fderivEqAdd (mvPolynomialInProof_6 s (I' i) π) := fun i π => by
    refine (fun a => ⟨a, ?_⟩) ((k3 _).2 fun b m => ?_)
    swap
    · rw [← one_mul (_ * K'), ← mvPolynomialInProof, mul_assoc, ← mul_assoc K', ← a, mul_assoc _ K, mvPolynomialInProof, mul_one]
    · have a := (t.aevalIdentity_12 b m).2.2.1 i
      have a' : Odd (primrecSucc (I' i) (-b)) := by simpa [primrecSucc] using a
      simp only [Y, w.submoduleZModEqCol, mul_sub, mul_smul_comm, mvPolynomialEqPrimrecSucc, a.neg_one_zpow, a'.neg_one_zpow, neg_mul, sub_mul, smul_mul_assoc]
      module
  have tt : ∀ U V : Finset s, fderivEqAdd U * fderivEqAdd V = fderivEqAdd V * fderivEqAdd U := fun _ _ => ddImpl _ _
  have sq : ∀ b ∈ β, (-c b : ℂ) ≠ 0 := fun b m => neg_ne_zero.2 (Complex.ofReal_ne_zero.2 (c0 b m).ne')
  refine ⟨K, K', fun p q => subringMono (flipCondition.1 p q) hPowLeG, fun p q => subringMono (flipCondition.2 p q) hPowLeG, fun I₁ l => ⟨⟨mvPolynomialInProof, k1Impl⟩, fun σ => ((k3 _).1 fun b m => ?_).symm, fun X m => ⟨(k2Impl I₁ l).1 X m, (k2Impl I₁ l).2 X m⟩⟩,
    fun C h => (k3 C).1 fun b m => h _ (sub_mem (idealMembership_3 (t.aevalIdentity_12 b m).1) (Submodule.smul_mem _ _ (w.submoduleZModMemCol (t.aevalIdentity_12 b m).1))),
    fun σ Z m pp a0 a1 => Matrix.ext fun p q => by_contra fun n => ?_, fun _ tb => ⟨?_, fun V hV => ?_⟩⟩
  · have k : ∀ b : submoduleZMod_13 r, b ⬝ᵥ μ σ = 0 → Commute (submoduleZMod_4 A ϖ s col b) (ringHomEqSupport fun p : s => p.1 ⬝ᵥ μ σ) := fun b e =>
      sub_eq_zero.1 ((submoduleZModIdentity_17 _).trans (by rw [e, zero_smul]))
    have e := (t.aevalIdentity_12 b m).2.1 _ ⟨σ, rfl⟩
    simp only [Y, w.submoduleZModEqCol]
    exact ((k b e).sub_left (((k _ (by simp [e])).smul_left _).smul_left _)).symm
  · have e := k4 Z (castAddEqV mvPolynomialInProof (idealInProof_2 0 _) (idealInProof_2 1 _) (tt _ _) (mulEqOne_52 _) (mulEqOne_52 _) a0 a1)
    rw [mul_assoc K', (k3 Z).1 fun b m => (e b m).symm, ← mul_assoc K', hValuePos_43, one_mul] at a1
    obtain ⟨r1, -, addBound⟩ := subDistinct m pp n
    obtain ⟨i, v⟩ := t.tr _ _ ⟨σ, rfl⟩ addBound r1 fun b k => by
      have c1 : Z * (Y b * Y b) = Y b * Y b * Z := (Commute.mul_left (e b k) (e b k)).symm
      rw [y2 b k, mul_smul_comm, smul_mul_assoc] at c1
      have c2 := sq_eq_sq_iff_eq_or_eq_neg.1 (mulDiagonalDiagonalMulEq (smul_right_injective _ (sq b k) c1) n)
      have z := (t.aevalIdentity_12 b k).2.1 _ ⟨σ, rfl⟩
      have c3Impl := w.pos (q.1 - p.1 + b) fun e => r1 (by rw [eq_neg_of_add_eq_zero_left e, neg_dotProduct, z, neg_zero])
      have ofNatCond := w.pos (q.1 - p.1 + -b) fun e => r1 (by rw [add_neg_eq_zero.1 e, z])
      rw [w.sNeMass, addBound.1, (t.aevalIdentity_12 b k).1.1] at c3Impl
      rw [w.sNeMass, addBound.1, (t.aevalIdentity_12 b k).1.existsCharZeroIsAlgClosed.1, mulVec_neg, dotProduct_neg] at ofNatCond
      rw [w.supportEqUpdate, ← w.derivMemW] at c3Impl ofNatCond ⊢
      omega
    have := congrFun₂ (Fin.forall_fin_two (p := fun i => fderivEqAdd (mvPolynomialInProof_6 s (I' i) (π i)) * Z = -(Z * fderivEqAdd (mvPolynomialInProof_6 s (I' i) (π i)))).2 ⟨a0, a1⟩ i) p q
    simp only [fderivEqAdd, diagonal_mul, Matrix.neg_apply, mul_diagonal, mvPolynomialIffEven] at this
    rw [← sub_add_cancel q.1 p.1, primrecSuccIdentity_7] at this
    simp only [add_assoc, Int.even_add (m := primrecSucc (I' i) (q.1 - p.1)), v, true_iff] at this
    refine n (?_ : Z p q = 0)
    split_ifs at this
    exacts [by linear_combination -this / 2, by linear_combination this / 2]
  · simpa only [mvPolynomialEqEven] using tb.cd
  obtain ⟨π', e⟩ : ∃ π' : Fin 2 → ℤ, ∀ i, V i = mvPolynomialInProof_6 s (I' i) (π' i) := (Classical.skolem (p := fun i t => V i = mvPolynomialInProof_6 s (I' i) t)).1
    fun i => (hV i).elim (⟨_, ·⟩) fun e =>
    ⟨π i + 1, e.1.trans (Finset.ext fun p => by simp only [mem_compl, mvPolynomialIffEven]; grind)⟩
  obtain ⟨p₀, h₀⟩ : ∃ p₀ : s, ∀ p ∈ V 0, p ∉ V 1 → (∀ b ∈ β, b ⬝ᵥ wt A ϖ p = 0) → p = p₀ := by
    by_cases x : ∃ p ∈ V 0, p ∉ V 1 ∧ ∀ b ∈ β, b ⬝ᵥ wt A ϖ p = 0
    swap
    · exact ⟨⟨0, w.z.1⟩, fun p a b c => absurd ⟨p, a, b, c⟩ x⟩
    obtain ⟨q, a', b', c'⟩ := x
    refine ⟨q, fun p a b c => tb.cr.elim (fun ⟨pairIdentity, f1, f2⟩ => absurd ?_ b) fun f => Subtype.ext (f _ p.2 _ q.2
      (fun b m => ⟨c b m, c' b m⟩) (Fin.forall_fin_two.2 (by simp only [e, mvPolynomialIffEven] at a b a' b'; grind)))⟩
    have k : ∀ W : Finset s, ¬ (W = (mvPolynomialInProof_6 s (I' 0) (π 0))ᶜ ∧ #W = #(mvPolynomialInProof_6 s (I' 0) (π 0))) := fun W ⟨u, v⟩ => f2 (by
      rw [← mvPolynomialEqEven, two_mul, ← Fintype.card_coe s, ← card_add_card_compl (mvPolynomialInProof_6 s (I' 0) (π 0)), ← u, v])
    have v1 := hV 1
    simp only [← pairIdentity, ← f1] at v1
    exact (((hV 0).resolve_right (k _)).trans (v1.resolve_right (k _)).symm).le a
  refine le_of_eq_of_le ?_ (finrankLeMinpoly _ _ (LinearMap.proj p₀) fun x a b => funext fun p => by_contra fun n => ?_)
  · rw [inlGtInr, rank_diagonal, Fintype.card_subtype]
    simpa [-univ_eq_attach] using ((hV 0).elim (congrArg card) And.right).symm
  have pairIdentity : ∀ p ∉ V 0, (inlGtInr (V 0) *ᵥ x) p = 0 := fun p h => by simp [inlGtInr, mulVec_diagonal, h]
  generalize inlGtInr (V 0) *ᵥ x = x at a b n pairIdentity
  have f1 : ∀ p ∈ V 1, ∀ q, (K' * of fun p (_ : s) => x p) p q = 0 := fun p h q => show (K' *ᵥ x) p = 0 by
    simpa [← mulVec_mulVec, inlGtInr, mulVec_diagonal, h] using congrFun a p
  obtain ⟨g0Impl, g1⟩ := k5 (of fun p _ => x p) (powEqZ_2 mvPolynomialInProof (idealInProof_2 0 (π' 0)) (idealInProof_2 1 (π' 1)) (tt _ _) (Matrix.ext fun p q => by
    by_cases h : p ∈ V 0 <;> simp [← e, fderivEqAdd, h, pairIdentity]) (Matrix.ext fun p q => by by_cases h : p ∈ V 1 <;> simp [← e, fderivEqAdd, h, f1]))
  rw [← g0Impl, ← mul_assoc, hValuePos_43, one_mul] at f1
  refine n (h₀ p (by_contra fun h => n (pairIdentity p h)) (fun h => n (f1 p h p)) (fun b m => ?_) ▸ b)
  have := congrFun₂ ((mul_assoc (Y b) _ _).trans ((congrArg _ (g1 b m)).trans (mul_zero _))) p p
  rw [y2 b m, smul_mul_assoc, ringHomEqSupport, Matrix.smul_apply, diagonal_mul] at this
  exact_mod_cast pow_eq_zero_iff two_ne_zero |>.1 (Int.cast_eq_zero.1 ((mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_left
    (sq b m))).resolve_right n))

theorem maxLeRange (hG : WithTopCondition F G) : RangeAlgebraMapCondition G := by
  intro r A ϖ s col E η μ w hη _ R I' π n g hAckBound matrixInProof_54 nR ⟨⟨c, _, infinitePlaceInProof_43⟩, ⟨m₀, h₀, e₀, s₀⟩, sep, iso⟩ cn
  have hValuePos_3 : ∀ i, (η i : ℂ) ≠ 0 := fun i => Complex.ofReal_ne_zero.2 (left_ne_zero_of_mul (hη i).2.ne')
  have c₀ : subMemSubmodule A ϖ g m₀ = {0} := Finset.ext fun k => by
    have a := fun i => (s₀ i).symm.trans (castSuccIdentity_2 w c h₀ i)
    have b := a ⟨0, by omega⟩
    induction k using Fin.induction with
    | zero => simp at b; grind
    | succ i ih => have := a i; simp at this ih ⊢; grind
  have o : ∀ m a b, primrecSucc I' (m + (derivationMvPolynomial g b - derivationMvPolynomial g a)) = primrecSucc I' m := fun m a b => primrecSuccIdentity_7.trans (add_eq_left.2 (sum_eq_zero
    fun j u => subEqZero_13 j fun v => mem_compl.1 u (forall_mem_image (p := (· ∈ I')).2 (fun i _ => infinitePlaceInProof_43 i) j v)))
  have o' : ∀ m k, primrecSucc I' (m + derivationMvPolynomial g k) = primrecSucc I' m := fun m k => by simpa [valueEqZero_434] using o m 0 k
  let U' : Finset s := {p | Even (primrecSucc I' p.1 + π) ∧ #(subMemSubmodule A ϖ g p) = 1}
  have mU : ∀ p, p ∈ U' ↔ Even (primrecSucc I' p.1 + π) ∧ #(subMemSubmodule A ϖ g p) = 1 := by simp [U']
  have supportEqUpdate : ∀ p ∈ U', ∃ k, ∃ m ∈ s, (Even (primrecSucc I' m + π) ∧ subMemSubmodule A ϖ g m = {0}) ∧ subMemSubmodule A ϖ g p = {k} ∧ p.1 = m + derivationMvPolynomial g k := fun p u => by
    obtain ⟨k, e⟩ := card_eq_one.1 ((mU p).1 u).2
    exact ⟨k, _, (addIdentity_305 w c p.2 e 0).1, ⟨(o _ _ _).symm ▸ ((mU p).1 u).1, (addIdentity_305 w c p.2 e 0).2⟩, e, by simp [valueEqZero_434]⟩
  have pB : ∀ m ∈ s, Even (primrecSucc I' m + π) → subMemSubmodule A ϖ g m = {0} → inlGtInr U' * matrixInProof_20 s g m = matrixInProof_20 s g m := fun m a b e => Matrix.ext fun p k => by
    rw [inlGtInr, diagonal_mul, matrixInProof_20, of_apply]
    by_cases q : p.1 = m + derivationMvPolynomial g k
    · rw [if_pos ((mU p).2 (by rw [q, o', (powIdentity_2 w c a e k).2]; exact ⟨b, rfl⟩)), one_mul]
    · rw [if_neg q, mul_zero]
  have padicIntDistinct : ∀ C, subgroupEquiv_3 (ofRealIdentity_4 A ϖ s col (univ.image g)) C → ∀ p q, C p q ≠ 0 → subMemSubmodule A ϖ g p = subMemSubmodule A ϖ g q := fun C k p q z =>
    sumDotProductSingleDotProductEq fun i => (w.subIdentity_107 (k _ (colMembership (w.singleInProof_3 (mem_image_of_mem g (mem_univ i))).2)) z).1
  have cUImpl : subgroupEquiv_3 (ofRealIdentity_4 A ϖ s col (univ.image g)) (inlGtInr U') := subgroupEquivCol w fun a b ne => (mulIdentityEqDiagonal fun p q e => by
    have := (addIff_12 w c p.2 ne).1 (e ▸ q.2)
    simp only [mU, e, o, addEqInsert w c p.2 ne (e ▸ q.2), card_insert_of_notMem (mt mem_of_mem_erase this.2), card_erase_add_one this.1]).symm
  let u : Fin (n + 1) → s := fun k => ⟨_, (powIdentity_2 w c h₀ c₀ k).1⟩
  have fromBlocksIdentity : ∀ x : PrimrecConstCondition s, x.submatrix u u = (matrixInProof_20 s g m₀)ᵀ * x * matrixInProof_20 s g m₀ := fun x => Matrix.ext fun a b =>
    ((mBImpl w c h₀ c₀ _ a b).trans ((congrFun₂ (transpose_mul xᵀ _) a _).symm.trans (mBImpl w c h₀ c₀ _ _ a))).symm
  refine ⟨U', (and_iff_right_of_imp fun k₀ => ⟨⟨fun p a => mvPolynomialIffEven.2 ((mU p).1 a).1, cUImpl, fun C k => diagonalIdentity_2 fun p q z => ?_, fun X m z => ?_⟩, fun σ C k =>
    diagonalIdentity_2 fun p q z => ?_, k₀.imp fun _ => And.right⟩).2 ⟨MinusculeWeights.matrixInProof_9 A ϖ s g (of fun a b => .X (u a, u b)), fun p q => ?_, ?_⟩⟩
  · have a := fun j m => (w.subIdentity_107 (k _ (colMembership (w.singleInProof_3 (i := j) m).2)) z).1
    have := sep _ p.2 _ q.2 a
    simp only [mU, sumDotProductSingleDotProductEq fun i => a _ (infinitePlaceInProof_43 i)]
    grind
  · refine (((w.smImpl cn).min (_ ⊓ LinearMap.ker (LinearMap.mulRight ℂ (inlGtInr U'))) inf_le_left fun Y a Z b => ⟨w.lieSub Y a Z b.1, ?_⟩).resolve_right
      fun e => ?_).le ⟨m, z⟩
    · show (Y * Z - Z * Y) * inlGtInr U' = 0
      rw [sub_mul, mul_assoc, mul_assoc, ← cUImpl Y a, ← mul_assoc Z, show Z * inlGtInr U' = 0 from b.2, mul_zero, zero_mul, sub_zero]
    · have := congrFun₂ (e.ge (colMembership (w.singleInProof_3 (mem_image_of_mem g (mem_univ ⟨0, by omega⟩))).2)).2 ⟨m₀, h₀⟩ ⟨m₀, h₀⟩
      simp [singleEqDiagonal_3, inlGtInr, mU, e₀, c₀, s₀ _] at this
  · simp only [inlGtInr, mul_diagonal, diagonal_mul, mul_ne_zero_iff, ite_ne_right_iff] at z
    obtain ⟨⟨k1Impl, m, a1, a2, a3, a4Impl⟩, l, m', b1Impl, b2Impl, b3Impl, b4Impl⟩ := And.intro (supportEqUpdate p z.1.1.1) (supportEqUpdate q z.2.1)
    have st : ∀ m ∈ s, subMemSubmodule A ϖ g m = {0} → Std A ϖ g 0 m := fun m a e i => by simp [castSuccIdentity_2 w c a, e]
    simp only [a4Impl, b4Impl, add_dotProduct, singleton_injective (a3.symm.trans ((padicIntDistinct C k p q z.1.2).trans b3Impl)),
      iso _ ⟨σ, rfl⟩ m a1 m' b1Impl a2.1 b2Impl.1 (st m a1 a2.2) (st m' b1Impl b2Impl.2)]
  · rw [MinusculeWeights.matrixInProof_9, of_apply, aevalEqZero]
    split_ifs
    · exact mvPolynomialGt_32 (S := monoMvPolynomial hG.1 hAckBound) (((Fintype.card_prod _ _).trans (by rw [Fintype.card_coe])).trans_le ((mulLeMax matrixInProof_54 matrixInProof_54).trans
        ((monoMvPolynomial hG.1 hAckBound).mulEqDiagonal 0 1))) (((Fintype.card_fin _).trans_le (card_le_univ _)).trans ((Fintype.card_fin _).trans_le
        (le_trans (show n + 1 ≤ finrankEqSubmodule R by nlinarith [idealLeValuationBound R]) ((monoMvPolynomial hG.1 hAckBound).mulEqDiagonal 0 1)))) (fun a b => (u (orderEmbOfFin _ rfl a), u (orderEmbOfFin _ ‹_› b)))
        (fin hG hAckBound 4)
    all_goals exact ⟨by simp, by simp⟩
  intro G
  have hDLeG : ∀ x, G x = MinusculeWeights.matrixInProof_9 A ϖ s g (x.submatrix u u) := fun x => Matrix.ext fun p q => by
    simp only [G, MinusculeWeights.matrixInProof_9, map_apply, of_apply]
    split_ifs
    · refine (castSuccIdentity (MvPolynomial.aeval (R := ℤ) fun i : s × s => x i.1 i.2).toRingHom _ _ _).trans ?_
      congr 1
      ext a b
      simp
    · exact map_zero _
  simp only [hDLeG]
  refine ⟨by rw [fromBlocksIdentity, Matrix.mul_one, intermediateFieldPowerSeries w c h₀ c₀, matrixEqOne_53 w c], fun x x1 x2Impl powBoundInProof_2 powBoundInProof_8 => ?_⟩
  have aevalSubalgebraCoe : ∀ m ∈ s, Even (primrecSucc I' m + π) → subMemSubmodule A ϖ g m = {0} → x * matrixInProof_20 s g m = matrixInProof_20 s g m * x.submatrix u u := fun m a b e => by
    have t := congrArg transpose (pB _ h₀ e₀ c₀)
    rw [transpose_mul, inlGtInr, diagonal_transpose] at t
    have := congrArg (· * matrixInProof_20 s g m₀) (x2Impl (matrixInProof_20 s g m * (matrixInProof_20 s g m₀)ᵀ) (subgroupEquivCol w fun a' b' ne => by
      rw [← Matrix.mul_assoc, mulIdentityEqMatrix w c a e ne, Matrix.mul_assoc, ← mulIdentityIdentity, ← transpose_mul, mulIdentityEqMatrix w c h₀ c₀ ne.symm, transpose_mul,
        transpose_single, Matrix.mul_assoc]))
    rw [← Matrix.mul_assoc (inlGtInr U'), pB m a b e, Matrix.mul_assoc (matrixInProof_20 s g m), inlGtInr, t] at this
    simpa only [fromBlocksIdentity, Matrix.mul_assoc, intermediateFieldPowerSeries w c h₀ c₀, Matrix.mul_one] using this.symm
  have d1 : (x.submatrix u u).det = 1 := by
    refine powBoundInProof_8 _ (Set.mem_of_eq_of_mem (det_eq_prod_roots_charpoly _) (multiset_prod_mem (S := Submonoid.closure _) _
      fun t a => Submonoid.subset_closure ?_)) ?_
    · obtain ⟨v, v0, v1⟩ := exists_mulVec_eq_zero_iff.2 ((eval_charpoly _ t).symm.trans (Polynomial.isRoot_of_mem_roots a))
      refine fun k => v0 ?_
      rw [← one_mulVec v, ← intermediateFieldPowerSeries w c h₀ c₀, ← mulVec_mulVec, mulVec_injective_iff_isUnit.2 k (a₁ := matrixInProof_20 s g m₀ *ᵥ v) (a₂ := 0) (by
        rw [mulVec_mulVec, Matrix.sub_mul, aevalSubalgebraCoe _ h₀ e₀ c₀, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul,
          smul_eq_mul_diagonal, ← Matrix.mul_sub, ← mulVec_mulVec, mulVec_zero]
        exact (congrArg _ v1).trans (mulVec_zero _)), mulVec_zero]
    let M := {p : s // Even (primrecSucc I' p.1 + π) ∧ subMemSubmodule A ϖ g p = {0}}
    let e : Fin (n + 1) × M → {p : s // Even (primrecSucc I' p.1 + π) ∧ #(subMemSubmodule A ϖ g p) = 1} := fun z => ⟨⟨_, (powIdentity_2 w c z.2.1.2 z.2.2.2 z.1).1⟩,
      (o' _ _).symm ▸ z.2.2.1, congrArg card (powIdentity_2 w c z.2.1.2 z.2.2.2 z.1).2⟩
    have condInr : ∀ (a b : M) k l, a.1.1 + derivationMvPolynomial g k = b.1.1 + derivationMvPolynomial g l ↔ l = k ∧ a = b := fun a b k l => ⟨fun z => by
      obtain rfl := singleton_injective ((powIdentity_2 w c a.1.2 a.2.2 k).2.symm.trans ((congrArg _ z).trans (powIdentity_2 w c b.1.2 b.2.2 l).2))
      exact ⟨rfl, Subtype.ext (Subtype.ext (add_right_cancel z))⟩, fun z => by rw [z.1, z.2]⟩
    have valuePos_6 : ∀ p q : s, ¬ (Even (primrecSucc I' q.1 + π) ∧ #(subMemSubmodule A ϖ g q) = 1) → x p q = (1 : PrimrecConstCondition s) p q := fun p q z => by
      have := congrFun₂ (x1.trans (one_mul _).symm) p q
      rwa [inlGtInr, ← diagonal_one, diagonal_sub, mul_diagonal, mul_diagonal, if_neg (mt (mU q).1 z), sub_zero, mul_one, mul_one] at this
    rw [twoBlockTriangular_det' x _ fun p a q b => (valuePos_6 p q b).trans (one_apply_ne fun z => b (z ▸ a)),
      show x.toSquareBlockProp (fun p : s => ¬ (Even (primrecSucc I' p.1 + π) ∧ #(subMemSubmodule A ϖ g p) = 1)) = 1 from Matrix.ext fun p q =>
        (valuePos_6 _ _ q.2).trans (if_congr Subtype.ext_iff.symm rfl rfl), det_one,
      mul_one, ← det_submatrix_equiv_self (Equiv.ofBijective e ⟨fun a b z => have := (condInr _ _ _ _).1 (congrArg (·.1.1) z)
        Prod.ext this.1.symm this.2, fun p => let ⟨k, m, a1, a2, _, a4Impl⟩ := supportEqUpdate _ ((mU _).2 p.2)
          ⟨(k, ⟨⟨m, a1⟩, a2⟩), Subtype.ext (Subtype.ext a4Impl.symm)⟩⟩)] at powBoundInProof_2
    refine isOfFinOrder_iff_pow_eq_one.2 ⟨#(univ : Finset M), card_pos.2 ⟨⟨⟨m₀, h₀⟩, e₀, c₀⟩, mem_univ _⟩, ?_⟩
    rw [← prod_const, ← det_blockDiagonal fun _ : M => x.submatrix u u]
    refine (congrArg det (Matrix.ext fun a b => Eq.trans ?_ ((congrFun₂ (aevalSubalgebraCoe _ b.2.1.2 b.2.2.1 b.2.2.2) (e a).1 b.1).symm.trans
      (mBImpl w c b.2.1.2 b.2.2.2 x _ b.1)))).trans powBoundInProof_2
    simp [mul_apply, matrixInProof_20, e, condInr, ite_and, blockDiagonal_apply]
  obtain ⟨p1, p2, p3Impl, primrecGtPair⟩ := matrixIdentity_671 w c hValuePos_3 m₀ _ d1
  refine ⟨Matrix.ext fun p q => ?_, p2, p3Impl, fun y e => primrecGtPair _ ?_⟩
  · rw [inlGtInr, mul_diagonal, mul_diagonal]
    split_ifs with a
    · obtain ⟨k, m, a1, a2, -, a4Impl⟩ := supportEqUpdate q a
      rw [show q = ⟨_, (powIdentity_2 w c a1 a2.2 k).1⟩ from Subtype.ext a4Impl, ← mBImpl w c a1 a2.2 x, ← mBImpl w c a1 a2.2 (MinusculeWeights.matrixInProof_9 A ϖ s g _),
        p1 m a1 a2.2, aevalSubalgebraCoe m a1 a2.1 a2.2]
    · simp
  have hB : (matrixInProof_20 s g m₀ * diagonal fun k => ∏ i, (η i : ℂ) ^ (m₀ + derivationMvPolynomial g k) i) = (diagonal fun p : s => ∏ i, (η i : ℂ) ^ p.1 i) *
      matrixInProof_20 s g m₀ := Matrix.ext fun p k => by
    simp only [mul_diagonal, diagonal_mul, matrixInProof_20, of_apply]
    split_ifs with a <;> simp [*]
  rw [transpose_submatrix, fromBlocksIdentity yᵀ, Matrix.mul_assoc _ (matrixInProof_20 s g m₀), hB, Matrix.mul_assoc, Matrix.mul_assoc _ (matrixInProof_20 s g m₀),
    ← aevalSubalgebraCoe _ h₀ e₀ c₀, Matrix.mul_assoc, ← Matrix.mul_assoc yᵀ, ← Matrix.mul_assoc (yᵀ * _), e, ← hB, ← Matrix.mul_assoc,
    intermediateFieldPowerSeries w c h₀ c₀, Matrix.one_mul]
end PureShimuraBounds.ComplexityBounds.ContainsSpecialLinearCardCondition_8
