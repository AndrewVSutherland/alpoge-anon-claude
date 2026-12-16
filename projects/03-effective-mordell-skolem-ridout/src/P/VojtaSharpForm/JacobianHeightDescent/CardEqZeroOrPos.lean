module

public import P.VojtaSharpForm.JacobianHeightDescent.GermCondition

@[expose] public section

noncomputable section
namespace Arithmetic.V.SharpForm
open Matrix Height Arithmetic.V.EffectiveForm Arithmetic.V.UltrafilterLogDerivatives
open Arithmetic.WittVectorMethod.NumberFieldSide (MatrixDerivationCondition supportCoeff)
open Fintype (card)

private theorem evalIdentity_13 {K F : Type} [Field K] [Field F] (z : Arithmetic.V.PointImpl K F) (y : z.A) :
    z.val y = z.φ y := by
  simp [Arithmetic.V.PointImpl.val]

private theorem subtypeIdentity_14 {K F α β : Type} [Field K] [Field F] (z : Arithmetic.V.PointImpl K F)
    (P : Matrix α β z.A) : (P.map z.A.subtype).map z.val = P.map z.φ := by
  ext i k
  exact evalIdentity_13 z (P i k)

private theorem mulIdentity_399 {K F α β γ : Type} [Field K] [Field F] [Fintype β]
    (z : Arithmetic.V.PointImpl K F) (M : Matrix α β K) (N : Matrix β γ K) (hM : ∀ i k, M i k ∈ z.A)
    (hN : ∀ k l, N k l ∈ z.A) :
    (M * N).map z.val = M.map z.val * N.map z.val := by
  obtain ⟨M', rfl⟩ : ∃ M' : Matrix α β z.A, M'.map z.A.subtype = M :=
    ⟨Matrix.of fun i k => ⟨M i k, hM i k⟩, rfl⟩
  obtain ⟨N', rfl⟩ : ∃ N' : Matrix β γ z.A, N'.map z.A.subtype = N :=
    ⟨Matrix.of fun i k => ⟨N i k, hN i k⟩, rfl⟩
  rw [← Matrix.map_mul, subtypeIdentity_14, subtypeIdentity_14, subtypeIdentity_14, Matrix.map_mul]

private theorem detEqMatrix {K F α : Type} [Field K] [Field F] [Fintype α] [DecidableEq α]
    (z : Arithmetic.V.PointImpl K F) (M : Matrix α α K) (hM : ∀ i k, M i k ∈ z.A) :
    z.val M.det = (M.map z.val).det := by
  obtain ⟨M', rfl⟩ : ∃ M' : Matrix α α z.A, M'.map z.A.subtype = M :=
    ⟨Matrix.of fun i k => ⟨M i k, hM i k⟩, rfl⟩
  have h1 : (M'.map z.A.subtype).det = z.A.subtype M'.det := (RingHom.map_det _ _).symm
  rw [h1, subtypeIdentity_14]
  exact (evalIdentity_13 z _).trans (RingHom.map_det _ _)

private theorem valuationEqUnder_2 {K F : Type} [Field K] [Field F] (z : Arithmetic.V.PointImpl K F) (c : ℤ) :
    z.val (c : K) = c := by
  have h := evalIdentity_13 z (c : z.A)
  rw [map_intCast] at h
  simpa using h

private theorem valueEqZero_2 {K F : Type} [Field K] [Field F] (z : Arithmetic.V.PointImpl K F) :
    z.val (0 : K) = 0 := by
  simpa using valuationEqUnder_2 z 0

private theorem addIdentity_744 {K F : Type} [Field K] [Field F] (z : Arithmetic.V.PointImpl K F) {x : K}
    (hx : x ∈ z.A) (c : ℤ) : z.val (x + c) = z.val x + c := by
  have h := evalIdentity_13 z (⟨x, hx⟩ + c)
  rw [map_add, map_intCast, ← evalIdentity_13 z ⟨x, hx⟩] at h
  simpa using h

private theorem supportCoeffBound_51 {σ : Type} (P R : MvPolynomial σ ℤ) :
    supportCoeff (P + R) ≤ supportCoeff P + supportCoeff R := by
  classical
  unfold supportCoeff
  calc ∑ d ∈ (P + R).support, ((P + R).coeff d).natAbs
      ≤ ∑ d ∈ P.support ∪ R.support, ((P + R).coeff d).natAbs :=
        Finset.sum_le_sum_of_subset MvPolynomial.support_add
    _ ≤ ∑ d ∈ P.support ∪ R.support, ((P.coeff d).natAbs + (R.coeff d).natAbs) :=
        Finset.sum_le_sum fun d _ => by simpa using Int.natAbs_add_le (P.coeff d) (R.coeff d)
    _ = _ := by
        rw [Finset.sum_add_distrib]
        congr 1
        · refine (Finset.sum_subset Finset.subset_union_left fun d _ hd => ?_).symm
          simp only [MvPolynomial.mem_support_iff, not_not] at hd
          simp [hd]
        · refine (Finset.sum_subset Finset.subset_union_right fun d _ hd => ?_).symm
          simp only [MvPolynomial.mem_support_iff, not_not] at hd
          simp [hd]

private theorem supportCoeffBound_44 {σ τ : Type} (s : Finset τ) (P : τ → MvPolynomial σ ℤ) :
    supportCoeff (∑ t ∈ s, P t) ≤ ∑ t ∈ s, supportCoeff (P t) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp [supportCoeff]
  · intro t s ht ih
    rw [Finset.sum_insert ht, Finset.sum_insert ht]
    exact (supportCoeffBound_51 _ _).trans (Nat.add_le_add_left ih _)

private theorem supportCoeffLeNatAbs {σ : Type} (d : σ →₀ ℕ) (c : ℤ) :
    supportCoeff (MvPolynomial.monomial d c) ≤ c.natAbs := by
  classical
  unfold supportCoeff
  by_cases hc : c = 0
  · simp [hc]
  · rw [MvPolynomial.support_monomial]
    simp [hc]

private theorem mvPolynomialLeNatAbs {σ : Type} (i : σ) (c : ℤ) :
    supportCoeff (MvPolynomial.C c * MvPolynomial.X i) ≤ c.natAbs := by
  rw [← pow_one (MvPolynomial.X i), MvPolynomial.C_mul_X_pow_eq_monomial]
  exact supportCoeffLeNatAbs _ _

private theorem supportCoeffLeOne_5 {σ : Type} (i k : σ) :
    supportCoeff (MvPolynomial.X i * MvPolynomial.X k : MvPolynomial σ ℤ) ≤ 1 := by
  simp only [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
  exact supportCoeffLeNatAbs _ _

private theorem supportCoeffLeNatAbs_4 {σ : Type} (c : ℤ) :
    supportCoeff (MvPolynomial.C c : MvPolynomial σ ℤ) ≤ c.natAbs := by
  rw [MvPolynomial.C_apply]
  exact supportCoeffLeNatAbs _ _

private theorem sizeBound_2 {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' :=
  Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos h)

private theorem powLeSize_2 {t L X : ℕ} (ht : t ≤ L) (hX : 2 ≤ X) : 2 ^ t ≤ X ^ size L := by
  have h1 : L ≤ size L := by
    unfold size
    exact ((Nat.lt_two_pow_self).le.trans (Nat.lt_two_pow_self).le)
  exact (Nat.pow_le_pow_right two_pos (ht.trans h1)).trans (Nat.pow_le_pow_left hX _)

private theorem sizeBound_4 (L : ℕ) : 2 ≤ size L := by
  unfold size
  calc 2 = 2 ^ 1 := rfl
    _ ≤ 2 ^ 2 ^ L := Nat.pow_le_pow_right two_pos (Nat.one_le_two_pow)

private theorem sizeDim (𝒢 : Germ ℚ) {a X L L' k k' : ℕ} (h : 𝒢.IntermediateFieldValMaskMaskData a X L k) (hL : a ≤ L')
    (hle : L' + dimInProof a k' ≤ L + dimInProof a k) : 𝒢.IntermediateFieldValMaskMaskData a X L' k' := by
  obtain ⟨h1, -, h3, h4⟩ := h
  exact ⟨h1, hL, h3, fun H hH hS => h4 H hH ⟨hS.1.trans (sizeBound_2 hle),
    hS.2.trans (Nat.pow_le_pow_right (by omega) (sizeBound_2 hle))⟩⟩

private theorem dimBound_29 (a : ℕ) : dimInProof a 3 + dimInProof a 1 + dimInProof a 2 + dimInProof a 1 ≤ dimInProof a 5 := by
  unfold dimInProof
  set c := 1000 * (a + 1)
  have hc : 4 ≤ c := by omega
  have h2 : 4 ≤ c ^ 2 := hc.trans (Nat.le_self_pow (by norm_num) c)
  have h13 : c ≤ c ^ 3 := Nat.le_self_pow (by norm_num) c
  have h23 : c ^ 2 ≤ c ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have e : c ^ 5 = c ^ 2 * c ^ 3 := by ring
  rw [e, pow_one]
  nlinarith

private theorem dimBound_8 (a : ℕ) {k k' : ℕ} (h : k ≤ k') : dimInProof a k ≤ dimInProof a k' :=
  Nat.pow_le_pow_right (by positivity) h

private theorem sizedInProof_2 (updateInProof_19 : CharZeroGermCondition) (𝒢 : Germ ℚ) {X L L' : ℕ} {f : 𝒢.K} (hX : 1 ≤ X)
    (hL : L ≤ L') (h : 𝒢.CoeffEvalCondition X L f) : 𝒢.CoeffEvalCondition X L' f :=
  (updateInProof_19 ℚ 𝒢 0 X L).1 X L' f hX le_rfl hL h

private theorem dimInProof_23 (updateInProof_19 : CharZeroGermCondition) (𝒢 : Germ ℚ) {a X L : ℕ} {ι : Type} [Fintype ι]
    (y : ι → 𝒢.K) (c : ι → ℤ) (hs : 𝒢.s ≤ a) (hALeL : a ≤ L) (hX : 2 ≤ X) (hcard : card ι ≤ 2 ^ a)
    (hy : ∀ i, 𝒢.CoeffEvalCondition X L (y i)) (hc : ∑ i, (c i).natAbs ≤ 2 ^ L) :
    𝒢.CoeffEvalCondition X (L + dimInProof a 1) (∑ i, y i * (c i : 𝒢.K)) := by
  have hS : MatrixDerivationCondition X (size L) (∑ i, MvPolynomial.C (c i) * MvPolynomial.X i) := by
    refine ⟨(MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_), ?_⟩
    · refine ((MvPolynomial.totalDegree_mul _ _).trans ?_).trans
        ((by norm_num : 1 ≤ 2).trans (sizeBound_4 L))
      rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
    · exact (supportCoeffBound_44 _ _).trans ((Finset.sum_le_sum fun i _ => mvPolynomialLeNatAbs i (c i)).trans
        (hc.trans (powLeSize_2 le_rfl hX)))
  have h := (updateInProof_19 ℚ 𝒢 a X L).2.2.2.1 ι y _ hs hALeL hX hcard hy hS
  simpa [mul_comm] using h

private theorem dimInProof_24 (updateInProof_19 : CharZeroGermCondition) (𝒢 : Germ ℚ) {a X L : ℕ} {μ : Type} [Fintype μ]
    (y z : μ → 𝒢.K) (c : ℤ) (hs : 𝒢.s ≤ a) (hALeL : a ≤ L) (hX : 2 ≤ X) (hcard : 2 * card μ ≤ 2 ^ a)
    (hy : ∀ k, 𝒢.CoeffEvalCondition X L (y k)) (hz : ∀ k, 𝒢.CoeffEvalCondition X L (z k)) (hc : card μ + c.natAbs ≤ 2 ^ L) :
    𝒢.CoeffEvalCondition X (L + dimInProof a 1) (∑ k, y k * z k + c) := by
  have hS : MatrixDerivationCondition X (size L) (∑ k, MvPolynomial.X (Sum.inl k) * MvPolynomial.X (Sum.inr k) +
      MvPolynomial.C c : MvPolynomial (μ ⊕ μ) ℤ) := by
    refine ⟨(MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_), ?_⟩
    · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun k _ => ?_)
      refine ((MvPolynomial.totalDegree_mul _ _).trans ?_).trans (sizeBound_4 L)
      simp
    · rw [MvPolynomial.totalDegree_C]
      exact Nat.zero_le _
    · refine (supportCoeffBound_51 _ _).trans (le_trans ?_ (hc.trans (powLeSize_2 le_rfl hX)))
      refine Nat.add_le_add ((supportCoeffBound_44 _ _).trans ?_) (supportCoeffLeNatAbs_4 c)
      refine (Finset.sum_le_sum fun k _ => supportCoeffLeOne_5 _ _).trans ?_
      simp
  have hyz : ∀ i, 𝒢.CoeffEvalCondition X L (Sum.elim y z i) := fun i => by cases i <;> simp [hy, hz]
  have h := (updateInProof_19 ℚ 𝒢 a X L).2.2.2.1 (μ ⊕ μ) (Sum.elim y z) _ hs hALeL hX
    (by simpa [Fintype.card_sum, two_mul] using hcard) hyz hS
  simpa using h

theorem cardEqZeroOrPos : SubmoduleConditionCondition_35 := by
  intro updateInProof_19 hgateInProof germCondition_6 originInProof 𝒢 a X L j h κ ν _ _ v Ψ uniformPointsHbasisApply ha hj htargetInProof_2 hΨ hH
  obtain ⟨m, B, hLinearIndependentEqBy, hExistsLinearIndependentGen, coeffInProof_57⟩ := hH
  have hpowImpl : card ν ≤ card ν ^ 2 ∧ card ν ^ 2 ≤ card ν ^ 4 := by
    rcases Nat.eq_zero_or_pos (card ν) with h0 | h0
    · simp [h0]
    · exact ⟨Nat.le_self_pow (by norm_num) _, Nat.pow_le_pow_right h0 (by norm_num)⟩
  have hna : card ν ≤ a := by linarith [hpowImpl.1, hpowImpl.2]
  have ha2Impl : a < 2 ^ a := Nat.lt_two_pow_self
  have hs : 𝒢.s ≤ a := uniformPointsHbasisApply.1
  have hALeL : a ≤ L := uniformPointsHbasisApply.2.1
  have hX : 2 ≤ X := uniformPointsHbasisApply.2.2.1
  have hLogNonneg_2 := dimBound_29 a
  have matroidInProof_2 : 𝒢.IntermediateFieldValMaskMaskData a X L 4 :=
    sizeDim 𝒢 uniformPointsHbasisApply hALeL (Nat.add_le_add_left (dimBound_8 a (by norm_num)) L)
  have hR3 : 𝒢.IntermediateFieldValMaskMaskData a X (L + dimInProof a 3 + dimInProof a 1) 2 := sizeDim 𝒢 uniformPointsHbasisApply (by omega) (by omega)
  obtain ⟨hHspan_7, m', ℓ, hlen, hMulVecIdentity, hli, hspanImpl⟩ := originInProof 𝒢 a X L j κ ν v Ψ matroidInProof_2 hna hj htargetInProof_2 hΨ
  have hmm : m' = m := by
    have e1 := finrank_span_eq_card hli
    have e2 := finrank_span_eq_card hLinearIndependentEqBy
    rw [hspanImpl] at e1
    rw [hExistsLinearIndependentGen] at e2
    simpa using e1.symm.trans e2
  subst hmm
  have hmn : m' ≤ card ν := by simpa using hLinearIndependentEqBy.fintype_card_le_finrank
  set R : Matrix (Fin m') ν 𝒢.K := Matrix.of fun i l => foldrInProof_4 v (ℓ i) (Ψ l) with hSubmoduleConditionEqMaxSubmodule
  have hDimIdentity_8 : ∀ i l, 𝒢.CoeffEvalCondition X (L + dimInProof a 3) (R i l) := fun i l => hHspan_7 (ℓ i) (hlen i).le l
  have hRA : ∀ i l, R i l ∈ 𝒢.z.A := fun i l => (hDimIdentity_8 i l).1
  obtain ⟨T, hRT⟩ : ∃ T : Matrix (Fin m') (Fin m') ℚ, R.map 𝒢.z.val = T * B := by
    have hc : ∀ i, ∃ c : Fin m' → ℚ, ∑ k, c k • B.row k = (R.map 𝒢.z.val) i := fun i => by
      rw [← Submodule.mem_span_range_iff_exists_fun, hExistsLinearIndependentGen, ← hspanImpl]
      exact Submodule.subset_span ⟨i, rfl⟩
    choose c hc using hc
    refine ⟨Matrix.of c, ?_⟩
    ext i l
    rw [← hc i]
    simp [Matrix.mul_apply, Finset.sum_apply, Matrix.row]
  have hDetDistinct_6 : T.det ≠ 0 := by
    intro h0
    obtain ⟨c, hc0, hcTImpl⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
    refine hc0 (funext (Fintype.linearIndependent_iff.1 hli c ?_))
    have h1 : c ᵥ* R.map 𝒢.z.val = 0 := by
      rw [hRT, ← Matrix.vecMul_vecMul, hcTImpl, Matrix.zero_vecMul]
    rw [← h1]
    ext l
    simp [Matrix.vecMul, dotProduct, Finset.sum_apply, hSubmoduleConditionEqMaxSubmodule]
  obtain ⟨𝒬, hOff_7, offInProof, hw⟩ := germCondition_6 ν m' B hLinearIndependentEqBy
  have hLogEqBy_60 : card ν ≤ 2 ^ a := by omega
  have key : ∀ Q ∈ 𝒬, IsUnit (R * Q.map ((↑) : ℤ → 𝒢.K)).det ∧ ∀ i l,
      ((R * Q.map ((↑) : ℤ → 𝒢.K))⁻¹ * R) i l ∈ 𝒢.z.A ∧
      𝒢.z.val (((R * Q.map ((↑) : ℤ → 𝒢.K))⁻¹ * R) i l) = ((B * Q.map ((↑) : ℤ → ℚ))⁻¹ * B) i l ∧
      ∀ c : ℤ, c.natAbs ≤ 1 →
        𝒢.CoeffEvalCondition X (L + dimInProof a 5) (((R * Q.map ((↑) : ℤ → 𝒢.K))⁻¹ * R) i l + c) := by
    intro Q hQ
    obtain ⟨hQb, hOff_5, -⟩ := offInProof Q hQ
    have hsum : ∀ k, ∑ l, (Q l k).natAbs ≤ 2 ^ (L + dimInProof a 3) := fun k => by
      calc ∑ l, (Q l k).natAbs ≤ ∑ _l : ν, 2 ^ (3 * card ν ^ 2) :=
            Finset.sum_le_sum fun l _ => by
              have h1 := hQb l k
              rw [Int.abs_eq_natAbs] at h1
              exact_mod_cast h1
        _ = card ν * 2 ^ (3 * card ν ^ 2) := by simp
        _ ≤ 2 ^ card ν * 2 ^ (3 * card ν ^ 2) := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
        _ = 2 ^ (card ν + 3 * card ν ^ 2) := (pow_add _ _ _).symm
        _ ≤ 2 ^ (L + dimInProof a 3) := Nat.pow_le_pow_right two_pos (by linarith [hpowImpl.1, hpowImpl.2])
    have hDimIdentity_2 : ∀ i k, 𝒢.CoeffEvalCondition X (L + dimInProof a 3 + dimInProof a 1) ((R * Q.map ((↑) : ℤ → 𝒢.K)) i k) :=
      fun i k => by
        have h1 := dimInProof_23 updateInProof_19 𝒢 (R i) (fun l => Q l k) hs (by omega) hX hLogEqBy_60
          (fun l => hDimIdentity_8 i l) (hsum k)
        simpa [Matrix.mul_apply] using h1
    obtain ⟨-, hPolynomialIdentityEqBy, hGerm_8⟩ :=
      (hgateInProof ℚ 𝒢 a X _ hR3).2.1 (Fin m') _ (by simpa using hmn.trans hna) hDimIdentity_2
    have hCoeffEqMulPos : ∀ i k, (R * Q.map ((↑) : ℤ → 𝒢.K)) i k ∈ 𝒢.z.A := fun i k => (hDimIdentity_2 i k).1
    have hDetIdentity_12 : (R * Q.map ((↑) : ℤ → 𝒢.K)).map 𝒢.z.val =
        R.map 𝒢.z.val * Q.map ((↑) : ℤ → ℚ) := by
      rw [mulIdentity_399 𝒢.z R (Q.map ((↑) : ℤ → 𝒢.K)) hRA (fun l k => intCast_mem _ _)]
      congr 1
      ext l k
      simp [valuationEqUnder_2]
    have hdetImpl : IsUnit (R * Q.map ((↑) : ℤ → 𝒢.K)).det := by
      refine isUnit_iff_ne_zero.2 fun h0 => ?_
      have h1 := detEqMatrix 𝒢.z _ hCoeffEqMulPos
      rw [h0, valueEqZero_2, hDetIdentity_12, hRT, Matrix.mul_assoc, Matrix.det_mul] at h1
      exact mul_ne_zero hDetDistinct_6 hOff_5 h1.symm
    have hMvPolynomial : ((R * Q.map ((↑) : ℤ → 𝒢.K))⁻¹ * R).map 𝒢.z.val =
        (B * Q.map ((↑) : ℤ → ℚ))⁻¹ * B := by
      rw [mulIdentity_399 _ _ _ (fun i k => (hPolynomialIdentityEqBy i k).1) hRA, hGerm_8, hDetIdentity_12, hRT,
        Matrix.mul_assoc T B, Matrix.mul_inv_rev, Matrix.mul_assoc,
        Matrix.nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.2 hDetDistinct_6)]
    refine ⟨hdetImpl, fun i l => ⟨?_, congrFun (congrFun hMvPolynomial i) l, fun c hc => ?_⟩⟩
    · rw [Matrix.mul_apply]
      exact Subring.sum_mem _ fun k _ => Subring.mul_mem _ (hPolynomialIdentityEqBy i k).1 (hRA k l)
    · have hcmImpl : card (Fin m') + c.natAbs ≤ 2 ^ (L + dimInProof a 3 + dimInProof a 1 + dimInProof a 2) := by
        have h1 : card ν + 1 ≤ 2 ^ card ν := Nat.lt_two_pow_self
        have h2 : 2 ^ card ν ≤ 2 ^ (L + dimInProof a 3 + dimInProof a 1 + dimInProof a 2) :=
          Nat.pow_le_pow_right two_pos (by omega)
        simp only [Fintype.card_fin]
        omega
      have h1 := dimInProof_24 updateInProof_19 𝒢 (fun k => (R * Q.map ((↑) : ℤ → 𝒢.K))⁻¹ i k)
        (fun k => R k l) c hs (by omega) hX
        (by simp only [Fintype.card_fin]; linarith [hpowImpl.1, hpowImpl.2]) (fun k => hPolynomialIdentityEqBy i k)
        (fun k => sizedInProof_2 updateInProof_19 𝒢 (by omega) (by omega) (hDimIdentity_8 k l)) hcmImpl
      rw [Matrix.mul_apply]
      exact sizedInProof_2 updateInProof_19 𝒢 (by omega) (by omega) h1
  let e : 𝒬 × Fin m' × ν → ℚ := fun t => ((B * t.1.1.map ((↑) : ℤ → ℚ))⁻¹ * B) t.2.1 t.2.2
  let c : 𝒬 × Fin m' × ν → ℤ := fun t => if e t = 0 then 1 else 0
  let g : 𝒬 × Fin m' × ν → 𝒢.K :=
    fun t => ((R * t.1.1.map ((↑) : ℤ → 𝒢.K))⁻¹ * R) t.2.1 t.2.2 + c t
  have hIoiIdentity : ∀ t, 𝒢.z.val (g t) = if e t = 0 then 1 else e t := by
    intro t
    obtain ⟨-, hNormLeX⟩ := key t.1.1 t.1.2
    rw [addIdentity_744 _ (hNormLeX _ _).1, (hNormLeX _ _).2.1]
    change e t + ((c t : ℤ) : ℚ) = _
    by_cases he : e t = 0 <;> simp [c, he]
  have hc1 : ∀ t, (c t).natAbs ≤ 1 := fun t => by
    simp only [c]
    split_ifs <;> simp
  have hMatrixGt : 0 ≤ logHeightSubmatrix B := logHeight_nonneg _
  refine ⟨card (𝒬 × Fin m' × ν), g ∘ (Fintype.equivFin _).symm, ⟨?_, fun k => ⟨?_, ?_⟩⟩,
    fun k => ?_, fun w => ?_⟩
  · simp only [Fintype.card_fin, Fintype.card_prod, Fintype.card_coe]
    have h1 : 𝒬.card * (m' * card ν) ≤ (2 * card ν ^ 2 + 2) * (card ν * card ν) :=
      Nat.mul_le_mul hOff_7 (Nat.mul_le_mul_right _ hmn)
    nlinarith [hpowImpl.1, hpowImpl.2]
  · set t := (Fintype.equivFin (𝒬 × Fin m' × ν)).symm k
    exact ((key t.1.1 t.1.2).2 t.2.1 t.2.2).2.2 (c t) (hc1 t)
  · rw [Function.comp_apply, hIoiIdentity]
    split_ifs with he
    · exact one_ne_zero
    · exact he
  · rw [Function.comp_apply, hIoiIdentity]
    split_ifs with he
    · rw [logHeight₁_one]
      have h5 : (0 : ℝ) ≤ 5 * (card ν : ℝ) ^ 3 := by positivity
      linarith [hMatrixGt.trans coeffInProof_57]
    · set t := (Fintype.equivFin (𝒬 × Fin m' × ν)).symm k
      exact ((offInProof t.1.1 t.1.2).2.2 t.2.1 t.2.2).trans (by linarith)
  · obtain ⟨Q, hQ, hAevalEqZero_2, hGerm_7⟩ := hw w
    obtain ⟨hdetImpl, hNormLeX⟩ := key Q hQ
    refine ⟨m', (R * Q.map ((↑) : ℤ → 𝒢.K))⁻¹ * R, Q, hmn, fun x hx => ?_, fun i => ?_,
      fun i l => ?_, hGerm_7⟩
    · rw [← hMulVecIdentity, Submodule.mem_span_range_iff_exists_fun] at hx
      obtain ⟨d, rfl⟩ := hx
      have hd : (∑ i, d i • (foldrInProof_4 v (ℓ i) ∘ Ψ)) = d ᵥ* R := by
        ext l
        simp [Matrix.vecMul, dotProduct, Finset.sum_apply, hSubmoduleConditionEqMaxSubmodule]
      rw [hd, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, ← Matrix.mul_assoc R,
        Matrix.mul_nonsing_inv_cancel_left _ _ hdetImpl]
    · rw [← hExistsLinearIndependentGen, Submodule.mem_span_range_iff_exists_fun]
      refine ⟨fun k => (B * Q.map ((↑) : ℤ → ℚ))⁻¹ i k, ?_⟩
      ext l
      rw [Function.comp_apply, (hNormLeX i l).2.1]
      simp [Matrix.mul_apply, Finset.sum_apply, Matrix.row]
    · refine ⟨Fintype.equivFin _ (⟨Q, hQ⟩, i, l), c (⟨Q, hQ⟩, i, l), by simp [g], ?_⟩
      rw [Function.comp_apply, Equiv.symm_apply_apply, hIoiIdentity]
      split_ifs with he
      · cases w <;> simp [elimPadicNorm]
      · exact hAevalEqZero_2 i l

end Arithmetic.V.SharpForm
