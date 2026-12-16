module
public import P.EffectiveVojtaInequality.SizeArithmetic.Germ
public import P.EffectiveVojtaInequality.SizeArithmetic.PowLePowRightTotalDegreeNeg2

@[expose] public section

noncomputable section
namespace Arithmetic.V.SharpForm
open MvPolynomial Matrix Arithmetic.V Arithmetic.V.UltrafilterLogDerivatives
open Arithmetic.WittVectorMethod.NumberFieldSide (MatrixDerivationCondition supportCoeff)
open Fintype (card)

namespace DualConditionLiftConditionCondition_3

theorem dimBound_8 (a : ℕ) {k k' : ℕ} (h : k ≤ k') : dimInProof a k ≤ dimInProof a k' :=
  Nat.pow_le_pow_right (by positivity) h

theorem dimBound_32 (a : ℕ) : 2 * dimInProof a 2 + 2 * dimInProof a 1 ≤ dimInProof a 3 := by
  unfold dimInProof
  have h : 1000 ≤ 1000 * (a + 1) := by omega
  generalize 1000 * (a + 1) = c at h
  have h1 : 2 * c ≤ c ^ 2 := by nlinarith
  have h2 : 2 * c ^ 2 ≤ c ^ 3 := by nlinarith [pow_pos (show 0 < c by omega) 2]
  nlinarith

theorem sizeBound_2 {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' :=
  Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos h)

theorem sizeBound_3 (L : ℕ) : 2 ≤ size L ∧ L ≤ size L := by
  unfold size
  have h1 : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  have h2 : L < 2 ^ L := Nat.lt_two_pow_self
  have h3 : 2 ^ L < 2 ^ 2 ^ L := Nat.lt_two_pow_self
  have h4 : 2 ^ 1 ≤ 2 ^ 2 ^ L := Nat.pow_le_pow_right two_pos h1
  omega

theorem mulLePow_11 (a : ℕ) : 2 * a ≤ 2 ^ a := by
  rcases a with _ | a
  · simp
  · have : a < 2 ^ a := Nat.lt_two_pow_self
    rw [pow_succ]
    omega

theorem sizeInProof_2 {σ : Type} {X b b' : ℕ} (hX : 1 ≤ X) (h : b ≤ b') {P : MvPolynomial σ ℤ} (hP : MatrixDerivationCondition X b P) :
    MatrixDerivationCondition X b' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right hX h)⟩

theorem sizeInProof_16 {σ : Type} {X N : ℕ} (hX : 2 ≤ X) {P : MvPolynomial σ ℤ} (hd : P.totalDegree ≤ 2)
    (hl : supportCoeff P ≤ N) : MatrixDerivationCondition X (size N) P := by
  obtain ⟨h2, hN⟩ := sizeBound_3 N
  refine ⟨hd.trans h2, hl.trans (hN.trans ?_)⟩
  calc size N ≤ 2 ^ size N := Nat.lt_two_pow_self.le
    _ ≤ X ^ size N := Nat.pow_le_pow_left hX _

theorem mvPolynomialLeSupportCoeff_13 {σ : Type} (i j : σ) :
    (X i * X j : MvPolynomial σ ℤ).totalDegree ≤ 2 ∧ supportCoeff (X i * X j : MvPolynomial σ ℤ) ≤ 1 := by
  constructor
  · calc (X i * X j : MvPolynomial σ ℤ).totalDegree ≤ (X i : MvPolynomial σ ℤ).totalDegree + (X j).totalDegree :=
          totalDegree_mul _ _
      _ = 2 := by simp [totalDegree_X]
  · calc supportCoeff (X i * X j : MvPolynomial σ ℤ) ≤ supportCoeff (X i : MvPolynomial σ ℤ) * supportCoeff (X j : MvPolynomial σ ℤ) :=
          Arithmetic.WittVectorMethod.NumberFieldSide.SupportTsubTsubApplyTheory.supportCoeffBound_2 _ _
      _ = 1 := by simp [X, Arithmetic.WittVectorMethod.NumberFieldSide.SupportTsubTsubApplyTheory.supportCoeffLeNatAbs]

section
variable {F : Type} [Field F] (𝒢 : Germ F)

theorem sizeDim {a X L k L' k' : ℕ} (h : 𝒢.IntermediateFieldValMaskMaskData a X L k) (ha : a ≤ L') (hL : L' + dimInProof a k' ≤ L + dimInProof a k) :
    𝒢.IntermediateFieldValMaskMaskData a X L' k' := by
  obtain ⟨hs, -, hX, hH⟩ := h
  exact ⟨hs, ha, hX, fun H hH0 hS => hH H hH0 (sizeInProof_2 (by omega) (sizeBound_2 hL) hS)⟩

end

section
variable {K F : Type} [Field K] [Field F] (z : PointImpl K F)

theorem evalIdentity_13 (x : z.A) : z.val x = z.φ x := by
  simp [PointImpl.val]

theorem valueEqZero_2 : z.val 0 = 0 := by
  simpa using evalIdentity_13 z 0

theorem valuationEqOne : z.val 1 = 1 := by
  simpa using evalIdentity_13 z 1

theorem algebraMapInProof_2 {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  have := evalIdentity_13 z (⟨x, hx⟩ * ⟨y, hy⟩)
  rw [map_mul] at this
  simpa [evalIdentity_13 z ⟨x, hx⟩, evalIdentity_13 z ⟨y, hy⟩] using this

theorem eqOrNeInvZeroEq {x : K} (hx : x ∈ z.A) (hx' : x⁻¹ ∈ z.A) (h0 : x ≠ 0) : z.val x⁻¹ = (z.val x)⁻¹ := by
  have h := algebraMapInProof_2 z hx hx'
  rw [mul_inv_cancel₀ h0, valuationEqOne] at h
  exact (eq_inv_of_mul_eq_one_right h.symm)

theorem mulIdentity_399 {μ ν ρ : Type} [Fintype ν] (M : Matrix μ ν K) (N : Matrix ν ρ K) (hM : ∀ i j, M i j ∈ z.A)
    (hN : ∀ i j, N i j ∈ z.A) : (M * N).map z.val = M.map z.val * N.map z.val := by
  let M' : Matrix μ ν z.A := Matrix.of fun i j => ⟨M i j, hM i j⟩
  let N' : Matrix ν ρ z.A := Matrix.of fun i j => ⟨N i j, hN i j⟩
  have hM' : M = M'.map z.A.subtype := by ext; rfl
  have hN' : N = N'.map z.A.subtype := by ext; rfl
  have hvImpl : ∀ (α β : Type) (Q : Matrix α β z.A), (Q.map z.A.subtype).map z.val = Q.map z.φ := by
    intro α β Q; ext i j; exact evalIdentity_13 z (Q i j)
  rw [hM', hN', ← Matrix.map_mul, hvImpl, hvImpl, hvImpl, Matrix.map_mul]

end

theorem sumIdentity_9 {K κ : Type} [Field K] [CharZero K] [Fintype κ] (c : κ → K) (v : κ → Derivation ℚ K K)
    (x : K) : (∑ b, c b • v b) x = ∑ b, c b * v b x := by
  simp

end DualConditionLiftConditionCondition_3

open DualConditionLiftConditionCondition_3 in
theorem hcardDimBound : DualConditionLiftConditionCondition_3 := by
  intro hR hgateInProof F _ _ 𝒢 a X L κ _ _ t v hEvalGt hU htargetInProof_2 hJImpl
  obtain ⟨hs, hALeL, hX, -⟩ := id hEvalGt
  obtain ⟨hcard, ht⟩ := hU
  have hX1 : 1 ≤ X := by omega
  have hc := dimBound_32 a
  have hPowEqPowLePowRight_16 := dimBound_8 a (show 2 ≤ 3 by omega)
  have hDimBoundIdentity_3 := dimBound_8 a (show 0 ≤ 3 by omega)
  have hMaxEqLeMaxRight_4 : 1 ≤ dimInProof a 2 := Nat.one_le_pow _ _ (by positivity)
  have hSizeDimIdentity_3 : 𝒢.IntermediateFieldValMaskMaskData a X L 2 := sizeDim 𝒢 hEvalGt hALeL (by omega)
  have hIdealMembershipEqRpowNonneg : 𝒢.IntermediateFieldValMaskMaskData a X L 0 := sizeDim 𝒢 hEvalGt hALeL (by omega)
  have mono : ∀ {L₀ L₀' : ℕ} {f : 𝒢.K}, L₀ ≤ L₀' → 𝒢.CoeffEvalCondition X L₀ f → 𝒢.CoeffEvalCondition X L₀' f :=
    fun {L₀ L₀' f} h hf => (hR F 𝒢 a X L₀).1 X L₀' f hX1 le_rfl h hf
  have ht0Impl : ∀ k, t k ≠ 0 := fun k h => (ht k).2 (by rw [h, valueEqZero_2])
  have hAlgOfSizeIdentity : ∀ k, 𝒢.CoeffEvalCondition X (L + 1) (t k)⁻¹ := fun k => ((hR F 𝒢 a X L).2.2.2.2.1 (t k) hIdealMembershipEqRpowNonneg (ht k).1).2
  have hvt : ∀ b k, 𝒢.CoeffEvalCondition X (L + dimInProof a 2) (v b (t k)) := fun b k =>
    (hR F 𝒢 a X L).2.2.2.2.2.1 (t k) (v b) hSizeDimIdentity_3 (ht k).1 (fun i => htargetInProof_2.2 b i)
  set M : Matrix κ κ 𝒢.K := Matrix.of fun b k => v b (t k) / t k with hMdefImpl
  have hDimIdentity_2 : ∀ b k, 𝒢.CoeffEvalCondition X (L + dimInProof a 2 + dimInProof a 1) (M b k) := by
    intro b k
    have ha1Impl : 1 ≤ a := le_trans (Fintype.card_pos_iff.mpr ⟨b⟩) hcard
    have h := (hR F 𝒢 a X (L + dimInProof a 2)).2.2.2.1 (Fin 2) ![v b (t k), (t k)⁻¹] (MvPolynomial.X 0 * MvPolynomial.X 1) hs (by omega) hX
      (by rw [Fintype.card_fin]; exact (Nat.pow_le_pow_right two_pos ha1Impl : 2 ^ 1 ≤ 2 ^ a))
      (by intro l; fin_cases l; exacts [hvt b k, mono (by omega) (hAlgOfSizeIdentity k)])
      (sizeInProof_16 hX (mvPolynomialLeSupportCoeff_13 0 1).1 ((mvPolynomialLeSupportCoeff_13 0 1).2.trans (by omega)))
    simpa [M, div_eq_mul_inv] using h
  have hDimEqSizeDim_2 : 𝒢.IntermediateFieldValMaskMaskData a X (L + dimInProof a 2 + dimInProof a 1) 2 := sizeDim 𝒢 hEvalGt (by omega) (by omega)
  obtain ⟨-, hHcomm_5, hPinfEqMax⟩ := (hgateInProof F 𝒢 a X _ hDimEqSizeDim_2).2.1 κ M hcard hDimIdentity_2
  have hIsUnitEqIsUnitIffNeZero : IsUnit M.det := isUnit_iff_ne_zero.mpr hJImpl
  have hDetIdentity_12 : M.map 𝒢.z.val = matrixInProof_80 (𝒢.z.val ∘ t) (𝒢.mvPolynomialIffEval v t) id := by
    ext b k
    simp only [Matrix.map_apply, M, Matrix.of_apply, matrixInProof_80, Germ.mvPolynomialIffEval, Function.comp, id, div_eq_mul_inv]
    rw [algebraMapInProof_2 _ (hvt b k).1 (hAlgOfSizeIdentity k).1, eqOrNeInvZeroEq _ (ht k).1.1 (hAlgOfSizeIdentity k).1 (ht0Impl k)]
  have honeImpl : M.map 𝒢.z.val * M⁻¹.map 𝒢.z.val = 1 := by
    rw [← mulIdentity_399 _ _ _ (fun i j => (hDimIdentity_2 i j).1) (fun i j => (hHcomm_5 i j).1), Matrix.mul_nonsing_inv _ hIsUnitEqIsUnitIffNeZero]
    exact Matrix.map_one _ (valueEqZero_2 _) (valuationEqOne _)
  have hDetDistinct_3 : (M.map 𝒢.z.val).det ≠ 0 := by
    intro h0
    have h := congrArg Matrix.det honeImpl
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h
    exact zero_ne_one h
  refine ⟨M⁻¹, ?_⟩
  intro v'
  have hv' : ∀ i, v' i = ∑ b, M⁻¹ i b • v b := fun i => rfl
  have hSpanGtWithLp : ∀ i k, v' i (t k) = if i = k then t k else 0 := by
    intro i k
    have hExpIdentity_5 : ∀ b, v b (t k) = M b k * t k := fun b => by simp [M, div_mul_cancel₀ _ (ht0Impl k)]
    rw [hv', sumIdentity_9]
    calc ∑ b, M⁻¹ i b * v b (t k) = (M⁻¹ * M) i k * t k := by
          rw [Matrix.mul_apply, Finset.sum_mul]
          exact Finset.sum_congr rfl fun b _ => by rw [hExpIdentity_5 b, mul_assoc]
      _ = _ := by rw [Matrix.nonsing_inv_mul _ hIsUnitEqIsUnitIffNeZero, Matrix.one_apply]; split_ifs <;> simp
  refine ⟨fun i b => mono (by omega) (hHcomm_5 i b), by rw [hPinfEqMax, hDetIdentity_12], by rwa [← hDetIdentity_12], ⟨?_, fun i j => ?_⟩,
    hSpanGtWithLp, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg k
    have h := congrArg (fun d : Derivation ℚ 𝒢.K 𝒢.K => d (t k)) hg
    simp only [sumIdentity_9, hSpanGtWithLp, Derivation.zero_apply] at h
    simpa [ht0Impl k] using h
  · let y : κ ⊕ κ → 𝒢.K := Sum.elim (M⁻¹ i) fun b => v b (𝒢.T j)
    let Q : MvPolynomial (κ ⊕ κ) ℤ := ∑ b, MvPolynomial.X (Sum.inl b) * MvPolynomial.X (Sum.inr b)
    have hQ : MatrixDerivationCondition X (size (L + dimInProof a 2 + dimInProof a 1 + dimInProof a 2)) Q := by
      refine sizeInProof_16 hX ((totalDegree_finsetSum _ _).trans (Finset.sup_le fun b _ => (mvPolynomialLeSupportCoeff_13 _ _).1))
        ((Arithmetic.WittVectorMethod.NumberFieldSide.SupportTsubTsubApplyTheory.supportCoeffBound _ _).trans
          ((Finset.sum_le_sum fun b _ => (mvPolynomialLeSupportCoeff_13 _ _).2).trans ?_))
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
      omega
    have h := (hR F 𝒢 a X (L + dimInProof a 2 + dimInProof a 1 + dimInProof a 2)).2.2.2.1 (κ ⊕ κ) y Q hs (by omega) hX
      (by rw [Fintype.card_sum]; have := mulLePow_11 a; omega)
      (by rintro (b | b); exacts [hHcomm_5 i b, mono (by omega) (htargetInProof_2.2 b j)]) hQ
    have he : aeval y Q = v' i (𝒢.T j) := by simp [Q, y, hv']
    rw [← he]
    exact mono (by omega) h
  · intro hI i k
    have hmem : ∀ i, v' i ∈ Submodule.span 𝒢.K (Set.range v) := fun i =>
      Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun 𝒢.K).mp (hI _ (hmem i) _ (hmem k))
    have hkill : ∀ j, ⁅v' i, v' k⁆ (t j) = 0 := by
      intro j
      rw [Derivation.commutator_apply, hSpanGtWithLp k j, hSpanGtWithLp i j]
      by_cases hkj : k = j <;> by_cases hij : i = j <;> simp [hkj, hij, hSpanGtWithLp]
    have hcM : Matrix.vecMul c M = 0 := by
      funext j
      have h1 := hkill j
      rw [← hc, sumIdentity_9] at h1
      simp only [Matrix.vecMul, dotProduct, M, Matrix.of_apply, Pi.zero_apply, ← mul_div_assoc]
      rw [← Finset.sum_div, h1, zero_div]
    have hc0 : c = 0 := by
      have h := congrArg (fun w => Matrix.vecMul w M⁻¹) hcM
      simpa only [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hIsUnitEqIsUnitIffNeZero, Matrix.vecMul_one,
        Matrix.zero_vecMul] using h
    rw [← hc, hc0]
    simp

end Arithmetic.V.SharpForm
