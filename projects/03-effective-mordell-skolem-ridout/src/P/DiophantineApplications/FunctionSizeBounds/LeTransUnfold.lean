module
public import P.DiophantineApplications.CurveDerivativeSizes.CorollariesCurvesCondition2

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial IntermediateField Arithmetic.V Arithmetic.V.EffectiveForm AbcStatement Corollaries.ModelValuationSubringFieldAdjoinData

section PairFilterLogUpdateCommData
variable {F : Type} [Field F] [NumberField F]

private theorem abcStatementNonneg_2 (x : F) : 0 ≤ ht x := by
  unfold ht
  exact div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem abcStatementEqZero : ht (0 : F) = 0 := by
  unfold ht
  rw [Height.logHeight₁_zero, zero_div]

private theorem heightLogHeightEq (x : F) : ht (-x) = ht x := by
  unfold ht
  rw [Height.logHeight₁_neg]

private def NatDegreeCoeffCondition_28 (N : ℕ) (H : ℝ) (p : F[X]) : Prop :=
  p.natDegree ≤ N ∧ ∀ j, ht (p.coeff j) ≤ N * (1 + H)

private theorem coeffZero_2 {N : ℕ} {H : ℝ} (hH : 0 ≤ H) : NatDegreeCoeffCondition_28 N H (0 : F[X]) := by
  refine ⟨by simp, fun j => ?_⟩
  rw [coeff_zero, abcStatementEqZero]
  positivity

private theorem natDegreeNegCoeffNeg_3 {N : ℕ} {H : ℝ} {p : F[X]} (hp : NatDegreeCoeffCondition_28 N H p) :
    NatDegreeCoeffCondition_28 N H (-p) := by
  refine ⟨by rw [natDegree_neg]; exact hp.1, fun j => ?_⟩
  rw [coeff_neg, heightLogHeightEq]
  exact hp.2 j

private theorem natDegreeLeCoeff_6 {p : F[X]} {a k : ℕ} {h : ℝ} (hh : 0 ≤ h) (hd : p.natDegree ≤ a)
    (hc : ∀ j, ht (p.coeff j) ≤ h) :
    (X ^ k * p).natDegree ≤ k + a ∧ ∀ j, ht ((X ^ k * p).coeff j) ≤ h := by
  refine ⟨(natDegree_mul_le).trans (by have := natDegree_X_pow_le (R := F) k; omega), fun j => ?_⟩
  rw [coeff_X_pow_mul']
  split_ifs
  · exact hc _
  · rw [abcStatementEqZero]; exact hh

end PairFilterLogUpdateCommData

private theorem powBoundInProof_1942 {G : ℕ → ℕ} (hAlgebraMapIdentity_8 : ValuationConditionJumpCondition) (hG : ValuationCondition G) (g : ℕ) :
    (g + 2) ^ 50 ≤ G^[3] g := by
  obtain ⟨hlt, -, -, -, hclos, -⟩ := hAlgebraMapIdentity_8 G hG
  have h2 : G^[2] g = G (G g) := by simp [Function.iterate_succ_apply']
  have hFInProof : 2 ≤ G g := by
    have := hG.2 g
    have : g + 2 ≤ (g + 2) ^ (g + 2) := Nat.le_self_pow (by omega) _
    omega
  have hA : g + 2 ≤ G^[2] g := by
    rw [h2]; have := hlt g; have := hlt (G g); omega
  have hB : 50 ≤ G^[2] g := by
    rw [h2]
    have h1 := hG.2 (G g)
    have : 4 ^ 4 ≤ (G g + 2) ^ (G g + 2) :=
      (Nat.pow_le_pow_left (by omega) 4).trans (Nat.pow_le_pow_right (by omega) (by omega))
    omega
  exact ((hclos 2 g (g + 2) 50 hA hB).2.2.1)


private theorem hBdefLeSelfPow {F : Type} [Field F] [NumberField F] (hMul : NumberFieldNatDegreeCondition_5)
    {g M : ℕ}
    (hM : (g + 2) ^ 50 ≤ M) {H : ℝ} (hH : 0 ≤ H) {p p' : F[X]} (hpd : p.natDegree ≤ (g + 2) ^ 12)
    (hph : ∀ j, ht (p.coeff j) ≤ ((g + 2) ^ 12 : ℕ) * (1 + H))
    (hNatDegreeLeAdd : p'.natDegree ≤ g + (g + 2) ^ 12)
    (coeffInProof_65 : ∀ j, ht (p'.coeff j) ≤ ((g + 2) ^ 12 : ℕ) * (1 + H)) : NatDegreeCoeffCondition_28 M H (p * p') := by
  obtain ⟨B, hBdefImpl⟩ : ∃ B, B = (g + 2) ^ 12 := ⟨_, rfl⟩
  rw [← hBdefImpl] at hpd hph hNatDegreeLeAdd coeffInProof_65
  have hgB : g + 2 ≤ B := hBdefImpl ▸ Nat.le_self_pow (by norm_num) _
  have hPowEqBy_592 : 27 * B ^ 3 ≤ M := by
    have hLamEqZeroLe : (g + 2) ^ 50 = B ^ 3 * (g + 2) ^ 14 := by rw [hBdefImpl, ← pow_mul, ← pow_add]
    have depCondition_6 : 27 ≤ (g + 2) ^ 14 :=
      le_trans (by norm_num) (Nat.pow_le_pow_left (show 2 ≤ g + 2 by omega) 14)
    calc 27 * B ^ 3 ≤ (g + 2) ^ 14 * B ^ 3 := Nat.mul_le_mul_right _ depCondition_6
      _ = (g + 2) ^ 50 := by rw [hLamEqZeroLe, mul_comm]
      _ ≤ M := hM
  refine ⟨(natDegree_mul_le).trans ?_, fun j => ?_⟩
  · have : 3 * B ≤ 27 * B ^ 3 := by
      have hB1 : 1 ≤ B := by omega
      have : B ≤ B ^ 3 := Nat.le_self_pow (by norm_num) B
      omega
    omega
  · have hCoeffBound : (0 : ℝ) ≤ (B : ℝ) * (1 + H) := by positivity
    refine (hMul F p p' B (g + B) _ _ hCoeffBound hCoeffBound hpd hNatDegreeLeAdd hph coeffInProof_65 j).trans ?_
    have hAddIdentity_282 : ((g : ℝ) + 2) ≤ B := by exact_mod_cast hgB
    have hB1 : (1 : ℝ) ≤ B := by linarith
    have hM' : (27 : ℝ) * (B : ℝ) ^ 3 ≤ M := by exact_mod_cast hPowEqBy_592
    have e1 : ((B : ℝ) + ((g + B : ℕ) : ℝ) + 2) ^     2 ≤ 9 * (B : ℝ) ^ 2 := by
      push_cast
      nlinarith
    have e2 : 1 + (B : ℝ) * (1 + H) + (B : ℝ) * (1    + H) ≤ 3 * B * (1 + H) := by nlinarith
    calc ((B : ℝ) + ((g + B : ℕ) : ℝ) + 2) ^ 2 * (1   + (B : ℝ) * (1 + H) + (B : ℝ) * (1 + H))
        ≤ (9 * (B : ℝ) ^ 2) * (3 * B * (1 + H)) :=    by
          apply mul_le_mul e1 e2 (by positivity) (by  positivity)
      _ = (27 * (B : ℝ) ^ 3) * (1 + H) := by ring
      _ ≤ M * (1 + H) := by apply mul_le_mul_of_nonneg_right hM' (by linarith)

section Span
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private theorem addGt_183 (𝓑 : MatrixIsSymmHermiteHermiteData F K) {M : ℕ} {H : ℝ} {f : K} (c : Fin (𝓑.m + 1) → F[X])
    (hc : ∀ l, NatDegreeCoeffCondition_28 M H (c l)) (hf : f = ∑ l, aeval 𝓑.t (c l) * 𝓑.ω l) :
    𝓑.PrimeIsAlgClosedCondition M (M * (1 + H)) (fun _ : Unit => (1 : K)) f :=
  ⟨fun l _ => c l, fun l _ => hc l, by simp [hf]⟩

private theorem addGt_196 (𝓑 : MatrixIsSymmHermiteHermiteData F K) {M : ℕ} {H : ℝ} {f : K}
    (c : Fin (𝓑.m + 1) → F[X]) (hc : ∀ l, NatDegreeCoeffCondition_28 M H (c l))
    (hf : f = ∑ l, aeval 𝓑.t⁻¹ (c l) * (𝓑.ω l / 𝓑.t ^ 𝓑.d l)) :
    𝓑.NatDegreeCoeffCondition_8 M (M * (1 + H)) (fun _ : Unit => (1 : K)) f :=
  ⟨fun l _ => c l, fun l _ => hc l, by simp [hf]⟩

end Span

theorem leTransUnfold_2 : CorollariesCurvesCondition_12 := by
  intro hL hT skelInProof_2 hMul dualInProof_110 dualInProof_112 haveILimUnder hAlgebraMapIdentity_8 G hG F K _ _ _ _ 𝓑 P y g H hS
  have wittVector_118 := dualInProof_110 hL skelInProof_2
  have finrankInProof_22 := dualInProof_112 hT skelInProof_2
  have hH : 0 ≤ H := le_trans (by
    unfold height
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abcStatementNonneg_2 _) hS.height_le
  have hm : 𝓑.m ≤ g := by
    have h1 := hS.model.natDegree_eq
    have h2 := Module.finrank_eq_card_basis 𝓑.ω
    have h3 := hS.degree.1
    simp only [Fintype.card_fin] at h2
    omega
  obtain ⟨q1Impl, c1, hq1Impl, hCardBoundTable, hCardBoundTable_4, hc1, hCardBoundTable_2⟩ := wittVector_118 F K 𝓑 g H hH hm hS.cardBound_5 hS.table
  obtain ⟨q2Impl, c2, hq2Impl, hNatDegreeEqNatDegreeCMul, hCardBoundTable_3, hc2Impl, hCardBoundTable_5⟩ := finrankInProof_22 F K 𝓑 g H hH hm hS.cardBound_5 hS.table
  obtain ⟨tableInProof_18, e, ht', hScIdentity_4, hd', hD', hTraceIdentity_4, hHtHd⟩ := haveILimUnder F K 𝓑
  have hm' : tableInProof_18.m ≤ g := by
    have := Fintype.card_congr e
    simp only [Fintype.card_fin] at this
    omega
  have hMulDvdMulIffLeftIdentity : ∀ l, tableInProof_18.d l ≤ g := fun l => (hd' l).symm ▸ hS.cardBound_5 _
  have hTableEqBy : ∀ l l' a j, ht ((tableInProof_18.table l l' a).coeff j) ≤ H := by
    intro l l' a j
    obtain ⟨j', hj'⟩ := hHtHd l l' a j
    rw [hj']
    exact hS.table _ _ _ _
  obtain ⟨r1, d1, hr1, hHm_5, hHm_2, hd1Impl, hHm_6⟩ := wittVector_118 F K tableInProof_18 g H hH hm' hMulDvdMulIffLeftIdentity hTableEqBy
  obtain ⟨r2, d2, hr2Impl, hHm_7, hHm_4, hd2Impl, hHm_8⟩ := finrankInProof_22 F K tableInProof_18 g H hH hm' hMulDvdMulIffLeftIdentity hTableEqBy
  simp only [corollariesCurves_5] at hCardBoundTable hCardBoundTable_4 hc1 hNatDegreeEqNatDegreeCMul hCardBoundTable_3 hc2Impl hHm_5 hHm_2 hd1Impl hHm_7 hHm_4 hd2Impl
  have hM := powBoundInProof_1942 hAlgebraMapIdentity_8 hG g
  have hCoeffBound : (0 : ℝ) ≤ (((g + 2) ^ 12 : ℕ) : ℝ) * (1 + H) := by positivity
  have ht0Impl : 𝓑.t ≠ 0 := fun h => 𝓑.transcendental (h ▸ isAlgebraic_zero)
  have Q : NatDegreeCoeffCondition_28 (G^[3] g) H (q1Impl * q2Impl) := hBdefLeSelfPow hMul hM hH hCardBoundTable hCardBoundTable_4 (by omega) hCardBoundTable_3
  have R : NatDegreeCoeffCondition_28 (G^[3] g) H (r1 * r2) := hBdefLeSelfPow hMul hM hH hHm_5 hHm_2 (by omega) hHm_4
  refine ⟨q1Impl * q2Impl, r1 * r2, mul_ne_zero hq1Impl hq2Impl, mul_ne_zero hr1 hr2Impl, Q.1, R.1,
    fun j => ⟨Q.2 j, R.2 j⟩, ?_, ?_⟩
  · intro i
    cases i with
    | none =>
      refine ⟨addGt_183 𝓑 (fun l => if l = 0 then q1Impl * q2Impl else 0)
        (fun l => by split_ifs; exacts [Q, coeffZero_2 hH]) ?_,
        addGt_196 𝓑 (fun l => if l = 0 then r1 * r2 else 0)
        (fun l => by split_ifs; exacts [R, coeffZero_2 hH]) ?_⟩
      · rw [Fintype.sum_eq_single 0 (fun l hl => by simp [hl])]
        simp [MatrixIsSymmHermiteHermiteData.elimInProof_71, 𝓑.hOneIdentity_2]
      · rw [Fintype.sum_eq_single 0 (fun l hl => by simp [hl])]
        simp [MatrixIsSymmHermiteHermiteData.elimInProof_50, 𝓑.hOneIdentity_2, 𝓑.d_zero]
    | some l =>
      refine ⟨addGt_183 𝓑 (fun b => q2Impl * c1 l b)
        (fun b => hBdefLeSelfPow hMul hM hH hNatDegreeEqNatDegreeCMul hCardBoundTable_3 (by have := (hc1 l b).1; omega)
          (hc1 l b).2) ?_,
        addGt_196 𝓑 (fun a => -(r2 * d1 (e.symm l) (e.symm a)))
        (fun a => natDegreeNegCoeffNeg_3 (hBdefLeSelfPow hMul hM hH hHm_7 hHm_4
          (by have := (hd1Impl (e.symm l) (e.symm a)).1; omega) (hd1Impl _ _).2)) ?_⟩
      · change aeval 𝓑.t (q1Impl * q2Impl) * 𝓑.D (𝓑.ω l) = _
        rw [map_mul, mul_comm (aeval 𝓑.t q1Impl), mul_assoc, hCardBoundTable_2 l, Finset.mul_sum]
        simp only [map_mul, mul_assoc]
      · have inlInProof_61 : tableInProof_18.ω (e.symm l) = 𝓑.ω l / 𝓑.t ^ 𝓑.d l := by rw [hScIdentity_4, e.apply_symm_apply]
        have key : 𝓑.t ^ 2 * 𝓑.D (𝓑.ω l / 𝓑.t ^ 𝓑.d l) = -tableInProof_18.D (tableInProof_18.ω (e.symm l)) := by
          rw [hD', inlInProof_61, neg_neg]
        change aeval 𝓑.t⁻¹ (r1 * r2) * (𝓑.t ^ 2 * 𝓑.D (𝓑.ω l / 𝓑.t       ^ 𝓑.d l)) = _
        rw [key, ← ht', map_mul, mul_neg, mul_comm (aeval tableInProof_18.t r1), mul_assoc, hHm_6 (e.symm l),
          Finset.mul_sum, ← Finset.sum_neg_distrib, ← e.sum_comp]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [e.symm_apply_apply, hScIdentity_4 b]
        simp only [map_neg, map_mul]
        ring
  · intro a
    obtain ⟨l, j⟩ := a
    have hj : (j : ℕ) + 2 ≤ 𝓑.d l := by have := j.2; omega
    have hOrderEqBy : (j : ℕ) ≤ g := by have := hS.cardBound_5 l; omega
    have hKLeG : 𝓑.d l - ((j : ℕ) + 2) ≤ g := by have := hS.cardBound_5 l; omega
    refine ⟨addGt_183 𝓑 (fun b => q1Impl * (X ^ (j : ℕ) * c2 l b))
      (fun b => hBdefLeSelfPow hMul hM hH hCardBoundTable hCardBoundTable_4
        (by have := (natDegreeLeCoeff_6 (k := (j : ℕ)) hCoeffBound (hc2Impl l b).1 (hc2Impl l b).2).1; omega)
        (natDegreeLeCoeff_6 hCoeffBound (hc2Impl l b).1 (hc2Impl l b).2).2) ?_,
      addGt_196 𝓑 (fun a => r1 * (X ^ (𝓑.d l - ((j : ℕ) + 2)) * d2 (e.symm l) (e.symm a)))
      (fun a => hBdefLeSelfPow hMul hM hH hHm_5 hHm_2
        (by
          have := (natDegreeLeCoeff_6 (k := 𝓑.d l - ((j : ℕ) + 2)) hCoeffBound (hd2Impl (e.symm l) (e.symm a)).1
            (hd2Impl _ _).2).1
          omega)
        (natDegreeLeCoeff_6 hCoeffBound (hd2Impl _ _).1 (hd2Impl _ _).2).2) ?_⟩
    · change aeval 𝓑.t (q1Impl * q2Impl) * (𝓑.t ^ (j : ℕ) * 𝓑.dual l) = _
      rw [show aeval 𝓑.t (q1Impl * q2Impl) * (𝓑.t ^ (j : ℕ) * 𝓑.dual l) =
          aeval 𝓑.t q1Impl * 𝓑.t ^ (j : ℕ) * (aeval 𝓑.t q2Impl * 𝓑.dual l) by rw [map_mul]; ring,
        hCardBoundTable_5 l, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [map_mul, map_pow, aeval_X]
      ring
    · have hDualIdentity : tableInProof_18.dual (e.symm l) = 𝓑.t ^ 𝓑.d l * 𝓑.dual l := by
        rw [hTraceIdentity_4, e.apply_symm_apply]
      have key : 𝓑.t ^ 2 * (𝓑.t ^ (j : ℕ) * 𝓑.dual l) =
          tableInProof_18.t ^ (𝓑.d l - ((j : ℕ) + 2)) * tableInProof_18.dual (e.symm l) := by
        obtain ⟨k, hk⟩ : ∃ k, 𝓑.d l = (j : ℕ) + 2 + k := ⟨_, (Nat.add_sub_of_le hj).symm⟩
        rw [hDualIdentity, ht', show 𝓑.d l - ((j : ℕ) + 2) = k by omega,
          show 𝓑.t ^ 𝓑.d l = 𝓑.t ^ ((j : ℕ) + 2 + k) by rw [← hk], pow_add, inv_pow, pow_add]
        field_simp
      change aeval 𝓑.t⁻¹ (r1 * r2) * (𝓑.t ^ 2 * (𝓑.t ^ (j : ℕ) * 𝓑.dual l)) = _
      rw [key, ← ht', show aeval tableInProof_18.t (r1 * r2) *
            (tableInProof_18.t ^ (𝓑.d l - ((j : ℕ) + 2)) * tableInProof_18.dual (e.symm l)) =
          aeval tableInProof_18.t r1 * tableInProof_18.t ^ (𝓑.d l - ((j : ℕ) + 2)) *
            (aeval tableInProof_18.t r2 * tableInProof_18.dual (e.symm l)) by rw [map_mul]; ring,
        hHm_8 (e.symm l), Finset.mul_sum, ← e.sum_comp]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [e.symm_apply_apply, hScIdentity_4 b]
      simp only [map_mul, map_pow, aeval_X]
      ring

end Corollaries.Curves
