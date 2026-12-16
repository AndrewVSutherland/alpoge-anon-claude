module

public import P.GaloisReductionEstimates.EquivariantFamilies.SubmoduleExpIdentityCondition
public import P.GaloisReductionEstimates.EquivariantFamilies.SpanIdentity3
public import P.GaloisReductionEstimates.EquivariantFamilies.IsRatLeCard
public import P.GaloisReductionEstimates.EquivariantFamilies.AddLeAlgebraMap
public import P.GaloisReductionEstimates.RationalBoxSums.SuppIntegralIdentity
public import P.GaloisReductionEstimates.RationalBoxSums.IsRatLeSuppLog
public import P.GaloisReductionEstimates.UniformModularVariables.SpanUnivIdentity
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.SumLeSumOfSubsetOfNonnegDist

@[expose] public section

namespace ArtinLSeries.SubTranscendentalCondition

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction
open scoped NNReal

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem algebraMapGt_18 (w : PairMemDomUpperData L) {β : Type} [Fintype β] [DecidableEq β] {σ : β → Type}
    [∀ b, Fintype (σ b)] [∀ b, DecidableEq (σ b)] {sc : UltrafilterTendstoAtTopRepData} {q : ∀ b, σ b → ℕ}
    [∀ b α, NeZero (q b α)] {a : ∀ b, σ b → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (J : ∀ b α, w.MulSemiringActionCarrier sc (q b α) (a b α)) {R ε : ℝ} (D : β → ℝ) (hR : 1 ≤ R) (hε : 0 ≤ ε)
    (hRT : (Fintype.card β : ℝ) * R ≤ sc.T) (hN : (Fintype.card (Σ b, σ b) : ℝ) ≤ sc.T)
    (hAlgebraMapLeT : w.algebraMapInProof ^ 10 ≤ sc.T) (hΛ : sc.T ^ 40 ≤ sc.ω.Λ)
    (hJImpl : ∀ b, SubmoduleExpIdentityCondition_2 w (J b) R (D b) ε) :
    SubmoduleExpIdentityCondition_2 w (fun p : (Σ b, σ b) => J p.1 p.2) (2 * w.algebraMapInProof * Fintype.card β * R + 1)
      (∑ b, D b + w.algebraMapInProof * sc.T ^ 3) (4 * w.algebraMapInProof * (ε + 1 / sc.T)) := by
  classical
  intro X hX
  have hTBound_2 : 100 ≤ sc.T := sc.tEqLeSelfPowLe
  have hT0Impl : 0 < sc.T := by linarith
  have hc : (100 : ℝ) ≤ w.algebraMapInProof := w.algebraMapInProof_5.hundred
  have hc0 : 0 ≤ w.algebraMapInProof := by linarith
  obtain ⟨hXLeExp, hXI⟩ := (iffCardSubmoduleIndep (E := X)).mp hX
  let eSImpl : (∀ p : (Σ b, σ b), expIdentity w.D (q p.1 p.2)) ≃ (∀ b, ∀ α : σ b, expIdentity w.D (q b α)) :=
    ⟨fun f b α => f ⟨b, α⟩, fun f p => f p.1 p.2, fun _ => rfl, fun _ => rfl⟩
  let MatrixMulApplyCondition : ∀ b, MixedSampleSpace → ∀ α : σ b, expIdentity w.D (q b α) := fun b o α => X ⟨b, α⟩ o
  have hUbImpl : IsUniformLocal fun o (b : β) => MatrixMulApplyCondition b o := ExportDependsOnTheory.submoduleIndep hX eSImpl
  obtain ⟨squarefreeInProof_10, dependsOnInProof_18⟩ := (iffCardSubmoduleIndep (E := MatrixMulApplyCondition)).mp hUbImpl
  have hD0 : ∀ b, 0 ≤ D b := by
    intro b
    obtain ⟨E, -, -, hE, -⟩ := finsuppIdentity (∀ α : σ b, expIdentity w.D (q b α)) ∅
    obtain ⟨y, hy, -⟩ := hJImpl b (fun α ω => E ω α) hE
    exact le_trans (Ext.heightNonneg _ hy.fin) hy.ht
  let castAddInProof : ∀ b, (MixedSampleSpace → ∀ α : σ b, expIdentity w.D (q b α)) → w.W.M.F := fun b E =>
    w.spanUniv_8 (J b) fun α ω => E ω α
  have hBj : ∀ b, Eqv (castAddInProof b) := by
    intro b g' E hE
    show g' • boxSum Finset.univ _ = boxSum Finset.univ _
    rw [spanIdentity_2]
    congr 1
    funext α
    show g' • boxSum Finset.univ _ = boxSum Finset.univ _
    rw [spanIdentity_2]
    congr 1
    funext τ'
    exact (PairMemDomUpperData.NeZeroSubmoduleZModDigitsData.eqvRefl w (J b α τ').toNeZeroSubmoduleZModDigitsData).eqv g' (fun ω => E ω α)
      (((iffCardSubmoduleIndep (E := fun α ω => E ω α)).mp hE).1 α)
  have castAddInProof_8 : ∀ b E, IsUniformLocal E → IsPolarToInvariants (castAddInProof b E) := fun b E hE =>
    (PairMemDomUpperData.submoduleMatrixGtSpanUniv_2 w (J b) (fun α ω => E ω α)
      fun α => ((iffCardSubmoduleIndep (E := fun α ω => E ω α)).mp hE).1 α).2.2
  have hreg : w.spanUniv_8 (fun p : (Σ b, σ b) => J p.1 p.2) X = boxSum Finset.univ fun b => castAddInProof b (MatrixMulApplyCondition b) := by
    haveI : w.W.IsDense := w.toExt.isDense
    have hcen := PairMemDomUpperData.submoduleMatrixGtSpanUniv_2 w (fun p : (Σ b, σ b) => J p.1 p.2) X hXLeExp
    obtain ⟨CutOutInWeightContainsSpecial, hK, hmem, -⟩ := matrixConditionMembership hXI (x := fun p => w.pderivIdentity (J p.1 p.2) (X p))
      fun p => ⟨(hcen.1 p).2, (hcen.1 p).1⟩
    exact SigmaMkApplyUnivSigmaUnivTheory.spanIdentity_89 hK _ hmem
  rcases isEmpty_or_nonempty (Σ b, σ b) with rEPred_3 | hNe
  ·
    have h0 : w.spanUniv_8 (fun p : (Σ b, σ b) => J p.1 p.2) X = 0 := by
      unfold PairMemDomUpperData.spanUniv_8
      rw [Finset.univ_eq_empty, spanEqZero_8]
    refine ⟨0, (Ext.IsRat.aevalIff (h := w.toExt)).mono (by positivity)
      (add_nonneg (Finset.sum_nonneg fun b _ => hD0 b) (by positivity)), ?_⟩
    rw [h0, dist_self]
    exact mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  have hK1 : (1 : ℝ) ≤ Fintype.card (Σ b, σ b) := by exact_mod_cast Fintype.card_pos
  haveI : Nonempty β := ⟨(Classical.arbitrary (Σ b, σ b)).1⟩
  have hPowEqOnePow_2 : (1 : ℝ) ≤ Fintype.card β := by exact_mod_cast Fintype.card_pos
  have hNbLeT : (Fintype.card β : ℝ) ≤ sc.T := by nlinarith
  set δ : ℝ := 1 / sc.T ^ 2 with hAddIdentity_8
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by
    rw [hAddIdentity_8, div_le_one (by positivity)]; nlinarith
  have hCardEqBy_74 : (Fintype.card β : ℝ) * δ ≤ 1 / 100 := by
    have e : (Fintype.card β : ℝ) * δ = (Fintype.card β : ℝ) / sc.T * (1 / sc.T) := by
      rw [hAddIdentity_8]; field_simp
    have h1 : (Fintype.card β : ℝ) / sc.T ≤ 1 := by rw [div_le_one hT0Impl]; exact hNbLeT
    have h2 : 1 / sc.T ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hTBound_2
    rw [e]
    calc (Fintype.card β : ℝ) / sc.T * (1 / sc.T) ≤ 1 * (1 / 100) :=
          mul_le_mul h1 h2 (by positivity) (by norm_num)
      _ = 1 / 100 := one_mul _
  obtain ⟨g, I, hId, hIn⟩ := dependsOnInProof_18.pairwiseGtDisjoint
  let elimInProof_4 : ∀ b, MixedSampleSpace → ∀ α : σ b, expIdentity w.D (q b α) := fun b => moveVar g (MatrixMulApplyCondition b)
  have hElimIdentity_10 : ∀ b, IsUniformLocal (elimInProof_4 b) := fun b => (squarefreeInProof_10 b).locInProof g
  have hy₀ : ∀ b, ∃ y₀, w.IsRat y₀ (w.algebraMapInProof * R) (D b + w.algebraMapInProof * R * Real.log (2 * R / δ)) ∧
      dist y₀ (castAddInProof b (elimInProof_4 b)) ≤ (w.algebraMapInProof + 1) * (ε * √(Fintype.card (σ b))) + δ ∧ radius (polynomialIff y₀) ≤ δ :=
    fun b => HundredSubsetBiUnionOfMemTheory.isRatLeAlgebraMap w (castAddInProof_8 b _ (hElimIdentity_10 b))
      (hJImpl b (fun α ω => elimInProof_4 b ω α) (hElimIdentity_10 b)) hR hδ hδ1
  obtain ⟨y, hyR, distInProof_13⟩ := SigmaMkApplyUnivSigmaUnivTheory.isRatLeCard w castAddInProof hBj castAddInProof_8
    (fun b => D b + w.algebraMapInProof * R * Real.log (2 * R / δ))
    (fun b => (w.algebraMapInProof + 1) * (ε * √(Fintype.card (σ b))) + δ) elimInProof_4 hElimIdentity_10 hy₀ I hIn hId
  set subsemiringMvPolynomial : ℝ := w.algebraMapInProof * R + 2 * δ - 2 with algebraMapInProof_206
  have arithmeticCondition_166 : 1 ≤ subsemiringMvPolynomial := by rw [algebraMapInProof_206]; nlinarith
  have key : ∀ b, ∃ rNeEval : w.W.M.F, w.RangeStepCondition rNeEval ∧ StepLogCondition rNeEval δ (subsemiringMvPolynomial + 2) ∧
      w.heightImpl rNeEval ≤ D b + w.algebraMapInProof * R * Real.log (2 * R / δ) ∧ dist rNeEval (y b) ≤ 2 * δ ∧ |rNeEval.firstMoment| ≤ 2 * δ := by
    intro b
    obtain ⟨rNeEval, h1, h2, h3, h4, h5⟩ := (hyR b).inlBound hδ (R' := subsemiringMvPolynomial + 2) (by rw [algebraMapInProof_206]; linarith)
    exact ⟨rNeEval, h1, ⟨h2.1, h2.2.1, h2.2.2⟩, h3, h4, h5⟩
  choose qq hq using key
  set S : ℝ := (Fintype.card β : ℝ) * (subsemiringMvPolynomial + 2) with hSdef
  have hFilterIdentity_2 := foldrLeSuppLog w hδ hδ1 arithmeticCondition_166 (N := Fintype.card β) (S := S) rfl
    (Finset.univ.toList.map qq) (by simp) (by
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨i, -, rfl⟩ := hx
      exact ⟨(hq i).1, (hq i).2.1⟩)
  have hsum : ∀ f : w.W.M.F → ℝ, ((Finset.univ.toList.map qq).map f).sum = ∑ b, f (qq b) := fun f => by
    rw [List.map_map]
    exact Finset.sum_map_toList _ _
  have hlen : (Finset.univ.toList.map qq).length = Fintype.card β := by simp
  have hne' : Finset.univ.toList.map qq ≠ [] := by
    simpa using (Finset.univ_nonempty (α := β)).ne_empty
  have hbq : (Finset.univ.toList.map qq).foldr (· ⊞₂ ·) 0 = boxSum Finset.univ qq := rfl
  rw [hbq, hlen] at hFilterIdentity_2
  obtain ⟨hfin, realInProof_63, hToList_3⟩ := hFilterIdentity_2
  have hm := realInProof_63 hne'
  have hr : ResidueGeometry.StepCondition (boxSum Finset.univ qq) S := ⟨hm.2.1, hm.2.2⟩
  have spanUniv_33 : |(boxSum Finset.univ qq).firstMoment| ≤ 2 * Fintype.card β * δ := by
    rw [show (boxSum Finset.univ qq).firstMoment = ∑ b, (qq b).firstMoment from spanEqZero_2 (h := w.toSubmoduleMaskElimMaskData) _ _]
    calc |∑ b, (qq b).firstMoment| ≤ ∑ b, |(qq b).firstMoment| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _b : β, 2 * δ := Finset.sum_le_sum fun b _ => (hq b).2.2.2.2
      _ = 2 * Fintype.card β * δ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  let measureInProof_22 : w.CharZeroInjectiveCondition := ⟨∅, fun _ => L2Point.o, fun p => (w.surjectiveIffValuation p).integralIdentityEqZero⟩
  have hDivPosIdentity_3 : ∀ z : w.W.M.F, w.suppLog measureInProof_22 z = w.heightImpl z := fun z => by simp [SubmoduleMaskElimMaskData.suppLog, measureInProof_22]
  have hFinrankIdentity : w.heightImpl (boxSum Finset.univ qq) ≤ ∑ b, D b +
      Fintype.card β * (w.algebraMapInProof * R * Real.log (2 * R / δ)) +
      Fintype.card β * (w.algebraMapInProof * S * Real.log (2 * S / δ)) := by
    have h := hToList_3 measureInProof_22
    rw [hsum] at h
    simp only [hDivPosIdentity_3] at h
    have h2 : ∑ b, w.heightImpl (qq b) ≤ ∑ b, (D b + w.algebraMapInProof * R * Real.log (2 * R / δ)) :=
      Finset.sum_le_sum fun b _ => (hq b).2.2.1
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h2
    linarith
  have hS' : S = Fintype.card β * (w.algebraMapInProof * R + 2 * δ) := by rw [hSdef, algebraMapInProof_206]; ring
  have hAlgebraMapBound_9 := SigmaMkApplyUnivSigmaUnivTheory.algebraMapBound_18 hTBound_2 hc hAlgebraMapLeT hR hPowEqOnePow_2 hRT hAddIdentity_8 hS'
  have hvImpl := Ext.IsRat.isMaximalIffAlgebraMap hfin hr
  refine ⟨g⁻¹ • (boxSum Finset.univ qq).shiftByNegFirstMoment, PairMemDomUpperData.IsRat.g w (hvImpl.mono ?_ ?_) g⁻¹, ?_⟩
  ·
    have h1 : S ≤ w.algebraMapInProof * Fintype.card β * R + 2 * Fintype.card β * δ := by rw [hS']; ring_nf; rfl
    have h2 : 0 ≤ w.algebraMapInProof * Fintype.card β * R := by positivity
    linarith
  · linarith
  · have hB : g • boxSum Finset.univ (fun b => castAddInProof b (MatrixMulApplyCondition b)) = boxSum Finset.univ fun b => castAddInProof b (elimInProof_4 b) := by
      rw [spanIdentity_2]
      congr 1
      funext b
      exact hBj b g (MatrixMulApplyCondition b) (squarefreeInProof_10 b)
    rw [hreg, ← _root_.dist_smul g, smul_inv_smul, hB]
    have hqyImpl : dist (boxSum Finset.univ qq) (boxSum Finset.univ y) ≤ 2 * Fintype.card β * δ := by
      calc dist (boxSum Finset.univ qq) (boxSum Finset.univ y) ≤ ∑ b, dist (qq b) (y b) := distBound_7 _ _ _
        _ ≤ ∑ _b : β, 2 * δ := Finset.sum_le_sum fun b _ => (hq b).2.2.2.1
        _ = 2 * Fintype.card β * δ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    have hctr : dist (boxSum Finset.univ qq).shiftByNegFirstMoment (boxSum Finset.univ fun b => castAddInProof b (elimInProof_4 b)) ≤
        √(∑ b, ((w.algebraMapInProof + 1) * (ε * √(Fintype.card (σ b))) + δ) ^ 2) + Fintype.card β * δ +
          4 * Fintype.card β * δ := by
      have h1 := dist_triangle (boxSum Finset.univ qq).shiftByNegFirstMoment (boxSum Finset.univ qq)
        (boxSum Finset.univ fun b => castAddInProof b (elimInProof_4 b))
      have h2 := dist_triangle (boxSum Finset.univ qq) (boxSum Finset.univ y)
        (boxSum Finset.univ fun b => castAddInProof b (elimInProof_4 b))
      have h3 : dist (boxSum Finset.univ qq).shiftByNegFirstMoment (boxSum Finset.univ qq) = |(boxSum Finset.univ qq).firstMoment| :=
        distIdentity_34 (h := w.toSubmoduleMaskElimMaskData) _
      linarith
    have hsq : ∑ b, ((w.algebraMapInProof + 1) * (ε * √(Fintype.card (σ b))) + δ) ^ 2 ≤
        2 * (w.algebraMapInProof + 1) ^ 2 * ε ^ 2 * Fintype.card (Σ b, σ b) + 2 * Fintype.card β * δ ^ 2 := by
      have honeImpl : ∀ b, ((w.algebraMapInProof + 1) * (ε * √(Fintype.card (σ b))) + δ) ^ 2 ≤
          2 * (w.algebraMapInProof + 1) ^ 2 * ε ^ 2 * Fintype.card (σ b) + 2 * δ ^ 2 := by
        intro b
        have hs : √(Fintype.card (σ b) : ℝ) ^ 2 = Fintype.card (σ b) := Real.sq_sqrt (Nat.cast_nonneg _)
        have e : ((w.algebraMapInProof + 1) * (ε * √(Fintype.card (σ b)))) ^ 2 =
            (w.algebraMapInProof + 1) ^ 2 * ε ^ 2 * √(Fintype.card (σ b) : ℝ) ^ 2 := by ring
        rw [hs] at e
        nlinarith [sq_nonneg ((w.algebraMapInProof + 1) * (ε * √(Fintype.card (σ b))) - δ)]
      calc ∑ b, ((w.algebraMapInProof + 1) * (ε * √(Fintype.card (σ b))) + δ) ^ 2
          ≤ ∑ b, (2 * (w.algebraMapInProof + 1) ^ 2 * ε ^ 2 * Fintype.card (σ b) + 2 * δ ^ 2) :=
            Finset.sum_le_sum fun b _ => honeImpl b
        _ = 2 * (w.algebraMapInProof + 1) ^ 2 * ε ^ 2 * Fintype.card (Σ b, σ b) + 2 * Fintype.card β * δ ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Fintype.card_sigma, Nat.cast_sum,
            Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
    have hErrBound := SigmaMkApplyUnivSigmaUnivTheory.addLeAlgebraMap hTBound_2 hc hε hK1 (Nat.cast_nonneg _) hNbLeT hAddIdentity_8
      (Finset.sum_nonneg fun b _ => sq_nonneg _) hsq
    linarith

end ArtinLSeries.SubTranscendentalCondition
