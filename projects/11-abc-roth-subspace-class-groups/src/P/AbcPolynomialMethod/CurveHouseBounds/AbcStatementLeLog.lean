import P.AbcPolynomialMethod.CurveHouseBounds.Factorial2
import P.AbcPolynomialMethod.CurveHouseBounds.LogLeAdd

noncomputable section

namespace ExplicitBounds.CurvesImpl

open NumberField Polynomial Module ArithmeticProofFramework Arithmetic Arithmetic.D

section
variable {F : Type} [Field F] [NumberField F]

private theorem cardLeFinrank_5 : Fintype.card (InfinitePlace F) ≤ finrank ℚ F := by
  rw [← Embeddings.card F ℂ]
  exact Fintype.card_le_of_surjective InfinitePlace.mk fun w => ⟨w.embedding, w.mk_embedding⟩

private theorem filterLeOne_2 (w : InfinitePlace F) (u : F) (s : Finset ℕ) :
    (s.filter fun j : ℕ => w (u + j) < 1 / 2).card ≤ 1 := by
  refine Finset.card_le_one.2 fun j₁ h₁ j₂ h₂ => ?_
  rw [Finset.mem_filter, ← w.norm_embedding_eq] at h₁ h₂
  have h : |(j₁ : ℝ) - j₂| < 1 := by
    have e : (((j₁ : ℝ) - j₂ : ℝ) : ℂ) = w.embedding (u + j₁) - w.embedding (u + j₂) := by
      simp
    rw [← Real.norm_eq_abs, ← Complex.norm_real, e]
    exact (norm_sub_le _ _).trans_lt (by linarith [h₁.2, h₂.2])
  rcases abs_sub_lt_iff.1 h with ⟨h1, h2⟩
  have b1Impl : j₁ < j₂ + 1 := by exact_mod_cast (by linarith : (j₁ : ℝ) < j₂ + 1)
  have b2Impl : j₂ < j₁ + 1 := by exact_mod_cast (by linarith : (j₂ : ℝ) < j₁ + 1)
  omega

theorem logBound_8 (u : F) (q : F[X]) (hq : q ≠ 0) :
    ∃ j : ℕ, j ≤ finrank ℚ F + q.natDegree ∧ q.eval (-(j : F)) ≠ 0 ∧
      ∀ w : InfinitePlace F, 1 / 2 ≤ w (u + j) := by
  classical
  set S := Finset.range (finrank ℚ F + q.natDegree + 1)
  set B₁ := Finset.univ.biUnion fun w : InfinitePlace F => S.filter fun j : ℕ => w (u + j) < 1 / 2
  set B₂ := S.filter fun j : ℕ => q.eval (-(j : F)) = 0
  have h₁ : B₁.card ≤ finrank ℚ F :=
    (Finset.card_biUnion_le_card_mul _ _ 1 fun w _ => filterLeOne_2 w u S).trans <| by
      simpa using cardLeFinrank_5 (F := F)
  have h₂ : B₂.card ≤ q.natDegree := by
    refine le_trans ?_ ((Multiset.toFinset_card_le q.roots).trans (card_roots' q))
    refine Finset.card_le_card_of_injOn (fun j : ℕ => -(j : F)) (fun j hj => ?_) fun _ _ _ _ h => ?_
    · simpa [B₂, mem_roots hq] using (Finset.mem_filter.1 hj).2
    · simpa using h
  obtain ⟨j, hjSImpl, hValuationEqBy_6⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := B₁ ∪ B₂) (t := S) <| by
    rw [Finset.card_range]
    exact (Finset.card_union_le _ _).trans_lt (by omega)
  rw [Finset.mem_union, not_or] at hValuationEqBy_6
  refine ⟨j, Nat.lt_succ_iff.1 (Finset.mem_range.1 hjSImpl),
    fun h0 => hValuationEqBy_6.2 (Finset.mem_filter.2 ⟨hjSImpl, h0⟩), fun w => not_lt.1 fun hlt => ?_⟩
  exact hValuationEqBy_6.1 (Finset.mem_biUnion.2 ⟨w, Finset.mem_univ _, Finset.mem_filter.2 ⟨hjSImpl, hlt⟩⟩)

theorem abcStatementLeLog_4 {a N d : ℕ} (hd : finrank ℚ F = d)
    {matrixSubmoduleZMod : (MvPolynomial (Fin 2) (𝓞 F))[X]} (hG : MvPolynomialMonicMonicWittVectorData_2 a N matrixSubmoduleZMod) {L : ℝ} (hL : 0 ≤ L)
    (logMax_19 : ∀ i e, Real.log (max 1 (house (((matrixSubmoduleZMod.coeff i).coeff e : 𝓞 F) : F))) ≤ L)
    (hDL : ∀ i e, Real.log (max 1 (house ((((derivative matrixSubmoduleZMod).coeff i).coeff e : 𝓞 F) : F))) ≤ L)
    (h01Impl : MvPolynomial.eval ![0, 1] (finrankBound (subringInProof_40 matrixSubmoduleZMod) (derivative (subringInProof_40 matrixSubmoduleZMod))) ≠ 0)
    {t : F} (hz : MvPolynomial.eval ![1, t] (finrankBound (subringInProof_40 matrixSubmoduleZMod) (derivative (subringInProof_40 matrixSubmoduleZMod))) =
      0)
    (hw : ∀ w : InfinitePlace F, w t ≤ 2) : AbcStatement.ht t ≤ factorialInProof_14 a N d * (1 + L) +
      Real.log 2 := by
  have hmapImpl : MvPolynomial.map (algebraMap (𝓞 F) F) (mvPolynomialInProof_260 matrixSubmoduleZMod (derivative matrixSubmoduleZMod)) =
      finrankBound (subringInProof_40 matrixSubmoduleZMod) (derivative (subringInProof_40 matrixSubmoduleZMod)) := by
    rw [derivative_map]
    exact ExplicitBounds.normIdentity_4 (MvPolynomial.map (algebraMap (𝓞 F) F)) hG.monic (derivative matrixSubmoduleZMod)
  have isHomogeneousInProof_97 := finrankBoundDerivative (subringInProof_74 hG)
  have hh : (mvPolynomialInProof_260 matrixSubmoduleZMod (derivative matrixSubmoduleZMod)).IsHomogeneous (N * (a * (N - 1))) :=
    isHomogeneousInProof_3 RingOfIntegers.coe_injective (by rw [hmapImpl]; exact isHomogeneousInProof_97)
  set P := MvPolynomial.aeval (![1, X] : Fin 2 → (𝓞 F)[X]) (mvPolynomialInProof_260 matrixSubmoduleZMod (derivative matrixSubmoduleZMod))
  have hEvalGtElim : Polynomial.aeval t P = 0 := by rw [mvPolynomialIdentity_96, hmapImpl]; exact hz
  have htop : P.coeff (N * (a * (N - 1))) ≠ 0 := by
    intro h0
    apply h01Impl
    rw [mvPolynomialEqCoeff_5 isHomogeneousInProof_97, ← hmapImpl, ← mvPolynomialIdentity_61, coeff_map]
    exact (congrArg (algebraMap (𝓞 F) F) h0).trans (map_zero _)
  have hc0 : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 fun h => htop (by rw [h, coeff_zero])
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 (isIntegral_leadingCoeff_smul P t hEvalGtElim)
  rw [Algebra.smul_def] at hy
  have hlc : modularFormCard.varLocalHeight P.leadingCoeff ≤ factorialInProof_14 a N d * (1 + L) := by
    obtain h | ⟨e, he⟩ := coeffIdentity_62 hh P.natDegree
    · exact absurd h hc0
    · unfold modularFormCard.varLocalHeight
      rw [leadingCoeff, show P.coeff P.natDegree = _ from he]
      exact natDegreeLeCoeff a N d F hd matrixSubmoduleZMod (derivative matrixSubmoduleZMod) L hL hG
        ((natDegree_derivative_le _).trans (by rw [hG.natDegree_eq]; omega))
        (fun i => (derivativeCoeff hG i).totalDegree_le.trans
          ((Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))) logMax_19 hDL e
  linarith [abcStatementLeArithmetic hc0 hy hw]

end

end ExplicitBounds.CurvesImpl
