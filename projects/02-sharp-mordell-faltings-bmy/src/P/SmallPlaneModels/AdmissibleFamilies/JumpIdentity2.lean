module
public import P.SmallPlaneModels.AdmissibleFamilies.AdmissibleSizeLe
public import P.SmallPlaneModels.AdmissibleFamilies.FieldIdentity
public import P.SmallPlaneModels.AdmissibleFamilies.ValueIdentity
public import P.SmallPlaneModels.AdmissibleFamilies.Subring
public import P.SmallPlaneModels.ReducedLatticeBases.LamDiscrHbHlift

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField AlgebraicFunctionFields.V FunctionFieldDifferentials
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {s : BasisBranchData} {d : ℕ} {Ω : Type}

private theorem SubmoduleInfinitePlaceLamNormLeData.lamInProof_44 {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {n : ℕ}
    {E : Submodule F K} {Λ : Submodule (𝓞 F) K} {N : InfinitePlace F → K → ℝ} {Q Q' : ℝ} {f : Fin n → K}
    {lam : Fin n → ℝ} (h : SubmoduleInfinitePlaceLamNormLeData E Λ N Q f lam) (hQ : Q ≤ Q') (hN : ∀ v x, 0 ≤ N v x) :
    SubmoduleInfinitePlaceLamNormLeData E Λ N Q' f lam where
  linearIndependent := h.linearIndependent
  span_eq := h.span_eq
  mem := h.mem
  index := by
    obtain ⟨N₀, h0, hle, hs⟩ := h.index
    exact ⟨N₀, h0, hle.trans hQ, hs⟩
  norm_le := h.norm_le
  sumBound_7 v c a := (h.sumBound_7 v c a).trans (mul_le_mul_of_nonneg_right hQ (hN v _))

theorem SizeLeSizeAdmissibleAdmissibleData.jumpIdentity (hT : LogConditionLeafData) (V : SizeLeSizeAdmissibleAdmissibleData s d Ω) :
    ∃ W : LamLogCardBoundAdmissibleData hT s d Ω, W.toSizeLeSizeAdmissibleAdmissibleData = V := by
  classical
  have hg := s.σ.two_le
  have hcov : ∀ o, ∃ G G', (V.X o).AlgebraMapMapRingHomCondition (V.e o) (V.normLePow (s.σ.base 0)) G ∧
      (V.X o).AlgebraMapMapRingHomCondition (V.e o) (V.normLePow (s.σ.base 1)) G' ∧
      (V.X o).ElimCondition_2 (V.e o) (V.normLePow (s.σ.base 0)) (V.normLePow (s.σ.base 1)) G G' := fun o =>
    ⟨_, _, (V.C o).rangeInProof _, (V.C o).rangeInProof _, (V.C o).covers⟩
  have hdisc : ∀ o, (1 : ℝ) ≤ ((discr (V.X o).F).natAbs : ℝ) := fun o => by
    exact_mod_cast Int.natAbs_pos.2 (discr_ne_zero (V.X o).F)
  have differentiableOnEqExp : ∀ o, Real.log ((discr (V.X o).F).natAbs : ℝ) ≤ 1 * max 1 (V.J o) := fun o => by
    have h1 := (V.X o).arithmeticLeSize
    have h2 := V.size_le o
    simp only [Arithmetic.modularFormCard.logDiscr] at h1
    rw [Nat.cast_natAbs, one_mul]
    push_cast
    linarith [le_max_right 1 (V.J o)]
  have key : ∀ k : ValuationSubringNeZeroUnitGermData s.σ.g, ∃ (c : ℕ) (f : ∀ o, Fin (branchInProof s.σ.g k.1) → (V.X o).K)
      (lam : Ω → Fin (branchInProof s.σ.g k.1) → ℝ) (C : ℝ),
        (∀ a, MemBijectiveKerBoundedLaData V.X V.J V.e (V.normLePow s.σ.chartSize) k.1 fun o => f o a) ∧ ∀ o,
        SubmoduleInfinitePlaceLamNormLeData ((V.X o).bijectiveKer k.1) (((V.C o).matrixCard hT).iffLinearIndependentSubmodule ((V.X o).bijectiveKer k.1) k.1)
          (((V.C o).matrixCard hT).norm s.logInProof_14 k.1) (c * ((discr (V.X o).F).natAbs : ℝ) ^ c) (f o) (lam o) ∧
        ∀ a, 0 < lam o a ∧ |Real.log (lam o a)| ≤ C * V.J o := by
    intro k
    have hk := Finset.mem_Icc.1 k.2
    obtain ⟨b, hb, hbo⟩ := linearIndependentEqBijectiveKer_2 hg V.admissibleInProof hcov (k := k.1) (by omega)
    obtain ⟨c, hc⟩ := FrameFrameHeightOneSpectrumTrivData.existsNumberFieldSubmodule_2 (branchInProof s.σ.g k.1) d
    have hnDImpl : s.σ.irredInProof * s.β.d * (k.1 * s.irredInProof_3) ≤ s.logInProof_14 := by
      have hk' : k.1 ≤ 8 * s.σ.irredInProof + 2 := by
        unfold DepTauCardDepData.irredInProof
        omega
      have hF : 0 < Fintype.card (BranchCarrierCarrier s.σ.g) := Fintype.card_pos
      unfold BasisBranchData.logInProof_14 BasisBranchData.branchInProof_2
      calc s.σ.irredInProof * s.β.d * (k.1 * s.irredInProof_3)
          ≤ (s.σ.irredInProof * s.β.d + 1) * ((8 * s.σ.irredInProof + 2) * s.irredInProof_3) :=
            Nat.mul_le_mul (Nat.le_succ _) (Nat.mul_le_mul_right _ hk')
        _ ≤ Fintype.card (BranchCarrierCarrier s.σ.g) * (s.σ.irredInProof * s.β.d + 1) *
            ((8 * s.σ.irredInProof + 2) * s.irredInProof_3) := by
          rw [mul_assoc]
          exact Nat.le_mul_of_pos_left _ hF
    obtain ⟨f, lam, P, -, C, -, h⟩ := hc s.ArithmeticCarrierCarrier _ _ s.logInProof_14 k.1 Ω (fun o => (V.X o).F)
      (fun o => (V.X o).K) V.J (fun o => (V.C o).matrixCard hT) (fun o => (V.X o).bijectiveKer k.1) (fun o a => b a o) 1 hnDImpl
      (fun o => (V.X o).finrank_eq) differentiableOnEqExp (fun o => (V.C o).matrixCardBijectiveKer hT k.1) (fun o => (hbo o).1)
      (fun o => (hbo o).2) fun c₀ γ _ i => V.matrixCardMemSubring hT c₀ hb γ i
    refine ⟨c, f, lam, C, fun a => ⟨fun o => ?_, ?_⟩, fun o => ⟨(h o).1, fun a => ?_⟩⟩
    · rw [← (h o).1.span_eq]
      exact Submodule.subset_span ⟨a, rfl⟩
    · convert sum_mem fun i (_ : i ∈ Finset.univ) => subringInProof_64.cardEqPow (P a i) (hb i).bounded using 1
      funext o
      rw [(h o).2.1 a, Finset.sum_div]
      simp [Finset.sum_apply, smul_div_assoc]
    · obtain ⟨h1, h2⟩ := (h o).2.2 a
      exact ⟨h1, by rwa [max_eq_right (V.logBound_2 o)] at h2⟩
  choose c f lam C hbdImpl hkeyImpl using key
  refine ⟨{ toSizeLeSizeAdmissibleAdmissibleData := V
            f := fun o i => f i.1 o i.2
            lam := fun o i => lam i.1 o i.2
            logInProof := ∑ k, c k
            cardBound := ∑ k, |C k|
            reduced := fun o k => ?_
            bounded := fun i => hbdImpl i.1 i.2
            lamStrictBound := fun o i => ((hkeyImpl i.1 o).2 i.2).1
            logLeT := fun o i => ?_ }, rfl⟩
  · have hle : c k ≤ ∑ k, c k := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
    refine (hkeyImpl k o).1.lamInProof_44 ?_ fun v x => FrameFrameHeightOneSpectrumTrivData.normNonneg x
    exact mul_le_mul (by exact_mod_cast hle) (pow_le_pow_right₀ (hdisc o) hle) (by positivity) (by positivity)
  · have hC : C i.1 ≤ ∑ k, |C k| :=
      (le_abs_self _).trans (Finset.single_le_sum (fun k _ => abs_nonneg (C k)) (Finset.mem_univ i.1))
    exact ((hkeyImpl i.1 o).2 i.2).2.trans (mul_le_mul_of_nonneg_right hC (zero_le_one.trans (V.logBound_2 o)))

end Arithmetic.CurveReduction
