module

public import P.ResidueConePoints.ProjectiveLinePoints.RangeIoi
public import P.GaloisPrimeEstimates.ScaleParameters.RangeFinDet
public import P.GaloisPrimeEstimates.WitnessContexts.LogBound
public import P.GaloisPrimeEstimates.AlgebraicIntegerResidues.InlInr
public import P.PrimeDigitModels.DigitModelConstruction.Reindex

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

theorem hiDistinct (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (hK : Real.exp (g.K * g.η) ≤ sc.T) (hn : (sc.n : ℝ) ≤ sc.T)
    (P : Nat.Primes) (S : DepTauCardDepData g) (hi : ℝ) (hS : S.BelowInProof hi) (hf : ∀ i, S.f i ≤ sc.n) (s : ℝ)
    (hs : s = 0 ∨ g.β / sc.T ≤ s ∧ s ≤ g.β * sc.T) :
    ∃ lo hi' : ℝ, g.β ≤ lo ∧ lo ≤ hi' ∧ hi' ≤ g.β * sc.T ^ 2 ∧ hi' / lo ≤ P * (1 - 1 / sc.T) ∧
      ∀ m μ, ((rangeFinDet g S hi s P (g.β * sc.T) 0 m μ : ℝ) -
          rangeFinDet g S hi s P (g.β * sc.T) 1 m μ) ≠ 0 →
        (lo ≤ μ ∧ μ ≤ hi') ∧
        g.β / sc.T ^ 2 ≤ g.β * sc.T * ((rangeFinDet g S hi s P (g.β * sc.T) 0 m μ : ℝ) -
          rangeFinDet g S hi s P (g.β * sc.T) 1 m μ) ∧
        g.β * sc.T * ((rangeFinDet g S hi s P (g.β * sc.T) 0 m μ : ℝ) -
          rangeFinDet g S hi s P (g.β * sc.T) 1 m μ) ≤ μ := by
  have hβ := g.hValuePos
  have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have isCoprimeAlgebraMap_2 : 0 < g.β * sc.T := by positivity
  have hs0 : 0 ≤ s := by
    rcases hs with h | h
    · rw [h]
    · exact le_trans (by positivity) h.1
  have hP2 : (2 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast P.2.two_le
  have key : ∀ m μ, ((rangeFinDet g S hi s P (g.β * sc.T) 0 m μ : ℝ) -
      rangeFinDet g S hi s P (g.β * sc.T) 1 m μ) ≠ 0 →
      max g.β (3 * hi / (P : ℕ)) < μ ∧ μ ≤ min hi (g.β * sc.T) ∧
        g.β / sc.T ^ 2 ≤ g.β * sc.T * ((rangeFinDet g S hi s P (g.β * sc.T) 0 m μ : ℝ) -
          rangeFinDet g S hi s P (g.β * sc.T) 1 m μ) ∧
        g.β * sc.T * ((rangeFinDet g S hi s P (g.β * sc.T) 0 m μ : ℝ) -
          rangeFinDet g S hi s P (g.β * sc.T) 1 m μ) ≤ μ := by
    intro m μ hd
    by_cases hμ : ∃ i < g.K, μ ∈ g.tendstoGtElimDistinct i
    · obtain ⟨i, hILeK, hValuePos_29⟩ := hμ
      rw [HpIndepTheory.matrixEqFinDet g S hi s P _ 0 hILeK hValuePos_29, HpIndepTheory.matrixEqFinDet g S hi s P _ 1 hILeK hValuePos_29]
        at hd ⊢
      unfold finDet at hd ⊢
      by_cases hc : S.φ i ≠ 0 ∧ S.f i ≠ 0 ∧ 3 * hi / ((P : ℕ) : ℝ) ≤ g.β * Real.exp (i * g.η)
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)] at hd ⊢
        set st := min (g.β * Real.exp (i * g.η)) (s / S.f i) with hst
        have he : g.β ≤ g.β * Real.exp (i * g.η) :=
          le_mul_of_one_le_right hβ.le (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.hValuePos_2.le))
        have hLeMinIdentity : 0 ≤ st := le_min (by positivity) (div_nonneg hs0 (Nat.cast_nonneg _))
        have hmf : m < S.f i := by
          by_contra hm
          have h0 : S.f i - (m + 0) = 0 := by omega
          have h1 : S.f i - (m + 1) = 0 := by omega
          rw [h0, h1] at hd
          simp at hd
        have hcast : ((S.f i - (m + 0) : ℕ) : ℝ) = ((S.f i - (m + 1) : ℕ) : ℝ) + 1 := by
          have : S.f i - (m + 0) = S.f i - (m + 1) + 1 := by omega
          rw [this]; push_cast; ring
        have hd' : g.β * sc.T * (((((S.f i - (m + 0) : ℕ) : ℝ) * st / (g.β * sc.T)).toNNReal : ℝ) -
            ((((S.f i - (m + 1) : ℕ) : ℝ) * st / (g.β * sc.T)).toNNReal : ℝ)) = st := by
          rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity), hcast]
          field_simp
          ring
        rw [hd']
        have hμ1 : g.β * Real.exp (i * g.η) < μ := hValuePos_29.1
        have coeffFinsupp_4 : μ ≤ g.β * Real.exp ((i + 1) * g.η) := hValuePos_29.2
        have hStDistinct : st ≠ 0 := by
          intro h0
          apply hd
          rcases mul_eq_zero.1 (hd'.trans h0) with h3 | h3
          · exact absurd h3 isCoprimeAlgebraMap_2.ne'
          · exact h3
        have hupImpl : g.β * Real.exp ((i + 1) * g.η) ≤ g.β * sc.T := by
          have e1 := HpIndepTheory.expBound_67 g (show i + 1 ≤ g.K by omega)
          rw [Nat.cast_succ] at e1
          have e2 : g.β * Real.exp (g.K * g.η) ≤ g.β * sc.T := mul_le_mul_of_nonneg_left hK hβ.le
          linarith
        refine ⟨max_lt (by linarith) (by linarith [hc.2.2]), le_min (coeffFinsupp_4.trans (hS i hILeK hc.1 hc.2.1))
          (coeffFinsupp_4.trans hupImpl), ?_, (min_le_left _ _).trans hμ1.le⟩
        rcases hs with h | h
        · exfalso
          apply hStDistinct
          rw [hst, h, zero_div]
          exact min_eq_right (by positivity)
        · have hf1 : (1 : ℝ) ≤ S.f i := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hc.2.1
          have hAlgebraMapEqAeval_2 : (S.f i : ℝ) ≤ sc.T := (by exact_mod_cast hf i : (S.f i : ℝ) ≤ sc.n).trans hn
          refine le_min ?_ ?_
          · calc g.β / sc.T ^ 2 ≤ g.β := div_le_self hβ.le (by nlinarith)
              _ ≤ _ := he
          · calc g.β / sc.T ^ 2 = g.β / sc.T / sc.T := by ring
              _ ≤ s / sc.T := div_le_div_of_nonneg_right h.1 hT0Impl.le
              _ ≤ s / S.f i := div_le_div_of_nonneg_left hs0 (by linarith) hAlgebraMapEqAeval_2
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)] at hd
        simp at hd
    · push Not at hμ
      simp [HpIndepTheory.matrixEqZero_46 g S hi s P _ _ hμ] at hd
  by_cases hc : max g.β (3 * hi / (P : ℕ)) ≤ min hi (g.β * sc.T)
  · refine ⟨max g.β (3 * hi / (P : ℕ)), min hi (g.β * sc.T), le_max_left _ _, hc, ?_, ?_, ?_⟩
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_left (by nlinarith) hβ.le)
    · have hhi : 0 < hi := by
        have := (le_max_left g.β (3 * hi / (P : ℕ))).trans (hc.trans (min_le_left _ _))
        linarith
      have h3 : 0 < 3 * hi / ((P : ℕ) : ℝ) := by positivity
      have hTi : 1 / sc.T ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hT
      calc min hi (g.β * sc.T) / max g.β (3 * hi / (P : ℕ)) ≤ hi / (3 * hi / (P : ℕ)) :=
            div_le_div₀ hhi.le (min_le_left _ _) h3 (le_max_right _ _)
        _ = ((P : ℕ) : ℝ) / 3 := by field_simp
        _ ≤ ((P : ℕ) : ℝ) * (1 - 1 / sc.T) := by nlinarith
    · intro m μ hd
      obtain ⟨h1, h2, h3, h4⟩ := key m μ hd
      exact ⟨⟨h1.le, h2⟩, h3, h4⟩
  · refine ⟨g.β, g.β, le_rfl, le_rfl, ?_, ?_, ?_⟩
    · exact le_mul_of_one_le_right hβ.le (by nlinarith)
    · rw [div_self hβ.ne']
      have hTi : 1 / sc.T ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hT
      nlinarith
    · intro m μ hd
      obtain ⟨h1, h2, -, -⟩ := key m μ hd
      exact absurd (h1.le.trans h2) hc

section

attribute [-instance] ArithmeticProofFramework.Ultralimits.instNeZeroNatHPowValPrime_p

theorem existsLabValuationSubring (hS : PrimesCardCondition_3) : ∃ c : ℕ, ∀ (w : PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), ParWidthFactorialBoundTestData c sc g →
    ∀ (P : Nat.Primes), (P : ℝ) ≤ sc.T →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ], (2 * Fintype.card σ + 1 : ℝ) ≤ sc.T →
    ∀ (S : σ → DepTauCardDepData g) (hi : σ → ℝ), (∀ α, (S α).BelowInProof (hi α)) → (∀ α i, (S α).f i ≤ sc.n) →
    ∀ (s : σ → ℝ), (∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T) →
    ∀ (hLogBound_2 qYImpl : σ → ℕ) [∀ α, NeZero (hLogBound_2 α)] [∀ α, NeZero (qYImpl α)],
      (∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ qYImpl α) → (∀ α, (qYImpl α : ℝ) * sc.T ^ c ≤ hLogBound_2 α) →
      (∀ α, 4 * (P : ℝ) * qYImpl α ≤ sc.τ * hLogBound_2 α) → ∑ α, (Real.log (hLogBound_2 α) + Real.log (qYImpl α)) ≤ sc.T →
    ∀ (U : ∀ α, MixedSampleSpace → ZMod (hLogBound_2 α)) (Yv : ∀ α, MixedSampleSpace → ZMod (qYImpl α)), IsUniformLocal (fun ω α => (U α ω, Yv α ω)) →
    ∀ (V : Finset σ → σ ⊕ σ → MixedSampleSpace → ℤ),
      (∀ A α, V A (.inl α) = if α ∈ A then lieLeNorm (fun ω => U α ω - ((P * (Yv α ω).val : ℕ) : ZMod (hLogBound_2 α)))
        else lieLeNorm (U α)) → (∀ A α, V A (.inr α) = lieLeNorm (Yv α)) →
      (∀ A, ∀ P' ∈ sc.ω.S, ∃ E : σ ⊕ σ → MixedSampleSpace → ZMod ((P' : ℕ) ^ sc.n), IsUniformLocal (fun ω k => E k ω) ∧
        ∀ k, eventProbability (fun ω => E k ω ≠ submoduleInProof_2 _ (V A k) ω) ≤ sc.τ / 4) →
    ∀ x : Finset σ → w.A.M.F,
      (∀ A, w.SubmoduleZModCondition sc (fun k : σ ⊕ σ => k.elim
        (fun α => rangeFinDet g (S α) (hi α) (s α) P (g.β * sc.T) 0)
        (fun α => rangeFinDet g (S α) (hi α) (s α) P (g.β * sc.T) 1)) (V A) (x A)) →
      dist ((w.A.pl P).isUnitIffEval ((g.β * sc.T).toNNReal • x ∅))
        ((w.A.pl P).isUnitIffEval ((g.β * sc.T).toNNReal • x Finset.univ)) ≤ Fintype.card σ * (g.β / sc.T) := by
  obtain ⟨c, hc⟩ := hS
  refine ⟨c, ?_⟩
  intro w sc g hR P hP σ _ _ hσ S hi hSb hf s hs hLogBound_2 qYImpl _ _ hPowBound_79 hLogLeU hAevalEqMapSub differentiableOnEqExp U Yv hUY V hVl hVr hE x hx
  have hβ := g.hValuePos
  have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hMulIdentity_69 : 0 < g.β * sc.T := by positivity
  have hK : Real.exp (g.K * g.η) ≤ sc.T := hR.2.2.1
  have hn : (sc.n : ℝ) ≤ sc.T := sc.logLe_3
  have hs0 : ∀ β, 0 ≤ s β := by
    intro β
    rcases hs β with h | h
    · rw [h]
    · exact le_trans (by positivity) h.1
  have hMulEqBy_24 : ∀ β, s β ≤ g.β * sc.T := by
    intro β
    rcases hs β with h | h
    · rw [h]; positivity
    · exact h.2
  have hb : ∀ k : σ ⊕ σ, MeasurableCondition sc.n ((fun k : σ ⊕ σ => k.elim
      (fun α => rangeFinDet g (S α) (hi α) (s α) P (g.β * sc.T) 0)
      (fun α => rangeFinDet g (S α) (hi α) (s α) P (g.β * sc.T) 1)) k) ∧
      g.LamCondition ((fun k : σ ⊕ σ => k.elim
      (fun α => rangeFinDet g (S α) (hi α) (s α) P (g.β * sc.T) 0)
      (fun α => rangeFinDet g (S α) (hi α) (s α) P (g.β * sc.T) 1)) k) ∧
      ∀ m μ, (fun k : σ ⊕ σ => k.elim
      (fun α => rangeFinDet g (S α) (hi α) (s α) P (g.β * sc.T) 0)
      (fun α => rangeFinDet g (S α) (hi α) (s α) P (g.β * sc.T) 1)) k m μ ≤ 1 := by
    rintro (β | β)
    · exact measurableConditionLeOne sc.n g P (S β) (hi β) (hf β) (hs0 β) (hMulEqBy_24 β) 0
    · exact measurableConditionLeOne sc.n g P (S β) (hi β) (hf β) (hs0 β) (hMulEqBy_24 β) 1
  have hQc : ∀ k : σ ⊕ σ, NeZero (HpIndepTheory.elimInProof_30 hLogBound_2 qYImpl k) := by
    rintro (β | β) <;> simp only [HpIndepTheory.elimInProof_30, Sum.elim_inl, Sum.elim_inr] <;> infer_instance
  have logInProof_152 : ∀ k : σ ⊕ σ, Real.log (HpIndepTheory.elimInProof_30 hLogBound_2 qYImpl k) ≤ sc.T := by
    have hnn : ∀ β, 0 ≤ Real.log (hLogBound_2 β) + Real.log (qYImpl β) := fun β =>
      add_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)
    rintro (β | β)
    · have h1 := Finset.single_le_sum (fun β _ => hnn β) (Finset.mem_univ β)
      simp only [HpIndepTheory.elimInProof_30, Sum.elim_inl]
      linarith [Real.log_natCast_nonneg (qYImpl β)]
    · have h1 := Finset.single_le_sum (fun β _ => hnn β) (Finset.mem_univ β)
      simp only [HpIndepTheory.elimInProof_30, Sum.elim_inr]
      linarith [Real.log_natCast_nonneg (hLogBound_2 β)]
  have hQb : ∀ k : σ ⊕ σ, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ (HpIndepTheory.elimInProof_30 hLogBound_2 qYImpl k : ℝ) ∧
      (HpIndepTheory.elimInProof_30 hLogBound_2 qYImpl k : ℝ) ≤ Real.exp sc.T := by
    intro k
    have hpos : (0 : ℝ) < HpIndepTheory.elimInProof_30 hLogBound_2 qYImpl k := by
      have := (hQc k).out
      exact_mod_cast Nat.pos_of_ne_zero this
    refine ⟨?_, ?_⟩
    · rcases k with β | β
      · have h1 := hPowBound_79 β
        have h2 := hLogLeU β
        have h3 : (qYImpl β : ℝ) ≤ qYImpl β * sc.T ^ c :=
          le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ coefficientNormInProof)
        simp only [HpIndepTheory.elimInProof_30, Sum.elim_inl]
        linarith
      · simpa only [HpIndepTheory.elimInProof_30, Sum.elim_inr] using hPowBound_79 β
    · calc (HpIndepTheory.elimInProof_30 hLogBound_2 qYImpl k : ℝ) = Real.exp (Real.log (HpIndepTheory.elimInProof_30 hLogBound_2 qYImpl k)) := (Real.exp_log hpos).symm
        _ ≤ Real.exp sc.T := Real.exp_le_exp.2 (logInProof_152 k)
  have hVc : ∀ (A : Finset σ) (k : σ ⊕ σ), V A k = lieLeNorm (HpIndepTheory.submoduleZMod_59 P A U Yv k) := by
    intro A k
    rcases k with β | β
    · rw [hVl]
      by_cases hSubringMembership_2 : β ∈ A
      · simp only [HpIndepTheory.submoduleZMod_59, hSubringMembership_2, ↓reduceIte]; rfl
      · simp only [HpIndepTheory.submoduleZMod_59, hSubringMembership_2, ↓reduceIte]; rfl
    · rw [hVr]; rfl
  have hInsertIdentity : ∀ (A : Finset σ) (α : σ) (k : σ ⊕ σ), k ≠ .inl α → V (insert α A) k = V A k := by
    intro A α k hk
    rcases k with β | β
    · have hNeInProof : β ≠ α := fun h => hk (by rw [h])
      rw [hVl, hVl]
      simp [Finset.mem_insert, hNeInProof]
    · rw [hVr, hVr]
  have step : ∀ (A : Finset σ) (α : σ), α ∉ A →
      dist ((w.A.pl P).isUnitIffEval ((g.β * sc.T).toNNReal • x A))
        ((w.A.pl P).isUnitIffEval ((g.β * sc.T).toNNReal • x (insert α A))) ≤ g.β / sc.T := by
    intro A α hMulEqSubMem_2
    have hHouse_4 : IsUniformLocal (pairVariables (U α) (Yv α)) := (iffCardSubmoduleIndep.1 hUY).1 α
    have hXIdentity_5 : IsUniformLocal (U α) := ExportDependsOnTheory.submoduleSubmoduleHA hHouse_4
    obtain ⟨lo, hi', hlo, hLoLeHi_2, hhi, infinitePlaceInProof_41, hdiff⟩ :=
      hiDistinct sc g hK hn P (S α) (hi α) (hSb α) (hf α) (s α) (hs α)
    have hcard : (Fintype.card (Option ({k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α} ⊕ Unit)) : ℝ) ≤ sc.T := by
      rw [Fintype.card_congr (HpIndepTheory.inlInr_39 α), Fintype.card_sum]
      have : ((Fintype.card σ + Fintype.card σ : ℕ) : ℝ) ≤ 2 * Fintype.card σ + 1 := by push_cast; linarith
      linarith
    have hrestImpl : ∀ ω ω', (fun j : {β // β ≠ α} => (U j ω, Yv j ω)) = (fun j : {β // β ≠ α} => (U j ω', Yv j ω')) →
        ∀ j : {β // β ≠ α}, U j ω = U j ω' ∧ Yv j ω = Yv j ω' := by
      intro ω ω' h j
      have := congrFun h j
      exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
    have cardInProof_131 : (Fintype.card (ZMod (qYImpl α)) : ℝ) ≤ Real.exp sc.T := by
      rw [ZMod.card]; exact (hQb (.inr α)).2
    have cardInProof_129 : (Fintype.card (∀ j : {β // β ≠ α}, ZMod (hLogBound_2 j) × ZMod (qYImpl j)) : ℝ) ≤ Real.exp sc.T := by
      rw [Fintype.card_pi]
      simp only [Fintype.card_prod, ZMod.card]
      push_cast
      have hpos : ∀ j : {β // β ≠ α}, (0 : ℝ) < (hLogBound_2 j : ℝ) * qYImpl j := fun j => by
        have h1 : (0 : ℝ) < hLogBound_2 j := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
        have h2 : (0 : ℝ) < qYImpl j := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
        positivity
      have heq : ∏ j : {β // β ≠ α}, ((hLogBound_2 j : ℝ) * qYImpl j) =
          Real.exp (∑ j : {β // β ≠ α}, (Real.log (hLogBound_2 j) + Real.log (qYImpl j))) := by
        rw [Real.exp_sum]
        refine Finset.prod_congr rfl fun j _ => ?_
        have h1 : (hLogBound_2 j : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne _
        have h2 : (qYImpl j : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne _
        rw [← Real.log_mul h1 h2, Real.exp_log (hpos j)]
      rw [heq]
      refine Real.exp_le_exp.2 (le_trans ?_ differentiableOnEqExp)
      refine ((Finset.sum_subtype (Finset.univ.erase α) (p := fun β => β ≠ α) (fun β => by simp)
        (fun β => Real.log (hLogBound_2 β) + Real.log (qYImpl β))).symm.le).trans ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun β _ _ =>
        add_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)
    have hNormLeExp : IsUniformLocal (fun ω => (U α ω, (fun j : {β // β ≠ α} => (U j ω, Yv j ω)), Yv α ω)) :=
      ExportDependsOnTheory.submoduleIndep hUY ((Equiv.piSplitAt α fun β => ZMod (hLogBound_2 β) × ZMod (qYImpl β)).trans
        { toFun := fun p => (p.1.1, p.2, p.1.2), invFun := fun q => ((q.1, q.2.2), q.2.1),
          left_inv := fun _ => rfl, right_inv := fun _ => rfl })
    have hUc : ∀ k : σ ⊕ σ, IsUniformLocal (HpIndepTheory.submoduleZMod_59 P A U Yv k) := by
      rintro (β | β)
      · have hp : IsUniformLocal (pairVariables (U β) (Yv β)) := (iffCardSubmoduleIndep.1 hUY).1 β
        by_cases hSubringMembership_2 : β ∈ A
        · simp only [HpIndepTheory.submoduleZMod_59, hSubringMembership_2, ↓reduceIte]
          obtain ⟨hX, -, hXY⟩ := indepIff.1 hp
          exact (Indep.mvPolynomialDvdAeval hX hXY fun y => Equiv.subRight ((P * y.val : ℕ) : ZMod (hLogBound_2 β))).1
        · simp only [HpIndepTheory.submoduleZMod_59, hSubringMembership_2, ↓reduceIte]
          exact ExportDependsOnTheory.submoduleSubmoduleHA hp
      · exact ExportDependsOnTheory.submoduleHASubmodule ((iffCardSubmoduleIndep.1 hUY).1 β)
    have hF₀ : ∀ b : {k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α},
        IsDeterminedBy (HpIndepTheory.submoduleZMod_59 P A U Yv (HpIndepTheory.inlInr_39 α (some (.inl b)))) (fun ω j => (U j ω, Yv j ω) : MixedSampleSpace → ∀ j : {β // β ≠ α}, _) := by
      rintro ⟨k, h1, h2⟩ ω ω' h
      rcases k with β | β
      · have hNeInProof : β ≠ α := fun e => h1 (by rw [e])
        obtain ⟨e1, e2⟩ := hrestImpl ω ω' h ⟨β, hNeInProof⟩
        show HpIndepTheory.submoduleZMod_59 P A U Yv (.inl β) ω = HpIndepTheory.submoduleZMod_59 P A U Yv (.inl β) ω'
        by_cases hSubringMembership_2 : β ∈ A
        · simp only [HpIndepTheory.submoduleZMod_59, hSubringMembership_2, ↓reduceIte]; rw [e1, e2]
        · simp only [HpIndepTheory.submoduleZMod_59, hSubringMembership_2, ↓reduceIte]; exact e1
      · have hNeInProof : β ≠ α := fun e => h2 (by rw [e])
        exact (hrestImpl ω ω' h ⟨β, hNeInProof⟩).2
    have hEb : ∀ P' ∈ sc.ω.S, ∃ E : {k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α} ⊕ Unit → MixedSampleSpace → ZMod ((P' : ℕ) ^ sc.n),
        IsUniformLocal (fun ω β => E β ω) ∧
        ∀ β, eventProbability (fun ω => E β ω ≠ submoduleInProof_2 _ (lieLeNorm (HpIndepTheory.submoduleZMod_59 P A U Yv (HpIndepTheory.inlInr_39 α (some β)))) ω) ≤ sc.τ / 4 := by
      intro P' hP'
      obtain ⟨E, squarefreeInProof_10, hMaxEqBy⟩ := hE A P' hP'
      refine ⟨fun β => E (HpIndepTheory.inlInr_39 α (some β)), IsUniformLocal.reindexImpl squarefreeInProof_10 ?_, fun β => ?_⟩
      · intro β β' h
        exact Option.some_injective _ ((HpIndepTheory.inlInr_39 α).injective h)
      · rw [← hVc]; exact hMaxEqBy _
    have hx0 := HpIndepTheory.monoLeRflGt w sc (HpIndepTheory.inlInr_39 α) (fun k => (hb k).1) (hx A)
    have hx1 := HpIndepTheory.monoLeRflGt w sc (HpIndepTheory.inlInr_39 α) (fun k => (hb k).1) (hx (insert α A))
    have hV0 : V A (.inl α) = lieLeNorm (U α) := by rw [hVl]; simp only [hMulEqSubMem_2, ↓reduceIte]
    have hV1 : V (insert α A) (.inl α) =
        lieLeNorm (fun ω => U α ω - ((P * (Yv α ω).val : ℕ) : ZMod (hLogBound_2 α))) := by
      rw [hVl]; simp only [Finset.mem_insert_self, ↓reduceIte]
    have hLocEqBy_4 : Loc (V A (.inl α)) := by
      rw [hV0]; exact Loc.comp hXIdentity_5.1 (fun z : ZMod (hLogBound_2 α) => ((z.val : ℕ) : ℤ))
    have hLocEqBy : Loc (V (insert α A) (.inl α)) := by
      rw [hV1]
      exact Loc.comp hHouse_4.1
        (fun z : ZMod (hLogBound_2 α) × ZMod (qYImpl α) => (((z.1 - ((P * z.2.val : ℕ) : ZMod (hLogBound_2 α))).val : ℕ) : ℤ))
    have hp0 : eventProbability (fun ω => V A (.inl α) ω ≠ lieLeNorm (U α) ω + (0 : ℤ) * lieLeNorm (Yv α) ω) ≤ sc.τ / 4 := by
      have : eventProbability (fun ω => V A (.inl α) ω ≠ lieLeNorm (U α) ω + (0 : ℤ) * lieLeNorm (Yv α) ω) = 0 := by
        simp [hV0, eventProbability]
      rw [this]; linarith [sc.valuePos_2]
    have hp1 : eventProbability (fun ω => V (insert α A) (.inl α) ω ≠ lieLeNorm (U α) ω + (-((P : ℕ) : ℤ)) * lieLeNorm (Yv α) ω) ≤
        sc.τ / 4 := by
      rw [hV1]; exact HpIndepTheory.zModBound_4 hHouse_4 P (hAevalEqMapSub α)
    have hmodImpl : (0 : ℤ) ≡ -((P : ℕ) : ℤ) [ZMOD ((P : ℕ) : ℤ)] :=
      (Int.modEq_iff_dvd.2 (by simp))
    have hu0 : Real.log (1 + ((|(0 : ℤ)| : ℤ) : ℝ)) ≤ sc.T := by simp; linarith
    have hu1 : Real.log (1 + ((|(-((P : ℕ) : ℤ))| : ℤ) : ℝ)) ≤ sc.T := by
      have hP0 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) := Nat.cast_nonneg _
      have : (((|(-((P : ℕ) : ℤ))| : ℤ) : ℝ)) = ((P : ℕ) : ℝ) := by
        rw [abs_neg, Nat.abs_cast]; push_cast; rfl
      rw [this]
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + ((P : ℕ) : ℝ) by linarith)
      linarith
    have hInlGt_2 : (fun o : Option ({k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α} ⊕ Unit) => V A (HpIndepTheory.inlInr_39 α o)) =
        fun o => o.elim (V A (.inl α)) fun β => lieLeNorm (HpIndepTheory.submoduleZMod_59 P A U Yv (HpIndepTheory.inlInr_39 α (some β))) := by
      funext o
      rcases o with _ | β
      · rfl
      · exact hVc A _
    have hInlIdentity_20 : (fun o : Option ({k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α} ⊕ Unit) => V (insert α A) (HpIndepTheory.inlInr_39 α o)) =
        fun o => o.elim (V (insert α A) (.inl α)) fun β => lieLeNorm (HpIndepTheory.submoduleZMod_59 P A U Yv (HpIndepTheory.inlInr_39 α (some β))) := by
      funext o
      rcases o with _ | β
      · rfl
      · rw [Option.elim_some, hInsertIdentity A α _ ?_, hVc]
        rcases β with ⟨k, h1, h2⟩ | u
        · exact h1
        · simp [HpIndepTheory.inlInr_39]
    rw [hInlGt_2] at hx0
    rw [hInlIdentity_20] at hx1
    have : ∀ β : {k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α} ⊕ Unit, NeZero (HpIndepTheory.elimInProof_30 hLogBound_2 qYImpl (HpIndepTheory.inlInr_39 α (some β))) :=
      fun β => hQc _
    exact hc w sc g hR P hP {k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α} Unit () hcard
      (fun o => (fun k : σ ⊕ σ => k.elim
        (fun α => rangeFinDet g (S α) (hi α) (s α) P (g.β * sc.T) 0)
        (fun α => rangeFinDet g (S α) (hi α) (s α) P (g.β * sc.T) 1)) (HpIndepTheory.inlInr_39 α o))
      (fun o => (hb _).1) (fun o => (hb _).2.1) (fun o => (hb _).2.2) (g.β * sc.T) lo hi'
      (le_mul_of_one_le_right hβ.le coefficientNormInProof) (mul_le_mul_of_nonneg_left (by nlinarith) hβ.le) hlo hLoLeHi_2 hhi infinitePlaceInProof_41
      (fun m μ => HpIndepTheory.matrixBound_33 g (S α) (hi α) (s α) P (hs0 α) hMulIdentity_69 m μ) hdiff
      (hLogBound_2 α) (∀ j : {β // β ≠ α}, ZMod (hLogBound_2 j) × ZMod (qYImpl j)) (ZMod (qYImpl α)) (U α)
      (fun ω j => (U j ω, Yv j ω)) (Yv α) cardInProof_129 cardInProof_131 hNormLeExp
      (fun β => HpIndepTheory.elimInProof_30 hLogBound_2 qYImpl (HpIndepTheory.inlInr_39 α (some β))) (fun β => HpIndepTheory.submoduleZMod_59 P A U Yv (HpIndepTheory.inlInr_39 α (some β)))
      (fun β => hUc _) hF₀ (fun _ => ExportDependsOnTheory.submoduleInjectiveSubmodule _)
      (fun β => hQb _) hEb (hLogLeU α) (hQb (.inl α)).2 0 (-((P : ℕ) : ℤ)) hmodImpl hu0 hu1
      (V A (.inl α)) (V (insert α A) (.inl α)) hLocEqBy_4 hLocEqBy hp0 hp1 (x A) (x (insert α A)) hx0 hx1
  have chain : ∀ B : Finset σ, dist ((w.A.pl P).isUnitIffEval ((g.β * sc.T).toNNReal • x ∅))
      ((w.A.pl P).isUnitIffEval ((g.β * sc.T).toNNReal • x B)) ≤ B.card * (g.β / sc.T) := by
    intro B
    induction B using Finset.induction_on with
    | empty => simp
    | insert α A hα ih =>
      calc _ ≤ dist ((w.A.pl P).isUnitIffEval ((g.β * sc.T).toNNReal • x ∅)) ((w.A.pl P).isUnitIffEval ((g.β * sc.T).toNNReal • x A)) +
            dist ((w.A.pl P).isUnitIffEval ((g.β * sc.T).toNNReal • x A))
              ((w.A.pl P).isUnitIffEval ((g.β * sc.T).toNNReal • x (insert α A))) := dist_triangle _ _ _
        _ ≤ A.card * (g.β / sc.T) + g.β / sc.T := add_le_add ih (step A α hα)
        _ = (insert α A).card * (g.β / sc.T) := by
          rw [Finset.card_insert_of_notMem hα]; push_cast; ring
  simpa using chain Finset.univ

end

end ZeroFreeHalfPlane
