module
public import P.GaloisPrimeEstimates.AlgebraicIntegerResidues.NoneSome
public import P.GaloisPrimeEstimates.AlgebraicIntegerResidues.SubmoduleZMod
public import P.GaloisPrimeEstimates.ModulusChanges.SpanUniv
public import P.GaloisPrimeEstimates.AlgebraicIntegerResidues.ExistsLabValuationSubring2

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

namespace MeasurableZeroPropDecidableTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem houseEq {ν : Type} (β : L ≃ₐ[ℚ] L) (a : ν → ℕ → ℝ → ℝ≥0) (i : ν) : mulSemiringActionInProof β a (i, β) = a i := by
  simp [mulSemiringActionInProof]

theorem valueEqZero_510 {ν : Type} {β τ' : L ≃ₐ[ℚ] L} (h : τ' ≠ β) (a : ν → ℕ → ℝ → ℝ≥0) (i : ν) :
    mulSemiringActionInProof β a (i, τ') = 0 := by
  simp [mulSemiringActionInProof, h]

theorem measurableCondition_3 (n : ℕ) : MeasurableCondition n (0 : ℕ → ℝ → ℝ≥0) :=
  ⟨fun _ => measurable_zero, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

theorem houseGe (g : TendstoFinsetSumCondition) : g.LamCondition (0 : ℕ → ℝ → ℝ≥0) :=
  ⟨fun _ _ _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem measurableConditionLeOne_8 {ν : Type} (n : ℕ) (g : TendstoFinsetSumCondition) (β : L ≃ₐ[ℚ] L) {a : ν → ℕ → ℝ → ℝ≥0}
    (ha : ∀ i, MeasurableCondition n (a i) ∧ g.LamCondition (a i) ∧ ∀ m μ, a i m μ ≤ 1) (t : ν × (L ≃ₐ[ℚ] L)) :
    MeasurableCondition n (mulSemiringActionInProof β a t) ∧ g.LamCondition (mulSemiringActionInProof β a t) ∧ ∀ m μ, mulSemiringActionInProof β a t m μ ≤ 1 := by
  obtain ⟨i, τ'⟩ := t
  by_cases h : τ' = β
  · subst h
    rw [houseEq]
    exact ha i
  · rw [valueEqZero_510 h]
    exact ⟨measurableCondition_3 n, houseGe g, fun _ _ => by simp⟩

theorem numberFieldEqZero_2 : NumberField.house (0 : L) = 0 := by
  simp [NumberField.house]

theorem numberFieldIdentity_2 (x : L) : NumberField.house (-x) = NumberField.house x := by
  simp [NumberField.house]

theorem numberFieldBound_7 (σ : L ≃ₐ[ℚ] L) (x : 𝓞 L) :
    NumberField.house ((σ • x : 𝓞 L) : L) ≤ NumberField.house (x : L) := by
  have hc : ((σ • x : 𝓞 L) : L) = σ (x : L) := by first | rfl | simp [AlgEquiv.smul_def]
  rw [hc]
  unfold NumberField.house
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun φ => ?_
  exact NumberField.norm_embedding_le_house (x : L) (φ.comp (σ : L →+* L))

end MeasurableZeroPropDecidableTheory

theorem existsLabValuationSubring (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hS : PrimesCardCondition_3 L) :
    ∃ c : ℕ, ∀ (w : PairMemDomUpperData L) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), w.RpowNonnegCondition c sc g →
    ∀ (lab : L ≃ₐ[ℚ] L) (p : valuationSubringInProof L), ((p.1.P : ℕ) : ℝ) ≤ sc.T →
    ∀ (π : 𝓞 L), p.1.ι π = 0 → π ≠ 0 → NumberField.house (π : L) ≤ sc.T →
      NumberField.house ((π : L)⁻¹) ≤ sc.T →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ], (Fintype.card w.D : ℝ) * (2 * Fintype.card σ + 1) ≤ sc.T →
    ∀ (S : σ → DepTauCardDepData g) (hi : σ → ℝ), (∀ α, (S α).BelowInProof (hi α)) → (∀ α i, (S α).f i ≤ sc.n) →
    ∀ (s : σ → ℝ), (∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T) →
    ∀ (hLogBound_2 qYImpl : σ → ℕ) [∀ α, NeZero (hLogBound_2 α)] [∀ α, NeZero (qYImpl α)],
      (∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ qYImpl α) → (∀ α, (qYImpl α : ℝ) * sc.T ^ c ≤ hLogBound_2 α) →
      (∀ α, 4 * (Fintype.card w.D : ℝ) * w.algebraMapInProof ^ 3 * NumberField.house (π : L) * (qYImpl α : ℝ) ≤ sc.τ * hLogBound_2 α) →
      ∑ α, ((Fintype.card w.D : ℝ) * Real.log (hLogBound_2 α) + (Fintype.card w.D : ℝ) * Real.log (qYImpl α)) ≤ sc.T →
    ∀ (U : ∀ α, MixedSampleSpace → expIdentity w.D (hLogBound_2 α)) (Yv : ∀ α, MixedSampleSpace → expIdentity w.D (qYImpl α)), IsUniformLocal (fun ω α => (U α ω, Yv α ω)) →
    ∀ (V : Finset σ → σ ⊕ σ → MixedSampleSpace → 𝓞 L),
      (∀ A α, V A (.inl α) = if α ∈ A then w.submoduleInProof_5 1 (w.submoduleSubfieldZMod lab (U α) fun o => -(π * w.submoduleInProof_5 lab (Yv α) o))
        else w.submoduleInProof_5 1 (U α)) → (∀ A α, V A (.inr α) = w.submoduleInProof_5 1 (Yv α)) →
      (∀ A, ∀ P' ∈ sc.ω.S, ∃ E : (σ ⊕ σ) × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P' : ℕ) ^ sc.n),
        w.ScCondition P' sc.n (sc.τ / 4) E (V A)) →
    ∀ x : Finset σ → w.W.M.F,
      (∀ A, w.SubmoduleZModCondition sc (mulSemiringActionInProof lab fun k : σ ⊕ σ => k.elim
        (fun α => rangeFinDet g (S α) (hi α) (s α) (p.1.P : ℕ) (g.β * sc.T) 0)
        (fun α => rangeFinDet g (S α) (hi α) (s α) (p.1.P : ℕ) (g.β * sc.T) 1)) (V A) (x A)) →
      dist ((w.surjectiveIffValuation p).isUnitIffEval ((g.β * sc.T).toNNReal • x ∅))
        ((w.surjectiveIffValuation p).isUnitIffEval ((g.β * sc.T).toNNReal • x Finset.univ)) ≤ Fintype.card σ * (g.β / sc.T) := by
  refine ⟨Exists.choose hS, ?_⟩
  set c := Exists.choose hS
  intro w sc g hR lab p hP π hπ _ _ _ σ _ _ hσ S hi hSb hf s hs hLogBound_2 qYImpl _ _ hPowBound_79 hLogLeU hAevalEqMapSub differentiableOnEqExp U Yv hUY
    V hVl hVr hE x hx
  have hβ := g.hValuePos
  have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hMulIdentity_69 : 0 < g.β * sc.T := by positivity
  have hK : Real.exp (g.K * g.η) ≤ sc.T := hR.1.2.2.1
  have hn : (sc.n : ℝ) ≤ sc.T := sc.logLe_3
  have hd0Impl : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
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
  set st : σ ⊕ σ → ℕ → ℝ → ℝ≥0 := fun k => k.elim
    (fun α => rangeFinDet g (S α) (hi α) (s α) (p.1.P : ℕ) (g.β * sc.T) 0)
    (fun α => rangeFinDet g (S α) (hi α) (s α) (p.1.P : ℕ) (g.β * sc.T) 1)
  have hb : ∀ k : σ ⊕ σ, MeasurableCondition sc.n (st k) ∧ g.LamCondition (st k) ∧ ∀ m μ, st k m μ ≤ 1 := by
    rintro (β | β)
    · exact ZeroFreeHalfPlane.measurableConditionLeOne sc.n g p.1.P (S β) (hi β) (hf β) (hs0 β) (hMulEqBy_24 β) 0
    · exact ZeroFreeHalfPlane.measurableConditionLeOne sc.n g p.1.P (S β) (hi β) (hf β) (hs0 β) (hMulEqBy_24 β) 1
  have hQc : ∀ k : σ ⊕ σ, NeZero (ZeroFreeHalfPlane.HpIndepTheory.elimInProof_30 hLogBound_2 qYImpl k) := by
    rintro (β | β) <;> simp only [ZeroFreeHalfPlane.HpIndepTheory.elimInProof_30, Sum.elim_inl, Sum.elim_inr] <;> infer_instance
  have hLogEqMulNonneg : ∀ β, (Fintype.card w.D : ℝ) * Real.log (hLogBound_2 β) ≤ sc.T ∧
      (Fintype.card w.D : ℝ) * Real.log (qYImpl β) ≤ sc.T := by
    intro β
    have hnn : ∀ β, 0 ≤ (Fintype.card w.D : ℝ) * Real.log (hLogBound_2 β) + (Fintype.card w.D : ℝ) * Real.log (qYImpl β) :=
      fun β => add_nonneg (mul_nonneg hd0Impl (Real.log_natCast_nonneg _)) (mul_nonneg hd0Impl (Real.log_natCast_nonneg _))
    have h1 := Finset.single_le_sum (f := fun β =>
      (Fintype.card w.D : ℝ) * Real.log (hLogBound_2 β) + (Fintype.card w.D : ℝ) * Real.log (qYImpl β))
      (fun β _ => hnn β) (Finset.mem_univ β)
    have h2 := mul_nonneg hd0Impl (Real.log_natCast_nonneg (hLogBound_2 β))
    have h3 := mul_nonneg hd0Impl (Real.log_natCast_nonneg (qYImpl β))
    constructor <;> linarith
  have hQb : ∀ k : σ ⊕ σ, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ (ZeroFreeHalfPlane.HpIndepTheory.elimInProof_30 hLogBound_2 qYImpl k : ℝ) ∧
      (Fintype.card w.D : ℝ) * Real.log (ZeroFreeHalfPlane.HpIndepTheory.elimInProof_30 hLogBound_2 qYImpl k) ≤ sc.T := by
    rintro (β | β)
    · refine ⟨?_, ?_⟩
      · have h1 := hPowBound_79 β
        have h2 := hLogLeU β
        have h3 : (qYImpl β : ℝ) ≤ qYImpl β * sc.T ^ c :=
          le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ coefficientNormInProof)
        simp only [ZeroFreeHalfPlane.HpIndepTheory.elimInProof_30, Sum.elim_inl]
        linarith
      · simpa only [ZeroFreeHalfPlane.HpIndepTheory.elimInProof_30, Sum.elim_inl] using (hLogEqMulNonneg β).1
    · simpa only [ZeroFreeHalfPlane.HpIndepTheory.elimInProof_30, Sum.elim_inr] using And.intro (hPowBound_79 β) (hLogEqMulNonneg β).2
  have toIntegerInProof : ∀ (q : ℕ) [NeZero q],
      (Fintype.card (expIdentity w.D q) : ℝ) = Real.exp ((Fintype.card w.D : ℝ) * Real.log q) := by
    intro q _
    have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    rw [← Real.log_pow, Real.exp_log (pow_pos hq _)]
    simp [expIdentity, Fintype.card_pi, ZMod.card]
  have hVc : ∀ (A : Finset σ) (k : σ ⊕ σ),
      V A k = w.submoduleInProof_5 1 (ZeroFreeHalfPlane.Field.QuantitativeImpl.HpIndepTheory.submoduleZMod_59 w lab π A U Yv k) := by
    intro A k
    rcases k with β | β
    · rw [hVl]
      by_cases hSubringMembership_2 : β ∈ A <;> simp only [ZeroFreeHalfPlane.Field.QuantitativeImpl.HpIndepTheory.submoduleZMod_59, hSubringMembership_2, ↓reduceIte] <;> rfl
    · rw [hVr]; rfl
  have hInsertIdentity : ∀ (A : Finset σ) (α : σ) (k : σ ⊕ σ), k ≠ .inl α → V (insert α A) k = V A k := by
    intro A α k hk
    rcases k with β | β
    · have hNeInProof : β ≠ α := fun h => hk (by rw [h])
      rw [hVl, hVl]
      simp [Finset.mem_insert, hNeInProof]
    · rw [hVr, hVr]
  have step : ∀ (A : Finset σ) (α : σ), α ∉ A →
      dist ((w.surjectiveIffValuation p).isUnitIffEval ((g.β * sc.T).toNNReal • x A))
        ((w.surjectiveIffValuation p).isUnitIffEval ((g.β * sc.T).toNNReal • x (insert α A))) ≤ g.β / sc.T := by
    intro A α hMulEqSubMem_2
    have hHouse_4 : IsUniformLocal (pairVariables (U α) (Yv α)) := (iffCardSubmoduleIndep.1 hUY).1 α
    have hXIdentity_5 : IsUniformLocal (U α) := ExportDependsOnTheory.submoduleSubmoduleHA hHouse_4
    obtain ⟨lo, hi', hlo, hLoLeHi_2, hhi, infinitePlaceInProof_41, hdiff⟩ :=
      ZeroFreeHalfPlane.hiDistinct sc g hK hn p.1.P (S α) (hi α) (hSb α) (hf α) (s α) (hs α)
    have hcard : (Fintype.card w.D : ℝ) *
        Fintype.card (Option ({k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α} ⊕ Unit)) ≤ sc.T := by
      rw [Fintype.card_congr (ZeroFreeHalfPlane.HpIndepTheory.inlInr_39 α), Fintype.card_sum]
      have : ((Fintype.card σ + Fintype.card σ : ℕ) : ℝ) ≤ 2 * Fintype.card σ + 1 := by push_cast; linarith
      exact (mul_le_mul_of_nonneg_left this hd0Impl).trans hσ
    have hrestImpl : ∀ ω ω', (fun j : {β // β ≠ α} => (U j ω, Yv j ω)) = (fun j : {β // β ≠ α} => (U j ω', Yv j ω')) →
        ∀ j : {β // β ≠ α}, U j ω = U j ω' ∧ Yv j ω = Yv j ω' := by
      intro ω ω' h j
      have := congrFun h j
      exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
    have cardInProof_131 : (Fintype.card (expIdentity w.D (qYImpl α)) : ℝ) ≤ Real.exp sc.T := by
      rw [toIntegerInProof]; exact Real.exp_le_exp.2 (hLogEqMulNonneg α).2
    have cardInProof_129 : (Fintype.card (∀ j : {β // β ≠ α}, expIdentity w.D (hLogBound_2 j) × expIdentity w.D (qYImpl j)) : ℝ) ≤ Real.exp sc.T := by
      have heq : ∏ j : {β // β ≠ α}, ((Fintype.card (expIdentity w.D (hLogBound_2 j) × expIdentity w.D (qYImpl j)) : ℕ) : ℝ) =
          Real.exp (∑ j : {β // β ≠ α},
            ((Fintype.card w.D : ℝ) * Real.log (hLogBound_2 j) + (Fintype.card w.D : ℝ) * Real.log (qYImpl j))) := by
        rw [Real.exp_sum]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [Fintype.card_prod, Nat.cast_mul, toIntegerInProof, toIntegerInProof, Real.exp_add]
      rw [Fintype.card_pi, Nat.cast_prod, heq]
      refine Real.exp_le_exp.2 (le_trans ?_ differentiableOnEqExp)
      refine ((Finset.sum_subtype (Finset.univ.erase α) (p := fun β => β ≠ α) (fun β => by simp)
        (fun β => (Fintype.card w.D : ℝ) * Real.log (hLogBound_2 β) +
          (Fintype.card w.D : ℝ) * Real.log (qYImpl β))).symm.le).trans ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun β _ _ =>
        add_nonneg (mul_nonneg hd0Impl (Real.log_natCast_nonneg _)) (mul_nonneg hd0Impl (Real.log_natCast_nonneg _))
    have hNormLeExp : IsUniformLocal (fun ω => (U α ω, (fun j : {β // β ≠ α} => (U j ω, Yv j ω)), Yv α ω)) :=
      ExportDependsOnTheory.submoduleIndep hUY ((Equiv.piSplitAt α fun β => expIdentity w.D (hLogBound_2 β) × expIdentity w.D (qYImpl β)).trans
        { toFun := fun z => (z.1.1, z.2, z.1.2), invFun := fun z => ((z.1, z.2.2), z.2.1),
          left_inv := fun _ => rfl, right_inv := fun _ => rfl })
    have hUc : ∀ k : σ ⊕ σ, IsUniformLocal (ZeroFreeHalfPlane.Field.QuantitativeImpl.HpIndepTheory.submoduleZMod_59 w lab π A U Yv k) := by
      rintro (β | β)
      · have hp : IsUniformLocal (pairVariables (U β) (Yv β)) := (iffCardSubmoduleIndep.1 hUY).1 β
        by_cases hSubringMembership_2 : β ∈ A
        · simp only [ZeroFreeHalfPlane.Field.QuantitativeImpl.HpIndepTheory.submoduleZMod_59, hSubringMembership_2, ↓reduceIte]
          obtain ⟨hX, -, hXY⟩ := indepIff.1 hp
          exact (Indep.mvPolynomialDvdAeval hX hXY fun y =>
            Equiv.addRight (expIdentity_2 (w.linearIndependentMemSubmodule lab) (hLogBound_2 β) (-(π * lieLeNorm (w.linearIndependentMemSubmodule lab) y)))).1
        · simp only [ZeroFreeHalfPlane.Field.QuantitativeImpl.HpIndepTheory.submoduleZMod_59, hSubringMembership_2, ↓reduceIte]
          exact ExportDependsOnTheory.submoduleSubmoduleHA hp
      · exact ExportDependsOnTheory.submoduleHASubmodule ((iffCardSubmoduleIndep.1 hUY).1 β)
    have hF₀ : ∀ b : {k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α},
        IsDeterminedBy (ZeroFreeHalfPlane.Field.QuantitativeImpl.HpIndepTheory.submoduleZMod_59 w lab π A U Yv (ZeroFreeHalfPlane.HpIndepTheory.inlInr_39 α (some (.inl b))))
          (fun ω j => (U j ω, Yv j ω) : MixedSampleSpace → ∀ j : {β // β ≠ α}, expIdentity w.D (hLogBound_2 j) × expIdentity w.D (qYImpl j)) := by
      rintro ⟨k, h1, h2⟩ ω ω' h
      rcases k with β | β
      · have hNeInProof : β ≠ α := fun e => h1 (by rw [e])
        obtain ⟨e1, e2⟩ := hrestImpl ω ω' h ⟨β, hNeInProof⟩
        have e1' : U β ω = U β ω' := e1
        have e2' : Yv β ω = Yv β ω' := e2
        show ZeroFreeHalfPlane.Field.QuantitativeImpl.HpIndepTheory.submoduleZMod_59 w lab π A U Yv (.inl β) ω =
          ZeroFreeHalfPlane.Field.QuantitativeImpl.HpIndepTheory.submoduleZMod_59 w lab π A U Yv (.inl β) ω'
        by_cases hSubringMembership_2 : β ∈ A
        · simp only [ZeroFreeHalfPlane.Field.QuantitativeImpl.HpIndepTheory.submoduleZMod_59, hSubringMembership_2, ↓reduceIte, PairMemDomUpperData.submoduleSubfieldZMod, PairMemDomUpperData.submoduleInProof_5, e1', e2']
        · simp only [ZeroFreeHalfPlane.Field.QuantitativeImpl.HpIndepTheory.submoduleZMod_59, hSubringMembership_2, ↓reduceIte]
          exact e1'
      · have hNeInProof : β ≠ α := fun e => h2 (by rw [e])
        exact (hrestImpl ω ω' h ⟨β, hNeInProof⟩).2
    have hEb : ∀ P' ∈ sc.ω.S, ∃ E : ({k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α} ⊕ Unit) × (L ≃ₐ[ℚ] L) → MixedSampleSpace →
        ZMod ((P' : ℕ) ^ sc.n), w.ScCondition P' sc.n (sc.τ / 4) E (fun γ => w.submoduleInProof_5 1
          (ZeroFreeHalfPlane.Field.QuantitativeImpl.HpIndepTheory.submoduleZMod_59 w lab π A U Yv (ZeroFreeHalfPlane.HpIndepTheory.inlInr_39 α (some γ)))) := by
      intro P' hP'
      obtain ⟨E, hMonoIdentity_2⟩ := hE A P' hP'
      obtain ⟨squarefreeInProof_10, hMaxEqBy⟩ := hMonoIdentity_2
      refine ⟨fun t => E (ZeroFreeHalfPlane.HpIndepTheory.inlInr_39 α (some t.1), t.2), ?_⟩
      unfold PairMemDomUpperData.ScCondition
      letI : DecidableEq (L ≃ₐ[ℚ] L) := fun a b => Classical.propDecidable (a = b)
      letI : DecidableEq (σ ⊕ σ) := fun a b => Classical.propDecidable (a = b)
      letI : DecidableEq ({k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α} ⊕ Unit) := fun a b => Classical.propDecidable (a = b)
      have hinj : Function.Injective (fun t : ({k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α} ⊕ Unit) × (L ≃ₐ[ℚ] L) =>
          (ZeroFreeHalfPlane.HpIndepTheory.inlInr_39 α (some t.1), t.2)) := by
        rintro ⟨γ, τ₁⟩ ⟨γ', τ₂⟩ h
        simp only [Prod.mk.injEq] at h
        obtain ⟨h1, h2⟩ := h
        have := Option.some_injective _ ((ZeroFreeHalfPlane.HpIndepTheory.inlInr_39 α).injective h1)
        rw [this, h2]
      have hU' := IsUniformLocal.reindexImpl squarefreeInProof_10 hinj
      refine ⟨by convert hU' using 1, fun γ τ' => ?_⟩
      have h := hMaxEqBy (ZeroFreeHalfPlane.HpIndepTheory.inlInr_39 α (some γ)) τ'
      rw [hVc A] at h
      exact h
    have hx0 := ZeroFreeHalfPlane.Field.QuantitativeImpl.HpIndepTheory.monoLeRflGt w sc (ZeroFreeHalfPlane.HpIndepTheory.inlInr_39 α)
      (fun t => (MeasurableZeroPropDecidableTheory.measurableConditionLeOne_8 sc.n g lab hb t).1) (hx A)
    have hx1 := ZeroFreeHalfPlane.Field.QuantitativeImpl.HpIndepTheory.monoLeRflGt w sc (ZeroFreeHalfPlane.HpIndepTheory.inlInr_39 α)
      (fun t => (MeasurableZeroPropDecidableTheory.measurableConditionLeOne_8 sc.n g lab hb t).1) (hx (insert α A))
    have hV0 : V A (.inl α) = w.submoduleInProof_5 1 (U α) := by rw [hVl]; simp only [hMulEqSubMem_2, ↓reduceIte]
    have hV1 : V (insert α A) (.inl α) = w.submoduleInProof_5 1 (w.submoduleSubfieldZMod lab (U α) fun o => -(π * w.submoduleInProof_5 lab (Yv α) o)) := by
      rw [hVl]; simp only [Finset.mem_insert_self, ↓reduceIte]
    have hLocEqBy_4 : Loc (V A (.inl α)) := by
      rw [hV0]; exact Loc.comp hXIdentity_5.1 (fun z : expIdentity w.D (hLogBound_2 α) => lieLeNorm (w.linearIndependentMemSubmodule 1) z)
    have hLocEqBy : Loc (V (insert α A) (.inl α)) := by
      rw [hV1]
      exact Loc.comp hHouse_4.1 (fun z : expIdentity w.D (hLogBound_2 α) × expIdentity w.D (qYImpl α) =>
        lieLeNorm (w.linearIndependentMemSubmodule 1) (expIdentity_3 (w.linearIndependentMemSubmodule lab) z.1 (-(π * lieLeNorm (w.linearIndependentMemSubmodule lab) z.2))))
    have hp0 : eventProbability (fun o => V A (.inl α) o ≠ w.submoduleInProof_5 1 (U α) o + (0 : 𝓞 L) * w.submoduleInProof_5 1 (Yv α) o) ≤ sc.τ / 4 := by
      have : eventProbability (fun o => V A (.inl α) o ≠ w.submoduleInProof_5 1 (U α) o + (0 : 𝓞 L) * w.submoduleInProof_5 1 (Yv α) o) = 0 := by
        simp [hV0, eventProbability]
      rw [this]; linarith [sc.valuePos_2]
    have hp1 : eventProbability (fun o => V (insert α A) (.inl α) o ≠
        w.submoduleInProof_5 1 (U α) o + (lab⁻¹ • (-π)) * w.submoduleInProof_5 1 (Yv α) o) ≤ sc.τ / 4 := by
      rw [hV1]; exact ZeroFreeHalfPlane.Field.QuantitativeImpl.HpIndepTheory.zModBound_4 w lab hHouse_4 π (hAevalEqMapSub α)
    have hu0 : p.1.ι (lab • (0 : 𝓞 L)) = 0 := by rw [_root_.smul_zero, map_zero]
    have hu1 : p.1.ι (lab • (lab⁻¹ • (-π))) = 0 := by rw [_root_.smul_inv_smul, map_neg, hπ, neg_zero]
    have hAlgebraMapNeZero : Real.log (1 + NumberField.house ((0 : 𝓞 L) : L)) ≤ sc.T := by
      have h0 : (0 : ℝ) ≤ sc.T := by linarith
      simpa [MeasurableZeroPropDecidableTheory.numberFieldEqZero_2] using h0
    have hl1Impl : Real.log (1 + NumberField.house ((lab⁻¹ • (-π) : 𝓞 L) : L)) ≤ sc.T := by
      have h1 := MeasurableZeroPropDecidableTheory.numberFieldBound_7 lab⁻¹ (-π)
      rw [show ((-π : 𝓞 L) : L) = -(π : L) from rfl, MeasurableZeroPropDecidableTheory.numberFieldIdentity_2] at h1
      have h2 := NumberField.house_nonneg ((lab⁻¹ • (-π) : 𝓞 L) : L)
      have h3 := Real.log_le_sub_one_of_pos
        (show (0 : ℝ) < 1 + NumberField.house ((lab⁻¹ • (-π) : 𝓞 L) : L) by linarith)
      linarith
    have hInlGt_2 : (fun o : Option ({k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α} ⊕ Unit) =>
        V A (ZeroFreeHalfPlane.HpIndepTheory.inlInr_39 α o)) = fun o => o.elim (V A (.inl α)) fun β => w.submoduleInProof_5 1
          (ZeroFreeHalfPlane.Field.QuantitativeImpl.HpIndepTheory.submoduleZMod_59 w lab π A U Yv (ZeroFreeHalfPlane.HpIndepTheory.inlInr_39 α (some β))) := by
      funext o
      rcases o with _ | β
      · rfl
      · exact hVc A _
    have hInlIdentity_20 : (fun o : Option ({k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α} ⊕ Unit) =>
        V (insert α A) (ZeroFreeHalfPlane.HpIndepTheory.inlInr_39 α o)) = fun o => o.elim (V (insert α A) (.inl α)) fun β =>
          w.submoduleInProof_5 1 (ZeroFreeHalfPlane.Field.QuantitativeImpl.HpIndepTheory.submoduleZMod_59 w lab π A U Yv (ZeroFreeHalfPlane.HpIndepTheory.inlInr_39 α (some β))) := by
      funext o
      rcases o with _ | β
      · rfl
      · rw [Option.elim_some, hInsertIdentity A α _ ?_, hVc]
        rcases β with ⟨k, h1, h2⟩ | u
        · exact h1
        · simp [ZeroFreeHalfPlane.HpIndepTheory.inlInr_39]
    rw [hInlGt_2] at hx0
    rw [hInlIdentity_20] at hx1
    haveI : ∀ β : {k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α} ⊕ Unit,
        NeZero (ZeroFreeHalfPlane.HpIndepTheory.elimInProof_30 hLogBound_2 qYImpl (ZeroFreeHalfPlane.HpIndepTheory.inlInr_39 α (some β))) := fun β => hQc _
    let divisorsImage : NeZeroAlgebraicNumbersNoneData w sc g c {k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α} Unit
        (∀ j : {β // β ≠ α}, expIdentity w.D (hLogBound_2 j) × expIdentity w.D (qYImpl j)) (expIdentity w.D (qYImpl α)) (hLogBound_2 α)
        (fun β => ZeroFreeHalfPlane.HpIndepTheory.elimInProof_30 hLogBound_2 qYImpl (ZeroFreeHalfPlane.HpIndepTheory.inlInr_39 α (some β))) :=
      { j := ()
        τ := lab
        card := hcard
        a := fun t => mulSemiringActionInProof lab st (ZeroFreeHalfPlane.HpIndepTheory.inlInr_39 α t.1, t.2)
        of_applyInProof := fun t => (MeasurableZeroPropDecidableTheory.measurableConditionLeOne_8 sc.n g lab hb _).1
        lamCondition := fun t => (MeasurableZeroPropDecidableTheory.measurableConditionLeOne_8 sc.n g lab hb _).2.1
        le_one := fun t => (MeasurableZeroPropDecidableTheory.measurableConditionLeOne_8 sc.n g lab hb _).2.2
        matrixInProof_19 := g.β * sc.T
        hMatrixBound_3 := le_mul_of_one_le_right hβ.le coefficientNormInProof
        hMatrixLePow := mul_le_mul_of_nonneg_left (by nlinarith) hβ.le
        int := fun m μ => by
          simp only [MeasurableZeroPropDecidableTheory.houseEq]
          exact ZeroFreeHalfPlane.HpIndepTheory.matrixBound_33 g (S α) (hi α) (s α) p.1.P (hs0 α) hMulIdentity_69 m μ
        completionIdentity := fun m μ hd => by
          simp only [MeasurableZeroPropDecidableTheory.houseEq] at hd ⊢
          exact (hdiff m μ hd).2
        eq := fun τ' hτ' => by simp only [MeasurableZeroPropDecidableTheory.valueEqZero_510 hτ']
        X := U α
        T₀ := fun ω j => (U j ω, Yv j ω)
        T₁ := Yv α
        hCardLeExp := cardInProof_129
        hCardLeExp_2 := cardInProof_131
        valuationIdentity_2 := hNormLeExp
        U := fun β => ZeroFreeHalfPlane.Field.QuantitativeImpl.HpIndepTheory.submoduleZMod_59 w lab π A U Yv (ZeroFreeHalfPlane.HpIndepTheory.inlInr_39 α (some β))
        noneInProof := fun β => hUc _
        inlInProof_10 := hF₀
        inrInProof_3 := fun _ => ExportDependsOnTheory.submoduleInjectiveSubmodule _
        hPowLeAlgebraicNumbers := fun β => hQb _
        submoduleZMod_29 := hEb
        hAlgebraicNumbersLeCard := ⟨hLogLeU α, (hLogEqMulNonneg α).1⟩ }
    have sizesInProof_7 : divisorsImage.AddMonoidAlgebraCondition lo hi' := by
      intro m μ hd
      simp only [divisorsImage, MeasurableZeroPropDecidableTheory.houseEq] at hd
      exact (hdiff m μ hd).1
    exact (Exists.choose_spec hS) w sc g hR _ Unit _ _ (hLogBound_2 α) _ divisorsImage p hP lo hi' hlo hLoLeHi_2 hhi infinitePlaceInProof_41 sizesInProof_7 0 (lab⁻¹ • (-π)) hu0 hu1
      hAlgebraMapNeZero hl1Impl (V A (.inl α)) (V (insert α A) (.inl α)) hLocEqBy_4 hLocEqBy hp0 hp1 (x A) (x (insert α A)) hx0 hx1
  have chain : ∀ B : Finset σ, dist ((w.surjectiveIffValuation p).isUnitIffEval ((g.β * sc.T).toNNReal • x ∅))
      ((w.surjectiveIffValuation p).isUnitIffEval ((g.β * sc.T).toNNReal • x B)) ≤ B.card * (g.β / sc.T) := by
    intro B
    induction B using Finset.induction_on with
    | empty => simp
    | insert α A hα ih =>
      calc _ ≤ dist ((w.surjectiveIffValuation p).isUnitIffEval ((g.β * sc.T).toNNReal • x ∅)) ((w.surjectiveIffValuation p).isUnitIffEval ((g.β * sc.T).toNNReal • x A)) +
            dist ((w.surjectiveIffValuation p).isUnitIffEval ((g.β * sc.T).toNNReal • x A))
              ((w.surjectiveIffValuation p).isUnitIffEval ((g.β * sc.T).toNNReal • x (insert α A))) := dist_triangle _ _ _
        _ ≤ A.card * (g.β / sc.T) + g.β / sc.T := add_le_add ih (step A α hα)
        _ = (insert α A).card * (g.β / sc.T) := by
          rw [Finset.card_insert_of_notMem hα]; push_cast; ring
  simpa using chain Finset.univ

end ZeroFreeHalfPlane.Field.QuantitativeImpl
