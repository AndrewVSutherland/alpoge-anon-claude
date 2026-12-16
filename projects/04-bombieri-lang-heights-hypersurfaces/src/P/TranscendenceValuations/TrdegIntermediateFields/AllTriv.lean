import P.TranscendenceValuations.TrdegIntermediateFields.RatFuncTrdeg
import P.TranscendenceValuations.DerivativeValuationBounds.TrdegMid
import P.TranscendenceValuations.TrdegIntermediateFields.IrreducibleIffUniformizerIsDiscreteValuationRing
set_option autoImplicit false

noncomputable section
namespace UniformPoints.TrivExistsAndLeftTheory.C
open IntermediateField Set UniformBounds UniformPoints.C
open DynamicalSetting (AlgebraicClosureCarrier)
variable {k K : Type} [Field k] [CharZero k] [Field K] [Algebra k K] {n w m : ℕ} {z : Fin n → K} {D : Fin n → Derivation k K K} {μ : ValuationSubring K → ℕ}

theorem monoPowLePowLeft {U V : Set K} (h : U ⊆ V) (a : AdjoinDerivationCondition k U) : AdjoinDerivationCondition k V := AdjoinMapTopUniqueTheory.submoduleMemSubring one_ne_zero (fun g q => (one_mul g).symm ▸ h q) a

theorem mid (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) (uniformPoints_9 : UniformPoints.C.SubmoduleSubalgebraCondition_2) (canonicalHeights_17 : UniformPoints.C.LogFinrankCondition) (all : UniformPoints.C.ModelSpecCondition_3) (uniformPoints_44 : UniformPoints.C.CardSubmoduleCondition_4) [Algebra AlgebraicClosureCarrier k] (isHomogeneousIdentity : subringInProof_4 z D) (aMemIntermediateField : NumberFieldHeightOneSpectrum k K) (p : ∀ O, 0 < μ O)
    (lw : Lw D μ w) (hm : 2 ^ 2 ^ (n + 12) ≤ m) : AdjoinDerivationCondition k (submoduleInProof_30 D μ m : Set K) := by
  obtain ⟨finsuppStrictBound, y, g, ty, g0Impl, h⟩ := lw
  obtain ⟨k₁, K₁, A, fr, f₁, f₂, hCardIdentity_189⟩ := cardIdentity AlgebraicClosureCarrier isHomogeneousIdentity.fg aMemIntermediateField (((finite_range z).union (finite_range y)).insert g)
  have := zeroLocusGt AlgebraicClosureCarrier k₁
  obtain ⟨z₁, rfl⟩ : ∃ z₁ : Fin n → K₁, K₁.val ∘ z₁ = z := ⟨fun i => ⟨z i, A _ (.inr (.inl ⟨i, rfl⟩))⟩, rfl⟩
  obtain ⟨y₁, rfl⟩ : ∃ y₁ : Fin n → K₁, K₁.val ∘ y₁ = y := ⟨fun i => ⟨y i, A _ (.inr (.inr ⟨i, rfl⟩))⟩, rfl⟩
  obtain ⟨g₁, rfl⟩ : ∃ g₁ : K₁, K₁.val g₁ = g := ⟨⟨g, A _ (.inl rfl)⟩, rfl⟩
  obtain ⟨D₁, hAll, -⟩ := (vEqZero k₁ K₁ f₂ (Fin n) z₁ ((trdegEqCardinal fr z₁).2 isHomogeneousIdentity.tb)).1
  obtain ⟨b, b0Impl, b1Impl⟩ : ∃ b : Option (Fin n) → K₁, b none = g₁ * 1 ∧ ∀ i, b (some i) = g₁ * y₁ i := ⟨fun o => g₁ * o.elim 1 y₁, rfl, fun _ => rfl⟩
  obtain ⟨kl, up⟩ := (canonicalHeights_17 k₁ k K K₁ K₁.val hCardIdentity_189 fr (Fin n) z₁ D₁ D hAll isHomogeneousIdentity).2 _ b μ w finsuppStrictBound p (by
    rintro (_ | i)
    · rw [b0Impl, map_mul, map_one]
      exact h 1 (.inl rfl)
    · rw [b1Impl, map_mul]
      exact h _ (.inr ⟨i, rfl⟩))
  obtain ⟨singleMembership, mem⟩ := (uniformPoints_9 k₁ K₁ f₂ (Fin n) z₁ D₁ hAll).2.1 _ b w finsuppStrictBound
  have p₁ : ∀ O, 0 < submoduleInProof_8 D₁ w b O := fun O => one_pos.trans_le (le_max_left _ _)
  obtain ⟨l, linearIndependentInProof_56, hAllElim⟩ := all n k₁ K₁ f₂ (Fin n) z₁ D₁ hAll _ w f₁ False.elim (Fintype.card_fin n) p₁ singleMembership ⟨finsuppStrictBound, y₁, g₁, (trdegEqCardinal fr y₁).2 ty, fun e => g0Impl (by rw [e, map_zero]), by
    rintro _ (rfl | ⟨i, rfl⟩)
    · exact b0Impl ▸ mem kl none
    · exact b1Impl i ▸ mem kl (some i)⟩
  refine monoPowLePowLeft (Submodule.span_le.2 ?_) (AdjoinMapTopUniqueTheory.up K₁.val fr.1 (uniformPoints_44 k₁ K₁ f₂ (Fin n) z₁ D₁ hAll _ l f₁ p₁ hAllElim m (by rw [Fintype.card_fin]; exact ackBound n _ m l rfl linearIndependentInProof_56 hm)))
  rintro _ ⟨a, q, rfl⟩
  exact up m a q

theorem top (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) (evalEqSum : UniformBounds.MatrixLogAddSubgroupCondition) (uniformPoints_9 : UniformPoints.C.SubmoduleSubalgebraCondition_2) (canonicalHeights_17 : UniformPoints.C.LogFinrankCondition) (all : UniformPoints.C.ModelSpecCondition_3) (uniformPoints_44 : UniformPoints.C.CardSubmoduleCondition_4) (isHomogeneousIdentity : subringInProof_4 z D) (aMemIntermediateField : NumberFieldHeightOneSpectrum k K) (p : ∀ O, 0 < μ O)
    (singleMembership : AddSubgroupEncardCondition k μ) (lw : Lw D μ w) (hm : 2 ^ 2 ^ (n + 12) ≤ m) : AdjoinDerivationCondition k (submoduleInProof_30 D μ m : Set K) := by
  obtain ⟨finsuppStrictBound, y, G, ty, EvalEvalCondition, hG⟩ := lw
  obtain ⟨F, _, _, ⟨_⟩⟩ : ∃ (F : Type) (_ : Field F) (_ : Algebra k F), Nonempty (Algebra AlgebraicClosureCarrier F) := by
    have : Algebra.IsAlgebraic ℚ AlgebraicClosureCarrier := AlgebraicClosure.isAlgebraic ℚ
    exact ⟨AlgebraicClosure k, inferInstance, inferInstance, ⟨(IsAlgClosed.lift : AlgebraicClosureCarrier →ₐ[ℚ] AlgebraicClosure k).toRingHom.toAlgebra⟩⟩
  have := zeroLocusGt k F
  obtain ⟨L, _, _, _, _, j, fr⟩ := evalEqSum.2 k K isHomogeneousIdentity.fg F
  obtain ⟨D', hUniformBoundsEqBy, -⟩ := (vEqZero F L (InjectiveOfLinearIndependentIsTheory.intermediateFieldInProof_20 j fr.1 isHomogeneousIdentity.fg) (Fin n) _ ((trdegEqCardinal fr z).1 isHomogeneousIdentity.tb)).1
  obtain ⟨ν, p', u⟩ : ∃ ν : ValuationSubring L → ℕ, (∀ O, 0 < ν O) ∧ ∀ m, submoduleInProof_30 D' ν m = Submodule.span F (j '' submoduleInProof_30 D μ m) :=
    ⟨pull μ j.toRingHom, fun O => by
      unfold pull
      split_ifs
      exacts [one_pos, p _], fun m => (canonicalHeights_17 k F L K j aMemIntermediateField fr (Fin n) z D D' isHomogeneousIdentity hUniformBoundsEqBy).1 μ m singleMembership⟩
  have t := mid (w := w) vEqZero uniformPoints_9 canonicalHeights_17 all uniformPoints_44 hUniformBoundsEqBy (evalEqSum.1 k F L K j isHomogeneousIdentity.fg aMemIntermediateField fr).1 p' ⟨finsuppStrictBound, j ∘ y, j G, (trdegEqCardinal fr y).1 ty, (map_ne_zero j).2 EvalEvalCondition, by
      rw [u]
      rintro _ (rfl | ⟨i, rfl⟩)
      · exact Submodule.subset_span ⟨_, hG 1 (.inl rfl), by rw [mul_one, mul_one]⟩
      · exact Submodule.subset_span ⟨_, hG _ (.inr ⟨i, rfl⟩), map_mul j G (y i)⟩⟩ hm
  rw [u] at t
  exact AdjoinMapTopUniqueTheory.transitionMapImpl j (evalEqSum.1 k F L K j isHomogeneousIdentity.fg aMemIntermediateField fr).2.1 t

attribute [local irreducible] submoduleInProof_30
theorem zModIff (uniformPoints_9 : UniformPoints.C.SubmoduleSubalgebraCondition_2) (isHomogeneousIdentity : subringInProof_4 z D) {g : K} : g ∈ submoduleInProof_30 D μ m ↔ subalgebraInProof_8 D μ m (fun _ => 1) g := ((uniformPoints_9 k K isHomogeneousIdentity.fg (Fin n) z D isHomogeneousIdentity).1 μ m).1 g

theorem totalDegreeEqAeval (uniformPoints_9 : UniformPoints.C.SubmoduleSubalgebraCondition_2) (isHomogeneousIdentity : subringInProof_4 z D) : UniformPoints.IsTranscendenceBasisAtTopTheory.insertDistinct_2 D μ m = adjoin k {a | ∃ g ∈ submoduleInProof_30 D μ m, ∃ g' ∈ submoduleInProof_30 D μ m, a = g / g'} := by
  simp only [UniformPoints.IsTranscendenceBasisAtTopTheory.insertDistinct_2, freeAlgebraLePow, zModIff uniformPoints_9 isHomogeneousIdentity, exists_and_left]

theorem subalgebraGtMul (uniformBounds_4 : UniformBounds.SubmoduleSubalgebraCondition) (isHomogeneousIdentity : subringInProof_4 z D) {a b : K} (p : subalgebraInProof_8 D μ 0 (fun _ => 1) a) (q : subalgebraInProof_8 D μ 0 (fun _ => 1) b) : subalgebraInProof_8 D μ 0 (fun _ => 1) (a * b) := by
  have := ((uniformBounds_4 k K isHomogeneousIdentity.fg (Fin n) z D isHomogeneousIdentity μ 0 fun _ => 1).2.2 a p).1 0 (fun _ => 1) b q
  rw [add_zero] at this
  exact fun O o π u => (this O o π u).mono (mul_one 1).le

theorem polynomialIdentity (subMembership : UniformBounds.SubringSubCondition) (uniformBounds_4 : UniformBounds.SubmoduleSubalgebraCondition) (uniformPoints_9 : UniformPoints.C.SubmoduleSubalgebraCondition_2) (isHomogeneousIdentity : subringInProof_4 z D) {T : Finset K} (hT : ∀ O, (∀ t ∈ T, t ∈ O) → μ O = 1) (lw : Lw D μ w) :
    ∃ ν v, (∀ O, 0 < ν O) ∧ AddSubgroupEncardCondition k ν ∧ Lw D ν v ∧ ∀ m, submoduleInProof_30 D ν m ≤ submoduleInProof_30 D μ m := by
  obtain ⟨analyticAtInProof, y, g, ty, g0Impl, h⟩ := lw
  obtain ⟨v, finsuppStrictBound, G, EvalEvalCondition, hG⟩ := aevalEqU uniformBounds_4 subMembership isHomogeneousIdentity hT analyticAtInProof ty g0Impl fun a q => (zModIff uniformPoints_9 isHomogeneousIdentity).1 (h a q)
  obtain ⟨ν, hEquiv_2⟩ : ∃ ν : ValuationSubring K → ℕ, (fun O => if μ O = 0 then v else μ O) = ν := ⟨_, rfl⟩
  have k1Impl : ∀ O, 0 < ν O ∧ (μ O = 0 ∨ ν O = μ O) := fun O => by
    rw [← hEquiv_2]
    beta_reduce
    split_ifs with c
    exacts [⟨finsuppStrictBound, .inl c⟩, ⟨Nat.pos_of_ne_zero c, .inr rfl⟩]
  rw [hEquiv_2] at hG
  exact ⟨ν, v, fun O => (k1Impl O).1, ⟨T, fun O _ c => ((k1Impl O).2.resolve_left ((hT O c).trans_ne one_ne_zero)).trans (hT O c)⟩, ⟨finsuppStrictBound, y, G, ty, EvalEvalCondition, fun a q => (zModIff uniformPoints_9 isHomogeneousIdentity).2 (hG a q)⟩,
    fun m a q => (zModIff uniformPoints_9 isHomogeneousIdentity).2 (((uniformBounds_4 k K isHomogeneousIdentity.fg (Fin n) z D isHomogeneousIdentity ν m fun _ => 1).2.2 a ((zModIff uniformPoints_9 isHomogeneousIdentity).1 q)).2.1 (fun _ => 1) μ
      fun O => ⟨le_rfl, (k1Impl O).2.imp_right fun c => ⟨(k1Impl O).1, c.le⟩⟩)⟩

theorem low (uniformBounds_4 : UniformBounds.SubmoduleSubalgebraCondition) (uniformPoints_9 : UniformPoints.C.SubmoduleSubalgebraCondition_2) (isHomogeneousIdentity : subringInProof_4 z D) (aMemIntermediateField : NumberFieldHeightOneSpectrum k K) (singleMembership : AddSubgroupEncardCondition k μ) (al : Algebra.IsAlgebraic (UniformPoints.IsTranscendenceBasisAtTopTheory.insertDistinct_2 D μ w) K) :
    Lw D μ w ∨ ∀ E : IntermediateField k K, E = ⊤ := by
  rw [totalDegreeEqAeval uniformPoints_9 isHomogeneousIdentity] at al
  obtain ⟨-, a, -, c⟩ := (uniformPoints_9 k K isHomogeneousIdentity.fg (Fin n) z D isHomogeneousIdentity).1 μ w
  rcases w.eq_zero_or_pos with rfl | analyticAtInProof
  · exact .inr (triv aMemIntermediateField al (.inr ⟨a singleMembership, fun a p b q => (zModIff uniformPoints_9 isHomogeneousIdentity).2 (subalgebraGtMul uniformBounds_4 isHomogeneousIdentity ((zModIff uniformPoints_9 isHomogeneousIdentity).1 p) ((zModIff uniformPoints_9 isHomogeneousIdentity).1 q))⟩))
  · exact (Classical.em (submoduleInProof_30 D μ w = ⊥)).elim (fun n0 => .inr (triv aMemIntermediateField al (.inl n0))) fun n0 => .inl (c analyticAtInProof n0 al)

theorem coeffNeZero_8 (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) (subMembership : UniformBounds.SubringSubCondition) (evalEqSum : UniformBounds.MatrixLogAddSubgroupCondition) (uniformBounds_4 : UniformBounds.SubmoduleSubalgebraCondition) (uniformPoints_9 : UniformPoints.C.SubmoduleSubalgebraCondition_2) (canonicalHeights_17 : UniformPoints.C.LogFinrankCondition) (all : UniformPoints.C.ModelSpecCondition_3) (uniformPoints_44 : UniformPoints.C.CardSubmoduleCondition_4) (isHomogeneousIdentity : subringInProof_4 z D) (aMemIntermediateField : NumberFieldHeightOneSpectrum k K)
    {T : Finset K} (hT : ∀ O, (∀ t ∈ T, t ∈ O) → μ O = 1) (al : Algebra.IsAlgebraic (UniformPoints.IsTranscendenceBasisAtTopTheory.insertDistinct_2 D μ w) K) (hm : 2 ^ 2 ^ (n + 12) ≤ m) : UniformPoints.IsTranscendenceBasisAtTopTheory.insertDistinct_2 D μ m = ⊤ := by
  rcases low uniformBounds_4 uniformPoints_9 isHomogeneousIdentity aMemIntermediateField ⟨T, fun O _ => hT O⟩ al with lw | t
  · obtain ⟨ν, v, a, b, c, d⟩ := polynomialIdentity subMembership uniformBounds_4 uniformPoints_9 isHomogeneousIdentity hT lw
    have g := monoPowLePowLeft (SetLike.coe_subset_coe.2 (d m)) (top vEqZero evalEqSum uniformPoints_9 canonicalHeights_17 all uniformPoints_44 isHomogeneousIdentity aMemIntermediateField a b c hm)
    rw [totalDegreeEqAeval uniformPoints_9 isHomogeneousIdentity]
    simpa only [AdjoinDerivationCondition, SetLike.mem_coe] using g
  · exact t _

omit [CharZero k] in
theorem fieldIdentity (fg : (⊤ : IntermediateField k K).FG) (tendstoGtAtTop_2 : IsTranscendenceBasis k z) (du : (Matrix.of fun i j => D i (z j)) = 1) : subringInProof_4 z D :=
  ⟨fg, tendstoGtAtTop_2, fun a b => by rw [← Matrix.one_apply, ← du, Matrix.of_apply]⟩

theorem evalEqSuccAbove (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) (subMembership : UniformBounds.SubringSubCondition) (evalEqSum : UniformBounds.MatrixLogAddSubgroupCondition) (uniformBounds_4 : UniformBounds.SubmoduleSubalgebraCondition) (uniformPoints_9 : UniformPoints.C.SubmoduleSubalgebraCondition_2) (canonicalHeights_17 : UniformPoints.C.LogFinrankCondition) (all : UniformPoints.C.ModelSpecCondition_3) (uniformPoints_44 : UniformPoints.C.CardSubmoduleCondition_4) : UniformPoints.C.CountGeneralPositionCondition := by
  intro n k K _ _ _ _ z D fg aMemIntermediateField tendstoGtAtTop_2 du μ T hT hl m hm
  obtain ⟨l, al⟩ := hl
  refine coeffNeZero_8 vEqZero subMembership evalEqSum uniformBounds_4 uniformPoints_9 canonicalHeights_17 all uniformPoints_44 (fieldIdentity fg tendstoGtAtTop_2 du) aMemIntermediateField hT al (le_of_eq_of_le ?_ (ge_iff_le.1 hm))
  with_reducible_and_instances rfl

end UniformPoints.TrivExistsAndLeftTheory.C
