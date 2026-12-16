import P.SpecialClosureComplexity.AdicCongruenceSubgroups.LaMulVecLin
import P.SpecialClosureComplexity.AdicRootDecompositions.FullCondition

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open PureShimuraBounds.X
set_option autoImplicit false
noncomputable section
namespace PureShimura.AdicIndexBounds.SubmoduleMvPolynomialCondition
open Matrix Finset genSubgroupEquiv CoeffConstantZeroCondition
open L (MvPolynomialIsHomogeneousCondition mulVecDotProductEq matrixMapSmulEq traceIdentityTraceMulCommEq)
open LinearMap (range)
variable {n n' : ℕ} {L : LieLattice n} (L' : LieLattice n') {K : Type} [Field K] (v : Val K) {T Q : Submodule K (MatrixMvPolynomialCondition n K)} (R : MemLineSpanInclData L T)
  (e : FlipCondition n K) (ψ : Matrix (Fin n') (Fin n) K) (B S : ℝ) {x y : MatrixMvPolynomialCondition n K} {k : Fin R.m} {s : ℝ} {g : GL (Fin n) K}
variable {L' v R e ψ B S}
variable [CharZero K]
variable (h : subgroupInProof_4 L' v R e ψ B S)
include h
omit h
set_option maxHeartbeats 600000 in
theorem genIdentityLeOfAddRightLe [PureShimuraBounds.T.Sc] (idealSpan_3 : ContinuousFderivCondition) (genIdentity : PureShimura.AdicIndexBounds.T.ExpLieCondition) (fa : PureShimura.AdicIndexBounds.T.subalgebraInProof_13) (un : PureShimura.AdicIndexBounds.T.MvPolynomialSubringCondition_4) (xIdentity_6 : PureShimura.AdicIndexBounds.T.MvPolynomialSubgroupCondition_2) : PureShimura.AdicIndexBounds.T.MvPolynomialLinearMapCondition := by
  intro n n'
  obtain ⟨c₀, genIdentity⟩ := genIdentity n n'
  refine ⟨c₀ + n * n + 3 ^ (n + n + 1), fun c hc => ?_⟩
  have h3 := Nat.le_of_add_right_le hc
  replace hc := Nat.le_of_add_left_le hc
  obtain ⟨C₃, genIdentity⟩ := genIdentity c (by omega)
  obtain ⟨C₁, fa⟩ := fa c
  obtain ⟨C₂, un⟩ := un c
  obtain ⟨_, xIdentity_6⟩ := xIdentity_6 c
  refine ⟨(C₃ + 1) * ((C₁ + 2 * C₂ + 2) * 3 ^ (n + n + 1)), fun L L' K _ _ T T' R R' v b e e' ψ pd i j l => ?_⟩
  obtain ⟨b0Impl, d, ok⟩ := b1Impl pd.ok.1
  replace ok := ok C₃
  have addBound_13 : b ≤ b ^ (C₃ + 1) := le_self_pow₀ b0Impl C₃.succ_ne_zero
  have boundedDegreeMvPolynomial_6 : b ^ C₃ ≤ b ^ (C₃ + 1) := pow_le_pow_right₀ b0Impl C₃.le_succ
  rw [pow_mul] at l ⊢
  generalize b ^ (C₃ + 1) = B at *
  have B1Impl := b0Impl.trans addBound_13
  have finrankEqSubmodule : ∀ {k k'}, k ≤ k' → B ^ k ≤ B ^ k' := pow_le_pow_right₀ B1Impl
  obtain ⟨s, s0, hs⟩ : ∃ s, 0 ≤ s ∧ s ^ 3 ^ (n + n + 1) = v.ν (ψ i j) :=
    ⟨_, by positivity, Real.rpow_inv_natCast_pow (v.ν.nonneg _) (by positivity)⟩
  have BsImpl : B ^ (C₁ + 2 * C₂ + 2) < s := lt_of_pow_lt_pow_left₀ _ s0 (by rwa [hs, ← pow_mul])
  have s1 := ((one_le_pow₀ B1Impl).trans_lt BsImpl).le
  obtain ⟨k, kl, gp⟩ := completionIdentity (Sum.elim (fun k => dNotMemAdjoin v (ψ *ᵥ R.z k) / dNotMemAdjoin v (R.z k)) fun k => dNotMemAdjoin v (ψ *ᵥ R'.z k) / dNotMemAdjoin v (R'.z k)) s1
  have NumberFieldIndepConditionCondition : (s ^ 3 ^ k) ^ 3 ≤ v.ν (ψ i j) := by
    rw [← hs, ← pow_mul, ← pow_succ]
    have := CoeffConstantZeroCondition.card R; have := CoeffConstantZeroCondition.card R'
    simp only [Fintype.card_sum, Fintype.card_fin] at kl
    exact pow_le_pow_right₀ s1 (Nat.pow_le_pow_right three_pos (by omega))
  have modularFormEta : s ≤ s ^ 3 ^ k := le_self_pow₀ s1 (by positivity)
  generalize s ^ 3 ^ k = S at *
  replace BsImpl := BsImpl.trans_le modularFormEta
  have BSImpl : B < S := (le_self_pow₀ B1Impl (by omega)).trans_lt BsImpl
  have S1 := B1Impl.trans_lt BSImpl
  have smImpl := pd.psImpl.1.1
  have G : ∀ T T' (R : MemLineSpanInclData L T) (R' : MemLineSpanInclData L T'), RangeIsAlgClosedCondition L' R v R' c b e e' ψ → (∀ k, S < dNotMemAdjoin v (ψ *ᵥ R.z k) / dNotMemAdjoin v (R.z k) →
      S ^ 3 ≤ dNotMemAdjoin v (ψ *ᵥ R.z k) / dNotMemAdjoin v (R.z k)) → subgroupInProof_4 L' v R e ψ B S := fun T T' R R' pd gp => by
    have hy := (idealSpan_3 n n' L L' K T R e e' ψ d (b1Impl pd.ok.2).2.1 pd.psImpl.1 pd.psImpl.2.1).2.2
    have m : ∀ {m} (φ : Matrix (Fin m) (Fin n) K), R.subgroupInProof_3 v e φ (b ^ C₃) → R.subgroupInProof_3 v e φ B := fun φ a =>
      ⟨fun i w j k => (a.1 i w j k).trans boundedDegreeMvPolynomial_6, fun s t r p q => subringInProof_39 (a.2 s t r p q) (by gcongr)⟩
    have := genIdentity L L' K T T' R R' v b e e' ψ pd
    obtain ⟨x, q⟩ := Nat.dvd_factorial two_pos (show 2 ≤ 2 * c by have := ok.1; omega)
    refine ⟨⟨smImpl, pd.psImpl.2.1, ⟨hy.1, fun k => (hy.2 k).1⟩, fun k => (hy.2 k).2.2⟩, ⟨pd.psImpl.1.2.2.1, pd.psImpl.1.2.2.2.2⟩,
      ⟨m ψ this.1, m e this.2.1, fun k y s p q => subringInProof_39 (pd.valuationLePow.2.2.2.2.1 k y s p q) (by gcongr),
        fun k => valGtBound (pd.valuationLePow.2.2.1 k) addBound_13⟩, ⟨B1Impl, BSImpl, ok.2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩,
      fun k a => (le_div_iff₀ (valuePos_17 (R.continuousLinearMapProj k).1)).1 (gp k ((lt_div_iff₀ (valuePos_17 (R.continuousLinearMapProj k).1)).2 a))⟩
    rw [q, Nat.cast_mul, mul_assoc, map_mul, Nat.cast_ofNat]
    exact mul_le_of_le_one_right (v.ν.nonneg _) (WeilRestrictionEmbeddings.natAbsIsNonarchimedean ((isIntegral_natCast _).mul (.det fun _ _ => isIntegral_intCast _)))
  have h := G T T' R R' pd fun k => gp (.inl k)
  have h' := G T' T R' R ⟨pd.ok, ⟨pd.psImpl.1, pd.psImpl.2.2, pd.psImpl.2.1⟩, pd.valuationLePow.1, pd.valuationLePow.2.1, pd.valuationLePow.2.2.2.1, pd.valuationLePow.2.2.1, pd.valuationLePow.2.2.2.2.2,
    pd.valuationLePow.2.2.2.2.1⟩ fun k => gp (.inr k)
  have matrixInProof_62 : Zd L c (aaImpl v R ψ S) := WeilRestrictionEmbeddings.topUniqueBiSupMono inrFIff (by omega)
  have la := subringInProof_39 ((genIdentity L L' K T T' R R' v b e e' ψ pd).2.2 _ tMembership matrixInProof_62) boundedDegreeMvPolynomial_6
  have la' := subringInProof_39 la (le_self_pow₀ B1Impl (Nat.succ_ne_zero 1))
  replace xIdentity_6 := (xIdentity_6 n L K v b pd.ok.1).1
  have sub : Lie.Sub L (range e.mulVecLin) := fun x p y q => (rangeIff_2 smImpl).2 (colIdentity smImpl ((rangeIff_2 smImpl).1 p) ((rangeIff_2 smImpl).1 q))
  have zMod_34 := (rangeIff_2 smImpl).2 h.aevalEqSupport
  have r1 : S⁻¹ < 1 := inv_lt_one_of_one_lt₀ S1
  have dualInProof_5 : B ^ C₁ * (B / S) ^ 2 ≤ S⁻¹ := by
    rw [div_pow, ← mul_div_assoc, ← pow_add, div_le_iff₀ (by positivity), pow_two, inv_mul_cancel_left₀ (by positivity)]
    exact (finrankEqSubmodule (by omega)).trans BsImpl.le
  have U1Impl := (un n L K v _ ((b1Impl ok).2.2 1) _ _ S⁻¹ matrixInProof_62 la' sub zMod_34 (by positivity) (r1.le.trans (one_le_pow₀ B1Impl))).2
  have U2Impl := (un n L K v _ ((b1Impl ok).2.2 1) _ _ _ (topUniqueIcc matrixInProof_62) (fun k => (v.ν.map_neg _).trans_le (la' k)) sub (neg_mem zMod_34)
    (by positivity) le_rfl).1
  replace fa := fun Q => fa n L K v B ok _ _ _ (fun _ => Q) {0} matrixInProof_62 la sub zMod_34 (sq_nonneg _) (dualInProof_5.trans_lt r1) rfl
  clear genIdentity un G gp idealSpan_3
  obtain ⟨β, m⟩ : (U v R ψ S).Nonempty := by_contra fun o => by
    have := h.low (y := Pi.single j 1) (fun k m => (o ⟨k, m⟩).elim) one_pos.le (fun k => by rw [Pi.single_apply]; split_ifs <;> simp) i
    rw [mulVec_single_one, mul_one] at this
    exact (NumberFieldIndepConditionCondition.trans this).not_gt (by nlinarith [mul_pos (one_pos.trans S1) (one_pos.trans S1)])
  have w : ∀ u, subfieldInProof_2 L v c (range e.mulVecLin) (aaImpl v R ψ S) S⁻¹ u → ∀ y s, 0 ≤ s → subringInProof v s y → subringInProof v s (u.1 *ᵥ y) := fun u p y s q t => by
    simpa using ((valGtBound (U1Impl u p).2.1 (mul_inv_le_one_of_le₀ ((pow_mul B _ _).ge.trans ((finrankEqSubmodule (by omega)).trans BsImpl.le))
      (by positivity))).add matrixMatrix_2).inlIdentity t one_pos.le q
  have key : ∀ Q ≤ range e.mulVecLin, (∀ x ∈ Q, ∀ y ∈ Q, ad L K x *ᵥ y ∈ Q) → (∀ y ∈ Q, ∀ s, 0 ≤ s → subringInProof v s y →
      subringInProof v (S * (B * s)) (ψ *ᵥ y)) → Module.finrank K (P v R e ψ S) ≤ Module.finrank K Q →
      ∃ u ∈ subgroupInProof_42 L (range e.mulVecLin), (P v R e ψ S).map u.1.mulVecLin = Q ∧ subringInProof v B (u.1 *ᵥ aaImpl v R ψ S) ∧
        ∀ a' ∈ range e.mulVecLin, subringInProof v (B * B) a' → (∀ y ∈ Q, (u.1 *ᵥ aaImpl v R ψ S - a') ⬝ᵥ isKillingDistinct L K *ᵥ y = 0) →
        ∃ u u', subfieldInProof_2 L v c (range e.mulVecLin) (aaImpl v R ψ S) S⁻¹ u ∧ subfieldInProof_2 L v c (range e.mulVecLin) (-aaImpl v R ψ S)
          (B ^ ((C₁ + 2 * C₂ + 2) * 3 ^ (n + n + 1))) u' ∧ a' = (u * u').1 *ᵥ aaImpl v R ψ S := fun Q a1 a2 a3 a4Impl => by
    obtain ⟨u, p, q⟩ := fa Q fun i z => by obtain rfl : i = 0 := z; exact ⟨a1, a2, (h.isOpenMemTarget a1 a3).1, a4Impl⟩
    replace p := subfieldInProof_56 p dualInProof_5
    have p' := (U1Impl u p).2.2.1
    have t : u ∈ subgroupInProof_42 L (range e.mulVecLin) := ⟨xIdentity_6 (U1Impl u p).1, fun y m => (U1Impl u p).2.2.2.1.le ⟨y, m, rfl⟩,
      fun y m => (U1Impl _ p').2.2.2.1.le ⟨y, m, rfl⟩⟩
    refine ⟨u, t, q 0 rfl, w u p _ _ (by positivity) la, fun a' m l z => ?_⟩
    have m' : aaImpl v R ψ S - u⁻¹.1 *ᵥ a' ∈ range e.mulVecLin := sub_mem zMod_34 (t.2.2 a' m)
    obtain ⟨u', p', f⟩ := U2Impl _ ⟨m', h.mvPolynomialIffAeval d m' fun x o => by
      rw [← neBotIffMemIff t.1, mulVec_sub, idealInProof_6]; exact z _ ((q 0 rfl).le ⟨x, o, rfl⟩)⟩ (subringInProof_103 la' (w _ p' _ _ (by positivity) (pow_two B ▸ l)))
    refine ⟨u, u', p, subfieldInProof_56 p' ?_, by rw [evalGtIdentity, ← neg_neg (u'.1 *ᵥ _), ← mulVec_neg, f, neg_add_eq_sub, sub_sub_cancel_left, neg_neg, idealInProof_6]⟩
    rw [← pow_mul, ← pow_add]
    exact finrankEqSubmodule ((by omega : _ ≤ C₁ + 2 * C₂ + 2).trans (Nat.le_mul_of_pos_right _ (by positivity)))
  clear U1Impl U2Impl fa w
  have lw := fun y m s => h.low (y := y) (s := s) (h.valuationBound_7 m)
  refine ⟨aaImpl v R ψ S, S⁻¹, ⟨tMembership, fun z => ((h.mulEqSubmonoid.2 β (h.mulEqSubmonoid.1 β m)).1 m).ne' (Int.cast_eq_zero.1 ((avImpl β).symm.trans (by
    rw [z, map_zero]))), h.aevalEqSupport, matrixInProof_62, fun σ i _ => overSpec σ i⟩, by positivity, ?_, ?_, fun 𝒜 is g o => ?_⟩
  · rw [← hs, inv_pow]
    exact (inv_mul_le_one_of_le₀ ((pow_le_pow_left₀ s0 modularFormEta _).trans (pow_le_pow_right₀ S1.le hc)) (by positivity)).trans
      (one_le_pow₀ B1Impl)
  · obtain ⟨u, t, q, l, f⟩ := key (P v R' e ψ S) inf_le_left (fun x a => (rangeMembership_22 smImpl a).2) (fun y m s => h'.low (h'.valuationBound_7 m))
      (h'.isOpenMemTarget inf_le_left lw).2
    have hRangeEqZMod : u.1 *ᵥ aaImpl v R ψ S ∈ range e.mulVecLin := t.2.1 _ zMod_34
    have := h'.evalEqSuccAbove hRangeEqZMod fun x a y a' => by
      obtain ⟨x, p, rfl⟩ := q.ge a
      obtain ⟨y, p', rfl⟩ := q.ge a'
      rw [mulVecLin_apply, mulVecLin_apply, ← (WeilRestrictionEmbeddings.iffSubmoduleMemIInf.1 t.1).1.colIdentity]
      exact (neBotIffMemIff t.1 _ _).trans ((h.overEqLift m p).1 y p')
    exact ⟨_, (R'.dec _).1, f _ (sub_mem hRangeEqZMod this.1) (subringInProof_206 h'.genIdentity.2.2.2 B1Impl (by positivity) l) fun y a => by
      rw [sub_sub_cancel]; exact this.2 y a⟩
  have gVImpl : ∀ g ∈ 𝒜, ∀ y ∈ range e.mulVecLin, g.1 *ᵥ y ∈ range e.mulVecLin := fun g m y p => (rangeIff_2 smImpl).2 (by
    rw [mulVec_mulVec, WeilRestrictionEmbeddings.mulIff_3.1 (is.1 m).2, ← mulVec_mulVec, (rangeIff_2 smImpl).1 p])
  have subgroupNormSq : g ∈ G L K := (is.1 o).1.1
  obtain ⟨u, t, q, -, f⟩ := key ((P v R e ψ S).map g.1.mulVecLin) (by rintro _ ⟨y, a, rfl⟩; exact gVImpl g o y a.1) (by
    rintro _ ⟨x, a, rfl⟩ _ ⟨y, a', rfl⟩
    exact ⟨_, (rangeMembership_22 smImpl a).2 y a', (WeilRestrictionEmbeddings.iffSubmoduleMemIInf.1 subgroupNormSq).1.colIdentity x y⟩) (by
    rintro _ ⟨y, a, rfl⟩ s p q
    exact is.2 g o y _ (lw y a s p (lieLeNorm g y ▸ (subringInProof_148 one_pos.le (is.1 (inv_mem o)).1 p q).1)))
    (Submodule.equivMapOfInjective g.1.mulVecLin (Function.LeftInverse.injective (g := (g⁻¹.1 *ᵥ ·)) (lieLeNorm g)) _).finrank_eq.le
  refine f _ (gVImpl g o _ zMod_34) (subringInProof_148 one_pos.le (is.1 o).1 (by positivity) (pow_two B ▸ la')).1 ?_
  rintro _ ⟨y, a, rfl⟩
  have c : ∀ u g : GL (Fin n) K, (P v R e ψ S).map g.1.mulVecLin ≤ (P v R e ψ S).map u.1.mulVecLin → ∀ y ∈ P v R e ψ S,
      (u⁻¹ * g).1 *ᵥ y ∈ P v R e ψ S := fun u g q y a => by
    obtain ⟨x, p, z⟩ := q ⟨y, a, rfl⟩
    rwa [evalGtIdentity, show g.1 *ᵥ y = u.1 *ᵥ x from z.symm, lieLeNorm]
  rw [mulVecLin_apply, sub_dotProduct, neBotIffMemIff subgroupNormSq, ← idealInProof_6 u (g.1 *ᵥ y), neBotIffMemIff t.1, ← evalGtIdentity, sub_eq_zero]
  exact (h.overEqLift m a).2 (u⁻¹ * g) (mul_mem (inv_mem t) ⟨subgroupNormSq, gVImpl g o, gVImpl _ (inv_mem o)⟩)
    ⟨(G L K).mul_mem ((G L K).inv_mem t.1) subgroupNormSq, c u g q.ge, c g u q.le⟩
end PureShimura.AdicIndexBounds.SubmoduleMvPolynomialCondition
