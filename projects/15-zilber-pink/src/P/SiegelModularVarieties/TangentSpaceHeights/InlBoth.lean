import P.SiegelModularVarieties.TangentSpaceHeights.SymCond
import P.MumfordTateHeights.ThetaFunctions.Shift

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MonoidSymTheory
open Filter Topology Matrix Complex SiegelModularVarieties OptimalSubvarieties.ThetaGaloisOrbits NumberField SiegelModularVarieties.GaloisOrbitLemmas.I
open SiegelModularVarieties.SequenceOfBlowupsCondition (submoduleInProof_9 sym isTranscendenceBasisEqTrdeg submoduleInProof_13 submoduleInProof_11 MvPolynomialTotalDegreeCondition_2)
open SiegelModularVarieties.IntegralClosureBounds (subringInProof_12 submoduleMatrix_5 val mvPolynomialInProof_8 ModelInProof submoduleInProof_10)
open SiegelModularVarieties.GaloisOrbitLemmas (CardSubalgebraCondition Bd ExpElimCondition padicIntDistinct mvPolynomialInProof_26 mvPolynomialInProof_16 CardNatAbsCondition)
open SiegelModularVarieties.GaloisOrbitLemmas.R (symIdentity_2)
variable {g r M m n : ℕ}

theorem heightLeFinrank_4 {k κ : Type} [Field k] [NumberField k] [Fintype κ] {x : κ → k} {η : ℝ} (h0 : 0 ≤ η)
    (h : ∀ i, IsIntegral ℤ (x i) ∧ ∀ φ : k →+* ℂ, ‖φ (x i)‖ ≤ Real.exp η) :
    Height.logHeight x ≤ Module.finrank ℚ k * η := by
  obtain rfl | x0 := eq_or_ne x 0
  · rw [Height.logHeight_zero]; positivity
  have : Nonempty κ := ⟨(Function.ne_iff.1 x0).choose⟩
  rw [Height.logHeight_eq_log_mulHeight, Real.log_le_iff_le_exp (Height.mulHeight_pos _),
    NumberField.mulHeight_eq x0, Real.exp_nat_mul, ← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
  have f := finprod_induction (f := fun v : FinitePlace k => ⨆ i, v (x i)) (fun t : ℝ => 0 ≤ t ∧ t ≤ 1)
    ⟨zero_le_one, le_rfl⟩ (fun a b ha hb => ⟨mul_nonneg ha.1 hb.1, mul_le_one₀ ha.2 hb.1 hb.2⟩) fun v =>
    ⟨Real.iSup_nonneg fun i => apply_nonneg v _, ciSup_le fun i => by
      rw [← FinitePlace.norm_embedding_eq]
      exact FinitePlace.norm_le_one k v.maximalIdeal ⟨_, (h i).1⟩⟩
  have a : ∀ v : InfinitePlace k, 0 ≤ ⨆ i, v (x i) := fun v => Real.iSup_nonneg fun i => apply_nonneg v _
  refine (mul_le_of_le_one_right (Finset.prod_nonneg fun v _ => pow_nonneg (a v) _) f.2).trans
    (Finset.prod_le_prod₀ (fun v _ => pow_nonneg (a v) _) fun v _ => pow_le_pow_left₀ (a v) (ciSup_le fun i => ?_) _)
  rw [← InfinitePlace.norm_embedding_eq]
  exact (h i).2 v.embedding

theorem powLeExp_3 (X : ℕ) : (2 : ℝ) ^ X ≤ Real.exp X := by
  rw [← mul_one (X : ℝ), Real.exp_nat_mul]
  exact pow_le_pow_left₀ two_pos.le (by linarith [Real.add_one_le_exp 1]) X

theorem cardInProof_3 {a b c R : Type} [Fintype b] [SeminormedRing R] {A : Matrix a b R} {B : Matrix b c R} {x y : ℝ}
    (h : Bd x A) (h' : Bd y B) : Bd (Fintype.card b * (x * y)) (A * B) := fun i j =>
  (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun l _ => (norm_mul_le _ _).trans
    (mul_le_mul (h i l) (h' l j) (norm_nonneg _) ((norm_nonneg _).trans (h i l)))).trans_eq (nsmul_eq_mul _ _))

theorem oneApplyApplyIte (R : Type) [NormedField R] : Bd 1 (J (Fin g) R) := by
  rintro (i | i) (j | j) <;> simp [J, one_apply, apply_ite norm] <;> split_ifs <;> simp

theorem existsCardMorGt (modelInProof : DetMatrixCondition) : ∃ K : ℕ, ∀ (T : Pt (g + r)) (c P : ℝ), MorGtSubmoduleCondition c T → 1 ≤ P → Bd P (ofRealIdentity (rankLeMinpoly T)) →
    (∀ i j, |(ssImpl T i j).im| ≤ P) → Bd (K * P) (grImpl T) := by
  obtain ⟨q, hq⟩ : ∃ q, Fintype.card (idealMvPowerSeries_2 g) = q := ⟨_, rfl⟩
  refine ⟨q ^ 3 + q ^ 2 + q + 4, fun T c P h colIdentityMemValuationSubring h1 h2 => ?_⟩
  have v : Bd 1 (morGt T) := h.2.2.1
  have w := cardInProof_3 h1 v
  have x : Bd (1 + Fintype.card (idealMvPowerSeries_2 g) * (P * 1)) (I • matrixInProof_12 (morGt T) - matrixInProof_12 (ofRealIdentity (rankLeMinpoly T) * morGt T)) := fun i j =>
    (norm_sub_le _ _).trans (add_le_add (by simpa [matrixInProof_12] using v i j) ((norm_real _).trans_le (w i j)))
  have x' := cardInProof_3 (A := _ᵀ) (fun i j => x j i) (oneApplyApplyIte ℂ)
  have y := cardInProof_3 (cardInProof_3 (A := _ᵀ) (fun i j => w j i) (oneApplyApplyIte ℝ)) v
  have y' := cardInProof_3 (cardInProof_3 (A := _ᵀ) (fun i j => v j i) (oneApplyApplyIte ℝ)) w
  rw [hq] at x x' y y'
  have q0 : (0 : ℝ) ≤ q := q.cast_nonneg
  have := mul_le_mul_of_nonneg_left colIdentityMemValuationSubring q0
  have := mul_nonneg (pow_nonneg q0 2) (zero_le_one.trans colIdentityMemValuationSubring)
  have := mul_nonneg (pow_nonneg q0 3) (zero_le_one.trans colIdentityMemValuationSubring)
  have o : ∀ (c : ℂ) (a b : Fin r), ‖c‖ = 1 → ‖(c • (1 : subalgebraInProof_3 r ℂ)) a b‖ ≤ 1 := fun c a b h => by
    rw [Matrix.smul_apply, one_apply]; split_ifs <;> simp [h]
  rw [(modelInProof g r T h.1).2.2.1]
  intro i j
  rw [analyticAtIdentity, detEqFromCols, reindex_apply, submatrix_apply]
  generalize (e3Impl g r).symm i = a, (e3Impl g r).symm j = b
  push_cast
  obtain a | a | a := a <;> obtain b | b | b := b
  exacts [((norm_real _).trans_le (h1 a b)).trans (by linarith), norm_zero.trans_le (by linarith),
    (x a b).trans (by linarith), ((norm_neg _).trans_le (x' a b)).trans (by linarith),
    (o _ a b (by simp)).trans (by linarith), ((norm_sub_le _ _).trans (add_le_add ((norm_mul _ _).trans_le
      (mul_le_mul (show ‖(2 * I : ℂ)‖ ≤ 2 by simp) ((norm_le_abs_re_add_abs_im _).trans (add_le_add (h.2.2.2 a b) (h2 a b)))
        (norm_nonneg _) zero_le_two)) ((norm_mul _ _).trans_le (mul_le_mul (show ‖(2 : ℂ)⁻¹‖ ≤ 2⁻¹ by simp)
      ((norm_real _).trans_le ((norm_sub_le _ _).trans (add_le_add (y a b) (y' a b)))) (norm_nonneg _)
        (by norm_num))))).trans (by linarith), norm_zero.trans_le (by linarith), norm_zero.trans_le (by linarith),
    (o _ a b (by simp)).trans (by linarith)]

theorem condDistinct_2 {I : submoduleSubmoduleZMod g r M m} {c₀ T T'} {s : Fin m → ℂ} (h : RelativeInequalityAt I c₀ T T' s) (j) : cond j T' T ∈ detEqUniv g r ∧
    OptimalSubvarieties.co M (cond j T' T) (none, c₀) ≠ 0 ∧ F.totalDegreeEqAeval (OptimalSubvarieties.co M) (none, c₀) (cond j T' T) = s ∘ cond j I.u' I.u :=
  j.rec ⟨h.1, h.2.2.1, funext fun c => (h.2.2.2.2.2 c).1.symm⟩
    ⟨h.2.1, h.2.2.2.1, funext fun c => (h.2.2.2.2.2 c).2.symm⟩

theorem isIntegralDistinct (l2Impl : TendstoFilterCondition) (subgroupInProof_2 : MumfordTateBounds.subgroupInProof_6) (decayLog : MumfordTateBounds.AddValuationCondition) (f2 : ThetaFunctions.NumberFieldLamCondition) (c1 : ThetaFunctions.MvPolynomialAlgebraicNumbers) (prodEqMul : CharZeroSymplecticGroupCondition) (maxLeMaxRightMap : MorGtIsSymmCondition) (modelInProof : DetMatrixCondition)
    (hCardBound_3 : LieCondition) (b1Impl : B1Impl) {c 𝒯} (valuationLtOne : ValuationCondition g M c 𝒯) (b : OffMonoBaseVarTData g r M 𝒯) (lc : NumberFieldFinrankCondition_74 (g + g) M) :
    ∃ C e : ℕ, ∀ (I : submoduleSubmoduleZMod g r M m) c₀ T T' (s : Fin m → ℂ) (k : snocLast) [FiniteDimensional ℚ k] (D : ℂ) (η P : ℝ),
      RelativeInequalityAt I c₀ T T' s → D ≠ 0 → 1 ≤ η → (∀ i, s i ∈ k ∧ D * s i ∈ k ∧ IsIntegral ℤ (D * s i) ∧
        ∀ σ : ℂ ≃+* ℂ, ‖σ (D * s i)‖ ≤ Real.exp η) → C * ((Module.finrank ℚ k + 1) * η + 1) ≤ P →
      (∃ N : ℕ, TotalDegreeCondition (closedBallMembership ⊥ (boundedDegreeMembership T T')) N ∧ (N : ℝ) ≤ P ^ e) ∧
        ∀ j, ∃ α : submoduleAddSubmonoid (g + r), baseVarInProof α ∧ Bd P (grImpl (arithmeticActionImpl α.1 (cond j T' T))) := by
  obtain ⟨C1, H1⟩ := decayLog g M c 𝒯 valuationLtOne.base valuationLtOne.red.1
  obtain ⟨c0InProof_2, h1⟩ := exists_nat_ge C1
  obtain ⟨C2Impl, H2⟩ := matrixEqFinitePlace b valuationLtOne.base.card
  obtain ⟨K, YPairCondition⟩ := existsCardMorGt (g := g) (r := r) modelInProof
  obtain ⟨e, expSym_6⟩ := lc (r + r)
  obtain ⟨π₁, π₂, hπ, -⟩ := (b1Impl g r).2 g r M
  obtain ⟨q, hq⟩ : ∃ q, Fintype.card (elimAddCases (g + g) (r + r) M × elimAddCases (g + g) (r + r) M) = q := ⟨_, rfl⟩
  refine ⟨K * (c0InProof_2 + C2Impl + 1) + (2 * q + 2), e, fun I c₀ T T' s k _ D η P h D0Impl hη hs hP => ?_⟩
  have : NumberField k := ⟨⟩
  have d0 : (0 : ℝ) < Module.finrank ℚ k := Nat.cast_pos.2 Module.finrank_pos
  have comapIffValuation : ∀ j c, OptimalSubvarieties.co M (cond j T' T) c = OptimalSubvarieties.co M (cond j T' T) (none, c₀) / D * (D * s (cond j I.u' I.u c)) :=
    fun j c => by
      rw [← show _ = s (cond j I.u' I.u c) from congrFun (condDistinct_2 h j).2.2 c, F.totalDegreeEqAeval, ← mul_assoc,
        div_mul_cancel₀ _ D0Impl, mul_div_cancel₀ _ (condDistinct_2 h j).2.1]
  have n0 := fun j => div_ne_zero (condDistinct_2 h j).2.1 D0Impl
  have E1Impl := mul_le_mul_of_nonneg_left hη d0.le
  obtain ⟨E, hE⟩ : ∃ E, (Module.finrank ℚ k + 1) * η + 1 = E := ⟨_, rfl⟩
  have subalgebraInProof_4 : 1 ≤ E := by linarith
  rw [hE] at hP
  push_cast at hP
  refine ⟨?_, fun j => ?_⟩
  · let a : elimAddCases (g + g) (r + r) M → k := fun c =>
      ⟨D * s (I.u (π₁ c)) * (D * s (I.u' (π₂ c))), mul_mem (hs _).2.1 (hs _).2.1⟩
    have ha : ∀ c, IsIntegral ℤ (a c) ∧ ∀ φ : k →+* ℂ, ‖φ (a c)‖ ≤ Real.exp (η + η) := fun c =>
      ⟨(isIntegral_algHom_iff (algebraMap k ℂ).toIntAlgHom Subtype.val_injective).1
        ((hs _).2.2.1.mul (hs _).2.2.1), fun φ => by
        obtain ⟨σ, e⟩ := ThetaFunctions.existsFiniteEmptyInclusion c1 k φ.toRatAlgHom
        rw [← show σ (_ * _) = φ (a c) from e (a c), map_mul, norm_mul, Real.exp_add]
        exact mul_le_mul ((hs _).2.2.2 σ) ((hs _).2.2.2 σ) (norm_nonneg _) (Real.exp_nonneg _)⟩
    obtain ⟨N, n1, n2Impl⟩ := expSym_6 (boundedDegreeMembership T T') k (fun i => a i.1 / a i.2) ⟨((hCardBound_3 g r g r).1 _ _).1.2 ⟨h.1, h.2.1⟩,
      h.2.2.2.2.1 ▸ (hs _).1, fun i => by
        have : ∀ c, OptimalSubvarieties.co M (boundedDegreeMembership T T') c = _ * _ * (a c : ℂ) := fun c => (hπ T h.1 T' h.2.1 c).trans
          ((congrArg₂ _ (comapIffValuation false _) (comapIffValuation true _)).trans (mul_mul_mul_comm _ _ _ _))
        rw [rtImpl, this, this, mul_div_mul_left _ _ (mul_ne_zero (n0 false) (n0 true))]
        rfl⟩
    have t0 : 0 ≤ ht fun i : _ × _ => a i.1 / a i.2 :=
      div_nonneg (Finset.sum_nonneg fun _ _ => Height.zero_le_logHeight₁ _) d0.le
    have t1 : (ht fun i : _ × _ => a i.1 / a i.2) ≤ q * (η + η) := (div_le_iff₀ d0).2 ((Finset.sum_le_card_nsmul _ _ _
      fun i _ => (Height.logHeight₁_div_eq_logHeight _ _).trans_le (heightLeFinrank_4 (by linarith)
        (Fin.forall_fin_two.2 ⟨ha _, ha _⟩))).trans_eq (by rw [nsmul_eq_mul, Finset.card_univ, hq]; ring))
    refine ⟨N, n1, n2Impl.trans (pow_le_pow_left₀ (by positivity) ?_ e)⟩
    have := mul_le_mul_of_nonneg_left (show η ≤ E by linarith) q.cast_nonneg
    have : 0 ≤ K * (c0InProof_2 + C2Impl + 1) * E := by positivity
    linarith
  · obtain ⟨t1, t2, -⟩ := condDistinct_2 h j
    replace comapIffValuation := comapIffValuation j
    replace n0 := n0 j
    generalize cond j T' T = T₀, cond j I.u' I.u = u at t1 t2 comapIffValuation n0
    have nu : ∀ c, spanBound M (rankLeMinpoly T₀) c = _ := fun c => (((b1Impl g r).1 T₀ t1).2.2.2 M (none, c)).2.symm.trans (comapIffValuation _)
    obtain ⟨α, a1, a2⟩ := (maxLeMaxRightMap g r).2.2.2.2.2.2 c valuationLtOne.red.2 T₀ t1
    obtain ⟨-, -, ⟨γ, a3⟩, a4Impl⟩ := mulMembershipEqToR l2Impl prodEqMul maxLeMaxRightMap a1 t1
    obtain ⟨i1Impl, i2Impl⟩ := (subgroupInProof_2 g γ (rankLeMinpoly T₀)).2 M c 𝒯 k valuationLtOne.base valuationLtOne.maxIdentity.1 ⟨t1.2, ‹_›, 
      (h.2.2.2.2.1 ▸ (hs I.ζ).1 : ThetaGaloisOrbits.mvPolynomialInProof_7 M ∈ k), fun c c' => by
      rw [matrixIdentity_3, nu, nu, mul_div_mul_left _ _ n0]
      exact div_mem (hs _).2.1 (hs _).2.1⟩
    have b1Impl := H1 _ k η (a3 ▸ a2.2.1) i1Impl (i2Impl η ⟨by linarith, _, inv_ne_zero n0, fun c => by
      rw [nu, inv_mul_cancel_left₀ n0]; exact (hs _).2⟩)
    have b2Impl := H2 T₀ t1 (OptimalSubvarieties.co M T₀ · ≠ 0) E subalgebraInProof_4 ((b.off _ t1).1.imp fun U h =>
      ⟨h.1, Finset.prod_ne_zero_iff.1 h.2⟩) (b.off _ t1).2 fun c hc c' => by
        rw [comapIffValuation c, comapIffValuation c', norm_mul, norm_mul _ (D * _), mul_left_comm]
        refine mul_le_mul_of_nonneg_left (((hs _).2.2.2 (RingEquiv.refl ℂ)).trans (le_trans ?_
          (mul_le_mul_of_nonneg_left (f2 k _ η (hs _).2.1 (right_ne_zero_of_mul (comapIffValuation c ▸ hc)) (by linarith)
            (hs _).2.2.1 (hs _).2.2.2) (Real.exp_nonneg _)))) (norm_nonneg _)
        rw [← Real.exp_add, Real.exp_le_exp]
        linarith
    rw [hE, ← a3] at b1Impl
    have := mul_le_mul_of_nonneg_right h1 (zero_le_one.trans subalgebraInProof_4)
    have : 0 ≤ c0InProof_2 * E := by positivity
    have : 0 ≤ C2Impl * E := by positivity
    have : 0 ≤ q * E := by positivity
    exact ⟨α, a1, fun x y => (YPairCondition _ c ((c0InProof_2 + C2Impl + 1) * E) a2 (by linarith) (fun i j => (b1Impl i j).trans (by linarith))
      (fun i j => a4Impl i j ▸ (b2Impl i j).trans (by linarith)) x y).trans (by linarith)⟩

section
variable {L : Type} [Field L] [CharZero L] {C X Z N : ℕ} {S : Fin m → ℂ} {T : Fin (n + 1) → L} {ξ : Fin m → L}
  {ev : subringInProof_12 T →+* ℂ} {I : submoduleSubmoduleZMod g r M m} {t : ExpCondition_3 g r M}

theorem finiteDimensionalNeIsIntegral_2 [IsAlgClosed L] (p1 : IntegralClosureBounds.colIdentityMemValuationSubring) (h3 : IntegralClosureBounds.H3Impl) (subringInProof_17 : ModelInProof S X Z T ξ ev N) (φ : subringInProof_12 T →+* ℂ) {W : ℝ}
    (hW : 0 ≤ W) (h : ExpElimCondition W (padicIntDistinct fun i => val φ (T i))) : ∃ (k : snocLast) (D : ℂ), FiniteDimensional ℚ k ∧
      Module.finrank ℚ k ≤ X ^ m ∧ D ≠ 0 ∧ ∀ i, val φ (ξ i) ∈ k ∧ D * val φ (ξ i) ∈ k ∧ IsIntegral ℤ (D * val φ (ξ i)) ∧
        ∀ σ : ℂ ≃+* ℂ, ‖σ (D * val φ (ξ i))‖ ≤ Real.exp (X + 2 * (X * W)) := by
  obtain ⟨q, a, q0, q1Impl, ha⟩ := h
  have hT : ∀ i, val φ (T i) = (a (finSuccEquiv n i) : ℂ) / q := fun i => by rw [← (ha _).2]; simp [padicIntDistinct]
  have hvImpl : ∀ i, val φ (N * ξ i) = N * val φ (ξ i) := fun i => by
    rw [IntegralClosureBounds.algebraMapInProof_2 φ (natCast_mem _ N) (mulMemAMembershipMem subringInProof_17 i), IntegralClosureBounds.padicValNatIdentity]
  have hi : ∀ i, IsIntegral ℤ ((q : ℂ) ^ X * (N * val φ (ξ i))) ∧
      (minpoly ℚ ((q : ℂ) ^ X * (N * val φ (ξ i)))).natDegree ≤ X := fun i => by
    obtain ⟨P, a1, a2, a3, a4Impl⟩ := h3 _ L T subringInProof_17.basis _ (subringInProof_17.hs i).1
    have ackBound_2 := GaloisOrbitLemmas.R.evalEqZero_18 φ (subringInProof_17.hs i).aMembership (P := P) (by
      rw [← Polynomial.eval_map, a3, Polynomial.eval_map_algebraMap, minpoly.aeval])
    simp only [hT, hvImpl] at ackBound_2
    have := ThetaGaloisAction.isIntegralLeNatDegree a1 q0 (fun k => a2 ▸ (p1 _ _ _ _ (a4Impl _ _ (one_le_pow₀ one_le_two) (subringInProof_17.hs i) k)).1) _ ackBound_2
    exact ⟨this.1, this.2.trans (a2 ▸ GaloisOrbitLemmas.R.finrankPos subringInProof_17 i)⟩
  obtain ⟨k, k1Impl, k2Impl, k3⟩ := ThetaGaloisAction.finrankEqLog_2 _ (fun i => ⟨(hi i).1.tower_top, (hi i).2⟩) Finset.univ
  have s0 : (q : ℂ) ^ X * N ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by exact_mod_cast q0.ne')) (by exact_mod_cast subringInProof_17.pos.ne')
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast q0
  refine ⟨k, _, k1Impl, by simpa using k2Impl, s0, fun i => ⟨?_, ?_⟩⟩
  · have := mul_mem (inv_mem (mul_mem (pow_mem (natCast_mem k q) X) (natCast_mem k N))) (k3 i (Finset.mem_univ i))
    rwa [← mul_assoc (_ ^ X), inv_mul_cancel_left₀ s0] at this
  rw [mul_assoc]
  refine ⟨k3 _ (Finset.mem_univ _), (hi _).1, fun σ => ?_⟩
  have mvPolynomialInProof_9 : ∀ x ∈ subringInProof_12 T, val ((σ : ℂ →+* ℂ).comp φ) x = σ (val φ x) := fun x hx => by
    rw [IntegralClosureBounds.valInProof _ hx, IntegralClosureBounds.valInProof _ hx]; rfl
  have b1Impl := (subringInProof_17.hs i).2 ((σ : ℂ →+* ℂ).comp φ) _ (Real.one_le_exp hW) fun i => by
    rw [mvPolynomialInProof_9 _ (IntegralClosureBounds.aMembershipSubringMembershipMem T i), hT, map_div₀, map_intCast, map_natCast, norm_div, norm_intCast, norm_natCast]
    exact (div_le_self (abs_nonneg _) hq).trans (ha _).1
  rw [mvPolynomialInProof_9 _ (subringInProof_17.hs _).aMembership, hvImpl] at b1Impl
  have b2Impl := powLeExp_3 X
  rw [map_mul, map_pow, map_natCast, norm_mul, norm_pow, norm_natCast, two_mul, ← add_assoc, Real.exp_add,
    Real.exp_add, Real.exp_nat_mul, mul_comm]
  exact mul_le_mul (b1Impl.trans (by gcongr)) (by gcongr) (by positivity) (by positivity)

omit [CharZero L] in
theorem prodIdentityAlgebraMapGt (h : Is I C X ξ t) (a1 : ∀ i, ξ i ∈ subringInProof_12 T) (φ : subringInProof_12 T →+* ℂ) : Is I C X (fun i => val φ (ξ i)) t := by
  lift ξ to Fin m → subringInProof_12 T using a1
  have K : ∀ a b : subringInProof_12 T, (a : L) = b → φ a = φ b := fun a b e => congrArg φ (Subtype.ext e)
  simp only [IntegralClosureBounds.evalIdentity_13]
  obtain ⟨U, c₁⟩ | ⟨Z, a, c₁⟩ := t
  · obtain ⟨q, h1, h2, h3, h4⟩ := h
    exact ⟨q, by simpa using K (ξ I.χ * ∏ c ∈ U, ξ (I.u c)) 1 (by push_cast; exact h1),
      by simpa using K (ξ I.χ' * ∏ c ∈ U, ξ (I.u' c)) 1 (by push_cast; exact h2), by simpa using K _ (_ - _) h3,
      fun c => by simpa using K (_ - _) (_ * _) (h4 c)⟩
  · obtain ⟨q1Impl, q2Impl, q3Impl, h1, h2, h3, h4, q⟩ := h
    exact ⟨q1Impl, q2Impl, q3Impl, K _ _ h1, fun c => K _ _ (h2 c), fun c hc => (K _ 0 (h3 c hc)).trans (map_zero φ), fun c hc =>
      ⟨(map_pow φ _ _).symm.trans ((K _ _ (by exact (h4 c hc).1)).trans ((map_mul φ _ _).trans
        (congrArg (· * _) (map_pow φ _ _)))), by simpa using K (ξ _ * ξ _) 1 (h4 c hc).2⟩, q⟩

theorem isOpenMemTarget (D : Dt I C t S X Z T ξ ev N) (J : MvPolynomial (Fin (n + 1)) ℤ) : ∃ A : ℝ, ∀ p ∈ GaloisOrbitLemmas.I.MvPolynomialAevalCondition T ξ,
    MvPolynomial.eval p.1 (mvPolynomialInProof_16 (mvPolynomialInProof_26 J)) ≠ 0 → Is I C X p.2 t ∧ p.2 I.z ≠ 0 ∧ ∀ R, 1 ≤ R → ‖p.1‖ ≤ Real.exp R →
      (∀ i, ‖p.2 i‖ ≤ Real.exp (2 * X * R)) ∧
        (Real.exp (-R) ≤ ‖MvPolynomial.eval p.1 (mvPolynomialInProof_16 (mvPolynomialInProof_26 J))‖ → |Real.log ‖p.2 I.z‖| ≤ A * R) := by
  obtain ⟨Y, hY⟩ := (atTopSubmodule J).exists
  obtain ⟨Q, hQ, e⟩ := D.div
  have a1 := mulMemAMembershipMem D.mod
  refine ⟨2 * X + X * (2 * X) + 2 * Y + 1, ?_⟩
  rintro ⟨_, s⟩ ⟨φ, rfl, h2⟩ h
  obtain rfl : s = _ := funext h2
  rw [evalEqAeval_3, map_mul, MvPolynomial.aeval_X, e, IntegralClosureBounds.algebraMapInProof_2 φ (a1 _) (IntegralClosureBounds.aevalMemAdjoin _ a1 Q), IntegralClosureBounds.mvPolynomialIdentity_3 φ a1] at h ⊢
  have z := left_ne_zero_of_mul (left_ne_zero_of_mul h)
  refine ⟨prodIdentityAlgebraMapGt D.ty a1 φ, z, fun R hR hw => ?_⟩
  have k : ∀ {x y : ℝ} (a : ℕ), x ≤ 2 ^ a * Real.exp y ^ a → x ≤ Real.exp (a * R + a * y) := fun a h => h.trans (by
    rw [Real.exp_add, Real.exp_nat_mul _ a, Real.exp_nat_mul _ a]
    gcongr
    linarith [Real.add_one_le_exp R])
  have intermediateFieldFrame := zero_le_one.trans hR
  have t1 : ∀ i, ‖val φ (T i)‖ ≤ Real.exp R := fun i => le_trans (by
    simpa [padicIntDistinct] using norm_le_pi_norm (padicIntDistinct fun i => val φ (T i)) (finSuccEquiv n i)) hw
  have t2 : ∀ i, ‖val φ (ξ i)‖ ≤ Real.exp (2 * X * R) := fun i =>
    (k X (normLePow_5 D.mod φ (Real.one_le_exp intermediateFieldFrame) t1 i)).trans_eq (by ring_nf)
  refine ⟨t2, fun h' => ?_⟩
  rw [norm_mul, norm_mul] at h'
  replace h' := h'.trans (mul_le_mul (mul_le_mul_of_nonneg_left (k X (hQ _ _ (Real.one_le_exp (by positivity)) t2))
    (norm_nonneg _)) (k Y (hY _ _ (Real.one_le_exp intermediateFieldFrame) t1)) (norm_nonneg _) (by positivity))
  rw [← Real.exp_log (norm_pos_iff.2 z), ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp] at h'
  have := (Real.log_le_iff_le_exp (norm_pos_iff.2 z)).2 (t2 _)
  have : 0 ≤ X * R := by positivity
  have : 0 ≤ X * (X * R) := by positivity
  have : 0 ≤ Y * R := by positivity
  exact abs_le.2 ⟨by linarith, by linarith⟩

end

theorem existsMonoidCoreCondition (G : ℕ) : ∃ (R : Type) (_ : Monoid R) (_ : Fintype R) (f : submoduleAddSubmonoid G →* R),
    ∀ γ, f γ = 1 → CoreCondition 32 γ.1 1 :=
  ⟨_, _, inferInstance, (ThetaGaloisAction.matrixZMod 32).toMonoidHom.comp (symplecticGroup (Fin G) ℤ).subtype, fun _ h =>
    ThetaGaloisAction.subalgebraIffIdeal.2 (h.trans (map_one _).symm)⟩

theorem linearIndependentIdentity (l2Impl : TendstoFilterCondition) (j2Impl : SequenceOfBlowupsCondition.NumberFieldIsCMCondition) (withReducibleInProof_5 : SequenceOfBlowupsCondition.SubmoduleSubalgebraSubringCondition) (hValuationSubringGtPowerSeries : SequenceOfBlowupsCondition.IdealCondition) (c0 : SequenceOfBlowupsCondition.addSubgroupToAffine) (ci : SequenceOfBlowupsCondition.AnalyticAtInjectiveCondition) (c2 : SequenceOfBlowupsCondition.MatrixIntermediateFieldCondition) (prodEqMul : CharZeroSymplecticGroupCondition)
    (maxLeMaxRightMap : MorGtIsSymmCondition) (hCardBound_3 : LieCondition) (b1Impl : B1Impl) {𝒯} (b : OffMonoBaseVarTData g r M 𝒯) {R : Type} [Monoid R] [Fintype R]
    {f : submoduleAddSubmonoid (subgroupEquiv g r) →* R} (hf : ∀ γ, f γ = 1 → CoreCondition 32 γ.1 1) {X a : ℕ} {I : submoduleSubmoduleZMod g r M m} {c₀ h}
    {Q : MvPolynomialTotalDegreeCondition_2 (Option (Fin n)) (Fin m)} {𝒟} (q3Impl : Q.h = h ^ (a + 1)) (q4Impl : ∀ k, (Q.P k).natDegree ≤ X) (B : MvPolynomialMemEvalIsPrimeData Q 𝒟)
    (hD : ∀ p ∈ 𝒟, MvPolynomial.eval p.1 h ≠ 0 → ∃ T T', RelativeInequalityAt I c₀ T T' p.2) {w s T T'} (h0 : (w, s) ∈ 𝒟)
    (h1 : MvPolynomial.eval w h ≠ 0) (h2 : RelativeInequalityAt I c₀ T T' s) : ∃ (𝒮 : Set (TM g r n m)) (Γ : Subgroup (submoduleAddSubmonoid (subgroupEquiv g r)))
      (ρ : Bool → Γ →* submoduleAddSubmonoid (g + r)),
      SequenceOfBlowupsCondition.MvPolynomialSubgroupMemZeroLocusData h 𝒮 Γ ∧ IsConnected 𝒮 ∧ GaloisOrbitLemmas.CardInrIdentityCondition (X ^ m * Fintype.card R : ℕ) 𝒮 Γ ∧
      (∀ γ : Γ, γ.1.1 = rootMultiplicityEqD (ρ false γ).1 (ρ true γ).1 ∧ CoreCondition 4 γ.1.1 1 ∧ ∀ j, mvPolynomialInProof_2 M (ρ j γ)) ∧
      (∀ p ∈ 𝒮, (p.1, p.2.2) ∈ 𝒟 ∧ sym p.2.1 = boundedDegreeMembership (tj false p.2.1) (tj true p.2.1) ∧
        RelativeInequalityAt I c₀ (tj false p.2.1) (tj true p.2.1) p.2.2) ∧
      ∃ p ∈ 𝒮, p.1 = w ∧ tj false p.2.1 = T ∧ tj true p.2.1 = T' ∧ p.2.2 = s := by
  obtain ⟨φ, f1, f2, f3Impl⟩ := symDistinct l2Impl j2Impl prodEqMul maxLeMaxRightMap hCardBound_3 fun γ h => ((b.mem γ).1 h).1
  have on : ∀ {T T' s}, RelativeInequalityAt I c₀ T T' s → ∀ j, subringInProof_3 {v | sym v ∈ detEqUniv g r} (fun v => OptimalSubvarieties.co M (sym v)) (none, c₀)
      (isTranscendenceBasisEqTrdeg (cond j T' T)) (s ∘ cond j I.u' I.u) := fun h j => by
    have := condDistinct_2 h j
    rwa [← symIdentity_2 this.1.1] at this
  obtain ⟨c, tr⟩ := valuationIdentity_6 (aevalIdentity l2Impl j2Impl hValuationSubringGtPowerSeries prodEqMul maxLeMaxRightMap b1Impl b) c0 ci withReducibleInProof_5 B q3Impl analyticAtMatrix_3 (π := fun v j => isTranscendenceBasisEqTrdeg (tj j v))
    (continuous_pi fun j => continuousGtSym _) (fun v => funext fun j => by rw [matrixEqSym_2 j2Impl, ((j2Impl _).2.1 _).1]) φ f3Impl
    (u := fun j => cond j I.u' I.u) fun p hp h j => (hD p hp h).elim fun _ h => h.elim fun _ h => ⟨_, on h j⟩
  have p0 : (w, matrixInProof_73 fun j => isTranscendenceBasisEqTrdeg (cond j T' T), s) ∈ S2Impl _ _ _ matrixInProof_73 h 𝒟 fun j => cond j I.u' I.u :=
    ⟨h1, h0, _, rfl, on h2⟩
  obtain ⟨Γ, g1, g2, continuousLinearMapInProof⟩ := aevalEqRange c2 withReducibleInProof_5 c tr f (N := X ^ m) (fun w => (mvPolynomialLeFinrank Q q4Impl w).imp fun F h =>
      ⟨by simpa using h.1, fun q hq => h.2 (by rw [q3Impl, map_pow]; exact pow_ne_zero _ hq.1) _ (B.root _ hq.2.1)⟩) p0
  obtain ⟨l, hl⟩ : ∃ l : Γ →* (Bool → subgroupInProof_5 g r M), ∀ γ, φ (l γ) = γ.1 :=
    ⟨(MonoidHom.ofInjective f1).symm.toMonoidHom.comp (Subgroup.inclusion (g1.trans inf_le_left)),
      fun γ => MonoidHom.apply_ofInjective_symm f1 ⟨γ.1, (g1 γ.2).1⟩⟩
  have e0 := matrixEqSym_2 j2Impl fun j => isTranscendenceBasisEqTrdeg (cond j T' T)
  refine ⟨_, Γ, fun j => (subgroupInProof_5 g r M).subtype.comp ((Pi.evalMonoidHom _ j).comp l), g2,
    isConnected_connectedComponentIn_iff.2 p0, continuousLinearMapInProof, fun γ => ?_, fun p hp => ?_, _, mem_connectedComponentIn p0, rfl,
    (e0 false).trans (symIdentity_2 h2.1.1), (e0 true).trans (symIdentity_2 h2.2.1.1), rfl⟩
  · have e : γ.1.1 = rootMultiplicityEqD (l γ false).1.1 (l γ true).1.1 :=
      (congrArg Subtype.val (hl γ)).symm.trans (f2 _)
    have k : CoreCondition 32 γ.1.1 1 := hf _ (g1 γ.2).2
    have k' := coreConditionCoeffMembership_3 ((congrArg (CoreCondition 32 · 1) e).mp k)
    exact ⟨e, ThetaGaloisAction.expSym.actionInProof k (by norm_num), Bool.forall_bool.2 ⟨⟨(l γ false).2, k'.1⟩, (l γ true).2, k'.2⟩⟩
  · obtain ⟨a1, a2, v, e, o⟩ := connectedComponentIn_subset _ _ hp
    obtain ⟨_, _, a3⟩ := hD _ a2 a1
    simp only [e, matrixEqSym_2 j2Impl, symIdentity_40 j2Impl, true_and]
    exact ⟨a2, Set.mem_setOf.1 (o false).1, Set.mem_setOf.1 (o true).1, (o false).2.1, (o true).2.1, a3.2.2.2.2.1, fun c =>
      ⟨(congrFun (o false).2.2 c).symm, (congrFun (o true).2.2 c).symm⟩⟩

theorem inlBoth (l2Impl : TendstoFilterCondition) (j2Impl : SequenceOfBlowupsCondition.NumberFieldIsCMCondition) (withReducibleInProof_5 : SequenceOfBlowupsCondition.SubmoduleSubalgebraSubringCondition) (hValuationSubringGtPowerSeries : SequenceOfBlowupsCondition.IdealCondition) (c0 : SequenceOfBlowupsCondition.addSubgroupToAffine) (ci : SequenceOfBlowupsCondition.AnalyticAtInjectiveCondition) (c2 : SequenceOfBlowupsCondition.MatrixIntermediateFieldCondition) (p1 : IntegralClosureBounds.colIdentityMemValuationSubring)
    (matrixInProof_30 : IntegralClosureBounds.PtsMatrixCondition) (h3 : IntegralClosureBounds.H3Impl) (dq : GaloisOrbitLemmas.SubfieldCountableCondition_3) (re : GaloisOrbitLemmas.MvPolynomialCardCondition) (aevalNeEval : GaloisOrbitLemmas.CharZeroIsAlgClosedCondition_11) (op : GaloisOrbitLemmas.CharZeroIsAlgClosedCondition_5) (subgroupInProof_2 : MumfordTateBounds.subgroupInProof_6) (decayLog : MumfordTateBounds.AddValuationCondition)
    (f2 : ThetaFunctions.NumberFieldLamCondition) (c1 : ThetaFunctions.MvPolynomialAlgebraicNumbers) (prodEqMul : CharZeroSymplecticGroupCondition) (maxLeMaxRightMap : MorGtIsSymmCondition) (modelInProof : DetMatrixCondition) (sizeInProof : LieIntegralBoundCondition) (hCardBound_3 : LieCondition) (b1Impl : B1Impl) (submoduleInProof_8 : MBImpl)
    (gc : MvPolynomialCondition) (cl : IsDomainHenselianLocalRingCondition) : CharZeroIsAlgClosedCondition_65 := fun g r M m n ⟨_, lv, lc⟩ => by
  obtain ⟨c', 𝒯, valuationLtOne, hT⟩ := lv g (.inl rfl)
  have b := submoduleInProof_8 g r M c' 𝒯 valuationLtOne
  obtain ⟨𝔭, -, hp⟩ := (sizeInProof g r).2.1
  obtain ⟨C, C', C0, lo⟩ := finitePlaceEqFinrank (m := m) maxLeMaxRightMap b1Impl b hT
  obtain ⟨C2Impl, mapDomainEqDegree⟩ := both (m := m) b hT
  obtain ⟨fEqFinrank, e, ar⟩ := isIntegralDistinct (m := m) l2Impl subgroupInProof_2 decayLog f2 c1 prodEqMul maxLeMaxRightMap modelInProof hCardBound_3 b1Impl valuationLtOne b lc
  obtain ⟨e', he⟩ := GaloisOrbitLemmas.R.dLePow m 0 fEqFinrank
  choose 𝓔 E1Impl E2 using existsMvPolynomialAeval_2 dq (Y := detEqUniv g r) (θ := OptimalSubvarieties.co M) (ζ := ThetaGaloisOrbits.mvPolynomialInProof_7 M)
    (O := fun x => (detEqUniv g r).Nonempty ∧ subalgebraMvPolynomial 𝒯 x) (fun x ⟨⟨T, h⟩, o⟩ => (hp T h).2.1 ▸
      (cl g r M c' 𝒯 valuationLtOne 𝔭 T (hp T h).1).2.2.2 x o) fun σ u p v => (gc g r M valuationLtOne.maxIdentity.1 valuationLtOne.overSpec σ (by
        rw [InrInlCondition.mvPolynomialEqPow, map_pow]; exact congrArg (· ^ 4) u) p v).imp fun _ w => w.elim fun _ w => w.2
  obtain ⟨matrixInProof_11, R⟩ := re m
  obtain ⟨c, Eq⟩ := aevalNeEval n m
  obtain ⟨k, hk⟩ := eventually_atTop.1 ((atTopSubmodule (MvPolynomial.X (none : Option (elimAddCases g r M)) ^ (8 * M ^ 2) - 1)).and
    (eventually_all.2 fun c₀ => (𝓔 c₀).eventually_all.2 fun f _ => atTopSubmodule f))
  obtain ⟨R', _, _, f, hf⟩ := existsMonoidCoreCondition (subgroupEquiv g r)
  obtain ⟨ν, hν⟩ : ∃ ν, ν = n + 2 + (c + 1) + (m + Fintype.card R') + (k + 1) * matrixInProof_11 +
    (C' * 2 + 1) + e' * e + e' := ⟨_, rfl⟩
  refine ⟨C, ν, fun L _ _ _ I c₀ t τ τ' S X Z T ξ ev N D polynomialInProof hZImpl => ?_⟩
  have x2Impl := D.two
  have finsuppAntidiagIffDegree : ∀ {a}, a ≤ ν → X ^ a ≤ X ^ ν := Nat.pow_le_pow_right (by omega)
  have a1 := mulMemAMembershipMem D.mod
  have hLocIdentity_2 := polynomialInProof.2.2.2.2.1
  obtain ⟨y1Impl, y2⟩ := hk (X ^ (k + 1)) ((Nat.le_succ k).trans (Nat.lt_pow_self x2Impl).le)
  have xl : X ≤ X ^ (k + 1) := Nat.le_self_pow k.succ_ne_zero X
  replace R := fun (u : elimAddCases g r M → Fin m) f h => R _ L S X _ Z T ξ ev N D.mod (x2Impl.trans xl) xl
    (pow_mul X _ matrixInProof_11 ▸ (finsuppAntidiagIffDegree (by omega)).trans hZImpl) _ (submoduleRename (f := f) h fun o => Option.elim o I.ζ u)
  obtain ⟨J, a, Q, q1Impl, q2Impl, q3Impl, q4Impl, q5, q6⟩ := Eq L T D.mod.basis (Fin m) ξ (fun _ => N) (fun _ => 0) X
    (Fintype.card_fin m).le x2Impl fun i => ⟨D.mod.pos, by simpa using D.mod.hs i,
      finrankPos D.mod (IntermediateField.subset_adjoin _ _ (Set.mem_range_self i))⟩
  have pointSubmodule : 1 + X ^ c ≤ X ^ (c + 1) := by
    have := Nat.mul_le_mul_left (X ^ c) x2Impl
    have := Nat.one_le_pow c X (by omega)
    rw [pow_succ]; omega
  have hSubmoduleIdentity_4 := fun Y (h : X ^ (c + 1) ≤ Y) => ((submoduleInProof_10.X 0).mul q2Impl).mono (pointSubmodule.trans h) ((one_mul _).trans_le
    (pow_le_pow_right₀ one_le_two (show X ^ c ≤ Y by omega)))
  obtain ⟨A, finrankEqProd⟩ := isOpenMemTarget D J
  obtain ⟨𝒮, Γ, ρ, s1, s2, s3Impl, s4Impl, cardGt, synthInstanceCheckSynthOrder⟩ := linearIndependentIdentity l2Impl j2Impl withReducibleInProof_5 hValuationSubringGtPowerSeries c0 ci c2 prodEqMul maxLeMaxRightMap hCardBound_3 b1Impl b hf q3Impl q4Impl (linearIndependentMemSubmodule matrixInProof_30 op D.mod
    (fun φ i => q5 φ i _ (by simp [IntegralClosureBounds.algebraMapInProof_2 φ (natCast_mem _ N) (a1 i)])) (i := I.ζ) (K := 8 * M ^ 2)
    (by have := valuationLtOne.maxIdentity.1; positivity) (sub_eq_zero.1 (by
      simpa using R I.u _ y1Impl (by
        have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 valuationLtOne.maxIdentity.1.ne'
        simp only [map_sub, map_pow, MvPolynomial.rename_X, map_one, MvPolynomial.aeval_X, Option.elim, hLocIdentity_2,
          ThetaGaloisOrbits.mvPolynomialInProof_7, InrInlCondition.powEqI, sub_eq_zero]
        convert ThetaGaloisAction.mulEqPow 1 using 2
        push_cast
        field_simp)))) (fun p hp h => by
      obtain ⟨n1, n2Impl, -⟩ := finrankEqProd p hp.2 h
      choose U u1 primrecGtUnpair wittVector using fun j => E2 (none, c₀) (p.2 ∘ cond j I.u' I.u) (fun f hf => by
        obtain ⟨h0, φ, -, h2⟩ := hp
        have := congrArg (val φ) (R (cond j I.u' I.u) f (y2 _ f hf) (by
          rw [MvPolynomial.aeval_rename, ← E1Impl _ _ (condDistinct_2 polynomialInProof j).1 (condDistinct_2 polynomialInProof j).2.1 f hf, (condDistinct_2 polynomialInProof j).2.2, ← hLocIdentity_2]
          exact congrArg (MvPolynomial.aeval · f) (funext fun o => o.rec rfl fun _ => rfl)))
        rw [IntegralClosureBounds.mvPolynomialIdentity_3 φ a1, ← funext h2, IntegralClosureBounds.valueEqZero_2, MvPolynomial.aeval_rename] at this
        rw [← this, ← hLocIdentity_2, ← show p.2 I.ζ = S I.ζ from h0]
        exact congrArg (MvPolynomial.aeval · f) (funext fun o => o.rec rfl fun _ => rfl)) ⟨⟨_, polynomialInProof.1⟩, by
          obtain ⟨U, μ, ⟨⟨U₀, v1, v2⟩, v3⟩, -, gLePow, -⟩ := cNePolynomial n1 C0 n2Impl (norm_nonneg p.2) (fun i =>
            (norm_le_pi_norm _ i).trans (by linarith [Real.add_one_le_exp ‖p.2‖])) j
          exact ⟨⟨U₀, (hT _).2 v1, Finset.prod_ne_zero_iff.2 fun c hc => (gLePow _ (v2 c hc)).1⟩,
            fun o => (v3 o).imp fun c hc => (gLePow _ hc).1⟩⟩
      exact ⟨U false, U true, u1 _, u1 _, primrecGtUnpair _, primrecGtUnpair _, hp.1.trans hLocIdentity_2, fun c =>
        ⟨(congrFun (wittVector false) c).symm, (congrFun (wittVector true) c).symm⟩⟩)
    ⟨rfl, ev, rfl, fun i => (D.mod.optionEquivLeftEqAeval i).symm⟩ (fun h => q1Impl (by
      rw [(mul_eq_zero.1 (D.mod.indep _ (hSubmoduleIdentity_4 Z ((finsuppAntidiagIffDegree (by omega)).trans hZImpl)) ((evalEqAeval_3 _ J).symm.trans
        h))).resolve_left (MvPolynomial.X_ne_zero 0)]
      exact dvd_zero _)) polynomialInProof
  clear R y1Impl y2 E1Impl E2 hk Eq q5
  replace finrankEqProd := fun p hp => finrankEqProd _ (cardGt p hp).1.2 (s1.mem p hp).1
  have algebraMapIdentity_3 : ∀ j (v : submoduleInProof_9 (subgroupEquiv g r)), cond j (tj true v) (tj false v) = tj j v := fun j v => j.rec rfl rfl
  have evalFderiv := fun p hp j => algebraMapIdentity_3 j _ ▸ condDistinct_2 (cardGt p hp).2.2 j
  have logLeSubmodule : (2 : ℝ) ≤ X := Nat.ofNat_le_cast.2 x2Impl
  have one : ∀ {R : ℝ}, 1 ≤ R → 1 ≤ 2 * X * R := fun h => one_le_mul_of_one_le_of_one_le (by linarith) h
  refine ⟨J, 𝒮, Γ, ρ, ⟨q1Impl, ⟨size p1 (submoduleRename (hSubmoduleIdentity_4 _ le_rfl) _) (le_trans ?_ (finsuppAntidiagIffDegree (a := n + 2 + (c + 1)) (by omega))),
    s1, s2, fun p hp => ⟨(cardGt p hp).2.1 ▸ ((hCardBound_3 g r g r).1 _ _).1.2 ⟨(evalFderiv p hp _).1, (evalFderiv p hp _).1⟩, (cardGt p hp).2.1⟩,
    fun γ => ⟨(s4Impl γ).1, (s4Impl γ).2.1, fun j => ((b.mem _).1 ((s4Impl γ).2.2 j).1).1⟩, fun w => (s3Impl w).imp fun F h =>
      ⟨h.1.trans (Nat.cast_le.2 ((Nat.mul_le_mul_left _ (Nat.lt_pow_self x2Impl).le).trans
        ((pow_add _ _ _).ge.trans (finsuppAntidiagIffDegree (by omega))))), h.2⟩, fun p hp R hR hw j => lo I X t _ _ _ j _ _ (evalFderiv p hp j).1
      (finrankEqProd p hp).1 (finrankEqProd p hp).2.1 (one hR) ((finrankEqProd p hp).2.2 R hR hw).1 (evalFderiv p hp j).2.1 (evalFderiv p hp j).2.2 ?_,
    ⟨C2Impl * (2 * X + X * A), fun p hp R hR hw hh j i i' => (mapDomainEqDegree I C X t _ _ _ j _ _ (evalFderiv p hp j).1 (finrankEqProd p hp).1 C0
      (finrankEqProd p hp).2.1 (one hR) ((finrankEqProd p hp).2.2 R hR hw).1 (evalFderiv p hp j).2.1 (evalFderiv p hp j).2.2
      (((finrankEqProd p hp).2.2 R hR hw).2 hh) i i').trans_eq (by ring)⟩, fun W hW p hp h => ?_⟩,
    fun j γ => (s4Impl γ).2.2 j, fun p hp => ⟨(cardGt p hp).2.2, (cardGt p hp).1.2⟩, q6⟩, synthInstanceCheckSynthOrder⟩
  · rw [Fintype.card_option, Fintype.card_fin, pow_add _ (n + 2)]
    exact Nat.mul_le_mul_right _ (Nat.lt_pow_self x2Impl).le
  · rw [← mul_assoc, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans hR)
    exact_mod_cast (Nat.mul_le_mul_right X (Nat.lt_pow_self x2Impl).le).trans ((pow_succ _ _).ge.trans
      (finsuppAntidiagIffDegree (a := C' * 2 + 1) (by omega)))
  · obtain ⟨⟨-, φ, e1, e2⟩, e3Impl, e4⟩ := cardGt p hp
    obtain ⟨k, d, k1Impl, k2Impl, k3, k4⟩ := finiteDimensionalNeIsIntegral_2 p1 h3 D.mod φ hW (e1 ▸ h)
    have bddSigmaLe := (pow_one X).ge.trans (finsuppAntidiagIffDegree (by omega))
    have uniformPointsIffValuationSubring : (1 : ℝ) ≤ (X ^ ν : ℕ) + W := le_add_of_le_of_nonneg (Nat.one_le_cast.2 (by omega)) hW
    obtain ⟨⟨N', r1, r2⟩, addBound⟩ := ar I c₀ _ _ _ k d _ _ e4 k3 (le_add_of_le_of_nonneg (by linarith) (by positivity))
      (fun i => (e2 i : p.2.2 i = _).symm ▸ k4 i) (he X _ _ W x2Impl bddSigmaLe hW k2Impl).2
    simp only [algebraMapIdentity_3] at addBound
    refine ⟨⟨N', e3Impl ▸ r1, r2.trans ((pow_mul _ _ _).ge.trans (pow_le_pow_right₀ uniformPointsIffValuationSubring (by omega)))⟩, fun j =>
      (addBound j).imp fun α h => ⟨h.1, fun x y => (h.2 x y).trans ((pow_le_pow_right₀ uniformPointsIffValuationSubring (by omega)).trans
        ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)))⟩⟩

end OptimalSubvarieties.MonoidSymTheory
