import P.EffectiveAbelianVarieties.AbelianVarietyEncoding.IsForm
import P.EffectiveAbelianVarieties.AbelianVarietyEnumeration.ExpKerCondition
import P.EffectiveAbelianVarieties.AbelianVarietyEncoding.RangeSumCondition

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K Matrix Module NumberField Height GaloisIsCommMonObjOfIsProperOfTheory MvPolynomial

variable {K : snocLast} [NumberField K] {A : OverSpecGrpGaloisData K} {e : AlgebraicNumbers →+* ℂ} {g k m n B : ℕ} {F : AlgebraicNumbersChartOpensComplex A e g}
  {X : UniformlyEncardCondition g k (Pt A (e.comp (algebraMap K AlgebraicNumbers))) (GaloisIsCommMonObjOfIsProperOfTheory.submoduleMatrix_2 (e '' K))} {ω c : ℂ}

theorem classesEqTable (frames : NumberFieldZModCarrierCondition) (linear : NumberFieldAlgebraicNumbersCondition) (linar : NumberFieldAlgebraicNumbersCondition_4)
    (liftInProof_7 : SubmoduleSpanCondition_9) (cover : F.ChartMvPolynomialChartAtSourceData X) {b D H : ℕ} (hg : g ≤ b) (hn : 2 ≤ n) (hK : finrank ℚ K ≤ n)
    (existsMvPolynomialTotalDegree : ∀ z ∈ K, PrimeAlgebraicNumbersCondition_2 n z) (good : DimCondition_2 g n A) (c₀ : c ≠ 0) (h : X.LowOrbitRangeActionData (framesInProof g k) B ω)
    (low : ∀ b, X.IsAlgebraicLowActionData (framesInProof g k) B (c • X.evalIdentity_10 b) ∧ ∀ σ : RingAut ℂ, σ ω = ω →
      ∀ x, X.map (framesInProof g k • x) = 0 → σ (c * X.evalIdentity_10 b x) = c * X.evalIdentity_10 b x)
    (hD : framesInProof_2 b n k B + n * B * (2 * framesInProof b k ^ 2) + B = D) (hH : 3 ^ (D * D) = H) :
    ∃ m, ∃ C : SpacePtsConditionCondition g k m, C.IsAdmissibleImpl K n ∧ C.MatrixDerivationCondition ((H * H) ^ H * 2 ^ H * H ^ H + H + (k + D + D)) ∧
      C.DenMinpolyCondition A ∧ (∀ a, X.map (weierstrassPIdentity (SpanBoundArithmeticActionCondition.up a)) = 0 → a ∈ C.classes) ∧
        ∀ l a, valuationIdentity_4 (16 * k) X.Ω (nNeValuation (denseInProof_2 g k) (SpanBoundArithmeticActionCondition.up l)) a = c⁻¹ * e (C.table l a) := by
  have k₀ := X.ne_zero
  have M₀ : framesInProof g k ≠ 0 := by
    unfold framesInProof denseInProof
    positivity
  obtain ⟨m, hm, ψ, s, hψ⟩ := UniformlyEncardCondition.existsOrbitLin M₀ (Nat.mul_dvd_mul_right (dvd_mul_right _ _) k) h c₀
    (fun b => (low b).1) fun b σ => (low b).2 σ.1
  obtain ⟨f, Λ, model⟩ := s.existsIsThetaCastSmulEqNsmul
  obtain ⟨A', ch, iso, origin, points⟩ := flatLeCard frames linear cover s model fun i => (hψ i).isAlgebraicAdjoin
  have zero : X.map (framesInProof g k • 0) = 0 := by simp
  choose o ho using fun i => zMemAlgebraMap (K := K) e ((hψ i).low 0 zero).isAlgebraicAdjoin_4 fun σ => by
    simpa using s.subsingletonElimInProof σ i 1 0 0 one_ne_zero (by simp) (by simp)
  replace hm : m ≤ (16 * k) ^ (2 * b) * B :=
    hm.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega)))
  have hr := mulLeMulPowLePowLeftLe (N := 16 * k) (by omega) hg
  have T₀ : denseInProof_2 g k ≠ 0 := left_ne_zero_of_mul M₀
  have tor (l) : X.map (framesInProof g k • nNeValuation (denseInProof_2 g k) l) = 0 := by
    rw [nNeValuation, show framesInProof g k = k * denseInProof_2 g k from mul_comm _ _, mul_smul,
      ← Nat.cast_smul_eq_nsmul ℝ (denseInProof_2 g k), smul_inv_smul₀ (Nat.cast_ne_zero.2 T₀), X.exponent]
  obtain ⟨L₀, _, -, eReal_5, mem⟩ := existsNumberFieldFinrank_2 e h.low.isAlgebraicAdjoin_4 h.orbit
  obtain ⟨L, _, le, deg, table⟩ := X.finrankEqValuationIdentity (B := B) (c := c) T₀ (dvd_mul_right _ _) L₀ fun a x hx =>
    (mem _ ((low a).1.low x hx).isAlgebraicAdjoin_4 fun σ q => (low a).2 σ.1 q x hx).imp fun y q =>
      ⟨q.1, q.2, by rw [q.2]; exact (low a).1.low x hx⟩
  choose w w₁ w₂ w₃ using table
  choose v v₁ v₂ using fun i l => mem _ ((hψ i).low _ (tor l)).isAlgebraicAdjoin_4 fun σ q =>
    ((s.subsingletonElimInProof σ i).mulSmulAIdentityEq M₀ (h.fixed σ q) (tor l)).symm
  obtain ⟨S, len, rat, ker⟩ := s.mvPolynomialNeAeval_3 M₀ dvd_rfl h hψ
  have t0 : nNeValuation (ν := Fin g) (denseInProof_2 g k) 0 = 0 := by ext <;> simp [nNeValuation, weierstrassPIdentity]
  have spanBound (a : toLexInProof (Fin g) 8) (a') (q : SpanBoundArithmeticActionCondition.up a' = (2 * k) • SpanBoundArithmeticActionCondition.up a) : e (w 0 a') = c * intermediateFieldInProof_3 8 X.Ω a := by
    have : mvPolynomialEqAeval a' = mvPolynomialEqAeval a := by
      rw [SpanBoundArithmeticActionCondition.wittVectorIdentity, SpanBoundArithmeticActionCondition.wittVectorIdentity, q, ← natCast_zsmul, SpanBoundArithmeticActionCondition.symEq, smul_smul]
      congr 1
      push_cast
      field_simp
      norm_num
    simp [w₂, t0, valuationIdentityEqIntermediate X.pNeEval, algebraicIndependentEqZero, sym, SpanBoundArithmeticActionCondition.oneIdentity, intermediateFieldInProof_3, this]
  have lt (a : Fin 8) : 2 * k * a < 16 * k := by nlinarith [a.2, k₀.bot_lt]
  choose y hy using fun a : toLexInProof (Fin g) 8 => (⟨_, spanBound a (fun i => ⟨_, lt (a.1 i)⟩, fun i => ⟨_, lt (a.2 i)⟩)
    (by ext <;> simp [SpanBoundArithmeticActionCondition.up])⟩ : ∃ y, e y = c * intermediateFieldInProof_3 8 X.Ω a)
  let R := LinearMap.funLeft ℂ ℂ fun l : toLexInProof (Fin g) (16 * k * denseInProof_2 g k) => nNeValuation (denseInProof_2 g k) (SpanBoundArithmeticActionCondition.up l)
  have col (a) (d : DetIdentityCondition X.map.ker ((16 : ℝ) • mvPolynomialEqAeval a)) : (e ∘ fun l => w (SpanBoundArithmeticActionCondition.up l) a) = c • R (X.evalIdentity_10 a) :=
    funext fun l => (w₂ _ _).trans (by rw [valuationIdentityEqIntermediate X.pNeEval, UniformlyEncardCondition.evalIdentity_10, ite_eq_left d]; rfl)
  have val (i) : (e ∘ fun l => v i (SpanBoundArithmeticActionCondition.up l)) = R (ψ i) := funext fun l => v₂ _ _
  have form (u : (Fin (denseInProof g (16 * k)) → Fin m) → AlgebraicNumbers) (z : Fin m → AlgebraicNumbers) :
      e (∑ μ, u μ * ∏ j, z (μ j)) = ∑ μ, e (u μ) * ∏ j, (e ∘ z) (μ j) := by simp
  have := NeZero.mk k₀
  have rep : IdealSpanCondition e y (intermediateFieldInProof_3 8 X.Ω) := ⟨c⁻¹, inv_ne_zero c₀, funext fun a => by simp [hy, c₀]⟩
  have fix (l : toLexInProof (Fin g) (16 * k * denseInProof_2 g k)) (a : toLexInProof (Fin g) k) (ha : X.map (weierstrassPIdentity (SpanBoundArithmeticActionCondition.up a)) = 0) (t)
      (q : SpanBoundArithmeticActionCondition.up l = (4 * denseInProof_2 g k) • (SpanBoundArithmeticActionCondition.up a + k • t)) (i j) (γ : DualCondition K)
      (p : ∀ P : MatrixMvPolynomialMatrixZeroLocus A, 4 ^ 2 • P = 0 → γ • P = P) :
      γ.1 (v i (SpanBoundArithmeticActionCondition.up l) / v j (SpanBoundArithmeticActionCondition.up l)) = v i (SpanBoundArithmeticActionCondition.up l) / v j (SpanBoundArithmeticActionCondition.up l) := by
    have z (i) := cover.isLocalRingIdentity (s.subsingletonElimInProof · i) (x := weierstrassPIdentity (SpanBoundArithmeticActionCondition.up a + k • t)) (by
      rw [SpanBoundArithmeticActionCondition.addIdentity_8, ← natCast_zsmul, SpanBoundArithmeticActionCondition.symEq, Int.cast_natCast, Nat.cast_smul_eq_nsmul, map_add, X.exponent,
        add_zero]
      exact ha) ((v₂ i (SpanBoundArithmeticActionCondition.up l)).trans (congrArg _ (by
        rw [q, nNeValuation, ← natCast_zsmul, SpanBoundArithmeticActionCondition.symEq, smul_smul, ← Nat.cast_smul_eq_nsmul ℝ 4]
        congr 1
        push_cast
        field_simp))) γ p
    rw [map_div₀, z, z]
  refine ⟨m, ⟨{a | X.map (weierstrassPIdentity (SpanBoundArithmeticActionCondition.up a)) = 0}, fun l => w (SpanBoundArithmeticActionCondition.up l), y, fun i l => v i (SpanBoundArithmeticActionCondition.up l), fun i => o i, S⟩,
    ⟨k₀, ⟨0, (congrArg _ (by ext <;> simp [weierstrassPIdentity, SpanBoundArithmeticActionCondition.up])).trans (map_zero _), rfl⟩,
      ⟨e, _, c⁻¹, X.pNeEval, inv_ne_zero c₀, fun l a => by rw [w₂, inv_mul_cancel_left₀ c₀]⟩,
      le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_), fun u => .trans ⟨fun z x => ?_, fun z l => ?_⟩ (ker u),
      ⟨fun i => (o i).2, fun Q q μ => (rat Q q μ).elim fun x p => p.1 ▸ x.2⟩, fun l q => ?_,
      ((linar K A e g F _ k n y hn k₀ cover.expKer rep).1 good).1, fun l a ha t q i j =>
        algebraMapAlgebraicNumbers_2 hn existsMvPolynomialTotalDegree good.2 (fix l a ha t q i j)⟩, ?_, ?_, fun _ ha => ha,
      fun l a => by rw [w₂, inv_mul_cancel_left₀ c₀]⟩
  · rintro _ ⟨i, rfl⟩
    refine vMemSubmodule e (val i ▸ Submodule.mem_comap.1 (Submodule.span_le.2 ?_
      (liftInProof_7 _ _ _ _ X _ (s.isTheta i))))
    rintro _ ⟨a, rfl⟩
    by_cases d : DetIdentityCondition X.map.ker ((16 : ℝ) • mvPolynomialEqAeval a)
    · exact Submodule.mem_comap.2 ((Submodule.smul_mem_iff _ c₀).1
        (Submodule.subset_span ⟨_, ⟨a, (X.subDivisibility_2 a).1 d, rfl⟩, col a d⟩))
    · rw [UniformlyEncardCondition.evalIdentity_10, ite_eq_right d]
      exact zero_mem _
  · rintro _ ⟨a, d, rfl⟩
    refine vMemSubmodule e (col a ((X.subDivisibility_2 a).2 d) ▸ Submodule.smul_mem _ _
      (Submodule.mem_comap.1 (Submodule.span_le.2 ?_ (s.genInProof a))))
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨_, ⟨i, rfl⟩, val i⟩
  · have hom : (∑ μ, C (e (u μ)) * ∏ j, MvPolynomial.X (μ j) : MvPolynomial _ ℂ).IsHomogeneous _ :=
      IsHomogeneous.sum _ _ _ fun μ _ => IsHomogeneous.C_mul
        (IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun j _ => isHomogeneous_X ℂ (μ j)) _
    have sec := WittVectorMvPolynomialCondition.eval (w := 1) (x := fun x i => ψ i x) (fun i => (s.isTheta i).formInProof) hom
    simp only [map_sum, map_mul, eval_C, map_prod, eval_X] at sec
    refine congrFun (sec.gEqZero_3 X.pNeEval (.mul_right (by decide) _) T₀ (by simp [denseInProof_2]) fun l => ?_) x
    simpa [v₂] using congrArg e (z l)
  · exact e.injective (by simpa [v₂] using z _)
  · exact ⟨fun i => e.injective (by simpa [v₂, q, t0] using (ho i).symm),
      fun a a' p => e.injective (((congrArg (e <| w · a') q).trans (spanBound a a' p)).trans (hy a).symm)⟩
  · have n₁ : 1 ≤ finrank ℚ K := finrank_pos
    have factorialBound : (m ^ denseInProof g (16 * k)) ^ 2 * (actionInProof_2 B (denseInProof g (16 * k) * actionInProof_2 B B) + 1) *
        finrank ℚ K ≤ framesInProof_2 b n k B := by
      rw [framesInProof_2, add_assoc, add_assoc, add_assoc]
      refine le_trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left ?_ 2) ?_) hK) le_self_add
      · exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) hr)
      · unfold actionInProof_2
        gcongr
    have small : m ≤ framesInProof_2 b n k B ∧ n ≤ framesInProof_2 b n k B ∧ actionInProof_2 B B ≤ framesInProof_2 b n k B := by
      have := Nat.le_mul_of_pos_right (actionInProof_2 B B) (two_pos.trans_le hn)
      unfold framesInProof_2
      omega
    have subMembership : denseInProof_2 g k ≤ framesInProof b k :=
      (Nat.mul_le_mul_left _ hr).trans (Nat.le_mul_of_pos_right _ k₀.bot_lt)
    replace deg : finrank ℚ L ≤ D := (deg.trans (Nat.mul_le_mul (eReal_5.trans (Nat.mul_le_mul_right _ hK))
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left subMembership _)))).trans (hD ▸ le_add_right le_add_self)
    replace len := len.trans ((Nat.le_self_pow two_ne_zero _).trans ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans
      ((Nat.le_mul_of_pos_right _ n₁).trans factorialBound)))
    have hB : framesInProof_2 b n k B ≤ D ∧ B ≤ D := hD ▸ ⟨le_add_right le_self_add, le_add_self⟩
    have short {z} (p : z ∈ L) (q : NumberFieldLogHeightCondition_3 D (e z)) := encEqA (algebraMap L AlgebraicNumbers) ⟨z, p⟩ deg
      ((NumberFieldLogHeightCondition_3.logHeightLeFinrank_5 (i := e.comp (algebraMap L AlgebraicNumbers)) q).trans (by push_cast; gcongr)) hH
    refine ⟨le_add_left (add_le_add (add_le_add le_rfl (small.1.trans hB.1)) (len.trans hB.1)), fun z hz =>
      Exists.imp (fun P q => ⟨q.1, le_add_right (le_add_left q.2.1), fun i => le_add_right (le_add_right (q.2.2.1 i)),
        q.2.2.2⟩) (?_ : ∃ P : Polynomial ℤ, P ≠ 0 ∧ P.natDegree ≤ H ∧
          (∀ i, (P.coeff i).natAbs ≤ (H * H) ^ H * 2 ^ H * H ^ H) ∧ Polynomial.aeval z P = 0)⟩
    rcases hz with ⟨l, a, rfl⟩ | ⟨i, l, rfl⟩ | ⟨Q, q, μ, rfl⟩
    · exact short (w₁ _ _) ((w₃ _ _).mono (Nat.cast_le.2 hB.2))
    · exact short (le (v₁ _ _)) (v₂ _ _ ▸ ((hψ i).low _ (tor _)).mono (Nat.cast_le.2 (small.2.2.trans hB.1)))
    · obtain ⟨x, p, r⟩ := rat Q q μ
      exact p ▸ encEqA (algebraMap K AlgebraicNumbers) x (hK.trans (small.2.1.trans hB.1))
        (r.trans (Nat.cast_le.2 ((factorialBound.trans hB.1).trans (Nat.le_mul_self D)))) hH
  refine SpacePtsConditionCondition.DenMinpolyCondition.originPoints ⟨ch, origin _ (funext ho), fun z => (points z).trans
    (and_congr_right fun z₀ => ⟨?_, fun hz => by_contra fun off => ?_⟩)⟩ iso
  · rintro ⟨x, a, hz⟩ u hu
    obtain ⟨P, hP⟩ := X.pNeEval.algebraMapEqAeval
    obtain ⟨x, rfl⟩ := P.surjective x
    obtain ⟨d, -, hd⟩ := model.value x
    rw [hP, hd, smul_smul] at hz
    generalize a * d = t at hz
    refine e.injective ((form u z).trans ?_)
    simp only [hz, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, mul_left_comm _ (∏ _j, t), map_zero,
      ← Finset.mul_sum, (ker u).2 (Submodule.subset_span hu), mul_zero]
  · obtain ⟨Q, hQ, Q₀, Q₁⟩ := model.isHomogeneousIffClosure s (y := e ∘ z)
      (fun h0 => z₀ (funext fun i => e.injective ((congrFun h0 i).trans (map_zero e).symm))) fun x a q => off ⟨x, a, q⟩
    obtain ⟨u, u₀, u₁, -⟩ := s.sumNeLogHeight_2 M₀ dvd_rfl h hψ (e.comp (algebraMap K AlgebraicNumbers))
      (fun _ => zMemAlgebraMap e) hQ Q₀ Q₁
    exact u₁ ((form (fun μ => u μ) z).symm.trans ((map_eq_zero e).2 ((Submodule.span_le (p := LinearMap.ker
      (Fintype.linearCombination AlgebraicNumbers fun μ : Fin _ → Fin m => ∏ j, z (μ j)))).2 (fun Q q => hz Q q) ((ker _).1 u₀))))

attribute [local irreducible] Computable in
theorem computableDistinct {β : ℕ → ℕ} (hβ : Computable β) (frames : NumberFieldZModCarrierCondition) (linear : NumberFieldAlgebraicNumbersCondition)
    (covers : ElimCondition_2 β) (mulIdentity_79 : ComputableEvalIdentityCondition β) (linar : NumberFieldAlgebraicNumbersCondition_4) (formallyUnramifiedLocalization : NumberFieldPrimeCondition_4)
    (liftInProof_7 : SubmoduleSpanCondition_9) : ∃ q H, Computable q ∧ Computable₂ H ∧ (∀ n, q n ≠ 0) ∧ NumberFieldFinrankCondition_51 β q H := by
  obtain ⟨r, hr, covers⟩ := covers
  obtain ⟨B, hB, mulIdentity_79⟩ := mulIdentity_79
  have h₀ : Computable fun x : ℕ × ℕ => β x.1 := hβ.comp .fst
  have h₁ : Computable fun x : ℕ × ℕ => framesInProof (β x.1) x.2 := by
    unfold framesInProof denseInProof
    fun_prop
  have h₂ : Computable fun x : ℕ × ℕ => B x.1 (framesInProof (β x.1) x.2) := hB.comp .fst h₁
  have h₃ : Computable fun x : ℕ × ℕ => framesInProof_2 (β x.1) x.1 x.2 (B x.1 (framesInProof (β x.1) x.2)) := by
    obtain ⟨s, hs, e⟩ : ∃ s : ℕ × ℕ → ℕ, Computable s ∧ ∀ x, s x = denseInProof (β x.1) (16 * x.2) :=
      ⟨_, by unfold denseInProof; fun_prop, fun _ => rfl⟩
    obtain ⟨u, hu, e'⟩ : ∃ u : ℕ × ℕ → ℕ, Computable u ∧ ∀ x, u x = B x.1 (framesInProof (β x.1) x.2) :=
      ⟨_, h₂, fun _ => rfl⟩
    obtain ⟨t, ht, e''⟩ : ∃ t : ℕ × ℕ → ℕ, Computable t ∧ ∀ x, t x = actionInProof_2 (u x) (u x) :=
      ⟨_, by unfold actionInProof_2; fun_prop, fun _ => rfl⟩
    simp only [framesInProof_2, ← e, ← e', ← e'']
    unfold actionInProof_2
    fun_prop
  obtain ⟨D, hD, eq⟩ : ∃ D : ℕ × ℕ → ℕ, Computable D ∧ ∀ n k, framesInProof_2 (β n) n k (B n (framesInProof (β n) k)) +
      n * B n (framesInProof (β n) k) * (2 * framesInProof (β n) k ^ 2) + B n (framesInProof (β n) k) = D (n, k) :=
    ⟨_, AlgebraicNumberSetting.affineHeightIdeal.add (AlgebraicNumberSetting.affineHeightIdeal.add h₃ (AlgebraicNumberSetting.affineHeightIdeal.mul (AlgebraicNumberSetting.affineHeightIdeal.mul .fst h₂)
      (AlgebraicNumberSetting.affineHeightIdeal.mul (.const 2) (AlgebraicNumberSetting.affineHeightIdeal.pow h₁ (.const 2))))) h₂, fun _ _ => rfl⟩
  obtain ⟨H, hH, eq'⟩ : ∃ H : ℕ × ℕ → ℕ, Computable H ∧ ∀ x, 3 ^ (D x * D x) = H x := ⟨_, by fun_prop, fun _ => rfl⟩
  have h₄ : Computable fun x : ℕ × ℕ => (H x * H x) ^ H x * 2 ^ H x * H x ^ H x + H x + (x.2 + D x + D x) := by
    fun_prop
  refine ⟨fun n => (r n).factorial, fun n k => (H (n, k) * H (n, k)) ^ H (n, k) * 2 ^ H (n, k) *
    H (n, k) ^ H (n, k) + H (n, k) + (k + D (n, k) + D (n, k)), by fun_prop, h₄, fun _ => Nat.factorial_ne_zero _,
    fun K _ n A k R ζ hn hd metricStrictBound ⟨d₂, good⟩ k₀ dvd root => ?_⟩
  have d₁ := hd.trans (min_le_left _ _)
  have hK := And.intro (hd.trans (min_le_right _ _)) metricStrictBound
  have : NeZero (denseInProof_2 (dim A) k) := ⟨by unfold denseInProof_2 denseInProof; positivity⟩
  obtain ⟨e, he⟩ := isPrimitiveRootIffAlgebraicNumbers.1 root
  obtain ⟨F⟩ := ((frames K).2 A e).1
  obtain ⟨Y, cover⟩ := covers n K A e _ F d₁ d₂ hK good
  obtain ⟨j, hj⟩ : (r n).factorial ∣ k := ((dvd_mul_right _ _).mul_right _).trans dvd
  let X : UniformlyEncardCondition (dim A) k (Pt A (e.comp (algebraMap K AlgebraicNumbers))) (GaloisIsCommMonObjOfIsProperOfTheory.submoduleMatrix_2 (e '' K)) :=
    { Y with
      ne_zero := k₀
      exponent := fun l => by rw [hj, mul_nsmul, map_nsmul, Y.exponent, nsmul_zero] }
  obtain ⟨c, ω, c₀, h, low⟩ := mulIdentity_79 n (framesInProof (β n) k) K A e _ F d₁ d₂ hK good _
    (framesInProof (dim A) k) X (by unfold framesInProof denseInProof; positivity)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (mulLeMulPowLePowLeftLe (by omega) d₂)))
    ((dvd_mul_right _ _).mul_right _) cover
  obtain ⟨m, C, valid, small, hValidSmall, classes, table⟩ := classesEqTable (X := X) frames linear
    linar liftInProof_7 cover d₂ hn hK.1 ((formallyUnramifiedLocalization K n).2 fun p _ lt q => lt.not_ge
      ((Nat.le_of_dvd (Int.natAbs_pos.2 (discr_ne_zero K)) (Int.natCast_dvd.1 q)).trans metricStrictBound))
    ⟨le_rfl, good⟩ c₀ h low (eq n k) (eq' (n, k))
  refine ⟨m, C, valid, small, hValidSmall, dvd, fun a ⟨t, ht⟩ => classes a ?_, e, X.Ω, c⁻¹, he, X.pNeEval,
    inv_ne_zero c₀, table⟩
  rw [ht, ← natCast_zsmul, SpanBoundArithmeticActionCondition.symEq, Int.cast_natCast, Nat.cast_smul_eq_nsmul]
  exact Y.exponent t

end ExplicitAbelianVarieties
