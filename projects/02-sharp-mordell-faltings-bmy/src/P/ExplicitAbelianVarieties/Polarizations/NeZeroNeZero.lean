import P.ExplicitAbelianVarieties.Polarizations.ExpKerCondition
import P.ExplicitAbelianVarieties.Polarizations.Cover

section

open ExplicitBounds.DimCondition ExplicitBounds.NatRecIntEquivNatTheory ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix Module NumberField Height MvPolynomial

variable {K : intermediateFieldInProof_5} [NumberField K] {A : OverSpecGrpData K} {e : AlgebraicClosureCarrier →+* ℂ} {g k m n B : ℕ}
    {F : AlgebraicNumbersChartOpensComplex A e g}
  {X : UniformlyEncardCondition g k (AdditiveOverSpecCarrier A (e.comp (algebraMap K AlgebraicClosureCarrier))) (subgroupRingAut_2 (e '' K))} {ω c : ℂ}

theorem classesEqTable (frames : NumberFieldZModCarrierCondition) (linear : NumberFieldAlgebraicNumbersCondition)
    (linar : NumberFieldAlgebraicNumbersCondition_4)
    (liftInProof_7 : SubmoduleSpanCondition_9) (cover : F.ChartMvPolynomialChartAtSourceData X) {b D H : ℕ} (hg : g ≤ b) (hn : 2 ≤ n)
      (hK : finrank ℚ K ≤ n)
    (existsMvPolynomialTotalDegree : ∀ z ∈ K, PrimeAlgebraicNumbersCondition_2 n z) (good : DimCondition_2 g n A) (c₀ : c ≠ 0)
      (h : X.LowOrbitRangeActionData (framesInProof g k) B ω)
    (low : ∀ b, X.IsAlgebraicLowActionData (framesInProof g k) B (c • X.evalIdentity_10 b) ∧ ∀ σ : RingAut ℂ, σ ω = ω →
      ∀ x, X.map (framesInProof g k • x) = 0 → σ (c * X.evalIdentity_10 b x) = c * X.evalIdentity_10 b x)
    (hD : framesInProof_2 b n k B + n * B * (2 * framesInProof b k ^ 2) + B = D) (hH : 3 ^ (D * D) = H) :
    ∃ m, ∃ C : SpacePtsConditionCondition g k m, C.IsAdmissibleImpl K n ∧
      C.MatrixDerivationCondition ((H * H) ^ H * 2 ^ H * H ^ H + H + (k + D + D)) ∧
      C.DenMinpolyCondition A ∧ (∀ a, X.map (explicitBounds_2 (valuationInteger a)) = 0 → a ∈ C.classes) ∧
        ∀ l a, valuationIdentity_4 (16 * k) X.Ω (nNeValuation (denseInProof_2 g k) (valuationInteger l)) a = c⁻¹ * e
          (C.table l a) := by
  have k₀ := X.ne_zero
  have M₀ : framesInProof g k ≠ 0 := by
    unfold framesInProof denseInProof
    positivity
  obtain ⟨m, hm, ψ, s, hψ⟩ :=
    UniformlyEncardCondition.existsOrbitLin M₀ (Nat.mul_dvd_mul_right (dvd_mul_right _ _) k) h c₀
    (fun b => (low b).1) fun b σ => (low b).2 σ.1
  obtain ⟨f, Λ, model⟩ := s.existsIsThetaCastSmulEqNsmul
  obtain ⟨A', ch, iso, origin, points⟩ :=
    flatLeCard frames linear cover s model fun i => (hψ i).isAlgebraicAdjoin
  have zero : X.map (framesInProof g k • 0) = 0 := by simp
  choose o ho using fun i =>
    zMemAlgebraMap (K := K) e ((hψ i).low 0 zero).isAlgebraicAdjoin_4 fun σ => by
    simpa using s.subsingletonElimInProof σ i 1 0 0 one_ne_zero (by simp) (by simp)
  replace hm : m ≤ (16 * k) ^ (2 * b) * B :=
    hm.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega)))
  have hr := mulLeMulPowLePowLeftLe (N := 16 * k) (by omega) hg
  have T₀ : denseInProof_2 g k ≠ 0 := left_ne_zero_of_mul M₀
  have tor (l) : X.map (framesInProof g k • nNeValuation (denseInProof_2 g k) l) = 0 := by
    rw [nNeValuation, show framesInProof g k = k * denseInProof_2 g k from mul_comm _ _, mul_smul,
      ← Nat.cast_smul_eq_nsmul ℝ (denseInProof_2 g k), smul_inv_smul₀ (Nat.cast_ne_zero.2 T₀),
        X.exponent]
  obtain ⟨L₀, _, -, eReal_5, mem⟩ := existsNumberFieldFinrank_2 e h.low.isAlgebraicAdjoin_4 h.orbit
  obtain ⟨L, _, le, deg, table⟩ :=
    X.finrankEqValuationIdentity (B := B) (c := c) T₀ (dvd_mul_right _ _) L₀ fun a x hx =>
    (mem _ ((low a).1.low x hx).isAlgebraicAdjoin_4 fun σ q => (low a).2 σ.1 q x hx).imp fun y q =>
      ⟨q.1, q.2, by rw [q.2]; exact (low a).1.low x hx⟩
  choose w w₁ w₂ w₃ using table
  choose v v₁ v₂ using fun i l => mem _ ((hψ i).low _ (tor l)).isAlgebraicAdjoin_4 fun σ q =>
    ((s.subsingletonElimInProof σ i).mulSmulAIdentityEq M₀ (h.fixed σ q) (tor l)).symm
  obtain ⟨S, len, rat, ker⟩ := s.mvPolynomialNeAeval_3 M₀ dvd_rfl h hψ
  have t0 : nNeValuation (ν := Fin g) (denseInProof_2 g k) 0 = 0 := by ext <;> simp [nNeValuation, explicitBounds_2]
  have spanBound (a : FactorialCarrier (Fin g) 8) (a') (q : valuationInteger a' = (2 * k) • valuationInteger a) :
    e (w 0 a') = c * intermediateFieldInProof_3 8 X.Ω a := by
    have : explicitBounds_4 a' = explicitBounds_4 a := by
      rw [valuationIntegerIdentity, valuationIntegerIdentity, q,
        ← natCast_zsmul, explicitBoundsEq, smul_smul]
      congr 1
      push_cast
      field_simp
      norm_num
    simp [w₂, t0, valuationIdentityIdentity_8 X.pNeEval, expDifferentiable, explicitBounds, expEqOne,
      intermediateFieldInProof_3, this]
  have lt (a : Fin 8) : 2 * k * a < 16 * k := by nlinarith [a.2, k₀.bot_lt]
  choose y hy using fun a : FactorialCarrier (Fin g) 8 =>
    (⟨_, spanBound a (fun i => ⟨_, lt (a.1 i)⟩, fun i => ⟨_, lt (a.2 i)⟩)
    (by ext <;> simp [valuationInteger])⟩ : ∃ y, e y = c * intermediateFieldInProof_3 8 X.Ω a)
  let R := LinearMap.funLeft ℂ ℂ fun l : FactorialCarrier (Fin g) (16 * k * denseInProof_2 g k) =>
    nNeValuation (denseInProof_2 g k) (valuationInteger l)
  have col (a) (d : DetIdentityCondition X.map.ker ((16 : ℝ) • explicitBounds_4 a)) :
    (e ∘ fun l => w (valuationInteger l) a) = c • R (X.evalIdentity_10 a) :=
    funext fun l => (w₂ _ _).trans (by
      rw [valuationIdentityIdentity_8 X.pNeEval, UniformlyEncardCondition.evalIdentity_10, ite_eq_left d]; rfl)
  have val (i) : (e ∘ fun l => v i (valuationInteger l)) = R (ψ i) := funext fun l => v₂ _ _
  have form (u : (Fin (denseInProof g (16 * k)) → Fin m) → AlgebraicClosureCarrier) (z : Fin m → AlgebraicClosureCarrier) :
      e (∑ μ, u μ * ∏ j, z (μ j)) = ∑ μ, e (u μ) * ∏ j, (e ∘ z) (μ j) := by simp
  have := NeZero.mk k₀
  have rep : IdealSpanCondition e y (intermediateFieldInProof_3 8 X.Ω) := ⟨c⁻¹, inv_ne_zero c₀, funext fun a => by simp [hy, c₀]⟩
  have fix (l : FactorialCarrier (Fin g) (16 * k * denseInProof_2 g k)) (a : FactorialCarrier (Fin g) k)
    (ha : X.map (explicitBounds_2 (valuationInteger a)) = 0) (t)
      (q : valuationInteger l = (4 * denseInProof_2 g k) • (valuationInteger a + k • t)) (i j)
        (γ : explicitBoundsDimCondition K)
      (p : ∀ P : AlgebraMapCarrier_2 A, 4 ^ 2 • P = 0 → γ • P = P) :
      γ.1 (v i (valuationInteger l) / v j (valuationInteger l)) = v i (valuationInteger l) / v j
        (valuationInteger l) := by
    have z (i) := cover.isLocalRingIdentity (s.subsingletonElimInProof · i) (x := explicitBounds_2 (valuationInteger a + k • t)) (by
      rw [addIdentity_14, ← natCast_zsmul, explicitBoundsEq, Int.cast_natCast,
        Nat.cast_smul_eq_nsmul, map_add, X.exponent,
        add_zero]
      exact ha) ((v₂ i (valuationInteger l)).trans (congrArg _ (by
        rw [q, nNeValuation, ← natCast_zsmul, explicitBoundsEq, smul_smul,
          ← Nat.cast_smul_eq_nsmul ℝ 4]
        congr 1
        push_cast
        field_simp))) γ p
    rw [map_div₀, z, z]
  refine ⟨m, ⟨{a | X.map (explicitBounds_2 (valuationInteger a)) = 0}, fun l => w (valuationInteger l), y,
    fun i l => v i (valuationInteger l), fun i => o i, S⟩,
    ⟨k₀, ⟨0, (congrArg _ (by ext <;> simp [explicitBounds_2, valuationInteger])).trans (map_zero _), rfl⟩,
      ⟨e, _, c⁻¹, X.pNeEval, inv_ne_zero c₀, fun l a => by rw [w₂, inv_mul_cancel_left₀ c₀]⟩,
      le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_), fun u => .trans ⟨fun z x => ?_,
        fun z l => ?_⟩ (ker u),
      ⟨fun i => (o i).2, fun Q q μ => (rat Q q μ).elim fun x p => p.1 ▸ x.2⟩, fun l q => ?_,
      ((linar K A e g F _ k n y hn k₀ cover.expKer rep).1 good).1, fun l a ha t q i j =>
        algebraMapAlgebraicNumbers_2 hn existsMvPolynomialTotalDegree good.2 (fix l a ha t q i j)⟩, ?_, ?_, fun _ ha => ha,
      fun l a => by rw [w₂, inv_mul_cancel_left₀ c₀]⟩
  · rintro _ ⟨i, rfl⟩
    refine vMemSubmodule e (val i ▸ Submodule.mem_comap.1 (Submodule.span_le.2 ?_
      (liftInProof_7 _ _ _ _ X _ (s.isTheta i))))
    rintro _ ⟨a, rfl⟩
    by_cases d : DetIdentityCondition X.map.ker ((16 : ℝ) • explicitBounds_4 a)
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
    have sec := WittVectorMvPolynomialCondition.eval (w := 1) (x := fun x i => ψ i x) (fun i =>
      (s.isTheta i).formInProof) hom
    simp only [map_sum, map_mul, eval_C, map_prod, eval_X] at sec
    refine congrFun (sec.gEqZero_3 X.pNeEval (.mul_right (by decide) _) T₀ (by
      simp [denseInProof_2]) fun l => ?_) x
    simpa [v₂] using congrArg e (z l)
  · exact e.injective (by simpa [v₂] using z _)
  · exact ⟨fun i => e.injective (by simpa [v₂, q, t0] using (ho i).symm),
      fun a a' p => e.injective (((congrArg (e <| w · a') q).trans (spanBound a a' p)).trans (hy a).symm)⟩
  · have n₁ : 1 ≤ finrank ℚ K := finrank_pos
    have factorialBound : (m ^ denseInProof g (16 * k)) ^ 2 *
      (actionInProof_2 B (denseInProof g (16 * k) * actionInProof_2 B B) + 1) *
        finrank ℚ K ≤ framesInProof_2 b n k B := by
      rw [framesInProof_2, add_assoc, add_assoc, add_assoc]
      refine le_trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left ?_ 2) ?_) hK) le_self_add
      · exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) hr)
      · unfold actionInProof_2
        gcongr
    have small : m ≤ framesInProof_2 b n k B ∧ n ≤ framesInProof_2 b n k B ∧
      actionInProof_2 B B ≤ framesInProof_2 b n k B := by
      have := Nat.le_mul_of_pos_right (actionInProof_2 B B) (two_pos.trans_le hn)
      unfold framesInProof_2
      omega
    have subMembership : denseInProof_2 g k ≤ framesInProof b k :=
      (Nat.mul_le_mul_left _ hr).trans (Nat.le_mul_of_pos_right _ k₀.bot_lt)
    replace deg : finrank ℚ L ≤ D :=
      (deg.trans (Nat.mul_le_mul (eReal_5.trans (Nat.mul_le_mul_right _ hK))
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left subMembership _)))).trans (hD ▸ le_add_right le_add_self)
    replace len :=
      len.trans ((Nat.le_self_pow two_ne_zero _).trans
      ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans
      ((Nat.le_mul_of_pos_right _ n₁).trans factorialBound)))
    have hB : framesInProof_2 b n k B ≤ D ∧ B ≤ D := hD ▸ ⟨le_add_right le_self_add, le_add_self⟩
    have short {z} (p : z ∈ L) (q : NumberFieldLogHeightCondition_3 D (e z)) := encEqA (algebraMap L AlgebraicClosureCarrier) ⟨z, p⟩ deg
      ((NumberFieldLogHeightCondition_3.logHeightLeFinrank_5 (i := e.comp (algebraMap L AlgebraicClosureCarrier)) q).trans (by push_cast; gcongr)) hH
    refine ⟨le_add_left (add_le_add (add_le_add le_rfl (small.1.trans hB.1)) (len.trans hB.1)),
      fun z hz =>
      Exists.imp (fun P q => ⟨q.1, le_add_right (le_add_left q.2.1), fun i =>
        le_add_right (le_add_right (q.2.2.1 i)),
        q.2.2.2⟩) (?_ : ∃ P : Polynomial ℤ, P ≠ 0 ∧ P.natDegree ≤ H ∧
          (∀ i, (P.coeff i).natAbs ≤ (H * H) ^ H * 2 ^ H * H ^ H) ∧ Polynomial.aeval z P = 0)⟩
    rcases hz with ⟨l, a, rfl⟩ | ⟨i, l, rfl⟩ | ⟨Q, q, μ, rfl⟩
    · exact short (w₁ _ _) ((w₃ _ _).mono (Nat.cast_le.2 hB.2))
    · exact short (le (v₁ _ _)) (v₂ _ _ ▸ ((hψ i).low _ (tor _)).mono
        (Nat.cast_le.2 (small.2.2.trans hB.1)))
    · obtain ⟨x, p, r⟩ := rat Q q μ
      exact p ▸ encEqA (algebraMap K AlgebraicClosureCarrier) x (hK.trans (small.2.1.trans hB.1))
        (r.trans (Nat.cast_le.2 ((factorialBound.trans hB.1).trans (Nat.le_mul_self D)))) hH
  refine SpacePtsConditionCondition.DenMinpolyCondition.originPoints ⟨ch, origin _ (funext ho), fun z => (points z).trans
    (and_congr_right fun z₀ => ⟨?_, fun hz => by_contra fun off => ?_⟩)⟩ iso
  · rintro ⟨x, a, hz⟩ u hu
    obtain ⟨P, hP⟩ := X.pNeEval.existsToFunMapAdd
    obtain ⟨x, rfl⟩ := P.surjective x
    obtain ⟨d, -, hd⟩ := model.value x
    rw [hP, hd, smul_smul] at hz
    generalize a * d = t at hz
    refine e.injective ((form u z).trans ?_)
    simp only [hz, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, mul_left_comm _ (∏ _j, t),
      map_zero,
      ← Finset.mul_sum, (ker u).2 (Submodule.subset_span hu), mul_zero]
  · obtain ⟨Q, hQ, Q₀, Q₁⟩ := model.isHomogeneousIffClosure s (y := e ∘ z)
      (fun h0 => z₀ (funext fun i => e.injective ((congrFun h0 i).trans (map_zero e).symm))) fun x a
        q => off ⟨x, a, q⟩
    obtain ⟨u, u₀, u₁, -⟩ := s.sumNeLogHeight_2 M₀ dvd_rfl h hψ (e.comp (algebraMap K AlgebraicClosureCarrier))
      (fun _ => zMemAlgebraMap e) hQ Q₀ Q₁
    exact u₁ ((form (fun μ => u μ) z).symm.trans
      ((map_eq_zero e).2 ((Submodule.span_le (p := LinearMap.ker
      (Fintype.linearCombination AlgebraicClosureCarrier fun μ : Fin _ → Fin m => ∏ j, z (μ j)))).2 (fun Q q =>
        hz Q q) ((ker _).1 u₀))))

end ExplicitAbelianVarieties

end

section

open ExplicitBounds.DimCondition ExplicitBounds.GroundNumberFieldCondition ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix MvPolynomial SubgroupRingAutCoverCoverData

variable {K : intermediateFieldInProof_5} {e : AlgebraicClosureCarrier →+* ℂ} {g q k m m' d n n' : ℕ} {C C' : Type} [AddCommGroup C]
    [AddCommGroup C']
  {Y : SubgroupRingAutCoverCoverData g q m C (subgroupRingAut_2 (e '' K))} {Y' : SubgroupRingAutCoverCoverData g q m' C'
    (subgroupRingAut_2 (e '' K))} {c : SpacePtsConditionCondition g k m}
  {c' : SpacePtsConditionCondition g k m'}

private theorem aevalIdentity_30 {R R' κ I : Type} [Field R] [Field R'] [Fintype κ] (φ : R →+* R')
    (P : I → Prop)
    (A : κ → I → R) (r : κ → R) {x : κ → R'} (hx : ∀ i, P i → ∑ j, x j * φ (A j i) = 0)
    (h : ∑ j, x j * φ (r j) ≠ 0) : ∃ y : κ → R, (∀ i, P i → ∑ j, y j * A j i = 0) ∧ ∑ j,
      y j * r j ≠ 0 := by
  by_contra! ne
  refine h ((CompletionCondition.sumEqZero_9 φ P A _).2 (fun y hy => ?_) x hx)
  simpa only [map_sum, map_mul, map_zero] using congrArg φ (ne y hy)

private theorem sumIdentity_360 {R α β : Type} [Field R] [Fintype α] [DecidableEq α] [Fintype β]
    (x : α × β → R) (i : α)
    (f : β → R) : ∑ j, x j * (if j.1 = i then f j.2 else 0) = ∑ μ, x (i, μ) * f μ := by
  simp [Fintype.sum_prod_type_right]

private theorem bNeMvPolynomial {s : ℕ} (hs : s ≠ 0) (x : (Fin g → ℤ) × (Fin g → ℤ)) :
    ∃ (l : FactorialCarrier (Fin g) s) (t : (Fin g → ℤ) × (Fin g → ℤ)), valuationInteger l = x + s • t := by
  have := NeZero.mk hs
  obtain ⟨r, hr⟩ := valuationIntegerIdentity_2 (m := s) x
  obtain ⟨t, ht⟩ := hr 0
  rw [show valuationInteger (0 : FactorialCarrier (Fin g) s) = 0 from rfl, zero_add, zero_add,
    natCast_zsmul] at ht
  exact ⟨r, -t, by rw [ht, smul_neg, add_neg_cancel_right]⟩

private theorem mulIdentity_358 (l : ToLexDenseCarrier g k) :
    coverInProof l = ((16 * denseInProof_2 g k : ℕ) : ℝ)⁻¹ • explicitBounds_2 (valuationInteger l) := by
  rw [coverInProof, nNeValuation, smul_smul, Nat.cast_mul, mul_inv, Nat.cast_ofNat]

private theorem mvPolynomialIdentity_59 (k₀ : k ≠ 0) (l : ToLexDenseCarrier g k) : ∃ l' : ToLexDenseCarrier g k,
    (∃ t, valuationInteger l' = 2 • (valuationInteger l + (8 * k * denseInProof_2 g k) • t)) ∧
      ∀ {m C} [AddCommGroup C] {Γ}
      (Y : SubgroupRingAutCoverCoverData g q m C Γ), q ∣ k →
        Y.cover.map (coverInProof l') = Y.cover.map (2 • coverInProof l) := by
  obtain ⟨l', t, h⟩ := bNeMvPolynomial (s := 16 * k * denseInProof_2 g k)
    (by have := valueNeZero_169 (g := g) k₀; positivity) (2 • valuationInteger l)
  refine ⟨l', ⟨t, ?_⟩, fun Y hq => ?_⟩
  · rw [h, smul_add, smul_smul, ← mul_assoc, ← mul_assoc, show 2 * 8 = 16 from rfl]
  · rw [coverIdentity_2 k₀ hq h, mulIdentity_358, two_smul, two_smul, addIdentity_14, smul_add]

variable {U : FinInProof (Fin g) ≃ₗ[ℝ] FinInProof (Fin g)}

private theorem SubgroupRingAutCoverCoverData.LinearMatrixCoverCoverData.congr {U : FinInProof (Fin g) →ₗ[ℝ] FinInProof (Fin g)}
    (h : Y.LinearMatrixCoverCoverData Y' U) {a b : FinInProof (Fin g)}
    (e : Y.cover.map a = Y.cover.map b) : Y'.cover.map (U a) = Y'.cover.map (U b) := by
  rw [← sub_eq_zero, ← map_sub] at e ⊢
  rw [← map_sub]
  exact h.kernel _ e

private theorem SubgroupRingAutCoverCoverData.LinearMatrixCoverCoverData.valuationLeSize {U : FinInProof (Fin g) →ₗ[ℝ] FinInProof (Fin g)}
    (h : Y.LinearMatrixCoverCoverData Y' U) {a : FinInProof (Fin g)} {r : ℕ}
    (e : r • Y.cover.map a = 0) : r • Y'.cover.map (U a) = 0 := by
  rw [← map_nsmul] at e ⊢
  rw [← map_nsmul]
  exact h.kernel _ e

variable (Y Y') in
private def mvPolynomialLeCard (k : ℕ) (U : FinInProof (Fin g) →ₗ[ℝ] FinInProof (Fin g)) :
    Set (ToLexDenseCarrier g k × ToLexDenseCarrier g k) :=
  {p | (16 * denseInProof_2 g k) • Y.cover.map (coverInProof p.1) = 0 ∧
    Y'.cover.map (U (coverInProof p.1)) = Y'.cover.map (coverInProof p.2)}

private theorem swapIdentity_3 (h : Y.LinearMatrixCoverCoverData Y' U) (h' : Y'.LinearMatrixCoverCoverData Y U.symm) :
    Prod.swap ⁻¹' mvPolynomialLeCard Y Y' k U = mvPolynomialLeCard Y' Y k U.symm := Set.ext fun _ =>
  ⟨fun hp => ⟨hp.2 ▸ h.valuationLeSize hp.1, by simpa using (h'.congr hp.2).symm⟩,
    fun hp => ⟨hp.2 ▸ h'.valuationLeSize hp.1, by simpa using (h.congr hp.2).symm⟩⟩

private theorem neZeroCover (v : c.IsAdmissibleImpl K n) (dvd : q ∣ k) (t : Y.ValueCondition e c)
    (t' : Y'.ValueCondition e c')
    {U : FinInProof (Fin g) →ₗ[ℝ] FinInProof (Fin g)} (h : Y.LinearMatrixCoverCoverData Y' U) (formsImpl : ∃ G,
      Y.ArithmeticAbelianHeightsCondition_4 Y' d (Y.evalDistinctEqComapSubmodule Y' U) G) :
    c.RealZMODConditionElimCondition c' q d (mvPolynomialLeCard Y Y' k U) := by
  have k₀ := v.ne_zero
  have M₀ := valueNeZero_169 (g := g) k₀
  refine ⟨fun l ⟨x, hx⟩ => ?_, ?_⟩
  · have z : (16 * denseInProof_2 g k) • Y.cover.map (coverInProof l) = 0 := by
      rw [← map_nsmul, mulIdentity_358, ← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ (by
        positivity), hx,
        show explicitBounds_2 (q • x) = q • explicitBounds_2 x from map_nsmul (mkInProof g) q x]
      exact Y.cover.exponent x
    obtain ⟨l', hl'⟩ := coverEqP k₀ dvd (h.valuationLeSize z)
    exact ⟨l', z, hl'.symm⟩
  obtain ⟨G, hG, ⟨i₀, h₀⟩, send⟩ := formsImpl
  choose w hw using fun i => derivationEqAlgebraMap_2 (hG i)
  have := NeZero.mk (show 16 * k * denseInProof_2 g k ≠ 0 by positivity)
  have origin : ∀ i, Y.valueIdentity 0 i = e (c.origin i) := fun i => by
    rw [← (v.zero 0 rfl).1 i, ← t.valueIdentity, mulIdentity_358,
      show valuationInteger (0 : ToLexDenseCarrier g k) = 0 from rfl,
      valueEqZero_64, smul_zero]
  obtain ⟨y, hy, y₀⟩ := aevalIdentity_30 e (fun z : _ × Fin m' × Fin m' => z.1 ∈ mvPolynomialLeCard Y Y' k U)
    (fun (j : Fin m' × (Fin d → Fin m)) z =>
      (if j.1 = z.2.1 then (∏ s, c.value (j.2 s) z.1.1) * c'.value z.2.2 z.1.2 else 0) -
        if j.1 = z.2.2 then (∏ s, c.value (j.2 s) z.1.1) * c'.value z.2.1 z.1.2 else 0)
    (fun j => if j.1 = i₀ then ∏ s, c.origin (j.2 s) else 0) (x := fun j => w j.1 j.2)
    (fun ⟨p, i, j⟩ hp => by
      obtain ⟨a, ha⟩ := send (coverInProof p.1) (coverInProof p.2) ⟨_, Prod.ext rfl hp.2⟩
      simp only [hw, t.valueIdentity, t'.valueIdentity] at ha
      simp only [map_sub, apply_ite e, map_zero, map_mul, map_prod, mul_sub, Finset.sum_sub_distrib]
      rw [sumIdentity_360 _ i fun μ : Fin d → Fin m => (∏ s, e (c.value (μ s) p.1)) * e (c'.value j p.2),
        sumIdentity_360 _ j fun μ : Fin d → Fin m => (∏ s, e (c.value (μ s) p.1)) * e (c'.value i p.2)]
      simp only [← mul_assoc, ← Finset.sum_mul, ha]
      ring)
    (by
      simp only [apply_ite e, map_zero, map_prod, ← origin]
      rwa [sumIdentity_360 _ i₀ fun μ : Fin d → Fin m => ∏ s, Y.valueIdentity 0 (μ s), ← hw])
  refine ⟨fun i μ => y (i, μ), ⟨i₀, by
    rwa [sumIdentity_360 _ i₀ fun μ : Fin d → Fin m => ∏ s, c.origin (μ s)] at y₀⟩,
    fun p hp i j => ?_⟩
  have z := hy (p, i, j) hp
  simp only [mul_sub, Finset.sum_sub_distrib] at z
  rw [sumIdentity_360 _ i fun μ : Fin d → Fin m => (∏ s, c.value (μ s) p.1) * c'.value j p.2,
    sumIdentity_360 _ j fun μ : Fin d → Fin m => (∏ s, c.value (μ s) p.1) * c'.value i p.2,
      sub_eq_zero] at z
  simpa only [← mul_assoc, ← Finset.sum_mul] using z

private theorem injectiveMapMul (t : Y.ValueCondition e c) {s : RingAut AlgebraicClosureCarrier}
    {σ : subgroupRingAut_2 (e '' K)}
    (hσ : ∀ a, σ.1 (e a) = e (s a)) {l l' : ToLexDenseCarrier g k}
    (h : Y.action σ (Y.cover.map (coverInProof l)) = Y.cover.map (coverInProof l')) :
      c.NullCondition s l l' := by
  obtain ⟨a, ha⟩ := actionIffValueIdentity.1 h
  simp only [t.valueIdentity, hσ] at ha
  exact fun i j => e.injective (by rw [map_mul, map_mul, ha, ha, mul_right_comm])

theorem SpacePtsConditionCondition.neZeroNeZero (v : c.IsAdmissibleImpl K n) (v' : c'.IsAdmissibleImpl K n') (dvd : q ∣ k)
    (t : Y.ValueCondition e c)
    (t' : Y'.ValueCondition e c') {U : FinInProof (Fin g) ≃ₗ[ℝ] FinInProof (Fin g)} (h : Y.LinearMatrixCoverCoverData Y' U)
      (h' : Y'.LinearMatrixCoverCoverData Y U.symm)
    (formsImpl : ∃ G, Y.ArithmeticAbelianHeightsCondition_4 Y' d (Y.evalDistinctEqComapSubmodule Y' U) G) (coverInProof_3 : ∃ G,
      Y'.ArithmeticAbelianHeightsCondition_4 Y d (Y'.evalDistinctEqComapSubmodule Y U.symm) G) :
    c.SmoothHypersurfacesSubmoduleChart c' K q d := by
  have k₀ := v.ne_zero
  have M₀ := valueNeZero_169 (g := g) k₀
  have := NeZero.mk (show 16 * k * denseInProof_2 g k ≠ 0 by positivity)
  refine ⟨mvPolynomialLeCard Y Y' k U, ⟨0, ?_, rfl, rfl⟩, fun p hp => ?_, fun s p hp => ?_,
    neZeroCover v dvd t t' h formsImpl, ?_⟩
  · have z : coverInProof (0 : ToLexDenseCarrier g k) = 0 := by
      rw [mulIdentity_358, show valuationInteger (0 : ToLexDenseCarrier g k) = 0 from rfl, valueEqZero_64,
        smul_zero]
    simp [mvPolynomialLeCard, z]
  · obtain ⟨l, h₁, h₂⟩ := mvPolynomialIdentity_59 (q := q) k₀ p.1
    obtain ⟨l', k₁, k₂⟩ := mvPolynomialIdentity_59 (q := q) k₀ p.2
    refine ⟨(l, l'), ⟨?_, ?_⟩, h₁, k₁⟩
    · rw [h₂ Y dvd, map_nsmul, smul_comm, hp.1, smul_zero]
    · rw [h.congr (h₂ Y dvd), k₂ Y' dvd, map_nsmul, map_nsmul, map_nsmul, hp.2]
  · obtain ⟨σ, hσ⟩ := existsRingAut_3 e s.1
    let τ : subgroupRingAut_2 (e '' K) := ⟨σ, by
      rintro _ ⟨z, hz, rfl⟩
      rw [hσ, s.2 z hz]⟩
    have z : (16 * denseInProof_2 g k) • Y.action τ (Y.cover.map (coverInProof p.1)) = 0 := by
      rw [← map_nsmul, hp.1, map_zero]
    obtain ⟨l, hl⟩ := coverEqP k₀ dvd z
    obtain ⟨l', hl'⟩ := coverEqP k₀ dvd (h.valuationLeSize (hl ▸ z))
    have act := h.action τ (16 * denseInProof_2 g k) _ _ (by
      positivity) ((map_nsmul _ _ _).trans hp.1) hl.symm
    exact ⟨(l, l'), ⟨hl ▸ z, hl'.symm⟩, injectiveMapMul t hσ hl.symm,
      injectiveMapMul t' hσ (by rw [← hp.2, act, hl'])⟩
  · rw [swapIdentity_3 h h']
    exact neZeroCover v' dvd t' t h' coverInProof_3

end ExplicitAbelianVarieties

end
