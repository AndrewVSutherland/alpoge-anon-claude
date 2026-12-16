import P.EffectiveAbelianVarieties.ThetaValueIntegrality.OriginPoints

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K Matrix Module NumberField Height GaloisIsCommMonObjOfIsProperOfTheory MvPolynomial

variable {K : snocLast} [NumberField K] {A : OverSpecGrpGaloisData K} {e : AlgebraicNumbers →+* ℂ} {g k m n B : ℕ} {F : AlgebraicNumbersChartOpensComplex A e g}
  {X : UniformlyEncardCondition g k (Pt A (e.comp (algebraMap K AlgebraicNumbers))) (GaloisIsCommMonObjOfIsProperOfTheory.submoduleMatrix_2 (e '' K))} {ω c : ℂ} {ψ : Fin m → V (Fin g) → ℂ}

theorem UniformlyEncardCondition.IsThetaGenEvalIdentityActionData.mvPolynomialNeAeval_3 (s : X.IsThetaGenEvalIdentityActionData ψ) {r M B' : ℕ} (M₀ : M ≠ 0) (hM : 16 * k * r * k ∣ M)
    (h : X.LowOrbitRangeActionData M B ω) (low : ∀ i, X.IsAlgebraicLowActionData M B' (ψ i)) : ∃ S : List ((Fin r → Fin m) → AlgebraicNumbers), S.length ≤ m ^ r ∧
      (∀ Q ∈ S, ∀ μ, ∃ x : K, x = Q μ ∧
        logHeight₁ x ≤ ((m ^ r) ^ 2 * (actionInProof_2 B (r * B') + 1) * finrank ℚ K : ℕ)) ∧
      ∀ v, (∀ x, ∑ μ, e (v μ) * ∏ j, ψ (μ j) x = 0) ↔ v ∈ Submodule.span AlgebraicNumbers {Q | Q ∈ S} := by
  obtain ⟨T, le, span, ind⟩ := exists_linearIndependent AlgebraicNumbers {Q : (Fin r → Fin m) → AlgebraicNumbers |
    (∀ x, ∑ μ, e (Q μ) * ∏ j, ψ (μ j) x = 0) ∧ ∀ μ, ∃ x : K, x = Q μ ∧
      logHeight₁ x ≤ ((m ^ r) ^ 2 * (actionInProof_2 B (r * B') + 1) * finrank ℚ K : ℕ)}
  obtain ⟨T, rfl⟩ := ind.setFinite.exists_finset_coe
  refine ⟨T.toList, T.length_toList.trans_le (ind.finset_card_le_finrank.trans_eq (by simp)),
    fun Q q => (le (Finset.mem_toList.1 q)).2, fun v => ?_⟩
  simp only [Finset.mem_toList]
  rw [show Submodule.span AlgebraicNumbers {Q | Q ∈ T} = _ from span]
  refine ⟨fun z => by_contra fun o => ?_, fun q x => ?_⟩
  · obtain ⟨φ, φ₀, φ₁⟩ := Submodule.exists_dual_map_eq_bot_of_notMem o inferInstance
    have val (u) : e (φ u) = ∑ μ, e (u μ) * e (φ fun j => if μ = j then 1 else 0) := by
      rw [φ.pi_apply_eq_sum_univ, map_sum]
      simp only [smul_eq_mul, map_mul]
    obtain ⟨u, u₀, u₁, lamSubmodule⟩ := s.sumNeLogHeight_3 M₀ hM h low (e.comp (algebraMap K AlgebraicNumbers))
      (fun _ => zMemAlgebraMap e) z (val v ▸ (map_ne_zero e).2 φ₀)
    rw [Fintype.card_fin] at lamSubmodule
    exact u₁ ((val fun μ => u μ).symm.trans ((map_eq_zero e).2 (φ₁.le ⟨_, Submodule.subset_span
      ⟨u₀, fun μ => ⟨_, rfl, lamSubmodule μ⟩⟩, rfl⟩)))
  · induction q using Submodule.span_induction with
    | mem _ h => exact h.1 x
    | zero => simp
    | add _ _ _ _ a b => simp [add_mul, Finset.sum_add_distrib, a, b]
    | smul _ _ _ a => simp [mul_assoc, ← Finset.mul_sum, a]

theorem UniformlyEncardCondition.finrankEqValuationIdentity {M : ℕ} (M₀ : M ≠ 0) (d : 16 * k ∣ M) (L : snocLast) [NumberField L]
    (low : ∀ b x, X.map ((M * k) • x) = 0 → ∃ y ∈ L, e y = c * X.evalIdentity_10 b x ∧ NumberFieldLogHeightCondition_3 B (e y)) :
    ∃ (L' : snocLast) (_ : NumberField L'), L ≤ L' ∧ finrank ℚ L' ≤ finrank ℚ L * (2 * M ^ 2) ∧
      ∀ l b, ∃ y ∈ L', e y = c * valuationIdentity_4 (16 * k) X.Ω (nNeValuation M l) b ∧ NumberFieldLogHeightCondition_3 B (e y) := by
  have := NeZero.mk (ne_zero_of_dvd_ne_zero M₀ d)
  obtain ⟨ε, hε⟩ := ThetaConstants.K.algebraicNumbersIdentity_2 e
  obtain ⟨ζ, hζ⟩ : ∃ ζ, e ζ = ex (1 / M ^ 2) := ⟨ε (1 / M ^ 2), (hε _).trans (by simp)⟩
  have one : ζ ^ (2 * M ^ 2) = 1 := e.injective (by
    have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M₀
    rw [map_pow, hζ, map_one, ← zpow_natCast, ← mulEqPow_3,
      SpanBoundArithmeticActionCondition.mulOneMulRightCancelEq (t := 0) 1 (by push_cast; field_simp; ring), SpanBoundArithmeticActionCondition.oneIdentity])
  obtain ⟨L', _, le, mem, deg, -⟩ := BotLtDvdMulTheory.zIdentity_5 (K := L) (by positivity) one
  refine ⟨L', ‹_›, le, deg, fun l b => ?_⟩
  obtain ⟨j, r, v⟩ := valuationIdentityEqPow X.pNeEval M₀ d l b
  obtain ⟨y, hy, q, a⟩ := low 0 (mvPolynomialEqAeval r) (by
    rw [SpanBoundArithmeticActionCondition.wittVectorIdentity, mul_comm, mul_smul, ← Nat.cast_smul_eq_nsmul ℝ M, smul_inv_smul₀ (Nat.cast_ne_zero.2 M₀), X.exponent])
  have p0 : mvPolynomialEqAeval (0 : toLexInProof (Fin g) (16 * k)) = 0 := by ext <;> simp [mvPolynomialEqAeval]
  have root : NumberFieldLogHeightCondition_3 0 (e (ζ ^ j)) := ⟨L', _, _, e.comp (algebraMap L' AlgebraicNumbers), ⟨ζ, mem⟩ ^ j, by simp, by
    rw [logHeight₁_zpow, (mul_eq_zero.1 ((logHeight₁_pow _ (2 * M ^ 2)).symm.trans (by
      rw [show (⟨ζ, mem⟩ : L') ^ _ = 1 from Subtype.ext one, logHeight₁_one]))).resolve_left (by positivity)]
    simp⟩
  refine ⟨ζ ^ j * y, mul_mem (zpow_mem mem j) (le hy), ?_, by simpa only [map_mul, zero_add] using root.mul a⟩
  rw [map_mul, map_zpow₀, hζ, q, v, mul_left_comm, UniformlyEncardCondition.evalIdentity_10, p0,
    if_pos (show DetIdentityCondition _ _ from fun _ _ => ⟨0, by simp [sym]⟩)]
  simp [algebraicIndependentEqZero, sym, SpanBoundArithmeticActionCondition.oneIdentity, intermediateFieldInProof_3]

theorem UniformlyEncardCondition.subDivisibility_2 (b : toLexInProof (Fin g) (16 * k)) : DetIdentityCondition X.map.ker ((16 : ℝ) • mvPolynomialEqAeval b) ↔ ∀ a : toLexInProof (Fin g) k,
    X.map (weierstrassPIdentity (SpanBoundArithmeticActionCondition.up a)) = 0 → (k : ℤ) ∣ (SpanBoundArithmeticActionCondition.up b).1 ⬝ᵥ (SpanBoundArithmeticActionCondition.up a).2 - (SpanBoundArithmeticActionCondition.up b).2 ⬝ᵥ (SpanBoundArithmeticActionCondition.up a).1 := by
  have := NeZero.mk X.ne_zero
  have k₀ : (k : ℝ) ≠ 0 := NeZero.ne _
  have key (l) : (∃ n : ℤ, sym ((16 : ℝ) • mvPolynomialEqAeval b) (weierstrassPIdentity l) = n) ↔ (k : ℤ) ∣ (SpanBoundArithmeticActionCondition.up b).1 ⬝ᵥ l.2 - (SpanBoundArithmeticActionCondition.up b).2 ⬝ᵥ l.1 := by
    rw [SpanBoundArithmeticActionCondition.wittVectorIdentity, smul_smul, SpanBoundArithmeticActionCondition.symIdentity, SpanBoundArithmeticActionCondition.symEqSub, show (16 : ℝ) * _ = (k : ℝ)⁻¹ by push_cast; field_simp]
    exact exists_congr fun n => (inv_mul_eq_iff_eq_mul₀ k₀).trans (by norm_cast)
  refine ⟨fun h a o => (key _).1 (h _ o), fun h y o => ?_⟩
  obtain ⟨l, rfl⟩ := X.integral y o
  obtain ⟨a, ha⟩ := SpanBoundArithmeticActionCondition.polynomialIdentity (m := k) l
  obtain ⟨q, hq⟩ := ha 0
  rw [show SpanBoundArithmeticActionCondition.up (0 : toLexInProof (Fin g) k) = 0 from rfl, zero_add, zero_add] at hq
  rw [hq, AddMonoidHom.mem_ker, SpanBoundArithmeticActionCondition.addIdentity_8, SpanBoundArithmeticActionCondition.symEq, Int.cast_natCast, Nat.cast_smul_eq_nsmul, map_add, X.exponent,
    add_zero] at o
  rw [key, hq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, dotProduct_add, dotProduct_add,
    dotProduct_smul, dotProduct_smul, add_sub_add_comm, ← smul_sub]
  exact (h a o).add (dvd_mul_right _ _)

def SpacePtsConditionCondition.ExpKerCondition (C : SpacePtsConditionCondition g k m) (A : OverSpecGrpGaloisData K) : Prop := (∃ (e : _) (F : AlgebraicNumbersChartOpensComplex A e g) (Ω : _),
  ValuationSubringRegularOnCondition F.exp.ker Ω k ∧ IdealSpanCondition e C.intermediateFieldInProof_3 (ExplicitAbelianVarieties.intermediateFieldInProof_3 8 Ω)) ∧ ∀ l, ∀ a ∈ C.classes, ∀ t,
    SpanBoundArithmeticActionCondition.up l = (4 * denseInProof_2 g k) • (SpanBoundArithmeticActionCondition.up a + k • t) → ∀ i j (s : DualCondition K),
      (∀ P : MatrixMvPolynomialMatrixZeroLocus A, 4 ^ 2 • P = 0 → s • P = P) → s.1 (C.value i l / C.value j l) = C.value i l / C.value j l

theorem existsComputableNumberField (frames : NumberFieldZModCarrierCondition) (linear : NumberFieldAlgebraicNumbersCondition) (linar : NumberFieldAlgebraicNumbersCondition_4)
    (liftInProof_7 : SubmoduleSpanCondition_9) (cover : F.ChartMvPolynomialChartAtSourceData X) {b D H : ℕ} (hg : g ≤ b) (hn : 2 ≤ n) (hK : finrank ℚ K ≤ n)
    (existsMvPolynomialTotalDegree : ∀ z ∈ K, PrimeAlgebraicNumbersCondition_2 n z) (good : DimCondition_2 g n A) (c₀ : c ≠ 0) (h : X.LowOrbitRangeActionData (framesInProof g k) B ω)
    (low : ∀ b, X.IsAlgebraicLowActionData (framesInProof g k) B (c • X.evalIdentity_10 b) ∧ ∀ σ : RingAut ℂ, σ ω = ω →
      ∀ x, X.map (framesInProof g k • x) = 0 → σ (c * X.evalIdentity_10 b x) = c * X.evalIdentity_10 b x)
    (hD : framesInProof_2 b n k B + n * B * (2 * framesInProof b k ^ 2) + B = D) (hH : 3 ^ (D * D) = H) :
    ∃ m, ∃ C : SpacePtsConditionCondition g k m, C.IsAdmissibleImpl K n ∧ C.MatrixDerivationCondition ((H * H) ^ H * 2 ^ H * H ^ H + H + (k + D + D)) ∧
      C.DenMinpolyCondition A ∧ C.ExpKerCondition A := by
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
    funext fun l => (w₂ _ _).trans (by rw [valuationIdentityEqIntermediate X.pNeEval, UniformlyEncardCondition.evalIdentity_10, if_pos d]; rfl)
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
        algebraMapAlgebraicNumbers_2 hn existsMvPolynomialTotalDegree good.2 (fix l a ha t q i j)⟩, ?_, ?_, ⟨e, F, _, cover.expKer, rep⟩, fix⟩
  · rintro _ ⟨i, rfl⟩
    refine vMemSubmodule e (val i ▸ Submodule.mem_comap.1 (Submodule.span_le.2 ?_
      (liftInProof_7 _ _ _ _ X _ (s.isTheta i))))
    rintro _ ⟨a, rfl⟩
    by_cases d : DetIdentityCondition X.map.ker ((16 : ℝ) • mvPolynomialEqAeval a)
    · exact Submodule.mem_comap.2 ((Submodule.smul_mem_iff _ c₀).1
        (Submodule.subset_span ⟨_, ⟨a, (X.subDivisibility_2 a).1 d, rfl⟩, col a d⟩))
    · rw [UniformlyEncardCondition.evalIdentity_10, if_neg d]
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
theorem existsComputableNumberField_3 {β : ℕ → ℕ} (hβ : Computable β) (frames : NumberFieldZModCarrierCondition) (linear : NumberFieldAlgebraicNumbersCondition)
    (covers : ElimCondition_2 β) (mulIdentity_79 : ComputableEvalIdentityCondition β) (linar : NumberFieldAlgebraicNumbersCondition_4) (formallyUnramifiedLocalization : NumberFieldPrimeCondition_4)
    (liftInProof_7 : SubmoduleSpanCondition_9) : ∃ H : ℕ → ℕ, Computable H ∧ ∀ (K : snocLast) [NumberField K] n (A : OverSpecGrpGaloisData K),
      2 ≤ n → finrank ℚ K ≤ min (β n) n → (discr K).natAbs ≤ n → DimCondition_2 (β n) n A →
        ∃ k m, ∃ c : SpacePtsConditionCondition (dim A) k m, c.IsAdmissibleImpl K n ∧ c.MatrixDerivationCondition (H n) ∧ c.DenMinpolyCondition A ∧ c.ExpKerCondition A := by
  obtain ⟨k, hk, covers⟩ := covers
  obtain ⟨B, hB, mulIdentity_79⟩ := mulIdentity_79
  have h₁ : Computable fun n => framesInProof (β n) (k n).factorial := by
    unfold framesInProof denseInProof
    fun_prop
  have h₂ : Computable fun n => B n (framesInProof (β n) (k n).factorial) := hB.comp .id h₁
  obtain ⟨D, hD, eq⟩ : ∃ D : ℕ → ℕ, Computable D ∧ ∀ n, framesInProof_2 (β n) n (k n).factorial
      (B n (framesInProof (β n) (k n).factorial)) + n * B n (framesInProof (β n) (k n).factorial) *
        (2 * framesInProof (β n) (k n).factorial ^ 2) + B n (framesInProof (β n) (k n).factorial) = D n :=
    ⟨_, AlgebraicNumberSetting.affineHeightIdeal.add (AlgebraicNumberSetting.affineHeightIdeal.add (computableGt_41 hβ (by fun_prop) h₂) (AlgebraicNumberSetting.affineHeightIdeal.mul (AlgebraicNumberSetting.affineHeightIdeal.mul .id h₂)
      (AlgebraicNumberSetting.affineHeightIdeal.mul (.const 2) (AlgebraicNumberSetting.affineHeightIdeal.pow h₁ (.const 2))))) h₂, fun _ => rfl⟩
  obtain ⟨H, hH, eq'⟩ : ∃ H : ℕ → ℕ, Computable H ∧ ∀ n, 3 ^ (D n * D n) = H n := ⟨_, by fun_prop, fun _ => rfl⟩
  refine ⟨fun n => (H n * H n) ^ H n * 2 ^ H n * H n ^ H n + H n + ((k n).factorial + D n + D n), by fun_prop,
    fun K _ n A hn hd metricStrictBound ⟨d₂, good⟩ => ?_⟩
  have d₁ := hd.trans (min_le_left _ _)
  have hK := And.intro (hd.trans (min_le_right _ _)) metricStrictBound
  have := AlgebraicClosure.isAlgebraic ℚ
  let e : AlgebraicNumbers →+* ℂ := (IsAlgClosed.lift : AlgebraicNumbers →ₐ[ℚ] ℂ)
  obtain ⟨F⟩ := ((frames K).2 A e).1
  obtain ⟨X, cover⟩ := covers n K A e _ F d₁ d₂ hK good
  have k₀ := X.ne_zero
  obtain ⟨c, ω, c₀, h, low⟩ := mulIdentity_79 n (framesInProof (β n) (k n).factorial) K A e _ F d₁ d₂ hK good _
    (framesInProof (dim A) (k n).factorial) X (by unfold framesInProof denseInProof; positivity)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (mulLeMulPowLePowLeftLe (by omega) d₂)))
    ((dvd_mul_right _ _).mul_right _) cover
  exact ⟨_, existsComputableNumberField frames linear linar liftInProof_7 cover d₂ hn hK.1 ((formallyUnramifiedLocalization K n).2 fun p _ lt q =>
    lt.not_ge ((Nat.le_of_dvd (Int.natAbs_pos.2 (discr_ne_zero K)) (Int.natCast_dvd.1 q)).trans metricStrictBound))
    ⟨le_rfl, good⟩ c₀ h low (eq n) (eq' n)⟩

theorem framesLinear {β : ℕ → ℕ} (hβ : Computable β) (frames : NumberFieldZModCarrierCondition) (linear : NumberFieldAlgebraicNumbersCondition)
    (covers : ElimCondition_2 β) (mulIdentity_79 : ComputableEvalIdentityCondition β) (linar : NumberFieldAlgebraicNumbersCondition_4) (formallyUnramifiedLocalization : NumberFieldPrimeCondition_4)
    (liftInProof_7 : SubmoduleSpanCondition_9) : ComputableNumberFieldCondition_7 β :=
  have ⟨H, hH, h⟩ := existsComputableNumberField_3 hβ frames linear covers mulIdentity_79 linar formallyUnramifiedLocalization liftInProof_7
  ⟨H, hH, fun K _ n A a b c d => have ⟨k, m, C, p, q, r, _⟩ := h K n A a b c d; ⟨k, m, C, p, q, r⟩⟩

end ExplicitAbelianVarieties
