import P.PureShimuraVarieties.SiegelSets.SeminormedAddGroupFrequently
import P.PureShimuraVarieties.SiegelSets.NormMulLeOfLeNormSumLeOfLe
import P.PureShimuraVarieties.ShimuraDatumOperations.Coord
import P.PureShimuraVarieties.GaloisActionOnPoints.NodalNatDegreeNodal

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace PureShimuraBounds.SiegelSetBounds.NormSubNormLePiNormLeIffOfNonnegTheory
open PureShimura PureShimura.Dt Matrix Metric K
open H (valuationStrictBound)
open MonodromyFramework (MatrixIsOpenConvexIsConnectedData)
variable {D : Dt} {R a j r : ℕ} {F : ℕ → ℕ} {S : EvenAevalIdentityValuationData}

theorem aaImpl (i j R : ℕ) : A i (A j R) = A (i + j) R := (Function.iterate_add_apply _ _ _ _).symm
theorem pNeNatDegree_3 (K : Type) [Field K] [CharZero K] {q : ℚ} (h : IsAlgebraicSubringCondition a q) : IsAlgebraicSubringCondition a (q : K) := h.imp fun P k => ⟨k.1, k.2.1, k.2.2.1, by
  have := Polynomial.aeval_algHom_apply (Rat.castHom K).toIntAlgHom q P
  rw [k.2.2.2, map_zero] at this
  exact this⟩
theorem polynomialIdentityBound_3 {α : FlipCondition D.n ℚ} {z : MatrixMvPolynomialCondition D.n ℝ} (h : D.subsemiringDep D α) (m : z ∈ D.X) (c : D.aevalEqPolynomial (D.subDep z) = ⊥) :
    D.aevalEqPolynomial (D.subDep (valuationStrictBound D α z)) = ⊥ := by
  have differentiableOnIdentity : ∀ a ∈ (D.subDep z).map α.mulVecLin, ∀ b ∈ (D.subDep z).map α.mulVecLin, ad D.L ℚ a *ᵥ b = 0 := by
    rintro _ ⟨a, a1, rfl⟩ _ ⟨b, b1Impl, rfl⟩
    have : ad D.L ℚ a *ᵥ b = 0 := c.le (Submodule.subset_span ⟨a, a1, b, b1Impl, rfl⟩)
    rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, ← h.2.2.1, ← mulVec_mulVec, this, mulVec_zero]
  have l : D.subDep (valuationStrictBound D α z) ≤ (D.subDep z).map α.mulVecLin := by
    refine sInf_le ⟨fun a ha b hb => ?_, ?_⟩
    · rw [differentiableOnIdentity a ha b hb]
      exact zero_mem _
    · rw [L.submoduleIdentity_3]
      exact ⟨z, (L.subDep_2 m).2.2, rfl⟩
  exact Submodule.span_eq_bot.2 fun _ ⟨a, ha, b, hb, e⟩ => e.trans (differentiableOnIdentity a (l ha) b (l hb))
theorem differentiableAtGtTop (c : MatrixIsOpenConvexIsConnectedData D) {θ : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ} (h : ∀ i, D.OpensDifferentiableAtToMulData (θ · i)) : DifferentiableOn ℂ (fun v => θ (c.pt v)) c.Ω := by
  have e : ∀ v ∈ c.Ω, D.co D.y₀ (c.pt v) = c.B *ᵥ v := fun v m => by rw [← (c.bij.2 _ (c.bij.1 v m).1).2.2, (c.bij.1 v m).2]
  refine differentiableOn_pi.2 fun i => ?_
  obtain ⟨φ, d, k⟩ := h i
  exact (d.comp (LinearMap.toContinuousLinearMap c.B.mulVecLin).differentiable.differentiableOn
    fun v m => ⟨_, (c.bij.1 v m).1, e v m⟩).congr fun v m => (k _ (c.bij.1 v m).1).trans (congrArg φ (e v m))

section
variable (B : ContainsSpecialLinearImpl R)
include B
theorem subalgebraInProof_241 : {α : FlipCondition D.n ℚ | subalgebraInProof_3 R α}.Finite :=
  Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => (((ForAllDataInProof.detIdentity_2 R {z | IsAlgebraicSubringCondition R z} B fun _ => id).1.preimage
    (Rat.cast_injective (α := ℂ)).injOn).subset (s := _) (t := {q : ℚ | IsAlgebraicSubringCondition R q}) fun _ => pNeNatDegree_3 ℂ)
theorem mulIdentityCast (n : D.n ≤ R) {α : FlipCondition D.n ℚ} {z : MatrixMvPolynomialCondition D.n ℝ} (h : subalgebraInProof_3 R α) (k : MvPolynomialMatrixCondition ℝ R z) : MvPolynomialMatrixCondition ℝ (A 9 R) (valuationStrictBound D α z) := by
  have : mulIdentity (sAImpl B) D.n 0 := ⟨n⟩
  have : K.CsImpl ℝ (sAImpl B) z 0 := ⟨k⟩
  have u : K.CsImpl ℝ (sAImpl B) (α.map (Rat.cast : ℚ → ℝ)) 0 := ⟨fun y => pNeNatDegree_3 ℝ (h y.1 y.2.1)⟩
  unfold valuationStrictBound
  generalize α.map (Rat.cast : ℚ → ℝ) = M at u
  exact integralBound (sAImpl B) 9
theorem small (l : r ≤ R) (l' : j ≤ R) {G : (Fin r → ℂ) × (Fin r → ℂ) → Prop} (h : ElimCardValuationSubringCondition R G) {u : Fin r → ℂ}
    (e : ∀ p, G p → ∃ s : ℂ, p.2 = s • u) {i : Fin r} (n : u i ≠ 0) (x : ∃ v, G (v, (u i)⁻¹ • u)) :
    MvPolynomialMatrixCondition ℂ (A 20 R) (optionEquivLeftEqZero j ((u i)⁻¹ • u)) := by
  have := ForAllDataInProof.intermediateFieldInProof_11.sAImpl B
  have : mulIdentity (sAImpl B) r 0 := ⟨l⟩
  have : mulIdentity (sAImpl B) j 0 := ⟨l'⟩
  have := (logDet.subringLinearMap (s := sAImpl B) h).comp
  have d : ElimCardValuationSubringCondition (A 12 R) fun w : Fin r → ℂ => (∃ v, G (v, w)) ∧ w i = 1 := aMembership_2 (sAImpl B) 12
  have k := ((ncardBound_3 (ValInvImpTheory.factorialBound B) (subgroupEquivEval (sAImpl B) _ 12) d ⟨x, inv_mul_cancel₀ n⟩).2 ((Set.countable_singleton ((u i)⁻¹ • u)).mono
    fun w ⟨⟨v, p⟩, q⟩ => by
      obtain ⟨s, (rfl : w = _)⟩ := e _ p
      exact congrArg (· • u) (eq_inv_of_mul_eq_one_left q))).1
  rw [aaImpl] at k
  generalize (u i)⁻¹ • u = w at k
  have : K.CsImpl ℂ (sAImpl B) w 17 := ⟨k⟩
  exact fun t => integralBound (sAImpl B) 20 (b := ∏ l, w (t.1 l)) (by decide) t.2
theorem natDegreeNeEval {μ : Type} [Fintype μ] (l : Fintype.card μ ≤ R) {W : Set (μ → ℂ)} (h : ∀ w ∈ W, MvPolynomialMatrixCondition ℂ R w) {v c : μ → ℂ} {s m : ℝ}
    (hvImpl : ∀ c, (∀ w ∈ W, c ⬝ᵥ w = 0) → c ⬝ᵥ v = 0) (hc : ∀ w ∈ W, ‖c ⬝ᵥ w‖ ≤ s) (hm : ∀ i, ‖v i‖ ≤ m) :
    ∃ n ≤ R, ‖c ⬝ᵥ v‖ ≤ n * (s * (Fintype.card μ * ((A 17 R + 1 : ℕ) * m))) := by
  obtain ⟨n, hn, M, w, ⟨N, e⟩, sp⟩ := linearIndependentMemSubmodule W
  obtain ⟨t, rfl⟩ := sp v hvImpl
  have : mulIdentity (sAImpl B) (Fintype.card μ) 0 := ⟨l⟩
  have : mulIdentity (sAImpl B) n 0 := ⟨hn.trans l⟩
  have : K.CsImpl ℂ (sAImpl B) M 0 := ⟨fun y => h _ (w y.2.1) (y.1, y.2.2)⟩
  have d : ElimCardValuationSubringCondition (A 12 R) fun N : Matrix (Fin n) μ ℂ => N * M = 1 := aMembership_2 (sAImpl B) 12
  obtain ⟨N', e', k⟩ := (ncardBound_3 (ValInvImpTheory.factorialBound B) (subgroupEquivEval (sAImpl B) _ 12) d e).1
  rw [aaImpl] at k
  exact ⟨n, hn.trans l, logHeightBound e' (fun a i => (ForAllDataInProof.denIsIntegral _ _ (k (a, i, ()))).1.trans_eq (Nat.cast_succ _).symm) (fun a => hc _ (w a)) hm⟩
end

theorem aevalIdentity_5 (g : submoduleCompletion F) (N : ExplicitInequalitiesImpl F S) (cm : FiniteDimensionalStarCondition F) (subringEqOne : EvalExpCondition F) (subringInProof_26 : BasisDifferentiableCondition F) : IntermediateFieldGeneralType (casesZero F) S := by
  intro D R b sd l j mulOneEnd P s hP hs x hx y hy
  have up : ∀ {i k : ℕ}, i ≤ k → F^[i] R ≤ F^[k] R := fun h => J.ackBound_7 g h R
  have lv : ∀ i, subringInProof 3 (F^[i] R) := fun i => ⟨by decide, dvd_rfl, le_trans (by decide) (ackBoundZeroLe g sd i).1⟩
  have nm : matrixInProof_2 (S.C D) 3 (F^[1] R) := N.nm D 3 R sd (lv 0)
  have grImpl := fun z => N.grImpl D D 0 z 3 3 _ (ackBoundZeroLe g sd 9) (ackBoundZeroLe g sd 9) (lv 9) (lv 9)
    fun _ _ => (K.CsImpl.aevalIff (K := ℚ) (s := monoMvPolynomial g sd.1) (β := ℚ)).up (j := 9) (by decide) ()
  rw [← Function.iterate_succ_apply' F] at grImpl
  obtain ⟨k, hk, -, -, isHomogeneousIdentity, -⟩ := nm.bs
  have hr := nm.r
  have sc := nm.sc
  generalize (S.C D).θ 3 = θ at *
  have y0Impl : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have one : ∀ {n : ℕ} {u v : MatrixMvPolynomialCondition D.n ℝ}, ‖u - v‖ ≤ 1 / n → ‖u‖ ≤ ‖v‖ + 1 := fun {n u v} h => by
    linarith [norm_sub_norm_le u v, (one_div (n : ℝ)).trans_le (Nat.cast_inv_le_one n)]
  have : ∀ i, mulIdentity (monoMvPolynomial g sd.1) (F^[i] R) i := fun i => ⟨le_rfl⟩
  have : mulIdentity (monoMvPolynomial g sd.1) j 0 := ⟨mulOneEnd⟩
  have : mulIdentity (monoMvPolynomial g sd.1) k 1 := ⟨hk⟩
  have : mulIdentity (monoMvPolynomial g sd.1) ((S.C D).r 3) 1 := ⟨hr⟩
  have mulIdentity_5 : ∀ u : MatrixMvPolynomialCondition D.n ℝ, ‖u‖ ≤ (F^[1] R : ℕ) + 2 → natDegreeNeEval_2 (F^[2] R) u ≤ (F^[5] R : ℕ) := fun u h =>
    powBoundInProof_53 (a := F^[1] R + 2) (by exact_mod_cast h) (subgroupEquivEval (monoMvPolynomial g sd.1) _ 5)
  have r2 : ∀ {n : ℕ}, F^[2] R ≤ n → ((F^[1] R : ℕ) : ℝ) + 2 ≤ n := fun h => by
    exact_mod_cast (subgroupEquivEval (monoMvPolynomial g sd.1) (F^[1] R + 2) 2).trans h
  obtain ⟨z, subringInProof_19, matrixInProof_62, zc⟩ := cm.at g sd 0 1
  obtain ⟨c, -, -, ch⟩ := (subringInProof_26.at g sd 0 1).1
  obtain ⟨α₁, ⟨a1, a2⟩, valuationBound⟩ := Set.exists_max_image {α | TrdegGeneralTypeCondition D (F^[2] R) α ∧ ‖valuationStrictBound D α z - z‖ ≤ 1 / (F^[1] R : ℕ)}
    (fun α => ‖θ (valuationStrictBound D α z)‖) ((subalgebraInProof_241 (ackBoundZeroLe g sd 2).1).subset fun _ h => h.1.2) (by_contra fun n => by
      have := subringEqOne.at g sd 1 2 (by decide) _ (Nat.zero_le _) _ (-1) (GaloisActionOnPoints.K.subringGtMvPolynomial isHomogeneousIdentity (MvPolynomial.isHomogeneous_zero _ _ 0)) z subringInProof_19
        (fun α p q => (n ⟨α, p, q⟩).elim) z subringInProof_19.1
      linarith [(norm_nonneg _).trans this, valuePos_23 (b := F^[2] R) (y := z)])
  have hFibIdentity : valuationStrictBound D α₁ z ∈ D.X := a1.1.2.2.2 z subringInProof_19.1
  have analyticAtEqDet := polynomialIdentityBound_3 a1.1 subringInProof_19.1 zc
  have expInProof_15 : MvPolynomialMatrixCondition ℝ (F^[8] R) (valuationStrictBound D α₁ z) :=
    subringMonoMatrix (mulIdentityCast (ackBoundZeroLe g sd 2).1 (ackBoundZeroLe g sd 2).2.1.1 a1.2 (subringMonoMatrix matrixInProof_62 (up (by decide)))) (powBoundInProof_22 g R)
  have wn : ‖valuationStrictBound D α₁ z‖ ≤ (F^[1] R : ℕ) + 1 := by linarith [one a2, subringInProof_19.2]
  have hb : ∀ u ∈ D.X, ‖θ u‖ ≤ ‖θ (valuationStrictBound D α₁ z)‖ * natDegreeNeEval_2 (F^[2] R) u := fun u m =>
    (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg _) valuePos_23.le)).2 fun i => subringEqOne.at g sd 1 2 (by decide) k hk _ _ (isHomogeneousIdentity i) z subringInProof_19
      (fun α p q => (norm_le_pi_norm _ i).trans (valuationBound α ⟨p, q⟩)) u m
  clear valuationBound a2
  generalize valuationStrictBound D α₁ z = w at *
  have hb' : ∀ u ∈ D.X, ‖u‖ ≤ (F^[1] R : ℕ) + 2 → ‖θ u‖ ≤ ‖θ w‖ * (F^[5] R : ℕ) := fun u m h =>
    (hb u m).trans (mul_le_mul_of_nonneg_left (mulIdentity_5 u h) (norm_nonneg _))
  have s0 : 0 < ‖θ w‖ := (mul_pos_iff_of_pos_right valuePos_23).1 (one_pos.trans_le (sc.ge.trans (hb _ y0Impl)))
  obtain ⟨-, c1, c2⟩ := ch w hFibIdentity
  have finrankEqProd : ∀ u ∈ D.X, ‖u - w‖ ≤ 1 / (F^[7] R : ℕ) → ∃ i, θ u i ≠ 0 ∧ ‖(θ u i)⁻¹‖ ≤ 4 / ‖θ w‖ := fun u m h => by
    have primrecGt : natDegreeNeEval_2 (F^[1] R) w ≤ (F^[5] R : ℕ) := (normBoundPowOneLe (up (by decide))).trans (mulIdentity_5 w (by linarith))
    have p0 := valuePos_23.trans_le primrecGt
    have := isOpenMemTarget (f := fun v => θ (c.pt v)) (c := c.cd w) (v := c.cd u) oneBound_64 primrecGt
      ((differentiableAtGtTop c fun i => (isHomogeneousIdentity i).1.1).mono fun v a => (c1 v (ball_subset_closedBall a)).1) (fun v a => by
        obtain ⟨p, q⟩ := c1 v (ball_subset_closedBall a)
        have := (q.trans (mul_le_mul_of_nonneg_left (mem_ball_iff_norm.1 a).le valuePos_23.le)).trans_eq (mul_inv_cancel₀ valuePos_23.ne')
        rw [(c.bij.2 w hFibIdentity).2.1]
        exact hb' _ (c.bij.1 v p).1 (by linarith [norm_sub_norm_le (c.pt v) w]))
      ((c2 u m).trans (mul_le_mul_of_nonneg_left (h.trans (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast subgroupEquivEval (monoMvPolynomial g sd.1) (4 * F^[5] R ^ 3) 7))) valuePos_23.le))
    rw [(c.bij.2 w hFibIdentity).2.1, (c.bij.2 u m).2.1] at this
    exact factorialBound s0 this
  obtain ⟨countablePolynomial, ePImpl⟩ := rep hP
  obtain ⟨n, hn, fin⟩ := natDegreeNeEval (ackBoundZeroLe g sd 13).1 (subgroupEquivEval (monoMvPolynomial g sd.1) _ 13) (v := optionEquivLeftEqZero j (θ y)) (c := countablePolynomial) (s := (4 / ‖θ w‖) ^ j * s)
    (W := {v | ∃ α, TrdegGeneralTypeCondition D (F^[8] R) α ∧ ‖valuationStrictBound D α w - w‖ ≤ 1 / (F^[7] R : ℕ) ∧ ∃ i, θ (valuationStrictBound D α w) i ≠ 0 ∧
      ‖(θ (valuationStrictBound D α w) i)⁻¹‖ ≤ 4 / ‖θ w‖ ∧ v = optionEquivLeftEqZero j ((θ (valuationStrictBound D α w) i)⁻¹ • θ (valuationStrictBound D α w))})
    (by
      rintro _ ⟨α, p, -, i, n, -, rfl⟩
      have q : matrixInProof_4 (0 : FlipCondition D.n ℚ) = 0 := Matrix.map_zero _ Rat.cast_zero
      have d := grImpl _ (subringMonoMatrix (mulIdentityCast (ackBoundZeroLe g sd 8).1 (ackBoundZeroLe g sd 8).2.1.1 p.2 expInProof_15) (powBoundInProof_22 g R))
        ⟨fun _ => by rw [zero_mul, mul_zero], ⟨by rw [q, mul_zero], polynomialIdentityBound_3 p.1 hFibIdentity analyticAtEqDet⟩, fun _ _ => by
          rw [q, zero_mulVec, zero_add]; exact p.1.2.2.2 w hFibIdentity⟩
      simp only [q, zero_mulVec, zero_add] at d
      exact subringMonoMatrix (small (ackBoundZeroLe g sd 10).1 (hr.trans (up (by decide))) (mulOneEnd.trans (up (i := 0) (by decide))) d
        (fun _ ⟨_, _, _, t, _, _, e⟩ => ⟨t, congrArg Prod.snd e⟩) n ⟨_, w, hFibIdentity, 1, _, one_ne_zero, inv_ne_zero n, rfl⟩) (powBoundInProof_22 g R))
    (fun c' h => by
      obtain ⟨Q, hQ, eQImpl⟩ := mapsToIdentity c'
      have := subringEqOne.at g sd 7 8 (by decide) _ (subgroupEquivEval (monoMvPolynomial g sd.1) _ 7) _ 0 (GaloisActionOnPoints.K.subringGtMvPolynomial isHomogeneousIdentity hQ) w
        ⟨hFibIdentity, by linarith [r2 (up (k := 7) (by decide))]⟩ (fun α p q => by
          obtain ⟨i, n, e⟩ := finrankEqProd _ (p.1.2.2.2 w hFibIdentity) q
          have := h _ ⟨α, p, q, i, n, e, rfl⟩
          rw [degreeIdentity_2, dotProduct_smul, ← eQImpl] at this
          exact norm_le_zero_iff.2 ((smul_eq_zero.1 this).resolve_left (pow_ne_zero _ (inv_ne_zero n)))) y hy
      rwa [zero_mul, norm_le_zero_iff, eQImpl] at this)
    (by
      rintro _ ⟨α, p, q, i, -, e, rfl⟩
      rw [degreeIdentity_2, dotProduct_smul, ← ePImpl, norm_smul, norm_pow]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) e j) (hs _ ⟨p.1.2.2.2 w hFibIdentity, by linarith [one q, r2 (powBoundInProof_31 g l)]⟩)
        (norm_nonneg _) (by positivity))
    (aevalLeDegree _)
  have : mulIdentity (monoMvPolynomial g sd.1) n 13 := ⟨hn⟩
  have : mulIdentity (monoMvPolynomial g sd.1) (A 17 (F^[13] R)) 15 := ⟨powBoundInProof_22 g R⟩
  rw [ePImpl]
  refine algebraMapMemEval s0 ((norm_nonneg _).trans (hs z (impCastMul (powBoundInProof_31 g l) subringInProof_19))) (norm_nonneg _) (by positivity) (Nat.cast_nonneg _) fin
    (hb' x hx.1 (by linarith [(impCastMul (up (i := 0) (k := 1) (by decide)) hx).2])) ?_
  exact_mod_cast (subgroupEquivEval (monoMvPolynomial g sd.1) (n * (Fintype.card (Fin j → Fin ((S.C D).r 3)) * ((A 17 (F^[13] R) + 1) * (4 * F^[5] R) ^ j))) 30).trans
    (powBoundInProof_31 g l)

end PureShimuraBounds.SiegelSetBounds.NormSubNormLePiNormLeIffOfNonnegTheory
