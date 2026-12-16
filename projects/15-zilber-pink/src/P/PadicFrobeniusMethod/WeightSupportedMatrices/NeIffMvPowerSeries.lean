import P.PadicFrobeniusMethod.WeightSupportedMatrices.AdjFiniteTypeAlgebraMap
import P.PadicFrobeniusMethod.WeightSupportedMatrices.SupIdentity
import P.PadicFrobeniusMethod.TorusFrobeniusComparison.Module
import P.PadicFrobeniusMethod.WeightSupportedMatrices.GrpLoc
import P.PadicFrobeniusMethod.WeightSupportedMatrices.EqXMulShiftAddConstContDiffAt
import P.PadicFrobeniusMethod.WeightSupportedMatrices.SNeMass

set_option autoImplicit false
noncomputable section
namespace PureShimura.PowerSeriesExpansions.TrdegOverCondition
open Matrix PureShimura.PadicFrobenius PureShimura.PadicFrobenius.submoduleInProof_18 PureShimura.PadicFrobenius.FrobeniusMatrices PureShimura.PadicFrobenius.K Filter Topology
open PureShimura.PadicFrobenius.A hiding eNNRealLeMul
open matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero idealEqFinrank)
open SubgroupZModCondition (isAlgebraicIff)
open MvPolynomial (eval aeval vanishingIdeal)
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {p d N : ℕ} {β : FlipCondition D.n ℚ} {U : CoeffConstantZeroCondition D.n} {y : MatrixMvPolynomialCondition D.n ℝ}

theorem adjoinEqA {n : ℕ} (B : FlipCondition n ℤ) (a : MatrixMvPolynomialCondition n ℤ) : isAlgebraicIff B *ᵥ zeroLocusGt a = zeroLocusGt (B *ᵥ a) := funext fun i => ((Int.castRingHom ℚ).map_mulVec B a i).symm
theorem den [Fact p.Prime] (h3 : 3 < p) {v} (h : D.AddSubmonoidFormIsHomogeneousData U N v) (u : DenEqvCondition D D d β) (c : d.Coprime p) {η} (g : η ∈ subgroupZMod D p)
    (k : matrixInProof_10 p β * η ∈ existsSingle D p 3) (s : ∀ a ∈ U, η *ᵥ isAdicCompleteIdeal_2 p a ∈ Submodule.span (expAevalIdentity p) (isAdicCompleteIdeal_2 p '' (U : Set (MatrixMvPolynomialCondition D.n ℚ)))) :
    D.MatrixSubmoduleCondition (U.map β.mulVecLin) N := by
  have n0 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 h.1.ne'
  obtain ⟨π, hπ⟩ : ∃ π, (N : ℚ) • π = isAlgebraicIff v := ⟨_, smul_inv_smul₀ n0 _⟩
  have e1 : ∀ j, zeroLocusGt (Pi.single j 1 : MatrixMvPolynomialCondition D.n ℤ) = Pi.single j 1 := fun j => funext fun i => by simp [zeroLocusGt, Pi.single_apply]
  have p0 := fun j => h.2 (Pi.single j 1)
  simp only [← adjoinEqA, ← hπ, e1, smul_mulVec, ← smul_sub, smul_dotProduct, smul_eq_zero_iff_right n0, U.smul_mem_iff n0] at p0
  have p1 : ∀ a, π *ᵥ a ∈ U := fun a => by
    rw [pi_eq_sum_univ' a, mulVec_sum]
    exact sum_mem fun j _ => by rw [mulVec_smul]; exact U.smul_mem _ (p0 j).1
  have p2 : ∀ x ∈ U, πᵀ *ᵥ isKillingDistinct D.L ℚ *ᵥ x = isKillingDistinct D.L ℚ *ᵥ x := fun x m => funext fun j => by
    have := (p0 j).2 x m
    rw [sub_dotProduct, sub_eq_zero, single_one_dotProduct, mulVec_single_one] at this
    exact this.symm
  have isUnitDet_3 := (L.detNeZero (R := ℚ) D.mem).isUnit
  have p3Impl : πᵀ * (isKillingDistinct D.L ℚ * π) = isKillingDistinct D.L ℚ * π := mulVec_injective (funext fun a => by simp only [← mulVec_mulVec, p2 _ (p1 a)])
  have primrecGtPair : πᵀ * isKillingDistinct D.L ℚ = isKillingDistinct D.L ℚ * π := by
    have := congrArg transpose p3Impl
    rw [transpose_mul, transpose_mul, transpose_transpose, L.matrixCastEq, mul_assoc] at this
    exact this.symm.trans p3Impl
  have primrecGt : ∀ x ∈ U, π *ᵥ x = x := fun x m => mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 isUnitDet_3) (by
    rw [mulVec_mulVec, ← primrecGtPair, ← mulVec_mulVec, p2 x m])
  have matrixInProof_58 : isKillingDistinct D.L (expAevalIdentity p) = matrixInProof_10 p (isKillingDistinct D.L ℚ) := Matrix.ext fun _ _ => (map_intCast (subringMonomial p) _).symm
  have r := mulEqOne_4 h3 g
  have q := continuousLinearMapProj (K := matrixInProof_10 p (isKillingDistinct D.L ℚ)) (v := matrixInProof_10 p π) ((subringMonomial p).map_det (isKillingDistinct D.L ℚ) ▸ isUnitDet_3.map (subringMonomial p) :) ((matrixIdentity_17 πᵀ _).symm.trans (by rw [primrecGtPair, matrixIdentity_17]))
    (by rw [← matrixInProof_58]; nth_rw 2 [← L.MvPolynomialIsHomogeneousCondition.isKillingDistinct (B.mapMatrixSubringMonomial h3 g).2 r]; rw [mul_assoc _ η, r, mul_one]) (mulEqOne_5 h3 g)
    ((matrixIdentity_17 _ _).symm.trans (congrArg _ (mulVec_injective (funext fun a => (mulVec_mulVec _ _ _).symm.trans (primrecGt _ (p1 a))))))
    (Matrix.ext_of_mulVec_single fun j => by
      rw [show (Pi.single j 1 : MatrixMvPolynomialCondition D.n (expAevalIdentity p)) = isAdicCompleteIdeal_2 p (Pi.single j 1) from funext fun i =>
        (Pi.apply_single (fun _ => subringMonomial p) (fun _ => map_zero _) j 1 i).trans (by rw [map_one]) |>.symm]
      simp only [← mulVec_mulVec, matrixIdentity_136]
      exact Submodule.span_le (p := LinearMap.eqLocus (matrixInProof_10 p π).mulVecLin .id).2 (Set.forall_mem_image.2 fun x m =>
        (matrixIdentity_136 π x).trans (congrArg _ (primrecGt x m))) (s _ (p1 _)))
  obtain ⟨d0, i, hm, -, ⟨A, a⟩, A', a'⟩ := addIff_2.1 u
  have z : isAlgebraicIff (A * v * A') = ((d * d : ℕ) : ℚ) • (β * isAlgebraicIff v * β⁻¹) := by
    rw [mulIdentity_7, mulIdentity_7, a, a', smul_mul_assoc, smul_mul_smul_comm, Nat.cast_mul]
  obtain ⟨B', b⟩ := existsEqvOnePos mvPolynomialIsHomogeneous (mul_pos d0 d0) z (Nat.lt_pow_self (mvPolynomialIsHomogeneous (p := p)).one_lt).le fun l => by
    have := ((K.existsSingleNormNonneg (q := l) k).valuationIdentity_13 (matrixInProof_126 v)).valuationIdentity_13 (iffSubZeroCastOne.1 k.2.2 l)
    have w : η * matrixInProof_10 p (SubgroupZModCondition.isAlgebraicIff v) * η⁻¹ = matrixInProof_10 p (SubgroupZModCondition.isAlgebraicIff v) := by
      rw [← hπ, Nat.cast_smul_eq_nsmul, matrixEqSubringMonomial, map_nsmul, mul_smul_comm, smul_mul_assoc, ← matrixEqSubringMonomial, q]
    rwa [Matrix.mul_inv_rev, ← mul_assoc, mul_assoc _ η, mul_assoc (matrixInProof_10 p β), w, matrixIdentity_45 u, ← matrixIdentity_17, ← matrixIdentity_17] at this
  obtain ⟨m, n, e⟩ := Nat.isCoprime_iff_coprime.2 ((c.mul_left c).pow_right (d * d))
  obtain ⟨B, b⟩ : ∃ B, isAlgebraicIff B = β * isAlgebraicIff v * β⁻¹ := ⟨m • (A * v * A') + n • B', by
    rw [show isAlgebraicIff (m • (A * v * A') + n • B') = (m : ℚ) • isAlgebraicIff (A * v * A') + (n : ℚ) • isAlgebraicIff B' from Matrix.ext fun _ _ => by
        simp only [isAlgebraicIff, map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul], z, b,
      smul_smul, smul_smul, ← add_smul, show (m : ℚ) * _ + n * _ = 1 by exact_mod_cast e, one_smul]⟩
  refine ⟨h.1, fun a => ⟨B *ᵥ a, ?_⟩⟩
  rw [← adjoinEqA, b, ← hπ, ← mulVec_mulVec, ← mulVec_mulVec, smul_mulVec]
  refine ⟨⟨_, U.smul_mem _ (p1 _), rfl⟩, ?_⟩
  rintro _ ⟨x, m, rfl⟩
  nth_rw 1 [← one_mulVec (zeroLocusGt a)]
  rw [← i, ← mulVec_mulVec, ← mulVec_smul, ← mulVec_sub, ← vecMul_transpose, ← dotProduct_mulVec, mulVecLin_apply, mulVec_mulVec x,
    mulVec_mulVec x, ← mul_assoc, L.MvPolynomialIsHomogeneousCondition.isKillingDistinct hm.1 i, ← smul_sub, smul_dotProduct, sub_dotProduct, ← vecMul_transpose π, ← dotProduct_mulVec,
    p2 x m, sub_self, smul_zero]
theorem submoduleSubmoduleIdentity_3 (h : D.IntegralIdentityLogCondition U y) : D.submoduleSubmodule U y = D.submoduleSubmodule U 0 := Set.ext fun x => and_congr_right fun _ => by
  rw [sub_zero]; exact (submoduleInProof_2 U).sub_mem_iff_left h.2.2
variable (C U) in
def AevalMatrixCondition (v : Fin (C.r 3) → ℂ) : Prop := ∀ F ∈ vanishingIdeal ℂ (mvPolynomialInProof_2.distBound_5 (fun _ => 1) (C.θ 3) (D.submoduleSubmodule U 0)), ∀ s : ℂ, s ≠ 0 → eval (s • v) F = 0
theorem evalIdentity_24 {σ τ : Type} (x : τ → ℂ) (g : σ → MvPolynomial τ ℂ) (P) : eval x (aeval g P) = eval (fun k => eval x (g k)) P :=
  DFunLike.congr_fun (MvPolynomial.ringHom_ext (f := (eval x).comp (aeval g : _ →ₐ[ℂ] _).toRingHom) (by simp) (by simp)) P
theorem mvPolynomialDistinct_3 {ι κ : Type} {n : ℕ} (ε : Option (Option ι) ≃ Fin (n + 1)) {S : Set (κ → ℂ)} (h : mvPolynomialInProof_2.CardMonoCondition S n) (i) (I : Option ι → κ) :
    ∃ R : MvPolynomial (Option ι) ℂ, R ≠ 0 ∧ ∀ v : κ → ℂ, v i ≠ 0 → (∀ F ∈ vanishingIdeal ℂ S, ∀ s : ℂ, s ≠ 0 → eval (s • v) F = 0) →
      eval (fun j => v (I j) / v i) R = 0 := by
  obtain ⟨R, tendstoGtAtTop, r⟩ := h fun k => .X ((ε.symm k).elim i I)
  obtain ⟨w, hw⟩ : ∃ w, eval w (R * .X (ε none)) ≠ 0 := not_forall.1 fun h => mul_ne_zero tendstoGtAtTop (MvPolynomial.X_ne_zero (ε none))
    (MvPolynomial.funext fun w => by rw [h w, map_zero])
  rw [map_mul, MvPolynomial.eval_X, mul_ne_zero_iff] at hw
  refine ⟨aeval (fun k => (.C (w (ε none)) * (ε.symm k).elim 1 .X : MvPolynomial (Option ι) ℂ)) R, fun z => hw.1 ?_, fun v v0 z => ?_⟩
  · have := congrArg (eval fun j => w (ε (some j)) / w (ε none)) z
    rw [evalIdentity_24, map_zero] at this
    refine (congrArg (eval · R) (funext fun k => ?_)).trans this
    obtain ⟨_ | k, rfl⟩ := ε.surjective k <;> simp [mul_div_cancel₀ _ hw.2]
  · have := z _ r _ (div_ne_zero hw.2 v0)
    rw [evalIdentity_24] at this
    rw [evalIdentity_24]
    refine (congrArg (eval · R) (funext fun k => ?_)).trans this
    obtain ⟨_ | k, rfl⟩ := ε.surjective k <;> simp [v0, div_mul_eq_mul_div, mul_div_assoc]
theorem rel (rk : mvPolynomialInProof_2.BaseConditionDistBoundCondition) {ι : Type} [Fintype ι] (i) (I : Option ι → Fin (C.r 3)) (U) : ∃ R : MvPolynomial (Option ι) ℂ, R ≠ 0 ∧
    ∀ y, D.IntegralIdentityLogCondition U y → D.minpolyIdentity U y = Nat.card ι → ∀ v, v i ≠ 0 → AevalMatrixCondition C U v → eval (fun j => v (I j) / v i) R = 0 := by
  by_cases h : ∃ y, D.IntegralIdentityLogCondition U y ∧ D.minpolyIdentity U y = Nat.card ι
  · obtain ⟨y, a, b⟩ := h
    have r := rk D 3 _ (C.θ 3) _ three_pos dvd_rfl (C.base 3 three_pos dvd_rfl).1 U y (L.submoduleSpanInduction a)
    rw [submoduleSubmoduleIdentity_3 a] at r
    exact (mvPolynomialDistinct_3 (Fintype.equivFinOfCardEq (by simp [b])) r i I).imp fun R u => ⟨u.1, fun _ _ _ => u.2⟩
  · exact ⟨1, one_ne_zero, fun y a b => (h ⟨y, a, b⟩).elim⟩
theorem aevalIdentity_16 {e : Loc p} {Λ} {Z₀ : MatrixMvPolynomialCondition e.s.N e.w.V} (l : SubmoduleCondition e.H e.μ Λ Z₀) {t : e.w.V} (t0 : t ≠ 0) (P : MvPolynomial _ ℂ)
    (h : ∀ Z, SubmoduleCondition e.H e.μ Λ Z → (∀ i, t ∣ Z i - Z₀ i) → eval (e.w.V.subtype ∘ Z) P = 0) (Z) (z : SubmoduleCondition e.H e.μ Λ Z) : eval Z P = 0 := by
  have ev : ∀ s, (aeval (fun i => Polynomial.C (Z₀ i : ℂ) + Polynomial.C (Z i - Z₀ i) * .X) P).eval s =
      eval (fun i => Z₀ i + (Z i - Z₀ i) * s) P := fun s => DFunLike.congr_fun (MvPolynomial.ringHom_ext
    (f := (Polynomial.evalRingHom s).comp (aeval _ : _ →ₐ[ℂ] _).toRingHom) (by simp) (by simp)) P
  obtain ⟨j, hj⟩ := Q.powLeR e (fun i => Z i - Z₀ i) one_pos
  have := ev 1
  rw [Polynomial.eq_zero_of_infinite_isRoot _ (Set.infinite_of_injective_forall_mem (f := fun k : ℕ => (t : ℂ) * p ^ j * k)
    (fun _ _ q => Nat.cast_injective (mul_left_cancel₀ (mul_ne_zero (fun u => t0 (Subtype.ext u)) (pow_ne_zero j
      (Nat.cast_ne_zero.2 e.v.hp.1.ne_zero))) q)) fun k => (ev _).trans (Eq.trans (congrArg (eval · P) (funext fun i => ?_))
      (h (fun i => Z₀ i + t * (k * ⟨_, (e.valuationLePow_2 _).2 (hj i)⟩)) (fun i n => by_contra fun m => n (Subtype.ext ?_)) fun i => by simp)))] at this
  · simpa using this.symm
  · simp
    ring
  · simp [show Z₀ i = 0 from by_contra fun u => m (l i u), show Z i = 0 from by_contra fun u => m (z i u)]

theorem starIdentity (oneLtCast : NontriviallyNormedFieldComplete) {e : Loc p} (v : IsRegularIsAdicCompleteCondition p e.w.V) (γ : TwoFamGenSymData e.H e.μ e.w.V) (Λ : ChevalleyGroups.LtImpl e.l) {κ : Type} [Fintype κ]
    (G : κ → MvPowerSeries (Fin e.s.m) e.w.V) (i : Function.Injective (of fun a k => (MvPowerSeries.coeff (Finsupp.single k 1) (G a)).1).mulVec)
    (M : ℕ → FlipCondition e.s.N e.w.V) (a : ∀ n, DerivationSubmoduleDiagonalCondition e.H ⊤ (1 + (p : e.w.V) ^ (n + 2) • M n))
    (r : ∀ I : Option {k // e.H.wt (e.s.low k).1 ∈ Λ} → κ, ∃ R : MvPolynomial _ ℂ, R ≠ 0 ∧ ∀ n Z (ev : _ →ₐ[e.w.V] e.w.V),
      SubmoduleCondition e.H e.μ Λ Z → (∀ i, (p : e.w.V) ^ 2 ∣ Z i) → AddSubgroupMonoEqZeroOfNegEqZeroOf e.H e.μ (ex e.H (-supIdentity e fun k => p * ev (.X k)) *
        (1 + (p : e.w.V) ^ (n + 2) • M n) * ex e.H Z) → eval (fun j => (ev (G (I j))).1) R = 0) :
    ∃ n n', n < n' ∧ ∃ Z₀ t, SubmoduleCondition e.H e.μ Λ Z₀ ∧ t ≠ 0 ∧ ∀ Z, SubmoduleCondition e.H e.μ Λ Z → (∀ i, t ∣ Z i - Z₀ i) → ∃ Z' W, SubmoduleCondition e.H e.μ Λ Z' ∧
      SubmoduleCondition e.H e.μ ⊤ W ∧ AddSubgroupMonoEqZeroOfNegEqZeroOf e.H e.μ (ex e.H (-W) * (1 + (p : e.w.V) ^ (n + 2) • M n) * ex e.H Z) ∧
        AddSubgroupMonoEqZeroOfNegEqZeroOf e.H e.μ (ex e.H (-W) * (1 + (p : e.w.V) ^ (n' + 2) • M n') * ex e.H Z') := by
  classical
  obtain ⟨_, j, hj⟩ := e.cp
  obtain ⟨ω, hω⟩ : ∃ ω : e.w.V →+* ℂ_[p], ∀ a, ω a = j a := ⟨j.toRingHom.comp e.w.V.subtype, fun _ => rfl⟩
  have hNormIdentity_5 : ∀ a, ‖ω a‖ = e.v.ν a := fun a => by rw [hω, hj]
  have hInjectiveEqSubtype : Function.Injective ω := fun a b h => Subtype.ext (j.injective (by rwa [← hω, ← hω]))
  obtain ⟨τ, hOneBound_28⟩ := hInjectiveEqSubtype.hasLeftInverse
  have bsInProof : ∀ a, ‖a‖ ≤ 1 → ω (τ a) = a := fun a h => by
    obtain ⟨a, rfl⟩ := j.surjective a
    lift a to e.w.V using (e.valuationLePow_2 a).2 (hj a ▸ h)
    rw [← hω, hOneBound_28]
  have mvPowerSeriesConstantCoeff_5 : τ 0 = 0 := map_zero ω ▸ hOneBound_28 0
  have hFderivIdentityIdentity : ∀ {ι : Type} [Fintype ι] (w w' : ι → ℂ_[p]), ‖w‖ ≤ 1 → ‖w'‖ ≤ 1 → ∀ k, e.v.ν (τ (w k) - τ (w' k) : e.w.V) ≤ ‖w - w'‖ :=
    fun w w' h h' k => by
      rw [← hNormIdentity_5, map_sub, bsInProof _ ((norm_le_pi_norm w k).trans h), bsInProof _ ((norm_le_pi_norm w' k).trans h')]
      exact norm_le_pi_norm (w - w') k
  obtain ⟨ev, e1, e2⟩ := evalEqCoeff v e.s.m
  choose ζ W h using fun n => evalDistinctEqComapSubmodule v γ (dvd_pow_self (p : e.w.V) (n + 1).succ_ne_zero) (a n) Λ
  obtain ⟨L, L1, L2⟩ : ∃ L : ({k // e.H.wt (e.s.low k).1 ∈ Λ} → ℂ_[p]) × ({k // e.H.wt (e.s.low k).1 ∉ Λ} → ℂ_[p]) →L[ℂ_[p]]
      Fin e.s.m → ℂ_[p], (∀ {w k} m, L w k = w.1 ⟨k, m⟩) ∧ ∀ {w k} m, L w k = w.2 ⟨k, m⟩ :=
    ⟨.pi fun k => if m : e.H.wt (e.s.low k).1 ∈ Λ then .comp (.proj (⟨k, m⟩ : {k // e.H.wt (e.s.low k).1 ∈ Λ})) (.fst _ _ _)
      else .comp (.proj (⟨k, m⟩ : {k // e.H.wt (e.s.low k).1 ∉ Λ})) (.snd _ _ _),
      fun m => by rw [ContinuousLinearMap.pi_apply, dif_pos m]; rfl,
      fun m => by rw [ContinuousLinearMap.pi_apply, dif_neg m]; rfl⟩
  obtain ⟨z, z1Impl, z2Impl⟩ : ∃ z : _ → MatrixMvPolynomialCondition e.s.N e.w.V, (∀ x, SubmoduleCondition e.H e.μ Λ (z x)) ∧ ∀ x, z x = supIdentity e fun k => p ^ 2 * τ (L (x, 0) k) :=
    ⟨_, fun x => supIdentity_13 fun k n => by_contra fun m => n (by rw [show L (x, 0) k = 0 from L2 m, mvPowerSeriesConstantCoeff_5, mul_zero]), fun _ => rfl⟩
  choose c hc using fun n x k => ((h n _ (z1Impl x)).2.2.2.1 (e.s.low k).1).2.1
  have p2 := pow_ne_zero 2 (valuationBound_7 (e := e))
  have key : ∀ n x, (supIdentity e fun k => p * (p * τ (L (x, fun k => ω (p ^ n * c n x k.1)) k))) = W n (z x) := fun n x =>
    supIdentityEqAevalIdentity (h n _ (z1Impl x)).2.1 fun k => by
      by_cases m : e.H.wt (e.s.low k).1 ∈ Λ
      · rw [((h n _ (z1Impl x)).2.2.2.1 _).1 m, z2Impl, supIdentityIdentity_5, sq, mul_assoc]
        exact congrArg (fun a => _ * (_ * τ a)) ((L1 m).trans (L1 (w := (x, 0)) m).symm)
      · rw [L2 m]
        dsimp only
        rw [hOneBound_28, eq_add_of_sub_eq (hc n x k), z2Impl, supIdentityIdentity_5,
          show L (x, 0) k = 0 from L2 m, mvPowerSeriesConstantCoeff_5]
        ring
  have cardIdentityEqZero : ∀ t x x', (∀ k, t ∣ τ (x k) - τ (x' k)) → ∀ i, (p : e.w.V) ^ 2 * t ∣ z x i - z x' i := fun t x x' u => by
    rw [z2Impl, z2Impl]
    refine tDvdSupIdentity fun k => mul_sub ((p : e.w.V) ^ 2) _ _ ▸ mul_dvd_mul_left _ ?_
    by_cases m : e.H.wt (e.s.low k).1 ∈ Λ
    · rw [show L (x, 0) k = x ⟨k, m⟩ from L1 m, show L (x', 0) k = x' ⟨k, m⟩ from L1 m]
      exact u _
    · rw [show L (x, 0) k = L (x', 0) k from (L2 m).trans (L2 (w := (x', 0)) m).symm, sub_self]
      exact dvd_zero t
  have valuationIdentity_7 : ‖ω p‖ < 1 := (hNormIdentity_5 _).trans_lt (valuationLePow_4.trans_lt (valuationEqOne_3 (e := e)))
  have sd : HasStrictFDerivAt (fun w a => ω (ev (τ ∘ w) (G a))) (LinearMap.toContinuousLinearMap (of fun a k =>
      ω (p * MvPowerSeries.coeff (Finsupp.single k 1) (G a))).mulVecLin) (L 0) := by
    rw [map_zero, hasStrictFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c c0
    filter_upwards [Metric.closedBall_mem_nhds (0, 0) (lt_min c0 one_pos)] with w m
    obtain ⟨m1, prodEqMul⟩ := max_le_iff.1 (show max ‖w.1‖ ‖w.2‖ ≤ _ from mem_closedBall_zero_iff.1 m)
    rw [le_min_iff] at m1 prodEqMul
    have n := fun w m k => hFderivIdentityIdentity (ι := Fin e.s.m) w 0 m (norm_zero.trans_le one_pos.le) k
    simp only [Pi.zero_apply, mvPowerSeriesConstantCoeff_5, sub_zero] at n
    obtain ⟨ρ, realInProof_37, impCastHomEq⟩ := subgroupEquivEval (f := Sum.elim (τ ∘ w.1) (τ ∘ w.2)) c0.le (Sum.forall.2 ⟨fun k => (n _ m1.2 k).trans m1.1,
      fun k => (n _ prodEqMul.2 k).trans prodEqMul.1⟩)
    obtain ⟨t, t1, t2⟩ := subgroupEquivEval (norm_nonneg _) (hFderivIdentityIdentity _ _ m1.2 prodEqMul.2)
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => le_trans (Eq.trans_le ?_ (rootsIffNatDegree.1 (e2 (G a) ρ t (τ ∘ w.1) (τ ∘ w.2)
      fun k => ⟨impCastHomEq (.inl k), impCastHomEq (.inr k), t2 k⟩))) ((map_mul e.v.ν ρ.1 t).trans_le (mul_le_mul realInProof_37 t1 (e.v.ν.nonneg _) c0.le))
    rw [← hNormIdentity_5, map_sub ω, map_sub ω, map_sum ω]
    refine congrArg (fun s => ‖ω (ev (τ ∘ w.1) (G a)) - ω (ev (τ ∘ w.2) (G a)) - s‖) (show ∑ k, ω (p * MvPowerSeries.coeff
      (Finsupp.single k 1) (G a)) * (w.1 k - w.2 k) = _ from Finset.sum_congr rfl fun k _ => ?_)
    exact (by
      rw [map_mul ω _ (_ - _), map_sub, Function.comp_apply, Function.comp_apply, bsInProof _ ((norm_le_pi_norm _ k).trans m1.2),
        bsInProof _ ((norm_le_pi_norm _ k).trans prodEqMul.2)])
  have ijImpl : Function.Injective (of fun a k => ω (p * MvPowerSeries.coeff (Finsupp.single k 1) (G a))).mulVecLin :=
    (injective_iff_map_eq_zero _).2 fun w u => by
      have : j.symm ∘ w = 0 := i (funext fun a => j.injective (mul_left_cancel₀ ((hInjectiveEqSubtype.ne_iff' (map_zero ω)).2 valuationBound_7) (by
        have := congrFun u a
        simp only [mulVecLin_apply, mulVec, dotProduct, of_apply, map_mul, mul_assoc, ← Finset.mul_sum, hω (MvPowerSeries.coeff _ _)] at this
        simpa only [mulVec, dotProduct, of_apply, map_sum, map_mul, Function.comp_apply, RingEquiv.apply_symm_apply, Pi.zero_apply,
          mul_zero, map_zero, Finset.sum_const_zero] using this)))
      exact funext fun k => j.symm.injective ((congrFun this k).trans (map_zero _).symm)
  have iL : Function.Injective L := fun a b u => Prod.ext (funext fun k => (L1 k.2).symm.trans ((congrFun u k).trans (L1 k.2)))
    (funext fun k => (L2 k.2).symm.trans ((congrFun u k).trans (L2 k.2)))
  obtain ⟨φ, hφ⟩ : ∃ φ : ℕ → _ → {k // e.H.wt (e.s.low k).1 ∉ Λ} → ℂ_[p], ∀ n x, φ n x = fun k => ω (p ^ n * c n x k.1) :=
    ⟨_, fun _ _ => rfl⟩
  simp only [← hφ] at key
  have lp : ∀ n, LipschitzOnWith (‖ω p‖₊ ^ n) (φ n) (Metric.ball 0 1) := fun n => lipschitzOnWith_iff_dist_le_mul.2 fun x m x' m' => by
    obtain ⟨t, t1, t2⟩ := subgroupEquivEval (norm_nonneg _) (hFderivIdentityIdentity _ _ (mem_ball_zero_iff.1 m).le (mem_ball_zero_iff.1 m').le)
    rw [dist_eq_norm, dist_eq_norm]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
    have := ((h n _ (z1Impl x)).2.2.2.2 _ _ (z1Impl x')).1 (cardIdentityEqZero t x x' t2) (e.s.low k).1
    rw [Pi.sub_apply, hc, hc, ← mul_sub, mul_dvd_mul_iff_left (pow_ne_zero _ valuationBound_7)] at this
    rw [Pi.sub_apply, hφ, hφ, ← map_sub, ← mul_sub, map_mul, map_pow, norm_mul, norm_pow, hNormIdentity_5 (_ - _)]
    exact mul_le_mul_of_nonneg_left ((rootsIffNatDegree.1 ((dvd_mul_left t _).trans this)).trans t1) (by positivity)
  have analyticAtInProof : ∀ n, ‖φ n 0‖ ≤ (‖ω p‖₊ ^ n : NNReal) := fun n => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => by
    simp only [hφ]
    rw [map_mul, map_pow, norm_mul, norm_pow, hNormIdentity_5 (c _ _ _)]
    exact mul_le_of_le_one_right (by positivity) (valuationEqOne_9 _)
  have pderivGt : ∀ I : Option {k // e.H.wt (e.s.low k).1 ∈ Λ} → κ, ∃ R : MvPolynomial _ ℂ_[p], R ≠ 0 ∧ ∀ n, ∀ x ∈ Metric.ball 0 (1 : ℝ),
      eval ((fun a => ω (ev (τ ∘ L (x, φ n x)) (G a))) ∘ I) R = 0 := fun I => (r I).elim fun R u =>
    ⟨R.map j.toRingHom, ((MvPolynomial.map_injective j.toRingHom j.injective).ne_iff' (map_zero _)).2 u.1, fun n x _ => by
      have := congrArg j.toRingHom (u.2 n _ (ev (τ ∘ L (x, φ n x))) (h n _ (z1Impl x)).1 (fun i => by
        have := tDvdSupIdentity (e := e) (w' := 0) (w := fun k => p ^ 2 * τ (L (x, 0) k)) (t := p ^ 2) (fun k => by simp) i
        rw [← z2Impl, show supIdentity e (0 : Fin e.s.m → e.w.V) = 0 by simp [supIdentity], Pi.zero_apply, sub_zero] at this
        exact sub_add_cancel (ζ n (z x) i) (z x i) ▸ dvd_add ((pow_dvd_pow _ (by omega)).trans ((h n _ (z1Impl x)).2.2.2.1 i).2.2) this)
        (by simp only [e1, Function.comp_apply, key]; exact (h n _ (z1Impl x)).2.2.1))
      rw [MvPolynomial.map_eval, map_zero] at this
      exact (congrArg (eval · _) (funext fun a => hω _)).trans this⟩
  have pi : ∃ n n', n ≠ n' ∧ ∃ x ∈ Metric.ball 0 (1 : ℝ), φ n =ᶠ[𝓝 x] φ n' := oneLtCast ℂ_[p] _ _ κ _ _ φ _ 1 one_pos
    (sd.comp 0 L.hasStrictFDerivAt) (ijImpl.comp iL) (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one valuationIdentity_7) (fun n => ⟨lp n, analyticAtInProof n⟩) pderivGt
  obtain ⟨n, n', ne, x, x1, x2Impl⟩ := pi
  wlog l : n < n' generalizing n n'
  · exact this n' n ne.symm x2Impl.symm (by omega)
  obtain ⟨δ, δ0, naturalInProof_38⟩ := Metric.eventually_nhds_iff.1 x2Impl
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one δ0 valuationIdentity_7
  refine ⟨n, n', l, _, p ^ 2 * p ^ k, (h n _ (z1Impl x)).1, mul_ne_zero p2 (pow_ne_zero k valuationBound_7), fun Z l d => ?_⟩
  obtain ⟨y, y1Impl, rfl, y2⟩ := ((h n _ (z1Impl x)).2.2.2.2 _ Z l).2 d
  choose b hb using y2
  have matrixLog : ∃ x', z x' = y ∧ dist x' x < δ := ⟨fun q => ω (τ (x q) + p ^ k * b (e.s.low q).1), (z2Impl _).trans (supIdentityEqAevalIdentity y1Impl fun q => by
    by_cases m : e.H.wt (e.s.low q).1 ∈ Λ
    · rw [eq_add_of_sub_eq (hb _), z2Impl, supIdentityIdentity_5, L1 m, L1 m]
      dsimp only
      rw [hOneBound_28]
      ring
    · rw [L2 m]
      exact ((congrArg _ mvPowerSeriesConstantCoeff_5).trans (mul_zero _)).trans (by_contra fun u => m (y1Impl _ (Ne.symm u)).2)), (dist_pi_lt_iff δ0).2 fun q => by
      rw [dist_eq_norm, map_add, bsInProof _ ((norm_le_pi_norm x q).trans (mem_ball_zero_iff.1 x1).le), add_sub_cancel_left, map_mul, map_pow,
        norm_mul, norm_pow, hNormIdentity_5 (b _)]
      exact (mul_le_of_le_one_right (by positivity) (valuationEqOne_9 _)).trans_lt hk⟩
  obtain ⟨x', rfl, u⟩ := matrixLog
  exact ⟨_, _, (h n' _ y1Impl).1, (h n _ y1Impl).2.1, (h n _ y1Impl).2.2.1, by rw [← key, naturalInProof_38 u, key]; exact (h n' _ y1Impl).2.2.1⟩

end PureShimura.PowerSeriesExpansions.TrdegOverCondition
