import P.PadicFrobeniusMethod.WeightSupportedMatrices.P1W
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.EffectiveSizeLevels.SubgroupZModModelCondition
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.PowerSeriesExpansions.Q
open Matrix PureShimura.PadicFrobenius PureShimura.PadicFrobenius.K Filter Topology
open SubgroupZModCondition (SubfieldWittVectorCondition dNotMemAdjoin subringInProof)
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {p : ℕ}
variable [Fact p.Prime] {e : padicAlgCl D C p}
theorem redPos (ho : mvPolynomialInProof_2.CastGtContinuousOnCondition) : MvPolynomialTopCondition_165 := fun red ln finrankEqProd mvPolynomialMonomial pos powerSeriesEqTeichmuller li nb D C g selImpl => by
  obtain ⟨c₁, h, red⟩ := red D C g selImpl
  obtain ⟨c₂, -, pos⟩ := pos D C g selImpl
  obtain ⟨c₃, -, powerSeriesEqTeichmuller⟩ := powerSeriesEqTeichmuller D C g selImpl
  obtain ⟨c₄, -, li⟩ := li D C g selImpl
  obtain ⟨diagonalInProof_6, -, nb⟩ := nb D C g selImpl
  refine ⟨c₁ + c₂ + c₃ + c₄ + diagonalInProof_6, by omega, fun p _ e o c M k Λ P Δ ρ U ev g y E U' evalEqZero_5 g' y' E' m r u a u' a' => ?_⟩
  obtain ⟨-, red, -⟩ := red p e o (by omega)
  obtain ⟨-, p1, p2⟩ := pos p e o (by omega)
  replace li := li p e o (by omega) M k
  replace nb := (nb p e o (by omega) Λ P Δ).2 ρ
  obtain ⟨-, P₀, n0, a0⟩ := Δ.constantCoeffMemSubalgebra
  obtain ⟨i, f₀, cd, -⟩ := e.matrixInProof_50.fn 3 Δ.c a0.1
  replace powerSeriesEqTeichmuller := powerSeriesEqTeichmuller p e o (by omega) M k P₀ Δ.c _ _ ((MvPowerSeries.map e.ι).comp Δ.F) m a0 i f₀ cd
  obtain ⟨-, e2, e3Impl⟩ := mvPolynomialMonomial p e.toLoc Δ.m
  have p0 : (0 : ℝ) < p := Nat.cast_pos.2 mvPolynomialIsHomogeneous.pos
  have tendstoGtAtTop := (inv_pos.2 p0).trans_le r
  have gMemIdeal : ∀ (v : MvPowerSeries (Fin Δ.m) e.w.V →ₐ[e.w.V] e.w.V) i,
      v.toRingHom.comp (MvPowerSeries.map e.ι) (.X i) = v (.X i) := fun v i => congrArg v (MvPowerSeries.map_X _ _)
  have t3Impl : ∀ κ f, SubfieldWittVectorCondition C e.v M κ f → ∀ (A : ℝ) (B : ℕ), 0 < B → (∀ Z Q x F, SubmoduleCondition e.H e.μ Λ Z → subringInProof_5 e B Z → ElimInrCondition_2 U g Z Q →
      subsemiringMvPolynomial M k Q x F → logHeightLeFinrank_2 C e.v κ f x ≤ p ^ (-A)) → ∀ U' evalEqZero_5 g' y' E', Δ.subringInProof_3 ρ U' evalEqZero_5 g' → subsemiringMvPolynomial M k U' y' E' →
        logHeightLeFinrank_2 C e.v κ f y' ≤ ρ ^ (A / B) := fun κ f b A B constantZeroImpl h U' evalEqZero_5 g' y' E' u' a' => by
    obtain ⟨G, hG⟩ := powerSeriesEqTeichmuller κ f b
    have v : ∀ (w : MvPowerSeries (Fin Δ.m) e.w.V →ₐ[e.w.V] e.w.V) Q g x F, Δ.subringInProof_3 ρ Q (w.toRingHom.comp
        (MvPowerSeries.map e.ι)) g → subsemiringMvPolynomial M k Q x F → logHeightLeFinrank_2 C e.v κ f x = e.v.ν (w G).1 := fun w Q g x F u a => by
      have := hG w Q _ x F (((red _ _).2 ((red _ _).2 n0.1).1).2.1 Q (.inl u.1)) u.2.2.2.2.2 a
      rw [powIdentity_234 this.1, this.2]
    obtain ⟨w, rfl⟩ := e2 ev u.2.1
    obtain ⟨w', rfl⟩ := e2 evalEqZero_5 u'.2.1
    refine (v w' _ _ _ _ u' a').trans_le (e3Impl G w w' A ρ B constantZeroImpl ((pow_le_of_le_one (inv_pos.2 p0).le (r.trans u.2.2.2.1.le)
      constantZeroImpl.ne').trans r) u.2.2.2.1 (fun i => ((congrArg e.v.ν (sub_eq_add_neg _ _)).trans_le (e.v.sumLeMul _ _)).trans (max_le
        (gMemIdeal w' i ▸ u'.2.2.1 i) ((e.v.ν.map_neg _).trans_le (gMemIdeal w i ▸ u.2.2.1 i)))) fun w'' d => ?_)
    obtain ⟨Z, Q, g'', l, s, q, n⟩ := ((nb U _ g u).2 r).2 B (w''.toRingHom.comp (MvPowerSeries.map e.ι)) constantZeroImpl
      (fun x => (congrArg w'' (MvPowerSeries.map_C _ _)).trans (w''.commutes _)) fun i => by rw [gMemIdeal, gMemIdeal]; exact d i
    obtain ⟨x, F, b⟩ := (p1 M k U y E m a).2.1 Q q.1.1 n.2.2.2.2.2.2.1
    exact (v w'' _ _ _ _ n b).symm.trans_le (h Z Q x F l s q b)
  have psImpl := (p2 U g (nb U ev g u).1).1 M k y E a
  have polynomialMvPolynomial := fun i => ((ho D).2.1 _ ((C.base 3 three_pos dvd_rfl).1.differentiableAtGtTop i).1).1
  have t1 : ∀ κ f, SubfieldWittVectorCondition C e.v M κ f → ∀ n : ℕ, (∀ Z w, SubmoduleCondition e.H e.μ Λ Z → addSubgroupInProof e.tosubmoduleInProof_7 (g⁻¹ * E) Z w →
      (fun z => f (w z)) =O[𝓝 0] fun z : ℂ => ‖z‖ ^ n) → ∀ U' evalEqZero_5 g' y' E', Δ.subringInProof_3 ρ U' evalEqZero_5 g' → subsemiringMvPolynomial M k U' y' E' →
        logHeightLeFinrank_2 C e.v κ f y' ≤ ρ ^ n := fun κ f b n h U' evalEqZero_5 g' y' E' u' a' => by
    have l := (Real.continuousAt_const_rpow tendstoGtAtTop.ne').tendsto.comp
      (((tendsto_natCast_div_add_atTop (1 : ℝ)).mul_const (n : ℝ)).comp (tendsto_add_atTop_nat 1))
    rw [one_mul, Real.rpow_natCast] at l
    refine ge_of_tendsto' l fun B => (t3Impl κ f b ((B + 1) * n : ℕ) (1 + (B + 1)) (by positivity) (fun Z Q x F l s q d => ?_)
      U' evalEqZero_5 g' y' E' u' a').trans_eq (congrArg (ρ ^ ·) (by simp only [Function.comp]; push_cast; ring))
    obtain ⟨Z, s₀, rfl⟩ := subringEqPow_2 s
    obtain ⟨w, t⟩ := existsAddSubgroup_2 ln psImpl s₀.1
    obtain ⟨i, ch, hS⟩ := li U g y E Z w m (nb U ev g u).1 a s₀ t
    obtain ⟨S, s1, s2⟩ := hS κ f b
    obtain ⟨v, hvImpl⟩ := powIdentity_47 mvPolynomialMonomial e.toLoc B
    obtain ⟨S, rfl⟩ := PowerSeries.X_pow_dvd_iff.2 fun j (q : j < n) => Subtype.ext (coeffEqZero_21 s1 (by
      simpa only [div_eq_mul_inv, mul_one, Function.comp_apply] using (h Z w (fun i z => l i (mul_ne_zero (pow_ne_zero _
        (Nat.cast_ne_zero.2 mvPolynomialIsHomogeneous.ne_zero)) z)) t).mul (((((polynomialMvPolynomial i y ch.1).tendsto.comp (tendstoInProof_10 ln psImpl t)).pow κ).inv₀
          (pow_ne_zero κ ch.2.1)).isBigO_one ℝ)) j q)
    have := s2 v Q x F (hvImpl ▸ q) d
    rw [powIdentity_234 this.1, this.2, map_mul, map_pow, Real.rpow_neg p0.le, Real.rpow_natCast, ← inv_pow, ← e.v.hp.2, pow_mul,
      ← map_pow e.v.ν, ← hvImpl, ← map_pow e.v.ν]
    exact (map_mul _ _ _).trans_le (mul_le_of_le_one_right (e.v.ν.nonneg _) (sqrtBound_5 (v S)))
  refine ⟨fun S cl h Z w l t => ?_, fun κ f b => ⟨fun n o => t1 κ f b n (fun Z w _ t => (o.comp_tendsto
    (tendstoInProof_10 ln psImpl t)).trans ((subIdentity_154 ln psImpl t).norm_norm.pow n)) U' evalEqZero_5 g' y' E' u' a',
      fun A B constantZeroImpl h => t3Impl κ f b A B constantZeroImpl h U' evalEqZero_5 g' y' E' u' a'⟩⟩
  have natDegreeEqQ := (nb U' evalEqZero_5 g' u').1
  have atTopMemSubMembership_2 := (p2 U' g' natDegreeEqQ).1 M k y' E' a'
  obtain ⟨k₀, wt⟩ := (C.base 3 three_pos dvd_rfl).1.full
  refine (valueEqZero_620 ln ho atTopMemSubMembership_2 t).mono fun z q => by_contra fun n => ?_
  obtain ⟨κ, f, b, pairIdentity, f1⟩ := (finrankEqProd D C p e.v k₀ M wt m.1 m.2.1).2.2.1 S cl _ q.1 n
  obtain ⟨j, hj⟩ := powLeR e.toLoc Z (pow_pos (inv_pos.2 p0) 1)
  have s : subringInProof_5 e 1 ((p : ℂ) ^ j • Z) := ⟨contDiffAtGtFderiv t.1 _, hj⟩
  obtain ⟨i, ch, hS⟩ := li U' g' y' E' _ _ m natDegreeEqQ a' s (addSubgroupGtMul t _)
  obtain ⟨T, s1, s2⟩ := hS κ f b
  obtain rfl : T = 0 := depEqConstantCoeff mvPolynomialMonomial fun v _ => by
    obtain ⟨Q, q⟩ := ((p2 U' g' natDegreeEqQ).2 _ (subringInProof_222 s (v .X))).1
    obtain ⟨_, _, n⟩ := ((nb U' evalEqZero_5 g' u').2 r).1 _ Q (subringInProof_222 s (v .X)) q fun i z => (rightNeZeroOfMulMatrixIff (rightNeZeroOfMulMatrixIff l _) _ i z).2
    obtain ⟨x, F, d⟩ := (p1 M k U' y' E' m a').2.1 Q q.1.1 n.2.2.2.2.2.2.1
    have := s2 v Q x F q d
    exact Subtype.ext (e.v.ν.eq_zero.1 ((ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one tendstoGtAtTop.le u.2.2.2.1) fun j =>
      ((powIdentity_234 this.1).trans (congrArg _ this.2)).symm.trans_le (t1 κ f b j (fun Z w l t => (Asymptotics.isBigO_zero _ _).congr'
        ((h Z w l t).mono fun z m => (f1 _ m).symm) .rfl) Q _ _ x F n d)).antisymm (e.v.ν.nonneg _)))
  have j0Impl : (p : ℂ) ^ j ≠ 0 := pow_ne_zero j (Nat.cast_ne_zero.2 mvPolynomialIsHomogeneous.ne_zero)
  exact pairIdentity (q.2 f b.1.1 (((((continuous_id.div_const ((p : ℂ) ^ j)).tendsto' 0 0 (zero_div _)).eventually
    ((aevalIdentityEqZ s1).2 (map_zero _))).and (((polynomialMvPolynomial i y' ch.1).tendsto.comp (tendstoInProof_10 ln atTopMemSubMembership_2 t)).eventually_ne ch.2.1)).mono
      fun z d => (div_eq_zero_iff.1 (by simpa only [id, div_mul_cancel₀ z j0Impl, Function.comp_apply] using d.1)).resolve_right (pow_ne_zero κ d.2)))
theorem redPos_2 : PowerSeriesCondition_2 := fun red _ pr pos nb primrecSucc hk D C g selImpl => by
  obtain ⟨c₁, h, red⟩ := red D C g selImpl
  obtain ⟨c₂, -, pos⟩ := pos D C g selImpl
  obtain ⟨c₃, -, nb⟩ := nb D C g selImpl
  obtain ⟨c₄, -, primrecSucc⟩ := primrecSucc D C g selImpl
  obtain ⟨diagonalInProof_6, -, hk⟩ := hk D C g selImpl
  refine ⟨2 * D.n ^ 2 + (c₁ + c₂ + c₃ + c₄ + diagonalInProof_6), by omega, fun p _ e o c M k k' Λ P P' Δ Δ' r j a A U U' A' v₁ v₂ v₃ hExistsCongr
    g₁ g₂ g₃ g₄ y E y' E' m tendstoGtAtTop hb u₁ lamSubmodule u₃ u₄ mv b a₁ a₄ κ f n F or => ?_⟩
  obtain ⟨-, red, -⟩ := red p e o (by omega)
  obtain ⟨-, p1, p2⟩ := pos p e o (by omega)
  replace nb := nb p e o (by omega) Λ
  replace primrecSucc := primrecSucc p e o (by omega) M
  have p1' : (1 : ℝ) < p := Nat.one_lt_cast.2 mvPolynomialIsHomogeneous.one_lt
  have p0 := one_pos.trans p1'
  have r1 : (1 : ℝ) ≤ r := Nat.one_le_cast.2 tendstoGtAtTop
  have ρ : (p : ℝ)⁻¹ ≤ p ^ (-1 / r : ℝ) := (Real.rpow_neg_one _).symm.trans_le (Real.rpow_le_rpow_of_exponent_le p1'.le (by
    rw [neg_div, neg_le_neg_iff]; exact div_le_self zero_le_one r1))
  have rr : ∀ {P A U : Pt e}, KillingFormToSubmoduleCondition P A → KillingFormToSubmoduleCondition P U → KillingFormToSubmoduleCondition A U := fun a b => ((red _ _).2 ((red _ _).2 a).1).2.1 _ (.inl b)
  obtain ⟨x, G, a₂⟩ := (p1 M k A y E m a₁).2.1 U (rr u₁.1 lamSubmodule.1) lamSubmodule.2.2.2.2.2.2.1
  obtain ⟨x', G', a₃⟩ := (p1 M k' A' y' E' m a₄).2.1 U' (rr u₄.1 u₃.1) u₃.2.2.2.2.2.2.1
  obtain ⟨α, hOneBound_38, hOutIdentity_2, hArbitrary⟩ := (p1 M k' U' x' G' m a₃).2.2 j U k x G mv a₂
  obtain ⟨N, Ψ, inlInr_2, submoduleMatrix, natAddIdentity, natAddIdentity_2⟩ := pr D C p e.v j a M κ f _ m hb F ⟨α, hOneBound_38⟩
  have l₂ := ((nb P Δ).2 _ U v₂ g₂ lamSubmodule).1
  have l₃ := ((nb P' Δ').2 _ U' v₃ g₃ u₃).1
  have q := FrobeniusMatrices.addMemIsUnitNonsingInvIff (FrobeniusMatrices.isAlgebraicValuation (submonoidAddMem lamSubmodule.2.2.2.2.1)) (submonoidAddMem u₃.2.2.2.2.1)
  have valuationBound : ∀ {k Q h x G}, KInProof Q h → subsemiringMvPolynomial M k Q x G → x ∈ D.X := fun l a => ((p2 _ _ l).1 M _ _ _ a).1
  have s := ((primrecSucc k' Λ P' Δ' _ U' v₃ g₃ x' G' A' hExistsCongr g₄ y' E' m ρ u₃ a₃ u₄ a₄).2 _ Ψ natAddIdentity).2 (n / r) (2 + j) (by omega)
    fun Z Q' z' F' l s t' d' => by
      have s' := subringInProof_238 s q.1 b
      obtain ⟨Q, t⟩ := ((p2 U g₂ l₂).2 _ (hyperfilterInProof (j := 1) s')).1
      obtain ⟨_, _, w⟩ := (((nb P Δ).2 _ U v₂ g₂ lamSubmodule).2 ρ).1 _ Q (hyperfilterInProof (j := 1) s') t (submoduleAddMemMem q.2 fun i z => (l i z).2)
      obtain ⟨z, F₀, d⟩ := (p1 M k U x G m a₂).2.1 Q t.1.1 w.2.2.2.2.2.2.1
      obtain ⟨γ, gcdInProof_2, δ, naturalInProof_38, rfl⟩ := hk p e o (by omega) M k' k U' U Q' Q g₃ g₂ x' G' x G _ α Z z' F' z F₀ m l₃ l₂ a₃ a₂ hOneBound_38.1
        hOutIdentity_2 hArbitrary (hyperfilterInProof s) s' t' t d' d
      have := ((primrecSucc k Λ P Δ _ A v₁ g₁ y E Q _ _ _ F₀ m ρ u₁ a₁ w d).2 κ f F).1 n or
      rw [← arithmeticActionMulIdentity, ← arithmeticActionMulIdentity, ← mulIdentity_6, ← mulIdentity_6, ← Real.rpow_mul_natCast p0.le] at this
      exact (((natAddIdentity_2 z' (valuationBound (((p2 U' g₃ l₃).2 Z (hyperfilterInProof (j := 1 + j) (add_assoc 1 1 j ▸ s))).2 Q' t').1 d')).1 _
        (hasSumGtMul mvPolynomialIsHomogeneous hOneBound_38 naturalInProof_38 gcdInProof_2)).1.trans this).trans_eq (congrArg _ (by ring))
  obtain ⟨β, hAevalEqDFunLike, hCardEqPolynomialIdentity⟩ := (natAddIdentity_2 y' (valuationBound ((nb P' Δ').2 _ A' hExistsCongr g₄ u₄).1 a₄)).2
  refine ⟨β, hAevalEqDFunLike, le_of_pow_le_pow_left₀ inlInr_2.ne' (by positivity) ((hCardEqPolynomialIdentity.trans (mul_le_mul_of_nonneg_left s
    (by positivity))).trans ?_)⟩
  rw [← Real.rpow_mul p0.le, ← Real.rpow_natCast, ← Real.rpow_add p0, ← Real.rpow_mul_natCast p0.le]
  refine Real.rpow_le_rpow_of_exponent_le p1'.le ?_
  have w : (N * (2 + j : ℕ) : ℝ) ≤ p ^ ((2 * D.n ^ 2 + (c₁ + c₂ + c₃ + c₄ + diagonalInProof_6)) * (j + 1)) := by
    exact_mod_cast (Nat.mul_le_mul submoduleMatrix ((add_comm 2 j).trans_le (Nat.lt_pow_self (n := j + 1) mvPolynomialIsHomogeneous.one_lt))).trans
      ((pow_add _ _ _).symm.trans_le (Nat.pow_le_pow_right mvPolynomialIsHomogeneous.pos (by
        nlinarith [Nat.mul_le_mul_right (j + 1) (show 1 ≤ c₁ + c₂ + c₃ + c₄ + diagonalInProof_6 by omega)])))
  have N2 : (0 : ℝ) < N := Nat.cast_pos.2 inlInr_2
  have := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left n.cast_nonneg (by positivity)
    (mul_le_mul_of_nonneg_left w (by positivity : (0 : ℝ) ≤ r ^ 2))) N2.le
  rw [show (n : ℝ) / (r ^ 2 * (N * (2 + j : ℕ))) * N = -(-1 / r * (n / r / (2 + j : ℕ))) by field_simp] at this
  push_cast at this ⊢
  linarith
end PureShimura.PowerSeriesExpansions.Q
