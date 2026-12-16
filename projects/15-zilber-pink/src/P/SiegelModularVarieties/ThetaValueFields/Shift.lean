import P.SiegelModularVarieties.ThetaValueFields.MvPolynomialIffHyperfilter2
import P.SiegelModularVarieties.ThetaValueFields.ColIdentityReplace

set_option autoImplicit false
noncomputable section
namespace PureShimura.H.E
open Matrix Complex MvPolynomial PureShimura.Dt Filter Topology
open SiegelModularVarieties.IntegralClosureBounds (subringInProof_15 subringInProof_12 submoduleMatrix_5 val mvPolynomialInProof_8 HsImpl submoduleInProof_10 ModelInProof SubmoduleLiftCondition IsSaturatedImpl)
open SiegelModularVarieties.GaloisOrbitLemmas (CardNatAbsCondition mvPolynomialInProof_16 mvPolynomialEqLam padicIntDistinct mvPolynomialInProof_26 AnalyticOnNhdPolynomialCondition TendstoComapCondition ValuationLamCondition ArithmeticSubmoduleMatrixCondition finrankBound natDegreeNeEval_2 finSuccEquivIdentity analyticOnNhdConstPolynomialGt AlgebraicIndependentValuation)
open SiegelModularVarieties.SequenceOfBlowupsCondition (HsInProof)
open SiegelModularVarieties.F (totalDegreeEqAeval)
open PureShimura.MonodromyFramework (MatrixMvPolynomialMatrixZeroLocus inrIdentitySubmodule ZModTailDistSigData MvPolynomialSubgroupMemZeroLocusData inrIdentity submoduleInProof_13 submoduleAddSubmonoid submoduleInProof_9)
open SiegelModularVarieties.GaloisOrbitLemmas.R (algebraicIndependentIffLinear mulGt_13 subGt_10 tendstoGtAtTop_20 tendstoGtAtTop_3 uMembership_4 comapAtTop valuationLtOne_45)
open SiegelModularVarieties.ThetaGaloisAction (valueNeZero addEqMul)

section
variable {n : ℕ} {r : ℝ} {y : Fin n → ℂ} {u₀ : ℂ} {O : ValuationSubring ℂ} {f f' : ℂ → ℂ}
theorem aevalGt_16 {κ : Type} {F : ℂ → κ → ℂ} (h : ∀ k, AnalyticOnNhdPolynomialCondition r y (F · k)) (P : MvPolynomial κ ℤ) :
    AnalyticOnNhdPolynomialCondition r y fun u => aeval (F u) P := by
  refine algebraicIndependentIffLinear.2 ⟨?_, fun u hu => SiegelModularVarieties.IntegralClosureBounds.aevalMemAdjoin _ (fun k => (algebraicIndependentIffLinear.1 (h k)).2 u hu) P⟩
  induction P using MvPolynomial.induction_on with
  | C a => simpa only [aeval_C] using analyticOnNhd_const
  | add p q a b => simp only [map_add]; exact a.add b
  | mul_X p k a => simp only [map_mul, aeval_X]; exact a.mul (h k).1
theorem addMembership_19 (e : ℤ) {u : ℂ} (h : u ∈ HsInProof) : u + e ∈ HsInProof := by simpa [HsInProof] using h
theorem addGt_192 (h : AnalyticOnNhdPolynomialCondition r y f) (e : ℤ) : AnalyticOnNhdPolynomialCondition r y fun u => f (u + e) := algebraicIndependentIffLinear.2
  ⟨fun u hu => AnalyticAt.comp (g := f) (h.1 _ (addMembership_19 e hu)) (by fun_prop), fun u hu => by
    have := (algebraicIndependentIffLinear.1 h).2 _ (addMembership_19 e hu)
    rwa [show mvPolynomialEqLam r y (u + e) = mvPolynomialEqLam r y u by unfold mvPolynomialEqLam; rw [SiegelModularVarieties.ThetaGaloisAction.mulOneMulRightCancelEq e rfl]] at this⟩
theorem valueNeZero_484 {q : ℚ} (h : TendstoComapCondition f q) : ∀ᶠ u in comap im atTop, f u ≠ 0 :=
  let ⟨_, a, b⟩ := h; (b.eventually_ne a).mono fun _ k => left_ne_zero_of_mul k

variable (pu : AlgebraicIndependentValuation) (o : ValuationLamCondition r y u₀ O) (h : AnalyticOnNhdPolynomialCondition r y f)
include pu o h
theorem valuationIff_37 {c : ℂ} (z : Tendsto (fun t : ℝ => f (t * I)) atTop (𝓝 c)) : O.valuation (f u₀) < 1 ↔ c = 0 := by
  refine ⟨fun a => ?_, fun a => valuationLtOne_45 pu o h (a ▸ z)⟩
  by_cases h0 : f u₀ = 0
  · exact tendsto_nhds_unique_of_eventuallyEq z tendsto_const_nhds ((tendstoGtAtTop_3.eventually uMembership_4).mono fun _ => o.2.1 f h h0 _)
  obtain ⟨q, -, b⟩ := pu _ r y f h ⟨u₀, o.1, h0⟩
  exact tendsto_nhds_unique z (tendstoGtAtTop_20 b (not_le.1 fun k => a.not_ge
    ((map_one _).ge.trans ((o.2.2 _ _ _ _ (analyticOnNhdConstPolynomialGt r y).1 h (analyticOnNhdConstPolynomialGt r y).2 b).2 k))))
theorem valueNeZero_13 (h0 : f u₀ ≠ 0) : ∀ᶠ u in comap im atTop, f u ≠ 0 := let ⟨_, _, b⟩ := pu _ r y f h ⟨u₀, o.1, h0⟩; valueNeZero_484 b
variable (h' : AnalyticOnNhdPolynomialCondition r y f') (h0 : f' u₀ ≠ 0)
include h' h0
theorem conv (l : O.valuation (f u₀) ≤ O.valuation (f' u₀)) :
    ∃ c, Tendsto (fun u => f u / f' u) (comap im atTop) (𝓝 c) := by
  by_cases h1 : f u₀ = 0
  · exact ⟨0, tendsto_const_nhds.congr' (uMembership_4.mono fun u k => by simp [o.2.1 f h h1 u k])⟩
  obtain ⟨q, -, a⟩ := pu _ r y f h ⟨u₀, o.1, h1⟩
  obtain ⟨q', -, a'⟩ := pu _ r y f' h' ⟨u₀, o.1, h0⟩
  obtain ⟨s, rfl, s0⟩ : ∃ s, q = q' + s ∧ 0 ≤ s :=
    ⟨_, (add_sub_cancel _ _).symm, sub_nonneg.2 ((o.2.2 _ _ _ _ h h' a a').1 l)⟩
  obtain ⟨c, e⟩ : ∃ c, Tendsto (fun u => SiegelModularVarieties.ex (s * u)) (comap im atTop) (𝓝 c) := by
    rcases s0.eq_or_lt with rfl | s0
    · exact ⟨SiegelModularVarieties.ex 0, by simpa only [Rat.cast_zero, zero_mul] using tendsto_const_nhds⟩
    refine ⟨0, tendsto_zero_iff_norm_tendsto_zero.2 ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_comap.const_mul_atTop (r := 2 * Real.pi * s) (by positivity))).congr fun t => ?_)⟩
    simp [SiegelModularVarieties.ThetaGaloisAction.expIdentity_10, mul_assoc]
  obtain ⟨_, -, a⟩ := a
  obtain ⟨_, b, a'⟩ := a'
  refine ⟨_, ((a.mul e).div a' b).congr fun u => ?_⟩
  rw [Pi.div_apply, Rat.cast_add, add_mul, addEqMul, ← div_div, div_mul_cancel₀ _ (valueNeZero _), div_div_div_cancel_right₀ (valueNeZero _)]
theorem valuationLtOne_13 (z : Tendsto (fun u => f u / f' u) (comap im atTop) (𝓝 0)) : O.valuation (f u₀ / f' u₀) < 1 := by
  rw [map_div₀, div_lt_one₀ (O.valuation.pos_iff.2 h0)]
  by_contra! l
  have h1 := O.valuation.pos_iff.1 ((O.valuation.pos_iff.2 h0).trans_le l)
  obtain ⟨c, a⟩ := conv pu o h' h h1 l
  have := comapAtTop
  exact zero_ne_one ((zero_mul c).symm.trans (tendsto_nhds_unique_of_eventuallyEq (z.mul a) tendsto_const_nhds
    (((valueNeZero_13 pu o h h1).and (valueNeZero_13 pu o h' h0)).mono fun u k => (div_mul_div_cancel₀ k.2).trans (div_self k.1))))
omit h0 in
theorem shift (e : ℤ) : (f u₀ = 0 ↔ f (u₀ + e) = 0) ∧
    (f u₀ / f' u₀ ∈ O → O.valuation (f (u₀ + e) / f' (u₀ + e) - f u₀ / f' u₀) < 1) := by
  have z : ∀ {f}, AnalyticOnNhdPolynomialCondition r y f → (f u₀ = 0 ↔ f (u₀ + e) = 0) := fun h => ⟨fun a => o.2.1 _ h a _ (addMembership_19 e o.1),
    fun a => by simpa using o.2.1 _ (addGt_192 h e) a _ (addMembership_19 (-e) o.1)⟩
  refine ⟨z h, fun a => ?_⟩
  by_cases h0 : f' u₀ = 0
  · simp [h0, (z h').1 h0]
  have h1 := mt (z h').2 h0
  obtain ⟨c, b⟩ := conv pu o h h' h0 (by rwa [← O.valuation_le_one_iff, map_div₀, div_le_one₀ (O.valuation.pos_iff.2 h0)] at a)
  have := (b.comp (show Tendsto (· + (e : ℂ)) (comap im atTop) (comap im atTop) from tendsto_comap_iff.2
    (tendsto_comap.congr fun u => by simp))).sub b
  rw [sub_self c] at this
  rw [div_sub_div _ _ h1 h0]
  refine (valuationLtOne_13 pu o (subGt_10 (mulGt_13 (addGt_192 h e) h') (mulGt_13 (addGt_192 h' e) h)) (mulGt_13 (addGt_192 h' e) h')
    (mul_ne_zero h1 h0) (this.congr' ?_) :)
  filter_upwards [valueNeZero_13 pu o (addGt_192 h' e) h1, valueNeZero_13 pu o h' h0] with u k k' using div_sub_div (f (u + e)) (f u) k k'
end

theorem aevalIdentity {n l : ℕ} (hl : l.Prime) {A : FlipCondition n ℤ} (h : IsNilpotent (A - 1)) : ∃ k, fractionRingAlgebraMap l A ^ l ^ k = 1 := by
  obtain ⟨k, e⟩ := h.map (Int.castRingHom (ZMod l)).mapMatrix
  have := Fact.mk hl
  rcases n with _ | n
  · exact ⟨0, Subsingleton.elim _ _⟩
  replace e := pow_eq_zero_of_le (Nat.lt_pow_self hl.one_lt).le e
  rw [map_sub, map_one, sub_pow_char_pow_of_commute _ _ (Commute.one_right _), one_pow, sub_eq_zero] at e
  exact ⟨k, e⟩

theorem colIdentityReplace (hX : mvPolynomialInProof_2.CastGtContinuousOnCondition) (pu : AlgebraicIndependentValuation) : SubringCharZeroCondition_7 := by
  refine fun D C ζ _ m n _ => ⟨0, fun L _ _ _ I T ξ Y J g R 𝒮 Γ r y β e M γ κ u₀ O m₀ l Y' Λ v v' h B o lp mapsToIdentity nil li => ?_⟩
  have algebraicIndependentElim := smallPtsGt hX h B Λ
  rw [show (fun j => Λ.U I.c₀ (R.pt j (inrIdentity γ.1 (β u₀)).1)) = _ from funext (submoduleIdentity_30 h (B.2 _ o.1) γ.1)]
  intro U
  cases t : I.t
  · refine ⟨nofun, fun p => ?_⟩
    have k := mapsToIdentity _ (addMembership_19 (-e) o.1)
    rw [show u₀ + (-e : ℤ) + e = u₀ by simp] at k
    obtain ⟨E, a, b⟩ := p (Λ.ι (R.ρ false (γ * M * γ.1⁻¹))) fun P Q => by
      have F := aevalGt_16 (F := fun u => Sum.elim (β u).2 (Λ.mapDomainEqDegree (Λ.ι (R.ρ false γ))⁻¹ (Λ.U I.c₀ (R.pt false (β u).1))))
        (Sum.forall.2 ⟨analyticAtPiIffAnalyticAtSndGt h B, fun a => algebraicIndependentElim _ _⟩)
      have := shift pu o (F P) (F Q) (-e)
      rwa [show (β (u₀ + _)).2 = _ from (congrArg Prod.snd k).symm, show Λ.mapDomainEqDegree _ (Λ.U I.c₀ (R.pt false (β (u₀ + _)).1)) =
        Λ.mapDomainEqDegree (Λ.ι (R.ρ false (γ * M * γ.1⁻¹))) (U false) from funext fun a => .symm ((congrFun ((congrArg
          (fun q : ZModTailDistSigData g (Fin m) => Λ.U I.c₀ (R.pt false q.1)) k).trans (submoduleIdentity_30 h (B.2 _ (addMembership_19 (-e) o.1)) M false)) _).trans
            (by simp [Ls.mapDomainEqDegree]))] at this
    obtain ⟨k, c⟩ := aevalIdentity lp nil
    obtain ⟨i, c⟩ := exists_pow_eq_self_of_coprime (((lp.coprime_iff_not_dvd.2 a).symm.pow_right k).coprime_dvd_right
      (orderOf_dvd_of_pow_eq_one (x := Λ.red (Λ.ι (R.ρ false (γ * M * γ.1⁻¹)))) (by
        rw [← map_pow, map_mul, map_mul, map_mul, map_mul, map_inv, map_inv, conj_pow, map_mul, map_mul, map_pow, Λ.subMembership (R.ρ false M),
          c, mul_one, ← map_mul, mul_inv_cancel, map_one])))
    exact (congrArg (Commute · v) (c.trans (Λ.subMembership _))).mp (b.pow_left i)
  obtain ⟨b, b0Impl, b1Impl, b2Impl⟩ := li t
  have lm : ∀ {j b}, subfieldInProof_3 D (fun u => R.pt j (β u).1) b → C.θ 3 b I.c₀ ≠ 0 → ∀ a, Tendsto (fun t : ℝ =>
      Λ.U I.c₀ (R.pt j (β (t * Complex.I)).1) a) atTop (𝓝 (Λ.U I.c₀ b a)) := fun k z a =>
    (tendstoGtAtTop_80 hX h B k (Λ.differentiableAtGtTop a)).div ((tendstoGtAtTop_80 hX h B k ((powIdentity_2 C).differentiableAtGtTop _)).pow _) (pow_ne_zero _ z)
  have key : ∀ g, ValuationSubmonoidCondition Λ U O g ↔ g = Λ.ι (R.ρ true γ * κ * (R.ρ false γ)⁻¹) := fun g => by
    refine (forall_congr' fun a => valuationIff_37 pu o (subGt_10 (algebraicIndependentElim false _) (algebraicIndependentElim true _))
      ((lm b1Impl b0Impl _).sub (lm b2Impl (arithmeticActionEqPow_2 κ b1Impl.1 b0Impl).1 _))).trans ?_
    rw [arithmeticActionIdentity_129 κ b1Impl.1 b0Impl, map_mul, map_mul, map_inv, mul_assoc, ← inv_mul_eq_iff_eq_mul, ← inv_mul_eq_iff_eq_mul, eq_comm]
    exact ⟨fun k => Subtype.ext (Equiv.ext fun ω => Λ.sep b b1Impl.1 _ _ fun a => (div_left_inj' (pow_ne_zero _ b0Impl)).1
      (sub_eq_zero.1 (k (a, ω)))), fun k a => sub_eq_zero.2 (congrArg (Λ.mapDomainEqDegree · (Λ.U I.c₀ b) a) k)⟩
  exact ⟨fun _ => ⟨_, (key _).2 rfl⟩, fun ⟨g, a, b⟩ => by rwa [(key g).1 a, Λ.subMembership] at b⟩

end PureShimura.H.E
