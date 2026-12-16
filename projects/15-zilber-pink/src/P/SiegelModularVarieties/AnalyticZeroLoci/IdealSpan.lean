import P.SiegelModularVarieties.AnalyticZeroLoci.ExistsMvPolynomialMonic
import P.SiegelModularVarieties.AnalyticZeroLoci.AckBound
import P.SiegelModularVarieties.AnalyticZeroLoci.ThreePosLim

set_option autoImplicit false
noncomputable section
namespace PureShimura.Z.TotalDegreeCondition
open Matrix MvPolynomial Filter Topology PureShimura.H
open SiegelModularVarieties.F (AlgebraicNumbersImpl totalDegreeEqAeval)
open OptimalSubvarieties (OverEvalCondition)
open OptimalSubvarieties.ThetaGaloisOrbits (sInfAlg logDiscr_2)
open Module (finrank)

theorem idealSpan_18 : SubmoduleFieldHscalarCondition := fun lim h0 dq f3Impl valuationBoundImage plus subMembership existsMvPolynomialTotalDegree S D => by
  classical
  generalize S.C D = C
  refine by_contra fun h => ?_
  have h' : ∀ m : ℕ, ∃ (y : MatrixMvPolynomialCondition D.n ℝ) (k : snocLast) (_ : NumberField k) (R : ℝ), C.subalgebraInProof k y ∧ ToMultisetCondition C k y R ∧
      ¬ C.DerivationMvPolynomialCondition k y ((finrank ℚ k + 2) ^ m * (R + 1)) :=
    fun m => by_contra fun n => h ⟨m, fun y k existsNumberFieldFinrank R a b => by_contra fun c => n ⟨y, k, existsNumberFieldFinrank, R, a, b, c⟩⟩
  choose y k existsNumberFieldFinrank R hi hr hh using h'
  have intermediateFieldFrame : ∀ m, 0 ≤ R m := fun m => by simpa using hr m ∅ (by simp)
  have ne : ∀ᶠ m in (hyperfilter ℕ : Filter ℕ), ∃ c, C.θ 3 (y m) c ≠ 0 := .of_forall fun m =>
    Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.ne _ (hi m).1)
  obtain ⟨c₁, n⟩ := Ultrafilter.eventually_exists_iff.1 ne
  obtain ⟨ξ, l⟩ := (lim _ AlgebraicNumbersImpl (hyperfilter ℕ) (fun m => totalDegreeEqAeval (C.θ 3) c₁ (y m)) algebraicNumbersCountable).1
  obtain ⟨p, hp, p1, rfl⟩ := existsBaseThreePos C dq (fun m => (hi m).1) n l
  obtain ⟨M, a, s, 𝒜, c₀, I, A0Impl, lv, p0, bas, inrGt_2⟩ := plus D C p hp c₁ p1
  obtain ⟨x, l2Impl, hx⟩ := lift C lim subMembership n hp p1 l A0Impl lv p0
  obtain ⟨c, hc⟩ := existsMvPolynomialTotalDegree D C M _ 𝒜 lv
  have e1 : ∀ᶠ m in (hyperfilter ℕ : Filter ℕ), ∃ k' : {k' : snocLast // NumberField k'}, (∀ j, subringMembership C M 𝒜 c₀ (x m) j ∈ k'.1) ∧
      @logDiscr_2 k'.1 k'.2 + finrank ℚ k'.1 ≤ (finrank ℚ (k m) + 2) ^ c * (R m + 1) := hx.mono fun m b =>
    let ⟨k', hyperfilterInProof_5, u⟩ := hc (y m) (k m) (R m) (hi m) (hr m) (x m) b.1 b.2.2 c₀
    ⟨⟨k', hyperfilterInProof_5⟩, u⟩
  obtain ⟨k', hk⟩ := e1.choice
  have e2 : ∀ᶠ m in (hyperfilter ℕ : Filter ℕ), 1 ≤ sInfAlg (totalDegreeEqAeval (C.θ 3) c₁ (y m)) ∧
      (@logDiscr_2 (k' m).1 (k' m).2 + finrank ℚ (k' m).1) / sInfAlg (totalDegreeEqAeval (C.θ 3) c₁ (y m)) ≤ (1 / 2) ^ (m - (c + 1)) := by
    filter_upwards [hk, n, Nat.hyperfilter_le_atTop (eventually_ge_atTop (c + 1))] with m b1Impl b2Impl b3Impl
    have := intermediateFieldFrame m
    exact ackBound (intermediateFieldFrame m) (not_le.1 fun b => hh m (existsMvPolynomialMonic h0 f3Impl (hi m) b2Impl (by positivity) b)) b3Impl b1Impl.2
  have pos : ∀ m, 0 < max 1 (sInfAlg (totalDegreeEqAeval (C.θ 3) c₁ (y m))) := fun m => lt_max_of_lt_left one_pos
  let T : OptimalSubvarieties.ThetaGaloisOrbits.UltrafilterNumberFieldPosGermData := ⟨hyperfilter ℕ, fun m => (k' m).1, fun m => (k' m).2, fun m => max 1 (sInfAlg (totalDegreeEqAeval (C.θ 3) c₁ (y m))), pos,
    squeeze_zero' (.of_forall fun m => div_nonneg (add_nonneg (@logDiscrNonneg_3 _ (k' m).2) (Nat.cast_nonneg _)) (pos m).le)
      (e2.mono fun m b => by rw [max_eq_right b.1]; exact b.2)
      (((tendsto_pow_atTop_nhds_zero_of_lt_one one_half_pos.le one_half_lt_one).comp (tendsto_sub_atTop_nat (c + 1))).mono_left
        Nat.hyperfilter_le_atTop)⟩
  obtain ⟨w, hw⟩ : ∃ w : _ → ∀ m, (k' m).1, ∀ᶠ m in (hyperfilter ℕ : Filter ℕ), subringMembership C M 𝒜 c₀ (x m) = fun j => (w j m : ℂ) :=
    ⟨fun j m => if b : subringMembership C M 𝒜 c₀ (x m) j ∈ (k' m).1 then ⟨_, b⟩ else 0, hk.mono fun m b => funext fun j => by
      simp only [dif_pos (b.1 j)]⟩
  have e3Impl : ∀ᶠ m in (hyperfilter ℕ : Filter ℕ), (fun i => (w (.inr (0, c₁, i)) m : ℂ)) = totalDegreeEqAeval (C.θ 3) c₁ (y m) := by
    filter_upwards [hw, hx] with m b1Impl b2Impl
    exact funext fun i => (congrFun b1Impl _).symm.trans ((injectiveEqCard C A0Impl c₀ (x m) i).trans (congrFun b2Impl.2.1 i))
  have key := valuationBoundImage T s _ _ w _ _ _ (fun b => ⟨_, 1, rfl, ?_⟩) (eventuallyCongrMono l2Impl hw) bas ⟨c₁, (injectiveEqCard C A0Impl c₀ p c₁).trans (div_self p1)⟩ inrGt_2
    (1 / 2) one_half_pos
  · obtain ⟨m, b1Impl, b2Impl, b3Impl⟩ := (Eventually.and (f := (hyperfilter ℕ : Filter ℕ)) key (e3Impl.and e2)).exists
    replace b1Impl : sInfAlg (fun i => (w (.inr (0, c₁, i)) m : ℂ)) ≤ 1 / 2 * max 1 (sInfAlg (totalDegreeEqAeval (C.θ 3) c₁ (y m))) := b1Impl
    rw [b2Impl, max_eq_right b3Impl.1] at b1Impl
    linarith [b3Impl.1]
  refine (e3Impl.and n).mono fun m u => (div_le_one (pos m)).2 (le_max_of_le_right ?_)
  haveI := (k' m).2
  rw [← u.1]
  exact heightLogHeight h0 (w := fun i => w (.inr (0, c₁, i)) m) (Subtype.ext ((congrFun u.1 c₁).trans (div_self u.2))) (I b)

end PureShimura.Z.TotalDegreeCondition
