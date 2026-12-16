import P.TranscendenceValuations.SeparableDerivations.PsiIsTranscendenceBasis
import P.TranscendenceValuations.SeparableDerivations.Step

set_option autoImplicit false
noncomputable section
namespace UniformBounds.TrdegEqZeroIffSpanEqTheory
open IntermediateField GT ValuationHeightToolkit UniformBoundedness.ReductionModP.J Submodule Set Filter Module
open Fintype (card)
open DynamicalSetting (AlgebraicClosureCarrier)
section
variable {k F K σ : Type} [Field k] [Field F] [Field K] [Algebra k F] [Algebra F K] [Algebra k K] [Fintype σ] [DecidableEq σ] {D : σ → Derivation k K K}
def H (n m : ℕ) : Prop := CharZeroCondition_5 fun k K _ _ _ => ∀ [Algebra AlgebraicClosureCarrier k], IntermediateFieldCharZeroCondition AlgebraicClosureCarrier k → NumberFieldHeightOneSpectrum k K → Algebra.trdeg k K = n → GeneralType k K → subringInProof k K m
theorem step2Impl (sub : GeneralTypeIsAlgebraicCondition) (elimEqMonomial : IntermediateFieldInrInlCondition) (tow : BoxConditionLamCondition) [CharZero k] [IsScalarTower k F K] [Algebra AlgebraicClosureCarrier k] (q : IntermediateFieldCharZeroCondition AlgebraicClosureCarrier k) {z : σ → K} (f : subringInProof_4 z D)
    (matrixValuationSubring : NumberFieldHeightOneSpectrum k K) (gt : GeneralType k K) (g : NumberFieldHeightOneSpectrum F K) {d μ m : ℕ} (m0 : 0 < m) (h : H d m) (e : Algebra.trdeg F K = d) (B : submoduleInProof_39 F D μ) :
    subringInProof k K (2 * μ + 2) ∨ submoduleInProof_19 F D d ((2 * μ + 2) * m * d + 1) := by
  obtain ⟨w, finsuppStrictBound, N, inlInr_2, hNMembership_2, B⟩ := B
  letI : Algebra AlgebraicClosureCarrier F := ((algebraMap k F).comp (algebraMap AlgebraicClosureCarrier k)).toAlgebra
  haveI : IsScalarTower AlgebraicClosureCarrier k F := .of_algebraMap_eq fun _ => rfl
  have := zeroLocusGt k F
  have T := tow k F K q f.fg matrixValuationSubring σ z D (2 * μ + 1) w f finsuppStrictBound (boxInclusion (((elimEqMonomial k F K _ N).2 B).1 (2 * μ + 1) _ (by nlinarith)) (powLeMul_14 _ _))
  rcases d.eq_zero_or_pos with rfl | d0
  · refine .inl (T.1 fun x => ?_)
    have : Algebra.IsAlgebraic F K := trdeg_eq_zero_iff.1 (by simpa using e)
    exact IntermediateField.mem_bot.1 (g x (this.isAlgebraic x))
  · have equivFinInProof : GeneralType F K := sub k F K K (.id k K) gt (IntermediateFieldCharZeroCondition.top F f.fg)
      ⟨fun x => isAlgebraic_algebraMap (⟨x, subset_adjoin F _ ⟨x, rfl⟩⟩ : adjoin F (range (AlgHom.id k K)))⟩
    obtain ⟨u, hu⟩ := T.2 gt m m0 d (h F K (q.trans (dropIntermediateField B)) g e equivFinInProof) e
    refine .inr ⟨_, w * (u + 1), by positivity, ?_, lt_of_lt_of_le ?_ (hu (d * (u + 1)))⟩
    · have : u ≤ w * (u + 1) := by nlinarith
      calc _ = (2 * μ + 2) * m * d * (w * (u + 1)) + u := by ring
        _ ≤ (2 * μ + 2) * m * d * (w * (u + 1)) + w * (u + 1) := Nat.add_le_add_left this _
        _ = _ := by ring
    · rw [mul_left_comm]
      exact (Nat.pow_lt_pow_left (Nat.lt_succ_self _) d0.ne').trans_le (subMemSubmodule _ _)
end
theorem lLeSubring (sub : GeneralTypeIsAlgebraicCondition) (box : TrdegSubmoduleCondition_4) (elimEqMonomial : IntermediateFieldInrInlCondition) (uniformBounds_3 : SubringIsAlgebraicCondition) (tow : BoxConditionLamCondition) (n m : ℕ) (m0 : 0 < m) (h : ∀ d < n, H d m) (s : ℕ) :
    ∃ C, ∀ (k F K σ : Type) [Field k] [CharZero k] [Field F] [Field K] [Algebra k F] [Algebra F K] [Algebra k K]
    [IsScalarTower k F K] [Algebra AlgebraicClosureCarrier k] [Fintype σ] [DecidableEq σ] (z : σ → K) (D : σ → Derivation k K K), IntermediateFieldCharZeroCondition AlgebraicClosureCarrier k → subringInProof_4 z D → NumberFieldHeightOneSpectrum k K → GeneralType k K →
    NumberFieldHeightOneSpectrum F K → ∀ d < s, d ≤ n → Algebra.trdeg F K = (d : ℕ) → ∀ μ > 0, submoduleInProof_39 F D μ → submoduleInProof_19 F D d μ → ∃ l > 0, l ≤ C * μ ∧ subringInProof k K l := by
  obtain ⟨c, hc⟩ := step1Impl box elimEqMonomial uniformBounds_3 n
  induction s with
  | zero => exact ⟨0, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ d p => absurd p d.not_lt_zero⟩
  | succ s ih =>
    obtain ⟨C, hC⟩ := ih
    obtain ⟨a, ha⟩ : ∃ a, a = 1 + 2 * c := ⟨_, rfl⟩
    refine ⟨2 * a + 2 + C * ((2 * a + 2) * m * n + 1 + a), fun k F K σ _ _ _ _ _ _ _ _ _ _ _ z D q f matrixValuationSubring gt g d morSubalgebraEndGt totalDegreeIffEval e μ valueNeZero_2 B L => ?_⟩
    obtain ⟨E, AevalCondition_6, ⟨d', ddImpl, e'⟩, B'⟩ := hc k F K σ z D f gt g d μ totalDegreeIffEval e B L
    haveI : IsScalarTower k E K := .of_algebraMap_eq fun _ => rfl
    replace B' : submoduleInProof_39 E D (a * μ) := B'.mono (by subst ha; nlinarith)
    have p : 2 * (a * μ) + 2 ≤ (2 * a + 2) * μ := by nlinarith
    rcases step2Impl sub elimEqMonomial tow q f matrixValuationSubring gt AevalCondition_6 m0 (h d' (by omega)) e' B' with r | r
    · exact ⟨_, by positivity, p.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)), r⟩
    · obtain ⟨l, analyticAtInProof, t, r⟩ := hC k E K σ z D q f matrixValuationSubring gt AevalCondition_6 d' (by omega) (by omega) e' (((2 * a + 2) * m * n + 1 + a) * μ) (by positivity)
        (B'.mono (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))) (r.mono (by
          have : d' ≤ n := by omega
          have y : 1 ≤ μ + a * μ := lt_of_lt_of_le valueNeZero_2 (Nat.le_add_right _ _)
          exact (Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_right m p) this) y).trans_eq (by ring)))
      exact ⟨l, analyticAtInProof, t.trans (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _)), r⟩
theorem uniformBounds_97 : UniformBounds.GeneralPositionBoundedDegree_4 := fun vEqZero sub box elimEqMonomial uniformBounds_3 tow aevalDistinct_2 maxIdentity n => by
  induction n using Nat.strong_induction_on with | _ n ih => ?_
  obtain ⟨m, m0, hm⟩ : ∃ m > 0, ∀ d < n, H d m := by
    choose! M M0 hM using ih
    have p := Finset.prod_pos fun d (h : d ∈ Finset.range n) => M0 d (Finset.mem_range.1 h)
    exact ⟨_, p, fun d h k K _ _ _ _ _ a b c e => subringInProof_158 uniformBounds_3 (hM d h k K a b c e) (Finset.dvd_prod_of_mem _ (Finset.mem_range.2 h)) p⟩
  obtain ⟨C, hC⟩ := lLeSubring sub box elimEqMonomial uniformBounds_3 tow n m m0 hm (n + 1)
  obtain ⟨t, ht'⟩ : ∃ t, t = 2 * (C + 1) * ((n + 1) * (n + 3)) := ⟨_, rfl⟩
  have t0 : 0 < t := by subst ht'; positivity
  obtain ⟨m₁, m1, h₁⟩ := maxIdentity n ((n + 1) * t ^ n)
  have pos : 0 < m₁ * (2 * C).factorial := by positivity
  refine ⟨_, pos, fun k K _ _ _ _ _ q g e gt => ?_⟩
  have ex : ∃ l, 0 < l ∧ subringInProof k K l := by
    obtain ⟨fg, n, z, -, -, -, tb, -⟩ := id gt
    obtain ⟨D, f, -⟩ := (vEqZero k K fg _ z tb).1
    obtain ⟨i, i0, ne, ge⟩ := (uniformBounds_3 k K fg _ z D f 0).2.2.2.2.2 gt
    exact ⟨i, i0, (uniformBounds_3 k K fg _ z D f i).2.2.2.1.2 ⟨ne, ⟨fun x => isAlgebraic_algebraMap (⟨x, Eq.ge ge IntermediateField.mem_top⟩ : adjoin k _)⟩⟩⟩
  obtain ⟨l, ⟨analyticAtInProof, lv⟩, aevalEqZero⟩ : ∃ l, (0 < l ∧ subringInProof k K l) ∧ ∀ l', 0 < l' ∧ subringInProof k K l' → l ≤ l' := by
    classical exact ⟨_, Nat.find_spec ex, fun _ => Nat.find_min' ex⟩
  obtain ⟨σ, _, _, z, D, f, u, u0, hu⟩ := id lv
  have hc : card σ = n := by
    have := f.tb.cardinalMk_eq_trdeg
    rw [e, Cardinal.mk_fintype] at this
    exact_mod_cast this
  have := f.fin
  obtain ⟨r, hr, s, hs, s0, top⟩ := monicEqAlgebraMap _ (aevalDistinct_2 k K f.fg σ z D f q l u u0 hu)
  rw [hc] at hr hs
  have a : u ∈ ratFuncSubmodule D l := submoduleIff_5.2 fun O o => (hu O o).mono (inv_le_one_of_one_le₀ (oneBound_2 _ _))
  have b : ∀ i, z i * u ∈ ratFuncSubmodule D l := fun i => submoduleIff_5.2 fun O o => (hu O o).smul (mul_inv_le_one_of_le₀ (heightBound _ _ i) (valuePos_14 _ _).le)
  let ε := (Fintype.equivFinOfCardEq hc).symm
  rcases logLeFinrank (Fin.cons (r / s) (z ∘ ε) : Fin (n + 1) → K) _ _ (uniformBounds_3 k K f.fg σ z D f _).1 (t ^ n) _ (mul_ne_zero u0 s0) (mulMemAdd_10 a hs) (fun i => by
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [Fin.cons_zero, mul_assoc u, mul_div_cancel₀ _ s0]
      exact mulMemAdd_10 a hr
    · rw [Fin.cons_succ, mul_comm (u * s), ← mul_assoc]
      exact mulMemAdd_10 (b _) hs) (powLeMul_14 _ _) with p | p <;> rw [Fintype.card_fin] at p
  · have v := Nat.lt_mul_div_succ l (show 0 < 2 * (C + 1) by positivity)
    have v' := Nat.mul_div_le l (2 * (C + 1))
    generalize l / (2 * (C + 1)) = Q at v v'
    obtain ⟨l', p0, p1, p2⟩ := hC k k K σ z D q f g gt g n n.lt_succ_self le_rfl e (Q + 1) Q.succ_pos
      ⟨l, analyticAtInProof, l, analyticAtInProof, Nat.le_mul_of_pos_left _ Q.succ_pos, (elimEqMonomial k k K _ l).1 fun h => u0 (by simpa [h] using a)⟩
      ⟨(n + 1) * t ^ n * (l + ((n + 1) * l + 1)), t ^ (n + 1), by positivity, by
        have y : l + ((n + 1) * l + 1) ≤ (n + 3) * l := by nlinarith
        calc _ ≤ (n + 1) * t ^ n * ((n + 3) * (2 * (C + 1) * (Q + 1))) := by gcongr; exact y.trans (by gcongr)
          _ = (Q + 1) * (t ^ n * (2 * (C + 1) * ((n + 1) * (n + 3)))) := by ring
          _ = _ := by rw [← ht', ← _root_.pow_succ], by
        rw [finrankLeMinpoly, span_eq, ← pow_mul, mul_comm (n + 1) n, pow_mul]
        exact (Nat.pow_lt_pow_left (Nat.lt_succ_self _) n.succ_ne_zero).trans_le p⟩
    have := (aevalEqZero l' ⟨p0, p2⟩).trans p1
    exact subringInProof_158 uniformBounds_3 lv ((Nat.dvd_factorial analyticAtInProof (by nlinarith)).mul_left _) pos
  · refine subringInProof_158 uniformBounds_3 (h₁ k K _ ?_ e g p gt) (dvd_mul_right _ _) pos
    rw [Fin.range_cons, ε.surjective.range_comp, ← union_singleton, ← adjoin_adjoin_left, top]
    rfl
end UniformBounds.TrdegEqZeroIffSpanEqTheory
