module
public import P.EffectiveFaltingsCosets.GeneratedCotangentCharts.BoundedDegreeIdentity
public import P.EffectiveFaltingsCosets.GeneratedCotangentCharts.CardNeAbsoluteValue
public import P.EffectiveFaltingsCosets.GeneratedCotangentCharts.MatrixLeadNeAeval
public import P.EffectiveFaltingsCosets.GeneratedCotangentCharts.InfinitePlaceLeSum
public import P.EffectiveFaltingsCosets.GeneratedCotangentCharts.LogHeightLeInfinitePlace
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply
public import P.EffectiveFaltingsCosets.GeneratedCotangentCharts.LogHeightLeCard
import P.EffectiveFaltingsCosets.GeneratedCotangentCharts.MvPolynomialIdentity2
import P.EffectiveFaltingsCosets.EffectiveSpecialisation.OptionElimBounded
import P.EffectiveFaltingsCosets.EffectiveSpecialisation.LogNonneg

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent
open NumberField Height Module MvPolynomial

namespace EffectiveFormImpl
open Arithmetic.V.EffectiveForm

private theorem effectiveFormLePow {G : ℕ → ℕ} (hG : ValuationCondition G) (y b : ℕ) :
    maxInProof_17 (effectiveForm_9 G) y + b ≤ G^[99] (y + b) := by
  have h1 : 1 ≤ G^[16] (y + b) := le_trans (by omega) (hG.addLeMax 16 (y + b))
  have ha : effectiveForm_9 G y + 1 ≤ G^[17] (y + b) :=
    hG.add_memInProof (hG.powLeSize le_rfl (Nat.le_add_right y b)) h1
  have hp : (effectiveForm_9 G y + 1) ^ (effectiveForm_9 G y + 1) ≤ G^[18] (y + b) := hG.derivIdealSheafIterate_pow_le ha ha
  have hy : y ≤ G^[18] (y + b) := (Nat.le_add_right y b).trans (hG.bLePow 18 _)
  have hb : b ≤ G^[18] (y + b) := (Nat.le_add_left b y).trans (hG.bLePow 18 _)
  exact hG.up (hG.add_memInProof (max_le hy hp) hb) (by norm_num)

private theorem xBound_28 {G G' : ℕ → ℕ} (hJImpl : ClosedConditionDimCondition 4 G G') {g b c m x : ℕ} (hgb : g ≤ b)
    (hc : c ≤ G g) (hm : m ≤ (maxInProof_17 (effectiveForm_9 G))^[c] (G g)) (hx : x ≤ G^[99] (m + b)) :
    x ≤ G' b := by
  have hG := hJImpl.1
  refine hx.trans ((hG.1.iterate 99 (Nat.add_le_add_right hm b)).trans ?_)
  refine (hG.powLeEffectiveForm (b := b) (n := c)
    (x := fun j => (maxInProof_17 (effectiveForm_9 G))^[j] (G g) + b) ?_ ?_ ?_).trans ?_
  · exact hc.trans (hG.powLeSize (i := 1) (by norm_num) hgb)
  · have h1 : G g ≤ G^[1] b := hG.1 hgb
    exact hG.up (hG.add_memInProof h1 (hG.bLePow 1 b)) (by norm_num)
  · intro j _
    simp only [Function.iterate_succ_apply']
    exact effectiveFormLePow hG _ _
  · have h := hG.jumpLeRoot 1 3 b
    simp only [Function.iterate_one] at h
    exact h.trans (hJImpl.2 b)

private lemma logBound_202 {a a' M U : ℝ} (ha : 0 ≤ a) (haaImpl : a ≤ a') (ha' : 1 ≤ a') (hM : 1 ≤ M)
    (hMU : M ≤ U) :
    Real.log (a * M) ≤ Real.log a' + Real.log U := by
  rw [← Real.log_mul (by positivity) (by linarith)]
  rcases ha.eq_or_lt with h | h
  · rw [← h, zero_mul, Real.log_zero]
    exact Real.log_nonneg (by nlinarith)
  · exact Real.log_le_log (by positivity) (mul_le_mul haaImpl hMU (by linarith) (by linarith))

end EffectiveFormImpl

open EffectiveFormImpl Arithmetic.V.EffectiveForm in
theorem hliftDeg : ArithmeticEffectiveFormCondition_22 := by
  classical
  intro G G' hJImpl hframesInProof hlift hgen htan hnInProof oneLeExpExp posLogInProof_3 g k _ _ θ r ι _ ρ deg hρ ω hdata qs e hq
    he heImpl hs F _ _ _ z hz heightLeFinrank
  have hG : ValuationCondition G := hJImpl.1
  have hL : SizeCalculus.ModelCondition G := hframesInProof G fun _ => le_rfl
  have hz0Impl : z ≠ 0 := by
    rintro rfl
    apply heightLeFinrank
    have h := hs.mvPolynomialIdentity_19 (0 : F) (0 : Fin (r + 1) → F)
    simp only [zero_mul, zero_pow he.ne'] at h
    exact h
  obtain ⟨o, ho⟩ := Function.ne_iff.mp hz0Impl
  set B : Finset (Fin (r + 1)) := Finset.univ.filter fun b => z b ≠ 0 with hBdefImpl
  have hB : ∀ b, b ∈ B ↔ z b ≠ 0 := fun b => by simp [hBdefImpl]
  obtain ⟨_, -, -, ⟨IsDomainHenselianLocalRingCondition⟩⟩ := boundedDegreeIdentity hG hL hlift hgen htan (hnInProof G fun _ => le_rfl)
    hdata.intermediateFieldEqTop hdata.pNeNatDegree_4 hdata.addLeG ρ deg hρ hdata.eqnsInProof_2 qs hq heImpl
    z hz o ho B hB
  obtain ⟨N, comapBound_17, S, R, inlInr, hN, hR, hRootsIdentity, hInlInr_4, hF1Impl, hSphereMembership⟩ :=
    cardNeAbsoluteValue hG hL hρ ω hdata hs heightLeFinrank hB le_rfl IsDomainHenselianLocalRingCondition (oneLeExpExp G fun _ => le_rfl)
  obtain ⟨hBoundedDegree_2, hMap_2, hD2Impl, hframes⟩ :=
    matrixLeadNeAeval hG hL hρ ω hdata hq hs heightLeFinrank hB le_rfl IsDomainHenselianLocalRingCondition
  have valuationCondition_94 : Field.FormsNcardCondition (G^[12] IsDomainHenselianLocalRingCondition.m) (fun t : IsDomainHenselianLocalRingCondition.T => IsDomainHenselianLocalRingCondition.w t) (comapBound_17 ∪ hBoundedDegree_2) := by
    have hPowEqLeRfl_25 : G^[11] IsDomainHenselianLocalRingCondition.m ≤ G^[12] IsDomainHenselianLocalRingCondition.m := hG.powLeSize (by norm_num) le_rfl
    refine ⟨(Finset.card_union_le _ _).trans (hG.add_memInProof hF1Impl.1 hMap_2.1), fun x hx => ?_⟩
    obtain ⟨H, hH0, boundedDegree_138, hAevalIdentity_5⟩ := (Finset.mem_union.mp hx).elim (hF1Impl.2 x) (hMap_2.2 x)
    exact ⟨H, hH0, boundedDegree_138.mono hPowEqLeRfl_25, hAevalIdentity_5⟩
  obtain ⟨φ, isIntegralInProof_181, hφ⟩ := IsDomainHenselianLocalRingCondition.points _ valuationCondition_94
  have hAlgebraMapIdentity_117 : IsDomainHenselianLocalRingCondition.Z.PrimeDepCondition_6 comapBound_17 z φ := IsAlgClosedCharZeroCondition_2.PrimeDepCondition_6.mono IsDomainHenselianLocalRingCondition.Z Finset.subset_union_left isIntegralInProof_181
  have hMonoIdentity_33 : IsDomainHenselianLocalRingCondition.Z.PrimeDepCondition_6 hBoundedDegree_2 z φ := IsAlgClosedCharZeroCondition_2.PrimeDepCondition_6.mono IsDomainHenselianLocalRingCondition.Z Finset.subset_union_right isIntegralInProof_181
  obtain ⟨hγ, hloc⟩ := hSphereMembership φ hAlgebraMapIdentity_117 hφ
  have hD : ∀ j i, IsDomainHenselianLocalRingCondition.Z.D j (IsDomainHenselianLocalRingCondition.w i) ∈ φ.A := fun j i =>
    isIntegralInProof_181.2.1 _ (Finset.mem_union_right _ (hD2Impl j i))
  choose bv hbv using fun v : AbsoluteValue F ℝ =>
    Finset.exists_max_image Finset.univ (fun b => v (z b)) Finset.univ_nonempty
  have hSubmoduleIdentity_41 : ∀ (v : AbsoluteValue F ℝ) b', v (z b') ≤ v (z (bv v)) := fun v b' =>
    (hbv v).2 b' (Finset.mem_univ _)
  choose absoluteValueInProof_15 hI using fun v => hframes φ hMonoIdentity_33 hφ v (bv v) (hSubmoduleIdentity_41 v)
  have hpos : ∀ v : AbsoluteValue F ℝ,
      0 < univImageEffectiveForm IsDomainHenselianLocalRingCondition.Z ω (aeval IsDomainHenselianLocalRingCondition.Z.ξ (specialise θ qs)) e φ v (bv v) := by
    intro v
    obtain ⟨I, hI0⟩ := Function.ne_iff.mp hγ
    have hmem : IsDomainHenselianLocalRingCondition.Z.adjugateEqPerm (effectiveForm_5 IsDomainHenselianLocalRingCondition.Z ω) I ∈
        IsDomainHenselianLocalRingCondition.Z.univImage_3 (effectiveForm_5 IsDomainHenselianLocalRingCondition.Z ω) (aeval IsDomainHenselianLocalRingCondition.Z.ξ (specialise θ qs)) e (bv v) :=
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ I))
    exact (v.pos hI0).trans_le (le_ciSup (f := fun f : IsDomainHenselianLocalRingCondition.Z.univImage_3 (effectiveForm_5 IsDomainHenselianLocalRingCondition.Z ω)
      (aeval IsDomainHenselianLocalRingCondition.Z.ξ (specialise θ qs)) e (bv v) => v (φ.val f))
        (Set.finite_range _).bddAbove ⟨_, hmem⟩)
  have hsum := infinitePlaceLeSum hG ω hdata hq hs heightLeFinrank hB le_rfl IsDomainHenselianLocalRingCondition posLogInProof_3 φ hφ hD bv hpos absoluteValueInProof_15 hI
  have hxz : (fun l => z l / z o) = (z o)⁻¹ • z := funext fun l => by simp [div_eq_inv_mul]
  have hx0 : (fun l => z l / z o) ≠ 0 := by rw [hxz]; exact smul_ne_zero (inv_ne_zero ho) hz0Impl
  have ht : aeval (fun l => z l / z o) (specialise θ qs) ≠ 0 := by
    have h := hs.mvPolynomialIdentity_19 (z o)⁻¹ z
    rw [show (fun l => z l / z o) = fun i => (z o)⁻¹ * z i from hxz, h]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero ho)) heightLeFinrank
  let y : Option S → F := fun c => c.elim 1 fun c => algebraMap k F c.1
  have hy1 : ∀ v : AbsoluteValue F ℝ, 1 ≤ ⨆ i, v (y i) := fun v =>
    le_ciSup_of_le (Set.finite_range _).bddAbove none (by simp [y])
  have hnA : ∀ w : FinitePlace F, IsNonarchimedean w.1 := fun w => FinitePlace.add_le w
  have hLogGt : ∀ v : AbsoluteValue F ℝ, (e : ℝ) * Real.log (⨆ i, v ((fun l => z l / z o) i)) +
      (N : ℝ) * Real.log (⨆ I, v ((fun I => φ.val (IsDomainHenselianLocalRingCondition.Z.adjugateEqPerm (effectiveForm_5 IsDomainHenselianLocalRingCondition.Z ω) I)) I)) +
        (-1) * Real.log (v (aeval (fun l => z l / z o) (specialise θ qs))) ≤
      (N : ℝ) * Real.log (univImageEffectiveForm IsDomainHenselianLocalRingCondition.Z ω (aeval IsDomainHenselianLocalRingCondition.Z.ξ (specialise θ qs)) e φ v (bv v)) +
        (Real.log (if IsNonarchimedean v then 1 else max 1 (R : ℝ)) + Real.log (⨆ i, v (y i))) := by
    intro v
    have h := hloc v (bv v) (hSubmoduleIdentity_41 v)
    have hM : max 1 (⨆ c : S, v (algebraMap k F c)) ≤ ⨆ i, v (y i) := by
      refine max_le (hy1 v) ?_
      rcases isEmpty_or_nonempty S with hS | hS
      · rw [Real.iSup_of_isEmpty]
        linarith [hy1 v]
      · exact ciSup_le fun c => le_ciSup_of_le (Set.finite_range _).bddAbove (some c) le_rfl
    have hc := logBound_202 (a := if IsNonarchimedean v then 1 else (R : ℝ))
      (a' := if IsNonarchimedean v then 1 else max 1 (R : ℝ)) (by split_ifs <;> positivity)
      (by split_ifs <;> simp) (by split_ifs <;> simp) (le_max_left _ _) hM
    simp only at h ⊢
    linarith
  have hLogBound_71 : (Function.support fun w : FinitePlace F =>
      (N : ℝ) *
        Real.log (univImageEffectiveForm IsDomainHenselianLocalRingCondition.Z ω (aeval IsDomainHenselianLocalRingCondition.Z.ξ (specialise θ qs)) e φ w.1 (bv w.1))).Finite :=
    (Set.finite_iUnion fun b => finitePlaceGtLog_3 (fun f : IsDomainHenselianLocalRingCondition.Z.univImage_3 (effectiveForm_5 IsDomainHenselianLocalRingCondition.Z ω)
      (aeval IsDomainHenselianLocalRingCondition.Z.ξ (specialise θ qs)) e b => φ.val f.1)).subset fun w hw =>
        Set.mem_iUnion.mpr ⟨bv w.1, right_ne_zero_of_mul hw⟩
  have hSupportGtLog : (Function.support fun w : FinitePlace F =>
      Real.log (if IsNonarchimedean w.1 then 1 else max 1 (R : ℝ)) +
        Real.log (⨆ i, w.1 (y i))).Finite := by
    refine (finitePlaceGtLog_3 y).subset fun w hw => ?_
    simpa [hnA w] using hw
  have key := logHeightLeInfinitePlace_2 (fun l => z l / z o)
    (fun I => φ.val (IsDomainHenselianLocalRingCondition.Z.adjugateEqPerm (effectiveForm_5 IsDomainHenselianLocalRingCondition.Z ω) I))
    (aeval (fun l => z l / z o) (specialise θ qs)) hx0 hγ ht (e : ℝ) (N : ℝ) (-1) _ _ hLogGt hLogBound_71
    hSupportGtLog
  have hLogBound_92 : ∀ v : AbsoluteValue F ℝ, Real.log (if IsNonarchimedean v then 1 else max 1 (R : ℝ)) ≤
      Real.log (max 1 (R : ℝ)) := fun v => by
    split_ifs
    · rw [Real.log_one]
      exact Real.log_nonneg (le_max_left _ _)
    · exact le_rfl
  have hinf : ∑ w : InfinitePlace F, (w.mult : ℝ) *
      ((N : ℝ) * Real.log (univImageEffectiveForm IsDomainHenselianLocalRingCondition.Z ω (aeval IsDomainHenselianLocalRingCondition.Z.ξ (specialise θ qs)) e φ w.1 (bv w.1)) +
        (Real.log (if IsNonarchimedean w.1 then 1 else max 1 (R : ℝ)) +
          Real.log (⨆ i, w.1 (y i)))) ≤
      N * ∑ w : InfinitePlace F, (w.mult : ℝ) *
          Real.log (univImageEffectiveForm IsDomainHenselianLocalRingCondition.Z ω (aeval IsDomainHenselianLocalRingCondition.Z.ξ (specialise θ qs)) e φ w.1 (bv w.1)) +
        finrank ℚ F * Real.log (max 1 (R : ℝ)) +
        ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (⨆ i, w.1 (y i)) := by
    have hd : (∑ w : InfinitePlace F, (w.mult : ℝ)) = finrank ℚ F := by
      exact_mod_cast InfinitePlace.sum_mult_eq
    rw [← hd, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun w _ => ?_
    have h0 : (0 : ℝ) ≤ w.mult := by positivity
    have := mul_le_mul_of_nonneg_left (hLogBound_92 w.1) h0
    linarith
  have hfin : ∑ᶠ w : FinitePlace F,
      ((N : ℝ) * Real.log (univImageEffectiveForm IsDomainHenselianLocalRingCondition.Z ω (aeval IsDomainHenselianLocalRingCondition.Z.ξ (specialise θ qs)) e φ w.1 (bv w.1)) +
        (Real.log (if IsNonarchimedean w.1 then 1 else max 1 (R : ℝ)) +
          Real.log (⨆ i, w.1 (y i)))) =
      N * ∑ᶠ w : FinitePlace F,
          Real.log (univImageEffectiveForm IsDomainHenselianLocalRingCondition.Z ω (aeval IsDomainHenselianLocalRingCondition.Z.ξ (specialise θ qs)) e φ w.1 (bv w.1)) +
        ∑ᶠ w : FinitePlace F, Real.log (⨆ i, w.1 (y i)) := by
    simp only [hnA, ite_true, Real.log_one, zero_add]
    rw [finsum_add_distrib hLogBound_71 (finitePlaceGtLog_3 y), mul_finsum]
  have hy := logHeightEqInfinitePlace_2 (x := y) fun h => one_ne_zero (congrFun h none)
  have hPowEqLeTrans_74 : 1 ≤ G^[11] IsDomainHenselianLocalRingCondition.m := le_trans (by omega) (hG.addLeMax 11 IsDomainHenselianLocalRingCondition.m)
  have hyh : logHeight y ≤ ((S.card + 1) * G^[11] IsDomainHenselianLocalRingCondition.m : ℕ) * finrank ℚ F := by
    have h := logHeightLeCard_5 (x := y) (g := G^[11] IsDomainHenselianLocalRingCondition.m) fun c => by
      rcases c with _ | c
      · refine ⟨Polynomial.X - Polynomial.C 1, Polynomial.X_sub_C_ne_zero 1, by simp [y], ?_⟩
        have h2 : 2 ≤ 2 ^ G^[11] IsDomainHenselianLocalRingCondition.m := le_trans (by norm_num) (Nat.pow_le_pow_right two_pos hPowEqLeTrans_74)
        have h2' : ∑ k ∈ Finset.range (1 + 1),
            ((Polynomial.X - Polynomial.C 1 : Polynomial ℤ).coeff k).natAbs = 2 := by
          simp [Finset.sum_range_succ, Polynomial.coeff_X, Polynomial.coeff_one]
        rw [Polynomial.natDegree_X_sub_C, h2']
        exact h2
      · obtain ⟨p, hp0, hpb, hpc⟩ := hInlInr_4 c c.2
        refine qNePolynomial hp0 hpb ?_
        have h := congrArg (algebraMap k F) hpc
        rw [map_zero, ← MvPolynomial.aeval_algebraMap_apply] at h
        exact h
    simpa [Fintype.card_option] using h
  have hgm : G g ≤ IsDomainHenselianLocalRingCondition.m := IsDomainHenselianLocalRingCondition.powBoundInProof_64
  have hm2Impl : g + 2 ≤ IsDomainHenselianLocalRingCondition.m := (hG.addBound_4 g).trans hgm
  have hcard : Fintype.card (EffectiveFormCarrier r B) ≤ G g := cardBound_100 hG hdata.addLeG
  have hcmImpl : Fintype.card (EffectiveFormCarrier r B) ≤ IsDomainHenselianLocalRingCondition.m := hcard.trans hgm
  have he1 : (1 : ℝ) ≤ e := by exact_mod_cast he
  have hMulNonnegIdentity_2 :
      (N : ℝ) * (((Fintype.card (EffectiveFormCarrier r B) * (e + 2) : ℕ) : ℝ) / (effectiveForm_15 G IsDomainHenselianLocalRingCondition.m + 1)) ≤
        e / 2 := by
    have hnatImpl : 2 * N * (Fintype.card (EffectiveFormCarrier r B) * (e + 2)) ≤ effectiveForm_15 G IsDomainHenselianLocalRingCondition.m := by
      have hmm : IsDomainHenselianLocalRingCondition.m * IsDomainHenselianLocalRingCondition.m ≤ G^[1] IsDomainHenselianLocalRingCondition.m := hG.mulLeMax (i := 0) le_rfl le_rfl
      have hPowIdentity_403 : IsDomainHenselianLocalRingCondition.m * (IsDomainHenselianLocalRingCondition.m * IsDomainHenselianLocalRingCondition.m) ≤ G^[2] IsDomainHenselianLocalRingCondition.m := hG.mulLeMax (hG.bLePow 1 _) hmm
      have hQ : 2 * (Fintype.card (EffectiveFormCarrier r B) * (e + 2)) ≤ G^[8] IsDomainHenselianLocalRingCondition.m :=
        hG.up ((Nat.mul_le_mul (by omega) (Nat.mul_le_mul hcmImpl (by omega))).trans hPowIdentity_403) (by norm_num)
      calc 2 * N * (Fintype.card (EffectiveFormCarrier r B) * (e + 2))
          = N * (2 * (Fintype.card (EffectiveFormCarrier r B) * (e + 2))) := by ring
        _ ≤ G^[9] IsDomainHenselianLocalRingCondition.m := hG.mulLeMax hN hQ
        _ ≤ effectiveForm_15 G IsDomainHenselianLocalRingCondition.m := hG.powLeSize (by norm_num) le_rfl
    have hden : (0 : ℝ) < effectiveForm_15 G IsDomainHenselianLocalRingCondition.m + 1 := by positivity
    have hCardBound_21 : ((2 * N * (Fintype.card (EffectiveFormCarrier r B) * (e + 2)) : ℕ) : ℝ) ≤
        effectiveForm_15 G IsDomainHenselianLocalRingCondition.m := by
      exact_mod_cast hnatImpl
    rw [← mul_div_assoc, div_le_iff₀ hden]
    push_cast at hCardBound_21 ⊢
    nlinarith
  have hA : 2 * N ≤ G' g := by
    refine xBound_28 hJImpl le_rfl hcard IsDomainHenselianLocalRingCondition.natAbsLeSubgroup (hG.up (hG.mulLeMax (i := 8) ?_ ?_) (by norm_num))
    · exact (by omega : 2 ≤ IsDomainHenselianLocalRingCondition.m + g).trans (hG.bLePow 8 _)
    · exact hN.trans (hG.powLeSize le_rfl (Nat.le_add_right _ _))
  set d := finrank ℚ F with hd
  have hK : 2 * N * effectiveForm_14 G IsDomainHenselianLocalRingCondition.m d + 2 * (d * R) + 2 * ((S.card + 1) * G^[11] IsDomainHenselianLocalRingCondition.m * d) ≤
      atSum G' g d := by
    refine xBound_28 hJImpl (Nat.le_add_right g d) hcard IsDomainHenselianLocalRingCondition.natAbsLeSubgroup ?_
    set T := IsDomainHenselianLocalRingCondition.m + (g + d) with hT
    have hPowIdentity_760 : ∀ i x, x ≤ T → x ≤ G^[i] T := fun i x hx => hx.trans (hG.bLePow i T)
    have hMulLeT : ∀ i, G^[i] IsDomainHenselianLocalRingCondition.m ≤ G^[i] T := fun i => hG.powLeSize le_rfl (Nat.le_add_right _ _)
    have hPowEqLeTrans_3 : 2 ≤ T := by omega
    have hfc : effectiveForm_14 G IsDomainHenselianLocalRingCondition.m d ≤ G^[15] T :=
      hG.mulLeMax (hPowIdentity_760 14 2 hPowEqLeTrans_3) (hG.powBoundInProof_4 (hG.add_memInProof (hMulLeT 12) (hPowIdentity_760 12 d (by omega))))
    have h₁ : 2 * N * effectiveForm_14 G IsDomainHenselianLocalRingCondition.m d ≤ G^[17] T :=
      hG.mulLeMax (hG.mulLeMax (hPowIdentity_760 15 2 hPowEqLeTrans_3) (hG.up (hN.trans (hMulLeT 8)) (by norm_num)))
        (hG.up hfc (by norm_num))
    have h₂ : 2 * (d * R) ≤ G^[17] T :=
      hG.up (hG.mulLeMax (hPowIdentity_760 12 2 hPowEqLeTrans_3) (hG.mulLeMax (hPowIdentity_760 11 d (by omega)) (hR.trans (hMulLeT 11))))
        (by norm_num)
    have h₃ : 2 * ((S.card + 1) * G^[11] IsDomainHenselianLocalRingCondition.m * d) ≤ G^[17] T := by
      have hS1 : S.card + 1 ≤ G^[12] T := hG.add_memInProof (hRootsIdentity.trans (hMulLeT 11)) (hPowIdentity_760 11 1 (by omega))
      have hValuationIdentity_2 : (S.card + 1) * G^[11] IsDomainHenselianLocalRingCondition.m ≤ G^[13] T :=
        hG.mulLeMax hS1 (hG.up (hMulLeT 11) (by norm_num))
      exact hG.up (hG.mulLeMax (hPowIdentity_760 14 2 hPowEqLeTrans_3) (hG.mulLeMax hValuationIdentity_2 (hPowIdentity_760 13 d (by omega)))) (by norm_num)
    exact hG.up (hG.add_memInProof (hG.add_memInProof h₁ (hG.up h₂ (by norm_num))) (hG.up h₃ (by norm_num)))
      (by norm_num)
  have hAevalIdentity_5 : logHeight (fun l => z l / z o) = logHeight z := by
    rw [hxz, logHeight_smul_eq_logHeight z (inv_ne_zero ho)]
  have hValueNonneg_24 := logHeight_nonneg (fun I => φ.val (IsDomainHenselianLocalRingCondition.Z.adjugateEqPerm (effectiveForm_5 IsDomainHenselianLocalRingCondition.Z ω) I))
  have hH0 := logHeight_nonneg z
  have hZC := sumNonneg z (aeval z (specialise θ qs)) e
  have hL0Impl := logNonneg F
  have hR0Impl : (0 : ℝ) ≤ R := by positivity
  have hmax : max 1 (R : ℝ) ≤ 1 + R := max_le (by linarith) (by linarith)
  have hLogLePow_15 : Real.log (max 1 (R : ℝ)) ≤ R :=
    (Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < max 1 (R : ℝ))).trans (by linarith)
  have key2Impl := key.trans (add_le_add hinf hfin.le)
  rw [hAevalIdentity_5] at key2Impl
  have hprodImpl := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  have hMulLeMulOfNonnegRightIdentity_46 := mul_le_mul_of_nonneg_right hMulNonnegIdentity_2 hH0
  have hExpLeN := mul_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N) hValueNonneg_24
  have hdR := mul_le_mul_of_nonneg_left hLogLePow_15 (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
  have hA' : ((2 * N : ℕ) : ℝ) ≤ G' g := by exact_mod_cast hA
  have hK' : ((2 * N * effectiveForm_14 G IsDomainHenselianLocalRingCondition.m d + 2 * (d * R) + 2 * ((S.card + 1) * G^[11] IsDomainHenselianLocalRingCondition.m * d) :
      ℕ) : ℝ) ≤ atSum G' g d := by
    exact_mod_cast hK
  have hH : logHeight z ≤ e * logHeight z := le_mul_of_one_le_left hH0 he1
  push_cast at hyh hA' hK' ⊢
  have h₁ := mul_le_mul_of_nonneg_right hA' hZC
  have h₂ := mul_le_mul_of_nonneg_right hK' (by linarith : (0 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)|)
  have h₃ := mul_nonneg
    (by positivity : (0 : ℝ) ≤ 2 * (d * R) + 2 * ((S.card + 1) * G^[11] IsDomainHenselianLocalRingCondition.m * d)) hL0Impl
  linarith

end Corollaries.GeneratedCotangent
