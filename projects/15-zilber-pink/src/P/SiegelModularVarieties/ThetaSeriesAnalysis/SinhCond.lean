import P.SiegelModularVarieties.ThetaSeriesAnalysis.Box
import P.SiegelModularVarieties.ThetaSeriesAnalysis.IsNonarchimedeanFactorial
import P.SiegelModularVarieties.ThetaSeriesAnalysis.ArctanCastAdd

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.AdjContDiffPiTheory
open MixedSiegelBounds MixedSiegelBounds.C SiegelModularVarieties SiegelOptimalBounds SiegelOptimalBounds.P SiegelOptimalBounds.DeprecatedContDiffTheory Matrix Complex Finset
open MixedSiegelBounds.C.GroundNumberFieldCondition_5 hiding symInProof topEqLam
open SiegelModularVarieties.SequenceOfBlowupsCondition (submoduleInProof_9 matrixInProof_34 sym isTranscendenceBasisEqTrdeg)
open OptimalSubvarieties (detEqUniv rankLeMinpoly)
open MaxSynthPendingDepthDifferentiableTheory (submoduleInProof_4 SubringPullCondition_3 pull W)
open PureShimuraBounds.PolydiscPointCounting (V)
open scoped ContDiff
variable {g r a : ℕ}

def subringInProof_19 (u : Fin a ⊕ Fin a → ℝ) : V a := fun j => ⟨intermediateFieldBound (u (.inl j)), valuationBound_18 (u (.inr j)) - 7 / 12⟩
theorem subringMemSubmodule (u : Fin a ⊕ Fin a → ℝ) : subringInProof_19 u ∈ PureShimuraBounds.PolydiscPointCounting.submoduleInProof_39 a := fun j => ⟨oneStrictBound_23 _, by
  show _ < valuationBound_18 _ - 7 / 12; linarith [valuationBoundStrictBound (u (.inr j))]⟩
theorem surjectiveSubring {w : V a} (h : w ∈ PureShimuraBounds.PolydiscPointCounting.submoduleInProof_39 a) : ∃ u, subringInProof_19 u = w := by
  choose x hx using fun j => mulEqU (h j).1
  refine ⟨Sum.elim x fun j => Real.sinh (Real.log ((w j).im + 1 / 4)), funext fun j => Complex.ext ((one_mul _).symm.trans (hx j)) ?_⟩
  show valuationBound_18 (Real.sinh _) - 7 / 12 = _
  rw [valuationBoundEqExp, Real.arsinh_sinh, Real.exp_log (by linarith [(h j).2])]
  ring
theorem uEqV_22 {u v : Fin a ⊕ Fin a → ℝ} (h : subringInProof_19 u = subringInProof_19 v) : u = v := funext fun l => by
  rcases l with j | j
  · exact aEqB_41 (congrArg re (congrFun h j))
  · have e : valuationBound_18 (u (.inr j)) - 7 / 12 = valuationBound_18 (v (.inr j)) - 7 / 12 := congrArg im (congrFun h j)
    rw [valuationBoundEqExp, valuationBoundEqExp] at e
    exact Real.arsinh_injective (Real.exp_injective (by linarith))

theorem sMembership_2 {J : Type} [Fintype J] (l : J) : (fun x : J → ℝ => (√(1 + x l * x l))⁻¹) ∈ submoduleInProof_190 J :=
  List.mem_map.2 ⟨l, mem_toList.2 (mem_univ l), rfl⟩
theorem submoduleGt_110 {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] (e : I → J) {D : ℕ} {f : submoduleExt I} (h : StdElimCondition (submoduleInProof_190 I) D f) :
    StdElimCondition (submoduleInProof_190 J) D fun x => f (x ∘ e) := by
  have p := (MaxSynthPendingDepthDifferentiableTheory.A.subsetAppendLeftSubsetAppendRight.1 I (submoduleInProof_190 I) 0 D).2.2.1 J e
  have s : ∀ u ∈ (submoduleInProof_190 I).map (pull e), u ∈ submoduleInProof_190 J := fun u hu => by
    obtain ⟨_, h1, rfl⟩ := List.mem_map.1 hu
    obtain ⟨l, -, rfl⟩ := List.mem_map.1 h1
    exact sMembership_2 (e l)
  exact ⟨MaxSynthPendingDepthDifferentiableTheory.A.intermediateFieldGt s (p _ h.1), MaxSynthPendingDepthDifferentiableTheory.A.intermediateFieldGt s (p _ h.2)⟩
theorem submoduleContDiff {J : Type} [Fintype J] : ∀ f ∈ submoduleInProof_190 J, ContDiff ℝ ω f := fun f hf => by
  obtain ⟨l, -, rfl⟩ := List.mem_map.1 hf
  exact (ContDiff.sqrt (by fun_prop) fun x => (addPos_11 _).ne').inv fun x => (Real.sqrt_pos.2 (addPos_11 _)).ne'

def wxImpl (o : Fin a ⊕ Fin a ⊕ Fin a) (z : V a) : ℂ := o.elim (2 * z ·) (Sum.elim (-2 * z ·) fun j => I * (z j).im)

theorem submoduleGtSubring_3 {J : Type} [Fintype J] (e : Fin a ⊕ Fin a → J) (j : Fin a) : StdElimCondition (submoduleInProof_190 J) 3 fun x => subringInProof_19 (x ∘ e) j :=
  ⟨MaxSynthPendingDepthDifferentiableTheory.A.up (show 2 ≤ 3 by norm_num) (Set.mem_of_eq_of_mem (funext fun _ => (one_mul _).symm) (mulMemPow sMembership_2 1 (e (.inl j)))),
    sub_mem (valuationBoundMemPow sMembership_2 (e (.inr j))) (MaxSynthPendingDepthDifferentiableTheory.A.supportedMembership _)⟩
theorem boxCond (τ : Pt g) {z : V a} (h : z ∈ PureShimuraBounds.PolydiscPointCounting.submoduleInProof_39 a) (o : Fin a ⊕ Fin a ⊕ Fin a) (c : Bool) : Box τ 0 (cond c 0 (wxImpl o z)) := by
  have g0Impl : (0 : ℝ) ≤ g := g.cast_nonneg
  refine ⟨0, by simp, by simp [funext_iff], fun i => by simp [sq_nonneg], le_trans (b := 2) ?_ (by nlinarith)⟩
  rcases c with _ | _
  · rcases o with j | j | j
    · simpa [wxImpl, abs_mul] using (h j).1.le
    · simpa [wxImpl, abs_mul] using (h j).1.le
    · simp [wxImpl]
  · simp
theorem inlEqInr_6 (z : V a) (j : Fin a) : ex (wxImpl (.inl j) z / 2) = PureShimuraBounds.PolydiscPointCounting.eeImpl z j ∧ ex (wxImpl (.inr (.inl j)) z / 2) = (PureShimuraBounds.PolydiscPointCounting.eeImpl z j)⁻¹ ∧
    Real.exp (-Real.pi * (z j).im) = (ex (wxImpl (.inr (.inr j)) z / 2)).re := by
  rw [PureShimuraBounds.PolydiscPointCounting.LtAckRightAckMonoRightTheory.expIdentity_143, ← exp_ofReal_re]
  refine ⟨congrArg exp ?_, congrArg exp ?_, congrArg (fun u => (exp u).re) ?_⟩ <;> simp only [wxImpl, Sum.elim_inl, Sum.elim_inr]
  · ring
  · ring
  · push_cast
    linear_combination (-(Real.pi : ℂ) * (z j).im) * I_mul_I

theorem mulIdentity_830 (schemeSetting : ExpSymExpCondition) (elimEqMonomial : IntermediateFieldInrInlCondition) (mvPolynomialSubring : SubmoduleNonnegativeCondition) (adj : OneTraceCondition) (casesOnInProof_4 : SubmoduleSubmoduleExtCondition) (schemeSettingLim : SubmoduleSymCondition_3) (ch : EqvSymCondition) (mvPolynomialEqT : CardAlgOfSizeCondition) (nz : subgroupInProof_19) (coe : TailGtPolynomialCondition)
    (rangeExacts : SubmoduleDenCondition_2) (degreeEqPow : SubmoduleCardCondition_2) (lim : SubringCharZeroCondition_2) {M b R B : ℕ} (valuationLtOne : SiegelOptimalBounds.ValuationCondition (g + 1) M b) (hb : b ≤ R) (hr : g + r + a ≤ R) (hB : E 4 R ≤ B) :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (L : List (submoduleInProof_4 I)) (Y : (I → ℝ) → Pt (g + r)) (z : (I → ℝ) → V a) (s : submoduleExt I),
      Fintype.card I ≤ B ∧ SubmoduleCardCondition_3 L 14 B ∧ PureShimuraBounds.PolydiscPointCounting.LtAckRightAckMonoRightTheory.BsImpl L z B ∧ (Function.Injective fun t => (Y t, z t)) ∧
      (∀ t, Y t ∈ detEqUniv g r ∧ s t ≠ 0) ∧ (∀ p, CondSuccCondition R p → ∀ w ∈ PureShimuraBounds.PolydiscPointCounting.submoduleInProof_39 a, ∃ t, Y t = p ∧ z t = w) ∧
      (∀ i j, StdElimCondition L B fun t => Y t i j) ∧ ∀ k, StdElimCondition L B fun t => s t * OptimalSubvarieties.co M (Y t) k := by
  classical
  have hM : submoduleInProof_23 g M := ⟨(succPowLePowRightLe 3 (by omega)).trans valuationLtOne.low, dvd_trans ⟨16, rfl⟩ valuationLtOne.dvd⟩
  obtain ⟨I₀, _, _, Y, y1Impl, -, hRLeY, maxInProof, ofRealInv, hAddEqCastAdd⟩ := ch g r
  have intermediateFieldFrame : 65536 ≤ R := valuationLtOne.factorialBound.mono hb
  have dEqAdd : 65536 * R ≤ R * R := Nat.mul_le_mul_right R intermediateFieldFrame
  have n2Impl := (topEqLam valuationLtOne hb (Nat.zero_le _) (Nat.zero_le _)).2.1
  have spanBoundSubmodule : Fintype.card (I₀ ⊕ Fin a ⊕ Fin a) ≤ 9 * (R * R) := by
    have := y1Impl.trans (Nat.mul_le_mul_left 2 (sq R ▸ Nat.pow_le_pow_left (show g + r ≤ R by omega) 2))
    simp only [Fintype.card_sum, Fintype.card_fin]; omega
  have cN : Fintype.card (Option (matrixInProof_34 r) ⊕ Fin a ⊕ Fin a ⊕ Fin a) ≤ R * R + 1 := by
    have h1 : Fintype.card (matrixInProof_34 r) ≤ r * r := by simpa using Fintype.card_subtype_le fun p : Fin r × Fin r => p.1 ≤ p.2
    have h2 := Nat.mul_le_mul_left r (show r ≤ R by omega)
    have h3 := Nat.mul_le_mul_left a (show 3 ≤ R by omega)
    have h4 := Nat.mul_le_mul_right R (show r + a ≤ R by omega)
    rw [add_mul] at h4
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_option]; omega
  have y2 : SubringPullCondition_3 4 (submoduleInProof_190 (I₀ ⊕ Fin a ⊕ Fin a)) := sqrtPosAddPos sMembership_2 fun f hf => let ⟨l, _, e⟩ := List.mem_map.1 hf; ⟨l, e⟩
  have gLePow := fun i j => submoduleGt_110 (J := I₀ ⊕ Fin a ⊕ Fin a) .inl (maxInProof i j)
  have inrEqPow := submoduleGtSubring_3 (a := a) (J := I₀ ⊕ Fin a ⊕ Fin a) Sum.inr
  obtain ⟨L, l1, l2Impl, expLeNorm, fractionRingAlgebraMap, addBound_3, addLePow_2⟩ := gen schemeSetting elimEqMonomial mvPolynomialSubring adj casesOnInProof_4 schemeSettingLim mvPolynomialEqT nz rangeExacts degreeEqPow lim valuationLtOne hb spanBoundSubmodule cN y2 (τ := fun x => rankLeMinpoly (Y (x ∘ Sum.inl)))
    (Z := fun k x => k.1.elim (fun o => aevalIdentity_14 (o, k.2) (Y (x ∘ Sum.inl))) fun _ => 0)
    (U := fun k x => k.1.elim (fun o => valuationSubringInProof_3 (o, k.2) (Y (x ∘ Sum.inl))) fun o => cond k.2 0 (wxImpl o (subringInProof_19 (x ∘ Sum.inr))))
    (fun i j => gLePow _ _) (by
      rintro ⟨o | o, _ | _⟩ i
      exacts [zGt _ 0, sumGt_6 univ fun j => addGtMul (gLePow _ _) (zGt 0 (valuationStrictBound o j)), zGt _ 0, zGt _ 0])
    (by
      rintro ⟨o | j | j | j, _ | _⟩
      exacts [sumGt_6 univ fun i => mulGt_10 (valuationStrictBound o i) (sumGt_6 univ fun j => addGtMul (gLePow _ _) (zGt 0 (valuationStrictBound o j))), zGt _ 0,
        addMem (mulGt_10 2 (inrEqPow j)) (by omega), zGt _ 0, addMem (mulGt_10 (-2) (inrEqPow j)) (by omega), zGt _ 0,
        addMem (mulGt_10 I (addMemGt (inrEqPow j).2)) (by omega), zGt _ 0])
    (fun x => (ofRealInv _).2.1) (by
      rintro ⟨o | o, c⟩ x
      exacts [box (ofRealInv _) (o, c), boxCond _ (subringMemSubmodule _) o c])
    (by rintro (o | o) x <;> rfl) (by rintro (o | o) x <;> rfl) (.inl none)
    fun x => by simp only [Sum.elim_inl, valuationSubringInProof_3, cond, show valuationStrictBound (r := r) none = 0 from rfl, zero_dotProduct]
  refine ⟨_, inferInstance, inferInstance, L, fun x => Y (x ∘ Sum.inl), fun x => subringInProof_19 (x ∘ Sum.inr),
    fun x => (P.powerSeries M (isTranscendenceBasisEqTrdeg (rankLeMinpoly (Y (x ∘ Sum.inl)))))⁻¹, by omega, leRfl_10 expLeNorm hB,
    ⟨casesOnInProof l2Impl hB, contDiff_pi.2 fun j => contDiffInProof submoduleContDiff (inrEqPow j), Set.ext fun w => ⟨fun ⟨x, e⟩ => e ▸ subringMemSubmodule _, fun h => ?_⟩,
      fun j => ⟨addMem (addMemNegMem l1 (inrEqPow j)) (by omega), ?_, ?_, ?_⟩⟩, fun x x' h => funext fun l => ?_,
    fun x => ⟨⟨(ofRealInv _).1, show rankLeMinpoly (Y _) ∈ pNeEval g from symIdentity_2 (ofRealInv _).2.1.1 ▸ vMembership_6 schemeSetting (fractionRingAlgebraMap x)⟩, inv_ne_zero (intermediateFieldNeZero_3 mvPolynomialSubring hM (fractionRingAlgebraMap x) 0)⟩,
    fun p hp w h => ?_, fun i j => addMem (addMemNegMem l1 (gLePow i j)) (by omega), fun k => ?_⟩
  · obtain ⟨u, e⟩ := surjectiveSubring h
    exact ⟨Sum.elim 0 u, e⟩
  · exact Eq.mp (congrArg _ (funext fun x => (inlEqInr_6 _ j).1)) (addMem (addLePow_2 (.inr (.inl j))) (show 1 ≤ B by omega))
  · exact Eq.mp (congrArg _ (funext fun x => (inlEqInr_6 _ j).2.1)) (addMem (addLePow_2 (.inr (.inr (.inl j)))) (show 1 ≤ B by omega))
  · exact Set.mem_of_eq_of_mem (funext fun x => (inlEqInr_6 _ j).2.2) (addMem (addLePow_2 (.inr (.inr (.inr j)))) (show 1 ≤ B by omega)).1
  · rcases l with l | l
    exacts [congrFun (hRLeY (congrArg Prod.fst h)) l, congrFun (uEqV_22 (congrArg Prod.snd h)) l]
  · obtain ⟨x, e⟩ := hAddEqCastAdd R (hM.1.trans (valuationLtOne.le.1.trans hb)) p hp
    obtain ⟨u, e'⟩ := surjectiveSubring h
    exact ⟨Sum.elim x u, e, e'⟩
  · refine Eq.mp (congrArg _ (funext fun x => ?_))
      (addMem (addGtMul (addLePow_2 (.inl k.1)) (addBound_3 (.inl k.1) (k.2, none, none))) (show 1 + 1 ≤ B by omega))
    simp only [coe g r M _ k (ofRealInv _).1, Sum.elim_inl, finsuppAntidiagIffDegree, aevalEqZero, Option.elim, one_mul, aevalIdentity_14, valuationSubringInProof_3, cond]
    ring

end MixedShimuraBounds.AdjContDiffPiTheory
