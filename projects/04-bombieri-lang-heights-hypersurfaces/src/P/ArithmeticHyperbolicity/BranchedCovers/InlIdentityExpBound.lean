import P.ArithmeticHyperbolicity.BranchedCovers.Algebraic

noncomputable section

open Metric Set

namespace Arithmetic.MilnorWood.CoversAndRothBounds
open Hyperbolic (Space detIdentity DominatesImpl)

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n d : ℕ}

namespace GenIndexLocRedData
variable {y : Fin d → K} (A : GenIndexLocRedData k y n) {R : Subalgebra k K}

private lemma subsetAdjoinMem_4 (b : Fin A.N) (i : Fin A.M) : A.w i / A.σ b ∈ A.ring b :=
  Algebra.subset_adjoin ⟨i, rfl⟩

private lemma genLeDetLog (hR : A.SignIdentityWittVectorCondition R) (b : Fin A.N) : A.ring b ≤ R := by
  refine Algebra.adjoin_le ?_
  rintro _ ⟨i, rfl⟩
  simpa only [div_eq_mul_inv, SetLike.mem_coe] using R.mul_mem (hR.1 i) (hR.2.2 b).1

private lemma chartMemMem_2 (b : Fin A.N) (i : Fin n) : A.z b i ∈ A.ring b :=
  ((A.chartImpl b).2.mem i).1

private lemma subalgebraProdMemMem (b : Fin A.N) : divNatInProof (A.a b) (A.z b) ∈ A.ring b := Subalgebra.prod_mem _ fun i _ => A.chartMemMem_2 b i

private lemma valueNeZero_668 (b : Fin A.N) : divNatInProof (A.a b) (A.z b) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => ((A.chartImpl b).2.mem i).2

private lemma integralIdentityMemR (hR : A.SignIdentityWittVectorCondition R) (b : Fin A.N) : A.integralIdentity_3 b ∈ R := by
  have : (divNatInProof (A.a b) (A.z b))⁻¹ ∈ R := by
    rw [divNatInProof, ← Finset.prod_inv_distrib]
    exact R.prod_mem fun i _ => (hR.2.2 b).2.2.2 i
  simpa only [integralIdentity_3, div_eq_mul_inv] using R.mul_mem (hR.2.2 b).2.1 this

private lemma integralIdentityMemR_2 (hR : A.SignIdentityWittVectorCondition R) (b : Fin A.N) : (A.integralIdentity_3 b)⁻¹ ∈ R := by
  rw [integralIdentity_3, inv_div]
  simpa only [div_eq_mul_inv] using R.mul_mem (A.genLeDetLog hR b (A.subalgebraProdMemMem b)) (hR.2.2 b).2.2.1

private lemma integralIdentityNeZero {c : ℕ} (hc : A.ValuationSubringAlgebraMapCondition_4 c) (b : Fin A.N) : A.integralIdentity_3 b ≠ 0 := div_ne_zero (hc.2 b).1 (A.valueNeZero_668 b)

private lemma valuePos_155 {c : ℕ} (hc : A.ValuationSubringAlgebraMapCondition_4 c) : 0 < A.N := by
  obtain ⟨b, -⟩ := hc.1 ⊤ fun _ => trivial
  exact Fin.pos b

end GenIndexLocRedData

variable [Algebra k ℂ]

section Values
variable {R : Subalgebra k K}

private lemma pointEq {s : K} (hs : s ∈ R) (φ : MvPolynomialAevalCondition R) :
    φ.val s = (show R →ₐ[k] ℂ from φ) ⟨s, hs⟩ := by
  simp only [MvPolynomialAevalCondition.val, hs, dite_true]

private lemma valuationEqOne (φ : MvPolynomialAevalCondition R) : φ.val (1 : K) = 1 := by
  rw [pointEq R.one_mem]; exact map_one (show R →ₐ[k] ℂ from φ)

private lemma valueEqZero_2 (φ : MvPolynomialAevalCondition R) : φ.val (0 : K) = 0 := by
  rw [pointEq R.zero_mem]; exact map_zero (show R →ₐ[k] ℂ from φ)

private lemma algebraMapInProof_2 {s t : K} (hs : s ∈ R) (ht : t ∈ R) (φ : MvPolynomialAevalCondition R) : φ.val (s * t) = φ.val s * φ.val t := by
  rw [pointEq (R.mul_mem hs ht), pointEq hs, pointEq ht]
  exact map_mul (show R →ₐ[k] ℂ from φ) ⟨s, hs⟩ ⟨t, ht⟩

private lemma valuationBound_11 {s t : K} (hs : s ∈ R) (ht : t ∈ R) (φ : MvPolynomialAevalCondition R) : φ.val (s - t) = φ.val s - φ.val t := by
  rw [pointEq (R.sub_mem hs ht), pointEq hs, pointEq ht]
  exact map_sub (show R →ₐ[k] ℂ from φ) ⟨s, hs⟩ ⟨t, ht⟩

private lemma valuationEqUnder {s : K} (hs : s ∈ R) (m : ℕ) (φ : MvPolynomialAevalCondition R) : φ.val (s ^ m) = φ.val s ^ m := by
  rw [pointEq (R.pow_mem hs m), pointEq hs]
  exact map_pow (show R →ₐ[k] ℂ from φ) ⟨s, hs⟩ m

private lemma prodIdentity_4 {ι : Type} (S : Finset ι) (f : ι → K) (hf : ∀ i ∈ S, f i ∈ R) (φ : MvPolynomialAevalCondition R) :
    φ.val (∏ i ∈ S, f i) = ∏ i ∈ S, φ.val (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [valuationEqOne]
  | insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi,
      algebraMapInProof_2 (hf i (Finset.mem_insert_self i S)) (R.prod_mem fun j hj => hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

private lemma valuationNeZero {s : K} (hs : s ∈ R) (hs' : s⁻¹ ∈ R) (h0 : s ≠ 0) (φ : MvPolynomialAevalCondition R) : φ.val s ≠ 0 := by
  intro h
  have := algebraMapInProof_2 hs hs' φ
  rw [mul_inv_cancel₀ h0, valuationEqOne, h, zero_mul] at this
  exact one_ne_zero this

private lemma continuousGt_2 (s : K) : Continuous fun φ : MvPolynomialAevalCondition R => φ.val s := by
  have : Continuous fun φ : MvPolynomialAevalCondition R => fun s : K => φ.val s := continuous_induced_dom
  exact (continuous_apply s).comp this

end Values

namespace GenIndexLocRedData
variable {y : Fin d → K} (A : GenIndexLocRedData k y n) {R : Subalgebra k K}

private lemma detIdentityIdentity_6 (φ : MvPolynomialAevalCondition R) : detIdentity (φ.inlIdentity (A.w ∘ A.o)) = 1 + detIdentity (φ.inlIdentity A.submonoidEndRes) := by
  simp only [detIdentity, MvPolynomialAevalCondition.inlIdentity, Function.comp_apply, Fin.sum_univ_succ, A.one, valuationEqOne, norm_one, one_pow, GenIndexLocRedData.submonoidEndRes]

private lemma normLeDetIdentity_8 (hR : A.SignIdentityWittVectorCondition R) (hB : PosMatrixSubData R) (b : Fin A.N) :
    ∃ B : ℝ, ∀ φ : MvPolynomialAevalCondition R, ‖φ.val (A.σ b)‖ ^ 2 ≤ B * (1 + detIdentity (φ.inlIdentity A.submonoidEndRes)) := by
  obtain ⟨B, hB⟩ := hB (Fin (n + 1)) (A.w ∘ A.o) (A.σ b) (fun _ => hR.1 _) (hR.1 _) (A.dom (A.s b)).1
  exact ⟨B, fun φ => (hB φ).trans_eq (by rw [A.detIdentityIdentity_6 φ])⟩

omit [Algebra k ℂ] in
private lemma dominatesGtPow {c : ℕ} (hc : A.ValuationSubringAlgebraMapCondition_4 c) (b : Fin A.N) (t : K)
    (ht : ∀ b', (A.σ b / A.σ b') ^ c * t ∈ A.ring b') : DominatesImpl k (fun j => A.w (A.o j) ^ c) (A.σ b ^ c * t) := by
  intro O hO
  obtain ⟨b', hb'⟩ := hc.1 O hO
  obtain ⟨j, hj⟩ := (A.dom (A.s b')).1 O hO
  refine ⟨j, ?_⟩
  have hNeInProof : A.σ b' ≠ 0 := A.ne b'
  have e : A.σ b ^ c * t = (A.σ b / A.σ b') ^ c * t * A.σ b' ^ c := by
    rw [div_pow, mul_right_comm, div_mul_cancel₀ _ (pow_ne_zero c hNeInProof)]
  rw [e, map_mul, map_pow, map_pow]
  exact mul_le_of_le_one_of_le ((O.valuation_le_one_iff _).mpr (hb' _ (ht b')))
    (pow_le_pow_left₀ zero_le hj c)

private lemma algebraMapMembership_11 {c : ℕ} (hc : A.ValuationSubringAlgebraMapCondition_4 c) (hR : A.SignIdentityWittVectorCondition R) (hB : PosMatrixSubData R) (b : Fin A.N) :
    ∃ C : ℝ, ∀ φ : MvPolynomialAevalCondition R, ‖φ.val (A.σ b)‖ ^ (2 * c) * (1 + detIdentity (φ.inlIdentity (A.z b))) ≤ C * (1 + detIdentity (φ.inlIdentity A.submonoidEndRes)) ^ c := by
  have hσ : A.σ b ∈ R := hR.1 _
  have hg : ∀ j, A.w (A.o j) ^ c ∈ R := fun j => pow_mem (hR.1 _) c
  have hz : ∀ i, A.z b i ∈ R := fun i => A.genLeDetLog hR b (A.chartMemMem_2 b i)
  obtain ⟨B₀, hB₀⟩ := hB (Fin (n + 1)) (fun j => A.w (A.o j) ^ c) (A.σ b ^ c) hg (pow_mem hσ c) (by
    simpa using A.dominatesGtPow hc b 1 fun b' => by
      rw [mul_one]; exact pow_mem (A.subsetAdjoinMem_4 b' (A.s b)) c)
  choose B hB' using fun i => hB (Fin (n + 1)) (fun j => A.w (A.o j) ^ c) (A.σ b ^ c * A.z b i) hg
    (mul_mem (pow_mem hσ c) (hz i)) (A.dominatesGtPow hc b _ fun b' => ((hc.2 b).2.2.2 b').1 i)
  have hG : ∀ φ : MvPolynomialAevalCondition R, detIdentity (φ.inlIdentity fun j => A.w (A.o j) ^ c) ≤ (n + 1) * (1 + detIdentity (φ.inlIdentity A.submonoidEndRes)) ^ c := by
    intro φ
    rw [← A.detIdentityIdentity_6 φ]
    have h1 : ∀ j, ‖φ.inlIdentity (fun j => A.w (A.o j) ^ c) j‖ ^ 2 ≤ detIdentity (φ.inlIdentity (A.w ∘ A.o)) ^ c := fun j => by
      have := Finset.single_le_sum (f := fun i => ‖φ.inlIdentity (A.w ∘ A.o) i‖ ^ 2) (fun i _ => by positivity)
        (Finset.mem_univ j)
      simp only [MvPolynomialAevalCondition.inlIdentity, Function.comp_apply] at this ⊢
      rw [valuationEqUnder (hR.1 _), norm_pow, ← pow_mul, mul_comm c 2, pow_mul]
      exact pow_le_pow_left₀ (by positivity) this c
    calc detIdentity _ ≤ ∑ _j : Fin (n + 1), detIdentity (φ.inlIdentity (A.w ∘ A.o)) ^ c := Finset.sum_le_sum fun j _ => h1 j
      _ = _ := by simp
  refine ⟨(|B₀| + ∑ i, |B i|) * (n + 1), fun φ => ?_⟩
  have hG0Impl : 0 ≤ detIdentity (φ.inlIdentity fun j => A.w (A.o j) ^ c) := Finset.sum_nonneg fun _ _ => by positivity
  have e0 : ‖φ.val (A.σ b)‖ ^ (2 * c) = ‖φ.val (A.σ b ^ c)‖ ^ 2 := by
    rw [valuationEqUnder hσ, norm_pow, ← pow_mul, mul_comm]
  have e1 : ∀ i, ‖φ.val (A.σ b)‖ ^ (2 * c) * ‖φ.inlIdentity (A.z b) i‖ ^ 2 = ‖φ.val (A.σ b ^ c * A.z b i)‖ ^ 2 := by
    intro i
    rw [algebraMapInProof_2 (pow_mem hσ c) (hz i), valuationEqUnder hσ, norm_mul, norm_pow, mul_pow, ← pow_mul, mul_comm c 2]
    rfl
  calc ‖φ.val (A.σ b)‖ ^ (2 * c) * (1 + detIdentity (φ.inlIdentity (A.z b)))
      = ‖φ.val (A.σ b ^ c)‖ ^ 2 + ∑ i, ‖φ.val (A.σ b ^ c * A.z b i)‖ ^ 2 := by
        rw [mul_add, mul_one, detIdentity, Finset.mul_sum]; simp only [e1]; rw [e0]
    _ ≤ B₀ * detIdentity (φ.inlIdentity fun j => A.w (A.o j) ^ c) + ∑ i, B i * detIdentity (φ.inlIdentity fun j => A.w (A.o j) ^ c) :=
        add_le_add (hB₀ φ) (Finset.sum_le_sum fun i _ => hB' i φ)
    _ ≤ (|B₀| + ∑ i, |B i|) * detIdentity (φ.inlIdentity fun j => A.w (A.o j) ^ c) := by
        rw [add_mul, Finset.sum_mul]
        exact add_le_add (mul_le_mul_of_nonneg_right (le_abs_self _) hG0Impl)
          (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (le_abs_self _) hG0Impl)
    _ ≤ (|B₀| + ∑ i, |B i|) * ((n + 1) * (1 + detIdentity (φ.inlIdentity A.submonoidEndRes)) ^ c) :=
        mul_le_mul_of_nonneg_left (hG φ) (by positivity)
    _ = _ := by ring

private lemma DifferentiableOnBallCondition.addSubgroupInProof_10 {b : Fin A.N} {T : ValuationAlgebraMapNatTraceDualData (MvPolynomialAevalCondition R) n}
    (hT : A.DifferentiableOnBallCondition b T) {s : K} (hs : s ∈ A.ring b) :
    ∃ C : ℝ, ∀ ζ ∈ T.mvPolynomialEqAdjoin, ‖(T.ι ζ).val s‖ ≤ C := by
  obtain ⟨Φ, hΦ, -, hValues_6⟩ := hT.2
  obtain ⟨C, hC⟩ := (isCompact_closedBall T.c (2 * T.r)).exists_bound_of_continuousOn
    ((continuousGt_2 (R := A.ring b) s).comp_continuousOn hΦ)
  exact ⟨C, fun ζ hζ => (hValues_6 ζ hζ s hs).symm ▸ hC ζ (ball_subset_closedBall hζ.1)⟩

variable {U : SpaceMvPolynomialIsCoveringMapOnData (MvPolynomialAevalCondition R) n}

private lemma expBound_182 {c : ℕ} (hc : A.ValuationSubringAlgebraMapCondition_4 c) (hR : A.SignIdentityWittVectorCondition R) (hU : DerivationDimKerIsClopenFormallyData U A.submonoidEndRes A.D) :
    U.LinearIndependentCondition (A.expBound U c + (c : ℝ) • U.α) := by
  have hm : ∀ b, A.σ b ^ c * A.integralIdentity_3 b ∈ R := fun b => R.mul_mem (R.pow_mem (hR.1 _) c) (A.integralIdentityMemR hR b)
  refine ⟨A.N, fun b => MvPolynomialAevalCondition.val (A.σ b ^ c * A.integralIdentity_3 b), fun b => hU.detIdentityZeroLeOne _ (hm b), fun x _ => ⟨?_, ?_⟩⟩
  · have hNeInProof : ∀ b, x.val (A.σ b ^ c * A.integralIdentity_3 b) ≠ 0 := fun b => by
      refine valuationNeZero (hm b) ?_ (mul_ne_zero (pow_ne_zero _ (A.ne _)) (A.integralIdentityNeZero hc b)) x
      rw [mul_inv, ← inv_pow]
      exact R.mul_mem (R.pow_mem (hR.2.2 b).1 c) (A.integralIdentityMemR_2 hR b)
    show 0 < ∑ b, ‖x.val (A.σ b ^ c * A.integralIdentity_3 b)‖ ^ 2
    exact Finset.sum_pos' (fun b _ => by positivity)
      ⟨⟨0, A.valuePos_155 hc⟩, Finset.mem_univ _, pow_pos (norm_pos_iff.2 (hNeInProof _)) 2⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, GenIndexLocRedData.expBound, sub_add_cancel]
    rfl

private lemma isomorphicInProof_4 (hR : A.SignIdentityWittVectorCondition R) (hU : DerivationDimKerIsClopenFormallyData U A.submonoidEndRes A.D) {b : Fin A.N} {T : ValuationAlgebraMapNatTraceDualData (MvPolynomialAevalCondition R) n}
    (hT : A.DifferentiableOnBallCondition b T) : T.IsomorphicImpl_2 U.α (MvPolynomialAevalCondition.val (A.σ b) ∘ T.ι) := by
  have hMatrixZModEqMapSub : A.σ b ∈ R := hR.1 (A.s b)
  have algebraMapInProof_146 : A.σ b ≠ 0 := A.ne b
  choose C hC using fun i : Fin (n + 1) => DifferentiableOnBallCondition.addSubgroupInProof_10 A hT (A.subsetAdjoinMem_4 b (A.o i))
  obtain ⟨B, hB⟩ := A.normLeDetIdentity_8 hR hU.normLeEval b
  have hM : 0 < ∑ i, C i ^ 2 + 1 := by positivity
  have hB' : 0 < max B 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨max (Real.log (∑ i, C i ^ 2 + 1)) (Real.log (max B 1)), fun ζ hζ => ?_⟩
  set x := T.ι ζ
  have hvImpl : x.val (A.σ b) ≠ 0 := valuationNeZero hMatrixZModEqMapSub (hR.2.2 b).1 algebraMapInProof_146 x
  have hs : 0 < ‖x.val (A.σ b)‖ ^ 2 := by positivity
  have ht : 0 < 1 + detIdentity (x.inlIdentity A.submonoidEndRes) := by unfold detIdentity; positivity
  have hupImpl : 1 + detIdentity (x.inlIdentity A.submonoidEndRes) ≤ (∑ i, C i ^ 2 + 1) * ‖x.val (A.σ b)‖ ^ 2 := by
    rw [← A.detIdentityIdentity_6 x]
    calc ∑ i, ‖x.inlIdentity (A.w ∘ A.o) i‖ ^ 2 ≤ ∑ i, ‖x.val (A.σ b)‖ ^ 2 * C i ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          have he : x.inlIdentity (A.w ∘ A.o) i = x.val (A.σ b) * x.val (A.w (A.o i) / A.σ b) := by
            rw [← algebraMapInProof_2 hMatrixZModEqMapSub (A.genLeDetLog hR b (A.subsetAdjoinMem_4 b (A.o i))), mul_div_cancel₀ _ algebraMapInProof_146]; rfl
          rw [he, norm_mul, mul_pow]
          gcongr
          exact hC i ζ hζ
      _ ≤ (∑ i, C i ^ 2 + 1) * ‖x.val (A.σ b)‖ ^ 2 := by
          rw [← Finset.mul_sum, mul_comm]; gcongr; linarith
  have hdownImpl : ‖x.val (A.σ b)‖ ^ 2 ≤ max B 1 * (1 + detIdentity (x.inlIdentity A.submonoidEndRes)) :=
    (hB x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ht.le)
  have hα : U.α x = Real.log (1 + detIdentity (x.inlIdentity A.submonoidEndRes)) := by simp only [SpaceMvPolynomialIsCoveringMapOnData.α, hU.proj]
  refine ⟨hvImpl, ?_⟩
  rw [Function.comp_apply, hα, abs_sub_le_iff]
  constructor
  · have h := Real.log_le_log ht hupImpl
    rw [Real.log_mul hM.ne' hs.ne'] at h
    linarith [le_max_left (Real.log (∑ i, C i ^ 2 + 1)) (Real.log (max B 1))]
  · have h := Real.log_le_log hs hdownImpl
    rw [Real.log_mul hB'.ne' ht.ne'] at h
    linarith [le_max_right (Real.log (∑ i, C i ^ 2 + 1)) (Real.log (max B 1))]

private lemma inlIdentity_103 (hy : Function.Injective y) (hR : A.SignIdentityWittVectorCondition R) {b : Fin A.N} {T : ValuationAlgebraMapNatTraceDualData (MvPolynomialAevalCondition R) n} (hT : A.DifferentiableOnBallCondition b T) :
    T.DomainCases (MvPolynomialAevalCondition.inlIdentity y) (A.a b) := by
  obtain ⟨Φ, hΦ, hHahnSeriesIdentity_6, hValues_6⟩ := hT.2
  obtain ⟨l, hl, hq, hg, hg'⟩ := (A.chartImpl b).2.monomial
  set q : Fin d → K := fun j => y j / y l
  set m : K := ∏ i, A.z b i ^ A.a b i
  have hMulLeM : ∀ j, q j ∈ A.ring b := hq
  have hgm : completionIdentity q / m ∈ A.ring b := hg
  have hAddEqLeTrans_2 : m / completionIdentity q ∈ A.ring b := hg'
  have hMultiplicityEqBy : m ∈ A.ring b := prod_mem fun i _ => pow_mem (A.chartMemMem_2 b i) _
  have hMulBound_24 : completionIdentity q ∈ A.ring b := prod_mem fun i _ => prod_mem fun j _ => sub_mem (hMulLeM i) (hMulLeM j)
  have hm0 : m ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ ((A.chartImpl b).2.mem i).2
  have hg0 : completionIdentity q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj =>
    sub_ne_zero.mpr fun h => (Finset.ne_of_mem_erase hj) (hy ((div_left_inj' hl).mp h)).symm
  have hK := isCompact_closedBall T.c (2 * T.r)
  have hcont : ∀ s : K, ContinuousOn (fun ζ => (Φ ζ).val s) (closedBall T.c (2 * T.r)) :=
    fun s => (continuousGt_2 s).comp_continuousOn hΦ
  have hY : ContinuousOn (fun ζ => (Φ ζ).inlIdentity q) (closedBall T.c (2 * T.r)) :=
    continuousOn_pi.mpr fun j => hcont (q j)
  obtain ⟨C₁, hC₁⟩ := hK.exists_bound_of_continuousOn hY
  obtain ⟨C₂, hC₂⟩ := hK.exists_bound_of_continuousOn (hcont (completionIdentity q / m))
  obtain ⟨C₃, hValuePos_31⟩ := hK.exists_bound_of_continuousOn (hcont (m / completionIdentity q))
  refine ⟨l, fun ζ => (Φ ζ).inlIdentity q, max C₁ (max C₂ C₃), hY.mono ball_subset_closedBall, fun ζ hζ => ?_,
    fun ζ hζ => ?_⟩
  · funext j
    rw [Pi.smul_apply, smul_eq_mul]
    show (T.ι ζ).val (y j) = (T.ι ζ).val (y l) * (Φ ζ).val (q j)
    rw [← hValues_6 ζ hζ (q j) (hMulLeM j), ← algebraMapInProof_2 (hR.2.1 l).1 (A.genLeDetLog hR b (hMulLeM j)), mul_div_cancel₀ _ hl]
  have hζ' := ball_subset_closedBall hζ
  have hm : ∏ i, ζ i ^ A.a b i = (Φ ζ).val m := by
    rw [prodIdentity_4 _ _ fun i _ => pow_mem (A.chartMemMem_2 b i) _]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [valuationEqUnder (A.chartMemMem_2 b i), ← congrFun (hHahnSeriesIdentity_6 ζ hζ') i]; rfl
  have hMatrixBound : completionIdentity ((Φ ζ).inlIdentity q) = (Φ ζ).val (completionIdentity q) := by
    unfold completionIdentity
    rw [prodIdentity_4 _ _ fun i _ => prod_mem fun j _ => sub_mem (hMulLeM i) (hMulLeM j)]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [prodIdentity_4 _ _ fun j _ => sub_mem (hMulLeM i) (hMulLeM j)]
    exact Finset.prod_congr rfl fun j _ => (valuationBound_11 (hMulLeM i) (hMulLeM j) _).symm
  have e₁ : (Φ ζ).val (completionIdentity q) = (Φ ζ).val (completionIdentity q / m) * (Φ ζ).val m := by
    rw [← algebraMapInProof_2 hgm hMultiplicityEqBy, div_mul_cancel₀ _ hm0]
  have e₂ : (Φ ζ).val m = (Φ ζ).val (m / completionIdentity q) * (Φ ζ).val (completionIdentity q) := by
    rw [← algebraMapInProof_2 hAddEqLeTrans_2 hMulBound_24, div_mul_cancel₀ _ hg0]
  refine ⟨(hC₁ ζ hζ').trans (le_max_left _ _), ?_, ?_⟩
  · rw [hm, hMatrixBound, e₂, norm_mul]
    exact mul_le_mul_of_nonneg_right ((hValuePos_31 ζ hζ').trans ((le_max_right _ _).trans (le_max_right _ _)))
      (norm_nonneg _)
  · rw [hm, hMatrixBound, e₁, norm_mul]
    exact mul_le_mul_of_nonneg_right ((hC₂ ζ hζ').trans ((le_max_left _ _).trans (le_max_right _ _)))
      (norm_nonneg _)

private lemma isomorphicGt {c : ℕ} (hc : A.ValuationSubringAlgebraMapCondition_4 c) (hR : A.SignIdentityWittVectorCondition R) (hU : DerivationDimKerIsClopenFormallyData U A.submonoidEndRes A.D) {b : Fin A.N}
    {T : ValuationAlgebraMapNatTraceDualData (MvPolynomialAevalCondition R) n} (hT : A.DifferentiableOnBallCondition b T) (hon : T.MonoMonotoneFiniteSetoidData U) :
    T.IsomorphicImpl_2 (A.expBound U c) fun ζ => T.J (T.ι ζ) / divNatInProof (A.a b) ζ := by
  have hσ : ∀ b, A.σ b ∈ R := fun b => hR.1 _
  have hF : ∀ b, A.σ b ^ c * A.integralIdentity_3 b ∈ R := fun b => R.mul_mem (R.pow_mem (hσ b) c) (A.integralIdentityMemR hR b)
  have hg : ∀ b', (A.σ b' / A.σ b) ^ c * (A.integralIdentity_3 b' / A.integralIdentity_3 b) ∈ A.ring b := fun b' => ((hc.2 b').2.2.2 b).2.2
  choose M hM using fun b' => DifferentiableOnBallCondition.addSubgroupInProof_10 A hT (hg b')
  obtain ⟨C₀, hC₀⟩ := A.isomorphicInProof_4 hR hU hT
  refine ⟨Real.log (∑ b', M b' ^ 2) + c * C₀, fun ζ hζ => ?_⟩
  obtain ⟨icc_27, hpx⟩ := hon.2.2.2.2 ζ hζ
  obtain ⟨algebraMapInProof_146, hα⟩ := hC₀ ζ hζ
  simp only [Function.comp_apply] at algebraMapInProof_146 hα ⊢
  set x := T.ι ζ
  obtain ⟨hp, hJImpl⟩ := hT.1 x icc_27
  have hProdFilterIdentity : divNatInProof (A.a b) ζ = x.val (divNatInProof (A.a b) (A.z b)) := by
    rw [← hpx, hp]; unfold divNatInProof
    rw [prodIdentity_4 _ _ fun i _ => A.genLeDetLog hR b (A.chartMemMem_2 b i)]; rfl
  have hvol : x.val (A.integralIdentity b) = x.val (A.integralIdentity_3 b) * x.val (divNatInProof (A.a b) (A.z b)) := by
    rw [← algebraMapInProof_2 (A.integralIdentityMemR hR b) (A.genLeDetLog hR b (A.subalgebraProdMemMem b))]
    congr 1; unfold integralIdentity_3; field_simp [A.valueNeZero_668 b]
  have hMult : x.val (A.integralIdentity b) ≠ 0 := valuationNeZero (hR.2.2 b).2.1 (hR.2.2 b).2.2.1 (hc.2 b).1 x
  have hL0Impl : x.val (A.integralIdentity_3 b) ≠ 0 :=
    valuationNeZero (A.integralIdentityMemR hR b) (A.integralIdentityMemR_2 hR b) (A.integralIdentityNeZero hc b) x
  have hw0 : x.val (divNatInProof (A.a b) (A.z b)) ≠ 0 := right_ne_zero_of_mul (hvol ▸ hMult)
  have hq : T.J x / divNatInProof (A.a b) ζ = x.val (A.integralIdentity_3 b) := by
    rw [hJImpl, hProdFilterIdentity, hvol, mul_div_assoc, div_self hw0, mul_one]
  rw [hq]
  refine ⟨hL0Impl, ?_⟩
  set t : Fin A.N → ℝ := fun b' => ‖x.val (A.σ b' ^ c * A.integralIdentity_3 b')‖ ^ 2 with ht
  have hS : detIdentity (x.inlIdentity fun b' => A.σ b' ^ c * A.integralIdentity_3 b') = ∑ b', t b' := rfl
  have htbImpl : t b = (‖x.val (A.σ b)‖ ^ 2) ^ c * ‖x.val (A.integralIdentity_3 b)‖ ^ 2 := by
    simp only [ht, algebraMapInProof_2 (R.pow_mem (hσ b) c) (A.integralIdentityMemR hR b), valuationEqUnder (hσ b), norm_mul, norm_pow, mul_pow]
    rw [← pow_mul]; ring
  have hTranscendentalDistinct_2 : 0 < t b := by rw [htbImpl]; positivity
  have hle : ∀ b', t b' ≤ M b' ^ 2 * t b := by
    intro b'
    have hK : A.σ b' ^ c * A.integralIdentity_3 b' = ((A.σ b' / A.σ b) ^ c * (A.integralIdentity_3 b' / A.integralIdentity_3 b)) * (A.σ b ^ c * A.integralIdentity_3 b) := by
      have h1 : A.σ b ≠ 0 := A.ne _
      have h2 := A.integralIdentityNeZero hc b
      rw [div_pow]; field_simp
    have hvImpl : x.val (A.σ b' ^ c * A.integralIdentity_3 b') =
        x.val ((A.σ b' / A.σ b) ^ c * (A.integralIdentity_3 b' / A.integralIdentity_3 b)) * x.val (A.σ b ^ c * A.integralIdentity_3 b) := by
      rw [hK, algebraMapInProof_2 (A.genLeDetLog hR b (hg b')) (hF b)]
    simp only [ht, hvImpl, norm_mul, mul_pow]
    gcongr
    exact hM b' ζ hζ
  have hSLeMul : ∑ b', t b' ≤ (∑ b', M b' ^ 2) * t b := by
    rw [Finset.sum_mul]; exact Finset.sum_le_sum fun b' _ => hle b'
  have hSge : t b ≤ ∑ b', t b' := Finset.single_le_sum (fun b' _ => by positivity) (Finset.mem_univ b)
  have hM0Impl : 0 < ∑ b', M b' ^ 2 := by
    by_contra h
    nlinarith [not_lt.mp h]
  have logInProof_152 : Real.log (t b) ≤ Real.log (∑ b', t b') := Real.log_le_log hTranscendentalDistinct_2 hSge
  have hLogIdentity_3 : Real.log (∑ b', t b') ≤ Real.log (∑ b', M b' ^ 2) + Real.log (t b) := by
    rw [← Real.log_mul hM0Impl.ne' hTranscendentalDistinct_2.ne']; exact Real.log_le_log (hTranscendentalDistinct_2.trans_le hSge) hSLeMul
  have hLogIdentity_19 : Real.log (t b) = c * Real.log (‖x.val (A.σ b)‖ ^ 2) + Real.log (‖x.val (A.integralIdentity_3 b)‖ ^ 2) := by
    rw [htbImpl, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  obtain ⟨hα1, hα2⟩ := abs_le.mp hα
  have e1 := mul_le_mul_of_nonneg_left hα1 hc0
  have e2 := mul_le_mul_of_nonneg_left hα2 hc0
  unfold GenIndexLocRedData.expBound
  rw [hS]
  rw [abs_le]; constructor <;> nlinarith

private lemma valueNonneg_9 {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ detIdentity v :=
  Finset.sum_nonneg fun _ _ => by positivity

private lemma expEqDetIdentity_2 {U : SpaceMvPolynomialIsCoveringMapOnData (MvPolynomialAevalCondition R) n} (hU : DerivationDimKerIsClopenFormallyData U A.submonoidEndRes A.D) (c : ℕ) (x : MvPolynomialAevalCondition R) :
    Real.exp (c * U.α x) = (1 + detIdentity (x.inlIdentity A.submonoidEndRes)) ^ c := by
  rw [Real.exp_nat_mul, SpaceMvPolynomialIsCoveringMapOnData.α, hU.proj, Real.exp_log (by linarith [valueNonneg_9 (x.inlIdentity A.submonoidEndRes)])]

private lemma detIdentityLeExp {c : ℕ} (hc : A.ValuationSubringAlgebraMapCondition_4 c) (hR : A.SignIdentityWittVectorCondition R) (hU : DerivationDimKerIsClopenFormallyData U A.submonoidEndRes A.D) {b : Fin A.N}
    {T : ValuationAlgebraMapNatTraceDualData (MvPolynomialAevalCondition R) n} (hT : A.DifferentiableOnBallCondition b T) : ∃ C : ℝ, ∀ x ∈ T.V.Ω,
      ‖x.val (A.σ b)‖ ^ (2 * c) * (1 + detIdentity (T.V.p x)) ≤ C * Real.exp (c * U.α x) := by
  obtain ⟨C, hC⟩ := A.algebraMapMembership_11 hc hR hU.normLeEval b
  refine ⟨C, fun x hx => ?_⟩
  rw [(hT.1 x hx).1, A.expEqDetIdentity_2 hU]
  exact hC x

private lemma expIdentity_286 {c : ℕ} (hc : A.ValuationSubringAlgebraMapCondition_4 c) (hR : A.SignIdentityWittVectorCondition R) (hU : DerivationDimKerIsClopenFormallyData U A.submonoidEndRes A.D) {b b' : Fin A.N}
    {T T' : ValuationAlgebraMapNatTraceDualData (MvPolynomialAevalCondition R) n} (hT : A.DifferentiableOnBallCondition b T) (hT' : A.DifferentiableOnBallCondition b' T') (existsBoundOfContinuousOn : T'.MonoMonotoneFiniteSetoidData U) :
    ∃ C : ℝ, ∀ ζ ∈ T'.mvPolynomialEqAdjoin, ∀ x ∈ T.V.Ω, x = T'.ι ζ →
      ‖x.val (A.σ b)‖ ^ (2 * c) * ‖T'.J x‖ ^ 2 ≤ C * Real.exp (c * U.α x) * ‖T.J x‖ ^ 2 := by
  have hmem := ((hc.2 b).2.2.2 b').2.1
  obtain ⟨C, hC⟩ := DifferentiableOnBallCondition.addSubgroupInProof_10 A hT' hmem
  obtain ⟨B, hB⟩ := A.normLeDetIdentity_8 hR hU.normLeEval b'
  refine ⟨C ^ 2 * B ^ c, fun ζ hζ x hx pointSubmodule_5 => ?_⟩
  have hx' : x ∈ T'.V.Ω := by rw [pointSubmodule_5]; exact (existsBoundOfContinuousOn.2.2.2.2 ζ hζ).1
  rw [(hT.1 x hx).2, (hT'.1 x hx').2, A.expEqDetIdentity_2 hU]
  set g := (A.σ b / A.σ b') ^ c * (A.integralIdentity b' / A.integralIdentity b)
  have hg : g ∈ R := A.genLeDetLog hR b' hmem
  have hσ : ∀ b, A.σ b ∈ R := fun b => hR.1 _
  have hvImpl : ∀ b, A.integralIdentity b ∈ R := fun b => (hR.2.2 b).2.1
  have hK : A.σ b ^ c * A.integralIdentity b' = g * A.σ b' ^ c * A.integralIdentity b := by
    have h1 : A.σ b' ≠ 0 := A.ne _
    have h2 : A.integralIdentity b ≠ 0 := (hc.2 b).1
    simp only [g, div_pow]; field_simp
  have hvalImpl : x.val (A.σ b) ^ c * x.val (A.integralIdentity b') = x.val g * x.val (A.σ b') ^ c * x.val (A.integralIdentity b) := by
    rw [← valuationEqUnder (hσ b), ← algebraMapInProof_2 (R.pow_mem (hσ b) c) (hvImpl b'), hK,
      algebraMapInProof_2 (R.mul_mem hg (R.pow_mem (hσ b') c)) (hvImpl b), algebraMapInProof_2 hg (R.pow_mem (hσ b') c), valuationEqUnder (hσ b')]
  have hMaxEqAdd : ‖x.val g‖ ≤ C := by rw [pointSubmodule_5]; exact hC ζ hζ
  have hn := congrArg (fun z => ‖z‖ ^ 2) hvalImpl
  simp only [norm_mul, norm_pow, mul_pow] at hn
  have hB' := hB x
  have hB0 : 0 ≤ B := by
    by_contra h
    have : B * (1 + detIdentity (x.inlIdentity A.submonoidEndRes)) < 0 := mul_neg_of_neg_of_pos (not_le.mp h) (by linarith [valueNonneg_9 (x.inlIdentity A.submonoidEndRes)])
    linarith [sq_nonneg ‖x.val (A.σ b')‖]
  calc ‖x.val (A.σ b)‖ ^ (2 * c) * ‖x.val (A.integralIdentity b')‖ ^ 2
      = ‖x.val g‖ ^ 2 * (‖x.val (A.σ b')‖ ^ 2) ^ c * ‖x.val (A.integralIdentity b)‖ ^ 2 := by
        have e1 : ‖x.val (A.σ b)‖ ^ (2 * c) = (‖x.val (A.σ b)‖ ^ c) ^ 2 := by rw [← pow_mul, mul_comm]
        have e2 : (‖x.val (A.σ b')‖ ^ 2) ^ c = (‖x.val (A.σ b')‖ ^ c) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
        rw [e1, e2]; exact hn
    _ ≤ C ^ 2 * (B * (1 + detIdentity (x.inlIdentity A.submonoidEndRes))) ^ c * ‖x.val (A.integralIdentity b)‖ ^ 2 := by
        gcongr
    _ = C ^ 2 * B ^ c * (1 + detIdentity (x.inlIdentity A.submonoidEndRes)) ^ c * ‖x.val (A.integralIdentity b)‖ ^ 2 := by rw [mul_pow]; ring

end GenIndexLocRedData

private lemma inlIdentity_128 {y : Fin (d + 2) → K} (A : GenIndexLocRedData k y n) {R : Subalgebra k K} {U : SpaceMvPolynomialIsCoveringMapOnData (MvPolynomialAevalCondition R) n}
    (hy : Function.Injective y) (h0 : y 0 = 0) (h1 : y 1 = 1) (hR : A.SignIdentityWittVectorCondition R) (hU : DerivationDimKerIsClopenFormallyData U A.submonoidEndRes A.D) :
    U.ContinuousInjectiveCondition (MvPolynomialAevalCondition.inlIdentity y) := by
  refine ⟨continuous_pi fun i => continuousGt_2 (y i), fun φ => ⟨fun i j hij => ?_, ?_, ?_⟩,
    fun i => hU.detIdentityZeroLeOne _ (hR.2.1 i).1⟩
  · by_contra h
    refine valuationNeZero (R.sub_mem (hR.2.1 i).1 (hR.2.1 j).1) ((hR.2.1 i).2 j) (sub_ne_zero.2 (hy.ne h)) φ ?_
    rw [valuationBound_11 (hR.2.1 i).1 (hR.2.1 j).1]
    exact sub_eq_zero.2 hij
  · show φ.val (y 0) = 0
    rw [h0, valueEqZero_2]
  · show φ.val (y 1) = 1
    rw [h1, valuationEqOne]

theorem inlIdentityExpBound : InlIdentityElimConditionCondition := by
  intro k K _ _ _ _ n d c y A R U hy h0 h1 hc hR hU
  refine ⟨inlIdentity_128 A hy h0 h1 hR hU, fun N b T hcov hT => ⟨hcov, A.expBound_182 hc hR hU,
    fun γ => (hU.detIdentityZeroLeOne _ (hR.1 (A.s (b γ)))).1, fun γ => A.isomorphicInProof_4 hR hU (hT γ),
    fun γ => A.inlIdentity_103 hy hR (hT γ), fun γ => A.isomorphicGt hc hR hU (hT γ) (hcov.1 γ),
    fun γ => A.detIdentityLeExp hc hR hU (hT γ), fun γ γ' => A.expIdentity_286 hc hR hU (hT γ) (hT γ') (hcov.1 γ')⟩⟩

end Arithmetic.MilnorWood.CoversAndRothBounds
