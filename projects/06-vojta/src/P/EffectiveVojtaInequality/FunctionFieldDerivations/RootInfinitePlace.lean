import P.EffectiveVojtaInequality.FunctionFieldDerivations.ArithmeticAllDegreesFormCondition
import P.EffectiveVojtaInequality.ModelProximityRelations.RootInfinitePlace
import P.EffectiveVojtaInequality.DegreeOneTransfer.Arithmetic

noncomputable section
namespace Arithmetic.AllDegreesForm.UniformVojtaSteps
open NumberField Module Height Arithmetic.V modularFormCard
open AbcStatement (ht)
open Arithmetic.WittVectorMethod.Core (ModelInProof)
open Arithmetic.V.FinitePlaceCoreTheory (FrameTopSideSideData posLogEqLog_2 oneBound_119 oneIdentity_87
  posLogEqLog)

private theorem valueNonneg_47 (F : Type) [Field F] [NumberField F] : 0 ≤ cfInProof_2 F := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hD : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
  have hD' : (1 : ℝ) ≤ |(discr F : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast hD
  have h1 : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
  have h2 : 0 ≤ cfInProof F := div_nonneg (Real.log_nonneg hD') (by positivity)
  unfold cfInProof_2
  positivity

private theorem oneBound_168 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (x : 𝓞 F) :
    w (x : F) ≤ 1 := by
  have h := FinitePlace.norm_le_one F w.maximalIdeal x
  rwa [FinitePlace.norm_embedding_eq] at h

theorem rootInfinitePlace_2 : SideCondition_2 := by
  intro realInProof_89 hRootInProof_7 iSupConstZero_2 hTypeInProof_10 rpowNonneg_2 γ Φ B _ _ s 𝓜 l D c W A hA F _ _ v a b hvImpl
  classical
  have : Nonempty Φ := ⟨𝓜.primrecGtUnpair_2 𝓜.root⟩
  have hv0Impl : ∀ g, v g ≠ 0 := fun g h => by simpa [h] using hvImpl g
  choose fa hfaImpl using fun w : InfinitePlace F => Finite.exists_max fun g => w (v g)
  choose fb hfb using fun w : FinitePlace F => Finite.exists_max fun g => w (v g)
  have hInfinitePlace_8 : ∀ w : InfinitePlace F, 1 ≤ w (v (fa w)) := fun w =>
    oneBound_119 w.1 𝓜.inv v hvImpl (hfaImpl w)
  have hFinitePlace_4 : ∀ w : FinitePlace F, 1 ≤ w (v (fb w)) := fun w =>
    oneBound_119 w.1 𝓜.inv v hvImpl (hfb w)
  obtain ⟨hsupp, hsum⟩ := realInProof_89 F Φ v fa fb
  obtain ⟨n, hn⟩ : ∃ n : FinitePlace F → ℝ, n = fun w => Real.posLog (w (v (fb w))) := ⟨_, rfl⟩
  have hsupp' : (Function.support n).Finite := by subst hn; exact hsupp
  have hsum' : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (w (v (fa w))) + ∑ᶠ w, n w ≤
      ∑ f, logHeight₁ (v f) := by subst hn; exact hsum
  have naturalInProof_40 : ∀ w, n w = Real.log (w (v (fb w))) := fun w => by
    subst hn; exact posLogEqLog_2 (hFinitePlace_4 w)
  have hn0Impl : ∀ w, 0 ≤ n w := fun w => by subst hn; exact Real.posLog_nonneg
  set SubmoduleIndepCondition := ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (w (v (fa w))) with hIsIntegralIdentity_7
  have hSumNonnegIdentity : 0 ≤ SubmoduleIndepCondition := Finset.sum_nonneg fun w _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg
  have hToAffineEqSubset : 0 ≤ ∑ᶠ w, n w := finsum_nonneg hn0Impl
  set H := ∑ f, logHeight₁ (v f) with hH
  have hHBound : ∑ᶠ w, n w ≤ H := by linarith
  have hH0 : 0 ≤ H := by linarith
  have hFinitePlace_10 : ∀ w : FinitePlace F, n w = 0 → ∀ g, w (v g) = 1 := by
    intro w h0 g
    have h1 : w (v (fb w)) ≤ 1 := not_lt.mp fun h => by
      have := Real.log_pos h
      rw [← naturalInProof_40 w, h0] at this
      exact lt_irrefl _ this
    exact oneIdentity_87 w.1 𝓜.inv v hvImpl (hfb w) h1 g
  have hLogIdentity_148 : ∀ w, n w = 0 ∨ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ n w := fun w => by
    subst hn; exact posLogEqLog hRootInProof_7 w (hv0Impl _)
  obtain ⟨m, S, hm0, hLogHsupp, hS, hnS, hLogIdentity_10⟩ := hTypeInProof_10 F n A hA hsupp' hLogIdentity_148
  have hA1 : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have hA0Impl : (0 : ℝ) < A := by linarith
  have hq0Impl : ∀ w : InfinitePlace F, 0 ≤ Real.posLog (w (v (fa w))) / A := fun w =>
    div_nonneg Real.posLog_nonneg hA0Impl.le
  obtain ⟨t, hBB, htsImpl⟩ := rpowNonneg_2 F (fun w => Real.posLog (w (v (fa w))) / A) hq0Impl
  have ht0Impl : t ≠ 0 := by
    rintro rfl
    obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
    have h := (htsImpl w).1
    simp only [map_zero, Real.log_zero, neg_zero] at h
    linarith [hq0Impl w]
  have hCastNeZeroDistinct : (m : F) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hm0
  let u : Bool → Fˣ := fun j => cond j (Units.mk0 t ht0Impl) (Units.mk0 (m : F) hCastNeZeroDistinct)
  have hd1Impl : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hSumEqFinrank : ∑ f, ht (v f) = H / finrank ℚ F := by rw [hH, Finset.sum_div]; rfl
  have hfE := valueNonneg_47 F
  have differentiableOnBall_4 : 0 ≤ H / finrank ℚ F := by positivity
  have hFinrankIdentity : ∀ j, ht (u j : F) ≤ 3 * ∑ f, ht (v f) + 4 * cfInProof_2 F := by
    rw [hSumEqFinrank]
    intro j
    cases j
    · change ht ((m : 𝓞 F) : F) ≤ _
      have h1 := Arithmetic.V.DegreeOneTransfer.oneNeZeroHspanLe m
      have h2 : 3 * (∑ᶠ w, n w) / finrank ℚ F ≤ 3 * (H / finrank ℚ F) := by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hHBound (by positivity)) (by norm_num)
      linarith
    · change ht t ≤ _
      have h1 : ∑ w : InfinitePlace F, (w.mult : ℝ) * (Real.posLog (w (v (fa w))) / A) = SubmoduleIndepCondition / A := by
        rw [hIsIntegralIdentity_7, Finset.sum_div]
        exact Finset.sum_congr rfl fun w _ => by ring
      have h2 : SubmoduleIndepCondition / A ≤ H := (div_le_self hSumNonnegIdentity hA1).trans (by linarith)
      have h3 : SubmoduleIndepCondition / A / finrank ℚ F ≤ H / finrank ℚ F := div_le_div_of_nonneg_right h2 (by positivity)
      rw [h1] at hBB
      linarith
  have hinf : ∀ w : InfinitePlace F, ∃ κ : FrameTopSideSideData Φ B s, κ.NatAbsMinCondition l c W A ∧
      (∀ i, w (κ.towerImpl 𝓜 v u i) ≤ 1) ∧ Real.log (w (κ.mvPolynomialInProof_4 𝓜 l D v u)) ≤
        l * Real.log (w (v (𝓜.primrecGtUnpair_2 (a w)))) + (D + c + s) * Real.posLog (w (v (fa w))) +
          W * (Real.posLog (w (v (fa w))) / A + 3) := by
    intro w
    obtain ⟨hlo, hhi⟩ := htsImpl w
    have htposImpl : 0 < w t := w.1.pos ht0Impl
    have hlt : w ((u true : Fˣ) : F) < 1 := by
      change w t < 1
      exact (Real.log_neg_iff htposImpl).1 (by linarith [hq0Impl w])
    have hp : Real.posLog (w (v (fa w))) = Real.log (w (v (fa w))) := posLogEqLog_2 (hInfinitePlace_8 w)
    have hA' : Real.log (w.1 (v (fa w))) ≤ A * -Real.log (w.1 ((u true : Fˣ) : F)) := by
      change Real.log (w (v (fa w))) ≤ A * -Real.log (w t)
      rw [← hp]
      calc Real.posLog (w (v (fa w))) = A * (Real.posLog (w (v (fa w))) / A) := (mul_div_cancel₀ _ hA0Impl.ne').symm
        _ ≤ A * -Real.log (w t) := mul_le_mul_of_nonneg_left (by linarith) hA0Impl.le
    obtain ⟨κ, hadm, htow, hg⟩ :=
      (iSupConstZero_2 γ Φ B s 𝓜 l D c W A F w.1 v u (a w) (fa w) true hvImpl (hfaImpl w) hlt.le).1 hlt hA'
    refine ⟨κ, hadm, htow, ?_⟩
    have hg' : Real.log (w (κ.mvPolynomialInProof_4 𝓜 l D v u)) ≤ l * Real.log (w (v (𝓜.primrecGtUnpair_2 (a w)))) +
        D * Real.log (w (v (fa w))) + W * -Real.log (w t) := hg
    rw [← hp] at hg'
    have h1 := mul_nonneg (by positivity : (0 : ℝ) ≤ c + s) (Real.posLog_nonneg (x := w (v (fa w))))
    have h2 := mul_le_mul_of_nonneg_left hhi (Nat.cast_nonneg W : (0 : ℝ) ≤ W)
    linarith
  obtain ⟨mvPowerSeries_4, htS⟩ : ∃ mvPowerSeries_4 : FinitePlace F → ℝ, ∀ w, mvPowerSeries_4 w = if w ∈ S then -Real.log (w (m : F)) else 0 :=
    ⟨_, fun _ => rfl⟩
  have hfin : ∀ w : FinitePlace F, ∃ κ : FrameTopSideSideData Φ B s, κ.NatAbsMinCondition l c W A ∧
      (∀ i, w (κ.towerImpl 𝓜 v u i) ≤ 1) ∧
      (∀ r : ℝ, 0 ≤ r →
        ((∃ i, w (v (𝓜.fr (b w) i)) ≠ 1) → r = Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) →
        l * (Real.log (w ((v (𝓜.primrecGtUnpair_2 (b w)))⁻¹)) - r) - (D + c + s) * n w - W * mvPowerSeries_4 w ≤
          -Real.log (w (κ.mvPolynomialInProof_4 𝓜 l D v u))) ∧
      (w ∉ S → n w = 0 → Real.log (w (κ.mvPolynomialInProof_4 𝓜 l D v u)) = 0) := by
    intro w
    obtain ⟨hN2, hvalImpl⟩ := hRootInProof_7 F w
    have hN1 : (1 : ℝ) < (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
      exact_mod_cast (by omega : 1 < Ideal.absNorm w.maximalIdeal.asIdeal)
    have hm1 : w ((u false : Fˣ) : F) ≤ 1 := oneBound_168 w m
    have hLogIdentity_134 : Real.log (w ((v (𝓜.primrecGtUnpair_2 (b w)))⁻¹)) = -Real.log (w (v (𝓜.primrecGtUnpair_2 (b w)))) := by
      rw [map_inv₀, Real.log_inv]
    have hcs := mul_nonneg (by positivity : (0 : ℝ) ≤ c + s) (hn0Impl w)
    by_cases hwS : w ∈ S
    · obtain ⟨hlt, hnA⟩ := hS w hwS
      have hA' : Real.log (w.1 (v (fb w))) ≤ A * -Real.log (w.1 ((u false : Fˣ) : F)) := by
        change Real.log (w (v (fb w))) ≤ A * -Real.log (w (m : F))
        rw [← naturalInProof_40 w]; exact hnA
      obtain ⟨κ, hadm, htow, hg⟩ :=
        (iSupConstZero_2 γ Φ B s 𝓜 l D c W A F w.1 v u (b w) (fb w) false hvImpl (hfb w) hm1).1 hlt hA'
      refine ⟨κ, hadm, htow, fun r hr0 _ => ?_, fun h _ => absurd hwS h⟩
      have hg' : Real.log (w (κ.mvPolynomialInProof_4 𝓜 l D v u)) ≤ l * Real.log (w (v (𝓜.primrecGtUnpair_2 (b w)))) +
          D * Real.log (w (v (fb w))) + W * -Real.log (w (m : F)) := hg
      rw [← naturalInProof_40 w] at hg'
      rw [htS w, if_pos hwS, hLogIdentity_134]
      have := mul_nonneg (Nat.cast_nonneg l : (0 : ℝ) ≤ l) hr0
      linarith
    · by_cases hunit : ∀ i, w (v (𝓜.fr (b w) i)) = 1
      · obtain ⟨κ, hadm, htow, hg⟩ :=
          (iSupConstZero_2 γ Φ B s 𝓜 l D c W A F w.1 v u (b w) (fb w) false hvImpl (hfb w) hm1).2.1 hunit
        have hg' : Real.log (w (κ.mvPolynomialInProof_4 𝓜 l D v u)) = l * Real.log (w (v (𝓜.primrecGtUnpair_2 (b w)))) +
            D * Real.log (w (v (fb w))) := hg
        refine ⟨κ, hadm, htow, fun r hr0 _ => ?_, fun _ h0 => ?_⟩
        · rw [← naturalInProof_40 w] at hg'
          rw [htS w, if_neg hwS, hLogIdentity_134]
          have := mul_nonneg (Nat.cast_nonneg l : (0 : ℝ) ≤ l) hr0
          linarith
        · have hu := hFinitePlace_10 w h0
          simp [hg', hu]
      · push Not at hunit
        have hn' : n w ≠ 0 := fun h0 => by
          obtain ⟨i, hi⟩ := hunit
          exact hi (hFinitePlace_10 w h0 _)
        obtain ⟨hu, hnA⟩ := (hnS w hwS).resolve_left hn'
        have hlt : w ((u false : Fˣ) : F) < 1 := by
          change w (m : F) < 1
          rw [hu]; exact inv_lt_one_of_one_lt₀ hN1
        have logNumberField_4 : -Real.log (w (m : F)) = Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
          rw [hu, Real.log_inv, neg_neg]
        have hA' : Real.log (w.1 (v (fb w))) ≤ A * -Real.log (w.1 ((u false : Fˣ) : F)) := by
          change Real.log (w (v (fb w))) ≤ A * -Real.log (w (m : F))
          rw [← naturalInProof_40 w, logNumberField_4]; exact hnA
        have hpowImpl : ∀ i, ∃ e : ℤ, w.1 (v (𝓜.fr (b w) i)) = w.1 ((u false : Fˣ) : F) ^ e := fun i => by
          obtain ⟨e, he⟩ := hvalImpl _ (hv0Impl (𝓜.fr (b w) i))
          exact ⟨e, by change w (v (𝓜.fr (b w) i)) = w (m : F) ^ e; rw [he, hu, inv_zpow']⟩
        obtain ⟨κ, hadm, htow, hg⟩ :=
          (iSupConstZero_2 γ Φ B s 𝓜 l D c W A F w.1 v u (b w) (fb w) false hvImpl (hfb w) hm1).2.2 hlt hA' hpowImpl
        refine ⟨κ, hadm, htow, fun r _ hr => ?_, fun _ h0 => absurd h0 hn'⟩
        have hg' : Real.log (w (κ.mvPolynomialInProof_4 𝓜 l D v u)) ≤ l * (Real.log (w (v (𝓜.primrecGtUnpair_2 (b w)))) +
            -Real.log (w (m : F))) + (D + c + s) * Real.log (w (v (fb w))) := hg
        rw [← naturalInProof_40 w, logNumberField_4] at hg'
        rw [htS w, if_neg hwS, hLogIdentity_134, hr hunit]
        linarith
  choose a' ha' using hinf
  choose b' hb' using hfin
  refine ⟨u, a', b', hFinrankIdentity, fun w => ⟨(ha' w).1, (ha' w).2.1⟩, fun w => ⟨(hb' w).1, (hb' w).2.1⟩, ?_⟩
  obtain ⟨T, hT⟩ : ∃ T : Finset (FinitePlace F), T = hsupp'.toFinset ∪ S := ⟨_, rfl⟩
  have hoff : ∀ w, w ∉ T → w ∉ S ∧ n w = 0 := by
    intro w hw
    rw [hT, Finset.mem_union, Set.Finite.mem_toFinset, Function.mem_support, not_or, not_not] at hw
    exact ⟨hw.2, hw.1⟩
  have hST : S ⊆ T := hT ▸ Finset.subset_union_right
  have key : ∀ f : FinitePlace F → ℝ, (∀ w, w ∉ T → f w = 0) → ∑ᶠ w, f w = ∑ w ∈ T, f w :=
    fun f hf => finsum_eq_sum_of_support_subset f fun w hw => by
      by_contra h
      exact hw (hf w h)
  unfold infinitePlaceMult infinitePlaceMult_2
  rw [key _ (fun w hw => ?_), key _ (fun w hw => ?_)]
  all_goals try (obtain ⟨h1, h0⟩ := hoff w hw; beta_reduce; first
    | exact (hb' w).2.2.2 h1 h0
    | (have hu := hFinitePlace_10 w h0
       rw [if_neg (fun ⟨i, hi⟩ => hi (hu _)), map_inv₀, hu, inv_one, Real.log_one, sub_zero]))
  have hd : (finrank ℚ F : ℝ) = ∑ x : InfinitePlace F, (x.mult : ℝ) := by
    rw [← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  have hptImpl : ∀ x : InfinitePlace F, (x.mult : ℝ) * Real.log (x ((a' x).mvPolynomialInProof_4 𝓜 l D v u)) ≤
      -(l * ((x.mult : ℝ) * Real.log (x ((v (𝓜.primrecGtUnpair_2 (a x)))⁻¹)))) +
        (D + c + s) * ((x.mult : ℝ) * Real.posLog (x (v (fa x)))) +
        W * ((x.mult : ℝ) * Real.posLog (x (v (fa x))) / A + 3 * x.mult) := by
    intro x
    have h1 := mul_le_mul_of_nonneg_left (ha' x).2.2 (Nat.cast_nonneg x.mult : (0 : ℝ) ≤ x.mult)
    rw [map_inv₀, Real.log_inv, mul_div_assoc]
    linarith
  have hI := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hptImpl x
  simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.sum_div, ← hd,
    ← hIsIntegralIdentity_7] at hI
  have hF : ∑ w ∈ T, Real.log (w ((b' w).mvPolynomialInProof_4 𝓜 l D v u)) ≤
      -(l * ∑ w ∈ T, (Real.log (w ((v (𝓜.primrecGtUnpair_2 (b w)))⁻¹)) -
        @ite ℝ (∃ i, w (v (𝓜.fr (b w) i)) ≠ 1) (Classical.propDecidable _)
          (Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) 0)) +
      (D + c + s) * ∑ w ∈ T, n w + W * ∑ w ∈ T, mvPowerSeries_4 w := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun w _ => ?_
    have hr0 : (0 : ℝ) ≤ @ite ℝ (∃ i, w (v (𝓜.fr (b w) i)) ≠ 1) (Classical.propDecidable _)
        (Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) 0 := by
      split_ifs
      · exact Real.log_natCast_nonneg _
      · exact le_rfl
    have := (hb' w).2.2.1 _ hr0 fun h => if_pos h
    linarith
  have hLogBound_39 : ∑ᶠ w, n w = ∑ w ∈ T, n w := key n fun w hw => (hoff w hw).2
  have htT : ∑ w ∈ T, mvPowerSeries_4 w = ∑ w ∈ S, -Real.log (w (m : F)) := by
    rw [← Finset.sum_subset hST fun w _ hw => by rw [htS w, if_neg hw]]
    exact Finset.sum_congr rfl fun w hw => by rw [htS w, if_pos hw]
  have hPolynomialGtAlgebraMap : (0 : ℝ) ≤ W := Nat.cast_nonneg _
  have hAddIdentity_68 : (0 : ℝ) ≤ D + c + s := by positivity
  have finsuppSingle_53 : SubmoduleIndepCondition / A + ∑ w ∈ T, mvPowerSeries_4 w ≤ 3 * H / A := by
    rw [htT]
    have h1 : SubmoduleIndepCondition / A + 2 * (∑ᶠ w, n w) / A = (SubmoduleIndepCondition + 2 * ∑ᶠ w, n w) / A := by ring
    have h2 : (SubmoduleIndepCondition + 2 * ∑ᶠ w, n w) / A ≤ 3 * H / A := div_le_div_of_nonneg_right (by linarith) hA0Impl.le
    linarith
  have hW := mul_le_mul_of_nonneg_left finsuppSingle_53 hPolynomialGtAlgebraMap
  have polynomialInProof_117 : (D + c + s) * (SubmoduleIndepCondition + ∑ w ∈ T, n w) ≤ (D + c + s) * H :=
    mul_le_mul_of_nonneg_left (by linarith) hAddIdentity_68
  linarith

end Arithmetic.AllDegreesForm.UniformVojtaSteps
