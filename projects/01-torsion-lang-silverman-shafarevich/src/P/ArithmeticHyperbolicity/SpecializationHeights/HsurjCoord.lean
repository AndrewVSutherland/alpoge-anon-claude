import P.ArithmeticHyperbolicity.SpecializationHeights.ArithmeticCondition
import P.ArithmeticHyperbolicity.PluriformHeightBounds.CountSize
import P.ArithmeticHyperbolicity.SpecializationHeights.ExistsSubmoduleMemSpanSingleton
import P.ArithmeticHyperbolicity.SpecializationHeights.AevalDistinct
import P.ArithmeticHyperbolicity.SpecializationHeights.EvalIdentity

noncomputable section

open MvPolynomial Arithmetic.V Arithmetic.V.SchemeSetting

namespace Arithmetic.BombieriLang.XZeroSpanTprodEqTopTheory

open RelevantSuccPredEqOfPosTheory

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem valueEqZero_275 {p : ℕ} (m : ℕ) (τ : Fin p → K) : existsSubalgebraAlgebraicIndependent k m τ 0 = 0 :=
  zero_smul _ _

theorem mulIdentity_706 {p : ℕ} (m : ℕ) (τ : Fin p → K) (a b : K) :
    a • existsSubalgebraAlgebraicIndependent k m τ b = existsSubalgebraAlgebraicIndependent k m τ (a * b) :=
  smul_smul _ _ _

theorem countSize_5 (Y : Model k K) {F : Type} [Field F] [Algebra k F] (T : Finset F)
    (y : Fin (Y.M + 1) → F) : (countSize_4 Y).ValuationSubringValuationCondition_4 T y :=
  fun _ _ j => j.elim0

theorem mulGt_24 (Y : Model k K) {F : Type} [Field F] [Algebra k F] {y : Fin (Y.M + 1) → F}
    (hy : AdditiveToMulCondition Y y) {c : F} (hc : c ≠ 0) : AdditiveToMulCondition Y fun i => c * y i := by
  refine ⟨fun h => hy.1 (funext fun i => ?_), fun G e hG hEvalNeZero => ?_⟩
  · have := congrFun h i
    simpa [hc] using this
  · rw [aevalEqAlgebraMap_3 hG, hy.2 G e hG hEvalNeZero, mul_zero]

theorem cardIdentity_59 {V : ProjVariety k} (Y : Model k V.functionFieldInProof)
    (ι : Fin (Y.M + 1) → Fin (V.M + 1))
    (hx : ∀ j, (Y.x j : V.FracFieldInProof) = V.coordImpl (ι j) / V.coordImpl (ι 0)) (hc : V.coordImpl (ι 0) ≠ 0)
    (hsurj : ∀ i, X i ∉ V.ideal → ∃ j, ι j = i) {F : Type} [Field F] [Algebra k F]
    {y : Fin (V.M + 1) → F} (hy : V.IsPointInProof y) : AdditiveToMulCondition Y (y ∘ ι) := by
  refine ⟨fun h0 => ?_, fun H e hH hAevalIdentity_5 => ?_⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hy.1
    have singleInProof_50 : X i ∉ V.ideal := fun singleInProof_50 => hi (by simpa using hy.2 _ singleInProof_50)
    obtain ⟨j, rfl⟩ := hsurj i singleInProof_50
    exact hi (congrFun h0 j)
  · rw [← aeval_rename]
    exact hy.2 _ ((aevalIffRename V Y ι hx hc hH).1 hAevalIdentity_5)

theorem aevalIdentity_256 (hFI : CharZeroModelCondition_3) [CharZero k] (hk : (⊤ : IntermediateField ℚ k).FG)
    (Y : Model k K) (Δ : ModelCountSizeEqnData Y) {n m : ℕ} (hn : 0 < n) (htrImpl : HasTrdeg k K n)
    (ω : Fin (n + 1) → PluriForm k K n m) (hind : IndependentRatios k n m ω)
    (hreg : ∀ i (O : ValuationSubring K), (∀ a : k, algebraMap k K a ∈ O) → Δ.RelIndexCondition O (ω i)) :
    ∃ (G : MvPolynomial (Fin (Y.M + 1)) k) (e : ℕ), G.IsHomogeneous e ∧ aeval Y.x G ≠ 0 ∧
      ∀ (F : Type) [Field F] [Algebra k F] (T : Finset F), (⊤ : IntermediateField k F).FG →
        {r : Fin (Y.M + 1) → F | r 0 = 1 ∧ AdditiveToMulCondition Y r ∧ aeval r G ≠ 0 ∧ Δ.ValuationSubringValuationCondition_4 T r}.Finite := by
  classical
  obtain ⟨s, hs⟩ := htrImpl
  obtain ⟨hValueNeZero_18, g, hg, hLe_66⟩ := hind
  obtain ⟨f₀, hf₀⟩ := existsSubmoduleMemSpanSingleton_3 hs m (ω 0)
  have hHcpos_2 : f₀ ≠ 0 := by
    rintro rfl
    exact hValueNeZero_18 (hf₀.trans (valueEqZero_275 _ _))
  let f : Fin (n + 1) → K := Fin.cons f₀ fun i => g i * f₀
  have hpowImpl : ∀ i, ω i = existsSubalgebraAlgebraicIndependent k m s (f i) := by
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · exact hf₀
    · rw [hLe_66, hf₀, mulIdentity_706]
      rfl
  have hSLeUniv : Δ.IndependentRatiosValuationSubring m s f := by
    refine ⟨hn, ?_, fun i O hO => (hpowImpl i) ▸ hreg i O hO⟩
    have h : (fun i => existsSubalgebraAlgebraicIndependent k m s (f i)) = ω := funext fun i => (hpowImpl i).symm
    rw [h]
    exact ⟨hValueNeZero_18, g, hg, hLe_66⟩
  obtain ⟨Q, P, hQ, hP⟩ := mvPolynomialEqAlgebraMap Y f
  have hNatDegreeLeN : ∀ i, (P i).totalDegree ≤ Finset.univ.sup fun i => (P i).totalDegree :=
    fun i => Finset.le_sup (f := fun i => (P i).totalDegree) (Finset.mem_univ i)
  choose q coeffInProof_59 hqv using fun i => aevalIdentity_339 (P i) (hNatDegreeLeN i)
  have hq : ∀ i, (q i).IsHomogeneous (Finset.univ.sup fun i => (P i).totalDegree) ∧
      aeval Y.x (q i) = aeval Y.x Q * f i := fun i =>
    ⟨coeffInProof_59 i, by rw [hqv i _ Y.x Y.x_zero, ← hP i, mul_comm]⟩
  obtain ⟨G, subgroupNormSq, hCoeffEqBy, hEvalNeZero, hfin⟩ := hFI k K Y Δ n m _ s f q (aeval Y.x Q) hk hSLeUniv hQ hq
  have hP0 : aeval Y.x (P 0) ≠ 0 := by
    rw [← hP 0]
    exact mul_ne_zero hHcpos_2 hQ
  have hgx : (fun i => aeval Y.x (P i.succ) / aeval Y.x (P 0)) = g := by
    funext i
    rw [← hP, ← hP]
    change g i * f₀ * aeval Y.x Q / (f₀ * aeval Y.x Q) = g i
    field_simp
  choose R relInProof_24 relInProof_22 using fun j : Fin (Y.M + 1) => monicEqZero hg ⟨s, hs⟩ (Y.x j)
  let D := Finset.univ.sup fun j => (Finset.range ((R j).natDegree + 1)).sup
    fun l => ((R j).coeff l).totalDegree
  have hDle : ∀ j l, ((R j).coeff l).totalDegree ≤ D := by
    intro j l
    by_cases hl : l ≤ (R j).natDegree
    · exact le_trans (Finset.le_sup (f := fun l => ((R j).coeff l).totalDegree)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hl)))
        (Finset.le_sup (f := fun j => (Finset.range ((R j).natDegree + 1)).sup
          fun l => ((R j).coeff l).totalDegree) (Finset.mem_univ j))
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.1 hl), totalDegree_zero]
      exact Nat.zero_le _
  choose H hH using fun j l => aevalDistinct_16 ((R j).coeff l) (hDle j l) (P 0)
    fun i => P i.succ
  let Rel : Fin (Y.M + 1) → MvPolynomial (Fin (Y.M + 1)) k := fun j =>
    ∑ l ∈ Finset.range ((R j).natDegree + 1), H j l * X j ^ l
  let W : MvPolynomial (Fin (Y.M + 1)) k := P 0 * ∏ j, H j (R j).natDegree
  have arithmeticAllDegreesForm : ∀ j (S : Type) [Field S] [Algebra k S] (z : Fin (Y.M + 1) → S), aeval z (P 0) ≠ 0 →
      aeval z (Rel j) = aeval z (P 0) ^ D * (R j).eval₂
        (aeval fun i => aeval z (P i.succ) / aeval z (P 0) :
          MvPolynomial (Fin n) k →ₐ[k] S).toRingHom (z j) := by
    intro j S _ _ z hz
    simp only [Rel, map_sum, map_mul, map_pow, aeval_X, hH j _ S z hz,
      Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp [mul_assoc]
  have hi'0InProof : ∀ j (S : Type) [Field S] [Algebra k S] (z : Fin (Y.M + 1) → S), aeval z (P 0) ≠ 0 →
      aeval z (H j (R j).natDegree) = aeval z (P 0) ^ D *
        aeval (fun i => aeval z (P i.succ) / aeval z (P 0)) (R j).leadingCoeff := by
    intro j S _ _ z hz
    rw [hH j _ S z hz, Polynomial.coeff_natDegree]
  have hAevalIdentity_182 : ∀ j, aeval Y.x (Rel j) = 0 := by
    intro j
    rw [arithmeticAllDegreesForm j K Y.x hP0, hgx, relInProof_22 j, mul_zero]
  have hWx : aeval Y.x W ≠ 0 := by
    simp only [W, map_mul, map_prod]
    refine mul_ne_zero hP0 (Finset.prod_ne_zero_iff.2 fun j _ => ?_)
    rw [hi'0InProof j K Y.x hP0, hgx]
    exact mul_ne_zero (pow_ne_zero _ hP0) (relInProof_24 j)
  obtain ⟨hformRec_2, etaleInProof_14, hHformRecAevalIdentity⟩ := aevalIdentity_339 W le_rfl
  refine ⟨G * hformRec_2, _, hCoeffEqBy.mul etaleInProof_14, by rw [map_mul, hHformRecAevalIdentity _ Y.x Y.x_zero]; exact mul_ne_zero hEvalNeZero hWx,
    fun F _ _ T hF => ?_⟩
  let Poly : Fin (Y.M + 1) → (Fin n → F) → Polynomial F := fun j v =>
    (R j).map (aeval v : MvPolynomial (Fin n) k →ₐ[k] F).toRingHom
  refine ((hfin F T hF).biUnion fun v _ => evalIdentity_63 fun j => Poly j v).subset ?_
  rintro r ⟨hr0, hr, hHsize, hFinrankEqIsIntegralClosure⟩
  rw [map_mul, hHformRecAevalIdentity _ r hr0] at hHsize
  have hLeTransIdentity_8 := right_ne_zero_of_mul hHsize
  simp only [W, map_mul, map_prod] at hLeTransIdentity_8
  have asIdealInProof_4 : aeval r (P 0) ≠ 0 := left_ne_zero_of_mul hLeTransIdentity_8
  have hAevalDistinct : ∀ j, aeval r (H j (R j).natDegree) ≠ 0 := fun j =>
    Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hLeTransIdentity_8) j (Finset.mem_univ j)
  refine Set.mem_biUnion (x := fun i => aeval r (P i.succ) / aeval r (P 0))
    ⟨r, hr, left_ne_zero_of_mul hHsize, hFinrankEqIsIntegralClosure, fun i => ?_⟩ fun j => ⟨?_, ?_⟩
  · rw [hqv 0 _ r hr0, hqv i.succ _ r hr0]
    exact div_mul_cancel₀ _ asIdealInProof_4
  · intro h0
    have h1 := congrArg (fun p => Polynomial.coeff p (R j).natDegree) h0
    simp only [Poly, Polynomial.coeff_map, Polynomial.coeff_natDegree, Polynomial.coeff_zero] at h1
    apply hAevalDistinct j
    rw [hi'0InProof j F r asIdealInProof_4]
    exact mul_eq_zero_of_right _ h1
  · have h1 := aevalEqZero_84 Y hr hr0 (hAevalIdentity_182 j)
    rw [arithmeticAllDegreesForm j F r asIdealInProof_4] at h1
    simp only [Poly, Polynomial.eval_map]
    exact (mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ asIdealInProof_4)

theorem aevalIdentity_119 (hFI : CharZeroModelCondition_3) [CharZero k] (hk : (⊤ : IntermediateField ℚ k).FG)
    (Y : Model k K) {n : ℕ} (hn : 0 < n) (hgt : HasTrdegPluriFormCondition k K n) :
    ∃ (G : MvPolynomial (Fin (Y.M + 1)) k) (e : ℕ), G.IsHomogeneous e ∧ aeval Y.x G ≠ 0 ∧
      ∀ (F : Type) [Field F] [Algebra k F], (⊤ : IntermediateField k F).FG →
        {r : Fin (Y.M + 1) → F | r 0 = 1 ∧ AdditiveToMulCondition Y r ∧ aeval r G ≠ 0}.Finite := by
  obtain ⟨htrImpl, m, ω, hind, hreg⟩ := hgt
  obtain ⟨G, e, hG, hEvalNeZero, hfin⟩ := aevalIdentity_256 hFI hk Y (countSize_4 Y) hn htrImpl ω hind
    fun i O hO => countSize_3 Y O (hreg i O hO)
  exact ⟨G, e, hG, hEvalNeZero, fun F _ _ hF => (hfin F ∅ hF).subset
    fun r hr => ⟨hr.1, hr.2.1, hr.2.2, countSize_5 Y ∅ r⟩⟩

end Arithmetic.BombieriLang.XZeroSpanTprodEqTopTheory

namespace Arithmetic.BombieriLang

open XZeroSpanTprodEqTopTheory RelevantSuccPredEqOfPosTheory

theorem hsurjCoord : ArithmeticCondition_417 := by
  classical
  intro hFI k _ _ V n hn hk hgt
  obtain ⟨Y, ι, hx, hι, hsurj⟩ := flatLeCard V
  have hc0 : V.coordImpl (ι 0) ≠ 0 := (coordIffIdeal V _).not.2 (hι 0)
  obtain ⟨G, e, hG, hEvalNeZero, hfin⟩ := aevalIdentity_119 hFI hk Y hn hgt
  have hGX : (G * X 0).IsHomogeneous (e + 1) := hG.mul (isHomogeneous_X _ _)
  refine ⟨rename ι (G * X 0), e + 1, hGX.rename_isHomogeneous, fun hmem => ?_, fun F _ _ hF => ?_⟩
  · have h := (aevalIffRename V Y ι hx hc0 hGX).2 hmem
    rw [map_mul, aeval_X, Y.x_zero, mul_one] at h
    exact hEvalNeZero h
  let φ : Projectivization F (Fin (V.M + 1) → F) → Fin (Y.M + 1) → F :=
    fun x j => (x.rep (ι 0))⁻¹ * x.rep (ι j)
  have hNeInProof : ∀ x : Projectivization F (Fin (V.M + 1) → F),
      aeval x.rep (rename ι (G * X 0)) ≠ 0 → x.rep (ι 0) ≠ 0 ∧ aeval (x.rep ∘ ι) G ≠ 0 := by
    intro x h
    rw [aeval_rename, map_mul, aeval_X] at h
    exact ⟨right_ne_zero_of_mul h, left_ne_zero_of_mul h⟩
  refine Set.Finite.of_finite_image (f := φ) ((hfin F hF).subset ?_) ?_
  · rintro _ ⟨x, ⟨hxV, hSubalgebraEqLeTrans⟩, rfl⟩
    obtain ⟨hy0, hPowEqAeval⟩ := hNeInProof x hSubalgebraEqLeTrans
    refine ⟨inv_mul_cancel₀ hy0, mulGt_24 Y (cardIdentity_59 Y ι hx hc0 hsurj hxV)
      (inv_ne_zero hy0), ?_⟩
    change aeval (fun i => (x.rep (ι 0))⁻¹ * (x.rep ∘ ι) i) G ≠ 0
    rw [aevalEqAlgebraMap_3 hG]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hy0)) hPowEqAeval
  · rintro x ⟨hxV, hSubalgebraEqLeTrans⟩ x' ⟨hxVImpl, hxVHxx⟩ hxx'
    have hy0 := (hNeInProof x hSubalgebraEqLeTrans).1
    have hSubtypeDistinct_2 := (hNeInProof x' hxVHxx).1
    rw [← Projectivization.mk_rep x, ← Projectivization.mk_rep x', Projectivization.mk_eq_mk_iff']
    refine ⟨x.rep (ι 0) * (x'.rep (ι 0))⁻¹, funext fun i => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul]
    by_cases hi : X i ∈ V.ideal
    · have h1 := hxV.2 _ hi
      have h1Impl := hxVImpl.2 _ hi
      rw [aeval_X] at h1 h1Impl
      rw [h1, h1Impl, mul_zero]
    · obtain ⟨j, rfl⟩ := hsurj i hi
      have h := congrFun hxx' j
      simp only [φ] at h
      rw [mul_assoc, ← h, ← mul_assoc, mul_inv_cancel₀ hy0, one_mul]

end Arithmetic.BombieriLang
