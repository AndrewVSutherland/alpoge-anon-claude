import Mathlib
import P.EllipticTranscendence.IsogenyEstimates.AffineHeight
import P.EllipticTranscendence.IsogenyEstimates.HeightDistinct
import P.EllipticTranscendence.UnlikelyIntersections.CoefficientNorm
import P.EllipticTranscendence.PeriodLattices.ArithmeticAbelianHeights
import P.EllipticTranscendence.PeriodLattices.Matrix
import P.EllipticTranscendence.PeriodLattices.AddGt
import P.EllipticTranscendence.PeriodLattices.AddGt2
import P.EllipticTranscendence.UnlikelyIntersections.SubmoduleField
import P.EllipticTranscendence.UnlikelyIntersections.Subalgebra
import P.EllipticTranscendence.PeriodLattices.ScalarColumnImage
import P.EllipticTranscendence.PeriodLattices.ToAffine

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace UnlikelyIntersections.HeightInequalities.MultisetProdMemIffExistsMemEvalTheory

open IntermediateField Polynomial Height

noncomputable section

theorem logHeightBound_100 {K : Type*} [Field K] [AdmissibleAbsValues K] {ι : Type*}
    [Fintype ι] (r : ι → K) : logHeight r ≤ ∑ i, logHeight₁ (r i) := by
  classical
  let e := Fintype.equivFin ι
  have h1 := UnlikelyIntersections.HeightInequalities.ISupNonnegNonemptySubtypeTheory.logHeightBound_7 (r ∘ e.symm)
  rw [logHeight_comp_equiv] at h1
  have h2 : ∑ i : Fin (Fintype.card ι), logHeight₁ ((r ∘ e.symm) i) = ∑ i, logHeight₁ (r i) :=
    Equiv.sum_comp e.symm (fun i => logHeight₁ (r i))
  linarith

theorem logHeightLeFinrank_13 {K : Type*} [Field K] [AdmissibleAbsValues K] (δ : ℕ) (φ : K) :
    logHeight (fun j : Fin (δ + 1) => φ ^ (j : ℕ)) ≤ δ * logHeight₁ φ := by
  classical
  let x : Fin δ → Fin 2 → K := fun _ => ![φ, 1]
  have hx : ∀ a, x a ≠ 0 := fun a h0 =>
    (one_ne_zero : (1 : K) ≠ 0) (by simpa [x] using congrFun h0 1)
  let f : Fin (δ + 1) → (Fin δ → Fin 2) := fun j a => if (a : ℕ) < j then 0 else 1
  have hT : (fun I : Fin δ → Fin 2 ↦ ∏ a, x a (I a)) ∘ f =
      fun j : Fin (δ + 1) => φ ^ (j : ℕ) := by
    ext j
    have hj := j.isLt
    have e1 : ∀ a : Fin δ, x a (f j a) = if (a : ℕ) < j then φ else 1 := by
      intro a
      simp only [x, f]
      split_ifs <;> rfl
    simp only [Function.comp_apply, e1]
    rw [Fin.prod_univ_eq_prod_range (fun a => if a < (j : ℕ) then φ else 1) δ, Finset.prod_ite,
      Finset.prod_const, Finset.prod_const_one, mul_one]
    have hf : (Finset.range δ).filter (fun a => a < (j : ℕ)) = Finset.range j := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hf, Finset.card_range]
  have h1 := logHeight_comp_le f (fun I : Fin δ → Fin 2 ↦ ∏ a, x a (I a))
  rw [hT, logHeight_fun_prod_eq hx] at h1
  simpa [x, logHeight₁_eq_logHeight] using h1

theorem logHeightLeTotalWeight_10 {K : Type*} [Field K] [AdmissibleAbsValues K] (d δ : ℕ)
    (hd : 1 ≤ d) (A : Fin (d + 1) × Fin (δ + 1) → K) (φ y : K)
    (hr : ∑ j : Fin (δ + 1), A (Fin.last d, j) * φ ^ (j : ℕ) ≠ 0)
    (h : ∑ i : Fin (d + 1), (∑ j : Fin (δ + 1), A (i, j) * φ ^ (j : ℕ)) * y ^ (i : ℕ) = 0) :
    logHeight₁ y ≤ (totalWeight K : ℝ) * Real.log d + (totalWeight K : ℝ) * Real.log (δ + 1) +
      ∑ ijImpl, logHeight₁ (A ijImpl) + δ * logHeight₁ φ := by
  let r : Fin (d + 1) → K := fun i => ∑ j : Fin (δ + 1), A (i, j) * φ ^ (j : ℕ)
  have houseInProof_8 := UnlikelyIntersections.HeightInequalities.ISupNonnegNonemptySubtypeTheory.heightLeRange d hd r hr y h
  have hDPos : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have h1 : logHeight₁ y ≤ Real.log ((d : ℝ) ^ totalWeight K * mulHeight r) :=
    Real.log_le_log (mulHeight₁_pos _) houseInProof_8
  rw [Real.log_mul (pow_ne_zero _ hDPos) (mulHeight_ne_zero r), Real.log_pow,
    ← logHeight_eq_log_mulHeight] at h1
  have h2 : logHeight r ≤ totalWeight K * Real.log (Nat.card (Fin (δ + 1))) + logHeight A +
      logHeight (fun j : Fin (δ + 1) => φ ^ (j : ℕ)) :=
    logHeight_linearMap_apply_le A (fun j : Fin (δ + 1) => φ ^ (j : ℕ))
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.cast_add, Nat.cast_one] at h2
  have h3 := logHeightBound_100 A
  have h4 := logHeightLeFinrank_13 δ φ
  linarith

end

end UnlikelyIntersections.HeightInequalities.MultisetProdMemIffExistsMemEvalTheory

namespace UnlikelyIntersections.HeightInequalities.MultisetProdMemIffExistsMemEvalTheory

open IntermediateField Polynomial Height

noncomputable section

theorem polynomialIdentity_18 (φ y : ℂ) (G : Polynomial (Polynomial ℂ)) :
    Polynomial.evalEval φ y G = (G.map (Polynomial.evalRingHom φ)).eval y := by
  induction G using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.evalEval_add, hp, hq, Polynomial.map_add, Polynomial.eval_add]
  | monomial n a => simp [Polynomial.evalEval]

theorem maxSynthPendingDepthInProof_14 : UnlikelyIntersections.HeightInequalities.PolynomialIsAlgebraicCondition := by
  intro G δ halg hdegImpl
  classical
  refine ⟨Real.log ((G.natDegree : ℝ) + 1) + Real.log ((δ : ℝ) + 1) +
    ∑ i ∈ Finset.range (G.natDegree + 1), ∑ j ∈ Finset.range (δ + 1),
      IsogenyEstimates.affineHeightImpl ((G.coeff i).coeff j), ?_⟩
  intro φ y hφ oneLeExpExp hNeInProof
  set f := G.map (Polynomial.evalRingHom φ) with hf
  have hcoefImpl : ∀ i, f.coeff i = ∑ j ∈ Finset.range (δ + 1), (G.coeff i).coeff j * φ ^ j := by
    intro i
    rw [hf, Polynomial.coeff_map, Polynomial.coe_evalRingHom,
      Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hdegImpl i))]
  have hfy : f.eval y = 0 := by rw [← polynomialIdentity_18]; exact oneLeExpExp
  have hfdegImpl : f.natDegree ≤ G.natDegree := Polynomial.natDegree_map_le
  have hd : 1 ≤ f.natDegree := by
    by_contra h0
    have h00Impl : f.natDegree = 0 := by omega
    have hC := Polynomial.eq_C_of_natDegree_eq_zero h00Impl
    rw [hC, Polynomial.eval_C] at hfy
    apply hNeInProof
    rw [hC, hfy, map_zero]
  have hQuotIdentity : ∀ L : IntermediateField ℚ ℂ, φ ∈ L →
      (∀ i, i ≤ G.natDegree → ∀ j, j ≤ δ → (G.coeff i).coeff j ∈ L) → ∀ n, f.coeff n ∈ L := by
    intro L algebraMapCoordBlowupChartRing hGLeSize n
    by_cases hn : n ≤ G.natDegree
    · rw [hcoefImpl]
      exact sum_mem fun j hj => mul_mem (hGLeSize n hn j (by
        have := Finset.mem_range.mp hj; omega)) (pow_mem algebraMapCoordBlowupChartRing _)
    · rw [hf, Polynomial.coeff_map, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
      exact zero_mem _
  let T : Finset ℂ := insert φ ((Finset.range (G.natDegree + 1) ×ˢ Finset.range (δ + 1)).image
    (fun ijImpl : ℕ × ℕ => (G.coeff ijImpl.1).coeff ijImpl.2))
  have hIsAlgebraicEqBy_27 : ∀ z ∈ T, IsAlgebraic ℚ z := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hφ
    · obtain ⟨ijImpl, _, rfl⟩ := Finset.mem_image.mp hz
      exact halg _ _
  have hIsDedekindDomainIff : ∀ L : IntermediateField ℚ ℂ, (∀ z ∈ T, z ∈ L) →
      ∀ i, i ≤ G.natDegree → ∀ j, j ≤ δ → (G.coeff i).coeff j ∈ L := by
    intro L hL i hi j hj
    have hij : ((i, j) : ℕ × ℕ) ∈ Finset.range (G.natDegree + 1) ×ˢ Finset.range (δ + 1) :=
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
    exact hL _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem (fun ijImpl : ℕ × ℕ => (G.coeff ijImpl.1).coeff ijImpl.2) hij))
  obtain ⟨subfieldInProof_4, hF0, hm0⟩ := UnlikelyIntersections.HeightInequalities.ISupNonnegNonemptySubtypeTheory.finiteDimensionalMembership_2 T hIsAlgebraicEqBy_27
  have hIsAlgebraicEqBy : IsAlgebraic ℚ y := by
    have : Algebra.IsAlgebraic ℚ subfieldInProof_4 := Algebra.IsAlgebraic.of_finite ℚ subfieldInProof_4
    have hlift : f ∈ Polynomial.lifts (algebraMap subfieldInProof_4 ℂ) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro n
      exact ⟨⟨f.coeff n, hQuotIdentity subfieldInProof_4 (hm0 φ (Finset.mem_insert_self _ _)) (hIsDedekindDomainIff subfieldInProof_4 hm0) n⟩, rfl⟩
    obtain ⟨g, hg⟩ := (Polynomial.mem_lifts f).mp hlift
    have hg0 : g ≠ 0 := by
      rintro rfl
      apply hNeInProof
      rw [← hg, Polynomial.map_zero]
    have algebraMapSubscheme : IsAlgebraic subfieldInProof_4 y :=
      ⟨g, hg0, by rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hg, hfy]⟩
    exact IsAlgebraic.restrictScalars ℚ algebraMapSubscheme
  obtain ⟨F, hF, hm⟩ := UnlikelyIntersections.HeightInequalities.ISupNonnegNonemptySubtypeTheory.finiteDimensionalMembership_2 (insert y T) (by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hIsAlgebraicEqBy
    · exact hIsAlgebraicEqBy_27 z hz)
  have : NumberField F := {}
  have hMulLeT : ∀ z ∈ T, z ∈ F := fun z hz => hm z (Finset.mem_insert_of_mem hz)
  have constantHImpl := hIsDedekindDomainIff F hMulLeT
  set d := f.natDegree with hdd
  have hA1 : ∀ i : Fin (d + 1), (i : ℕ) ≤ G.natDegree := fun i => by
    have := i.isLt
    omega
  have hA2 : ∀ j : Fin (δ + 1), (j : ℕ) ≤ δ := fun j => Nat.lt_succ_iff.mp j.isLt
  let A : Fin (d + 1) × Fin (δ + 1) → F := fun ijImpl =>
    ⟨(G.coeff ijImpl.1).coeff ijImpl.2, constantHImpl _ (hA1 ijImpl.1) _ (hA2 ijImpl.2)⟩
  let φ' : F := ⟨φ, hMulLeT φ (Finset.mem_insert_self _ _)⟩
  let y' : F := ⟨y, hm y (Finset.mem_insert_self _ _)⟩
  have mulLeAdd : ∀ i : Fin (d + 1),
      algebraMap F ℂ (∑ j : Fin (δ + 1), A (i, j) * φ' ^ (j : ℕ)) = f.coeff i := by
    intro i
    rw [map_sum, hcoefImpl, ← Fin.sum_univ_eq_sum_range (fun j => (G.coeff i).coeff j * φ ^ j)]
    simp only [map_mul, map_pow]
    rfl
  have hr : ∑ j : Fin (δ + 1), A (Fin.last d, j) * φ' ^ (j : ℕ) ≠ 0 := by
    intro h0
    have h1 := mulLeAdd (Fin.last d)
    rw [h0, map_zero, Fin.val_last] at h1
    exact hNeInProof (Polynomial.leadingCoeff_eq_zero.mp h1.symm)
  have hsum : ∑ i : Fin (d + 1), (∑ j : Fin (δ + 1), A (i, j) * φ' ^ (j : ℕ)) * y' ^ (i : ℕ) = 0 := by
    apply (algebraMap F ℂ).injective
    rw [map_sum, map_zero]
    simp only [map_mul, map_pow, mulLeAdd]
    rw [Polynomial.eval_eq_sum_range, ← Fin.sum_univ_eq_sum_range] at hfy
    exact hfy
  have hL := logHeightLeTotalWeight_10 d δ hd A φ' y' hr hsum
  rw [UnlikelyIntersections.HeightInequalities.ISupNonnegNonemptySubtypeTheory.heightEqFinrank_6 F] at hL
  have hn := UnlikelyIntersections.HeightInequalities.ISupNonnegNonemptySubtypeTheory.finrankStrictBound_3 F
  set n : ℝ := (Module.finrank ℚ F : ℝ) with natDegreeInProof_33
  have hy : IsogenyEstimates.affineHeightImpl y = logHeight₁ y' / n := UnlikelyIntersections.HeightInequalities.ISupNonnegNonemptySubtypeTheory.affineHeightEqHeight_2 F y'
  have hAevalIdentity_29 : IsogenyEstimates.affineHeightImpl φ = logHeight₁ φ' / n := UnlikelyIntersections.HeightInequalities.ISupNonnegNonemptySubtypeTheory.affineHeightEqHeight_2 F φ'
  have coeffInProof_56 : ∀ ijImpl, IsogenyEstimates.affineHeightImpl ((G.coeff ijImpl.1).coeff ijImpl.2) = logHeight₁ (A ijImpl) / n :=
    fun ijImpl => UnlikelyIntersections.HeightInequalities.ISupNonnegNonemptySubtypeTheory.affineHeightEqHeight_2 F (A ijImpl)
  have key : IsogenyEstimates.affineHeightImpl y ≤ Real.log d + Real.log (δ + 1) +
      ∑ ijImpl : Fin (d + 1) × Fin (δ + 1), IsogenyEstimates.affineHeightImpl ((G.coeff ijImpl.1).coeff ijImpl.2) + δ * IsogenyEstimates.affineHeightImpl φ := by
    rw [hy, hAevalIdentity_29, Finset.sum_congr rfl (fun ijImpl _ => coeffInProof_56 ijImpl), ← Finset.sum_div]
    have e1 := div_le_div_of_nonneg_right hL hn.le
    have e2 : (n * Real.log d + n * Real.log (δ + 1) + ∑ ijImpl, logHeight₁ (A ijImpl) +
        δ * logHeight₁ φ') / n = Real.log d + Real.log (δ + 1) + (∑ ijImpl, logHeight₁ (A ijImpl)) / n +
        δ * (logHeight₁ φ' / n) := by
      rw [add_div, add_div, add_div, mul_div_cancel_left₀ _ hn.ne',
        mul_div_cancel_left₀ _ hn.ne', mul_div_assoc]
    linarith
  have hLogEqBy : Real.log d ≤ Real.log ((G.natDegree : ℝ) + 1) := by
    apply Real.log_le_log (by exact_mod_cast (by omega : 0 < d))
    have : (d : ℝ) ≤ G.natDegree := by exact_mod_cast hfdegImpl
    linarith
  have hSumLeN : ∑ ijImpl : Fin (d + 1) × Fin (δ + 1), IsogenyEstimates.affineHeightImpl ((G.coeff ijImpl.1).coeff ijImpl.2) ≤
      ∑ i ∈ Finset.range (G.natDegree + 1), ∑ j ∈ Finset.range (δ + 1),
        IsogenyEstimates.affineHeightImpl ((G.coeff i).coeff j) := by
    have inner : ∀ i : ℕ, ∑ j : Fin (δ + 1), IsogenyEstimates.affineHeightImpl ((G.coeff i).coeff j) =
        ∑ j ∈ Finset.range (δ + 1), IsogenyEstimates.affineHeightImpl ((G.coeff i).coeff j) :=
      fun i => Fin.sum_univ_eq_sum_range (fun j => IsogenyEstimates.affineHeightImpl ((G.coeff i).coeff j)) (δ + 1)
    rw [Fintype.sum_prod_type]
    dsimp only
    simp only [inner]
    rw [Fin.sum_univ_eq_sum_range
      (fun i => ∑ j ∈ Finset.range (δ + 1), IsogenyEstimates.affineHeightImpl ((G.coeff i).coeff j)) (d + 1)]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro i hi
      simp only [Finset.mem_range] at hi ⊢
      omega
    · intro i _ _
      exact Finset.sum_nonneg fun j _ => UnlikelyIntersections.HeightInequalities.ISupNonnegNonemptySubtypeTheory.affineHeightNonneg _ (halg _ _)
  linarith

end

end UnlikelyIntersections.HeightInequalities.MultisetProdMemIffExistsMemEvalTheory

namespace UnlikelyIntersections.HeightInequalities.MultisetProdMemIffExistsMemEvalTheory

open UnlikelyIntersections

noncomputable section

theorem isAlgebraicAlgebraMap (z : JInvariantUnlikelyIntersections.AlgebraicNumbersImpl) : IsAlgebraic ℚ (algebraMap JInvariantUnlikelyIntersections.AlgebraicNumbersImpl ℂ z) :=
  mem_algebraicClosure_iff.1 z.2

theorem pMembership_32 {n k : ℕ} (p : Ideal (MvPolynomialAlgebraicNumbersCarrier n k)) (P : Fin n ⊕ Fin k → ℂ) (hP : P ∈ algebraicNumbersMvPolynomial p) :
    P ∈ mvPolynomialAeval_5 p := by
  obtain ⟨Q, hQ, -, rfl⟩ := hP
  intro F hF
  have h1 : MvPolynomial.aeval (fun v => algebraMap JInvariantUnlikelyIntersections.AlgebraicNumbersImpl ℂ (Q v)) F =
      algebraMap JInvariantUnlikelyIntersections.AlgebraicNumbersImpl ℂ (MvPolynomial.eval Q F) := by
    rw [MvPolynomial.aeval_def]
    show _ = algebraMap JInvariantUnlikelyIntersections.AlgebraicNumbersImpl ℂ (MvPolynomial.eval₂ (RingHom.id _) Q F)
    rw [MvPolynomial.eval₂_comp_left]
    rfl
  rw [h1, hQ F hF, map_zero]

theorem isAlgebraicInProof_126 {n k : ℕ} (p : Ideal (MvPolynomialAlgebraicNumbersCarrier n k)) (P : Fin n ⊕ Fin k → ℂ) (hP : P ∈ algebraicNumbersMvPolynomial p)
    (w : Fin n ⊕ Fin k) : IsAlgebraic ℚ (P w) := by
  obtain ⟨Q, -, -, rfl⟩ := hP
  exact isAlgebraicAlgebraMap (Q w)

theorem polynomialNotMemP {n k : ℕ} (p : Ideal (MvPolynomialAlgebraicNumbersCarrier n k)) (hp : p.IsPrime) (v : Fin n ⊕ Fin k)
    (hvImpl : v ∈ setoidSmul p) (w : Polynomial JInvariantUnlikelyIntersections.AlgebraicNumbersImpl) (hw : w ≠ 0) :
    Polynomial.aeval (MvPolynomial.X v : MvPolynomialAlgebraicNumbersCarrier n k) w ∉ p := by
  have hv' : ∀ a : JInvariantUnlikelyIntersections.AlgebraicNumbersImpl, (MvPolynomial.X v - MvPolynomial.C a : MvPolynomialAlgebraicNumbersCarrier n k) ∉ p := hvImpl
  intro hSubalgebraEqLog
  rw [(IsAlgClosed.splits w).eq_prod_roots, map_mul, map_multiset_prod, Multiset.map_map] at hSubalgebraEqLog
  rcases hp.mem_or_mem hSubalgebraEqLog with h | h
  · apply hp.ne_top
    refine p.eq_top_of_isUnit_mem h ?_
    rw [Polynomial.aeval_C]
    exact (isUnit_iff_ne_zero.2 (Polynomial.leadingCoeff_ne_zero.2 hw)).map _
  · obtain ⟨q, hq, hqQ⟩ := (hp.multiset_prod_mem_iff_exists_mem _).1 h
    obtain ⟨r, -, rfl⟩ := Multiset.mem_map.1 hq
    exact hv' r (by simpa using hqQ)

def polynomialAlgebraicNumbers_2 (finsuppStrictBound : Polynomial JInvariantUnlikelyIntersections.AlgebraicNumbersImpl) (EvalEvalCondition : Polynomial (Polynomial JInvariantUnlikelyIntersections.AlgebraicNumbersImpl)) :
    Polynomial (Polynomial JInvariantUnlikelyIntersections.AlgebraicNumbersImpl) :=
  Polynomial.C finsuppStrictBound - Polynomial.X * EvalEvalCondition

theorem affineHeightBound_17 (evalEvalInProof_14 : TorsionValuationSubringCondition) (logHeightInProof_10 : IdealMvPolynomialCondition) (h5 : PolynomialIsAlgebraicCondition) {n k : ℕ} (p : Ideal (MvPolynomialAlgebraicNumbersCarrier n k)) (hp : IsPrimeRingKrullDimCondition p)
    (v : Fin n ⊕ Fin k) (hvImpl : v ∈ setoidSmul p) (w : Fin n ⊕ Fin k) :
    ∃ (δ : ℕ) (C : ℝ) (E : Set (Fin n ⊕ Fin k → ℂ)), E.Finite ∧
      ∀ P ∈ algebraicNumbersMvPolynomial p, P ∉ E → IsogenyEstimates.affineHeightImpl (P w) ≤ δ * IsogenyEstimates.affineHeightImpl (P v) + C := by
  classical
  by_cases hw : (MvPolynomial.X w : MvPolynomialAlgebraicNumbersCarrier n k) ∈ p
  · refine ⟨0, IsogenyEstimates.affineHeightImpl (0 : ℂ), ∅, Set.finite_empty, fun P hP _ => ?_⟩
    have h0 : P w = 0 := by
      have := pMembership_32 p P hP _ hw
      simpa using this
    rw [h0]
    simp
  · obtain ⟨finsuppStrictBound, EvalEvalCondition, hw0, hG⟩ := evalEvalInProof_14 n k p hp v hvImpl (MvPolynomial.X w) hw
    let H : Polynomial (Polynomial ℂ) :=
      (polynomialAlgebraicNumbers_2 finsuppStrictBound EvalEvalCondition).map (Polynomial.mapRingHom (algebraMap JInvariantUnlikelyIntersections.AlgebraicNumbersImpl ℂ))
    let δ := H.support.sup fun i => (H.coeff i).natDegree
    have halg : ∀ i j : ℕ, IsAlgebraic ℚ ((H.coeff i).coeff j) := by
      intro i j
      simp only [H, Polynomial.coeff_map, Polynomial.coe_mapRingHom]
      exact isAlgebraicAlgebraMap _
    have hdegImpl : ∀ i : ℕ, (H.coeff i).natDegree ≤ δ := by
      intro i
      by_cases hi : i ∈ H.support
      · exact Finset.le_sup (f := fun i => (H.coeff i).natDegree) hi
      · rw [Polynomial.notMem_support_iff.mp hi]
        simp
    obtain ⟨C, hC⟩ := h5 H δ halg hdegImpl
    have hF := polynomialNotMemP p hp.1 v hvImpl finsuppStrictBound hw0
    refine ⟨δ, C, {P | P ∈ mvPolynomialAeval_5 p ∧ MvPolynomial.aeval P
      (Polynomial.aeval (MvPolynomial.X v : MvPolynomialAlgebraicNumbersCarrier n k) finsuppStrictBound) = 0}, (logHeightInProof_10 n k p hp _ hF).1, ?_⟩
    intro P hP hpreimageSub
    have hPG := pMembership_32 p P hP
    have hwv : Polynomial.aeval (P v) finsuppStrictBound ≠ 0 := by
      intro h0
      apply hpreimageSub
      refine ⟨hPG, ?_⟩
      rw [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
      exact h0
    have hrel := hPG _ hG
    rw [UnlikelyIntersections.HeightInequalities.KrullDimLEOneIffOfNoZeroDivisorsTheory.mvPolynomialEqPolynomial_13, MvPolynomial.aeval_X] at hrel
    have oneLeExpExp : Polynomial.evalEval (P v) (P w) H = 0 := by
      simp only [H]
      rw [UnlikelyIntersections.HeightInequalities.KrullDimLEOneIffOfNoZeroDivisorsTheory.polynomialEqEval_15]
      simp only [polynomialAlgebraicNumbers_2, Polynomial.eval₂_sub, Polynomial.eval₂_C, Polynomial.eval₂_mul,
        Polynomial.eval₂_X, Polynomial.coe_eval₂RingHom]
      rw [← Polynomial.aeval_def]
      exact hrel
    have hNeInProof : H.map (Polynomial.evalRingHom (P v)) ≠ 0 := by
      intro h0
      have h1 := congrArg (fun q => q.coeff 0) h0
      simp only [H, polynomialAlgebraicNumbers_2, Polynomial.coeff_map, Polynomial.coeff_zero, Polynomial.coe_mapRingHom,
        Polynomial.coe_evalRingHom, Polynomial.coeff_sub, Polynomial.coeff_C_zero,
        Polynomial.coeff_X_mul_zero, sub_zero, Polynomial.eval_map] at h1
      apply hwv
      rw [Polynomial.aeval_def]
      exact h1
    exact hC (P v) (P w) (isAlgebraicInProof_126 p P hP v) oneLeExpExp hNeInProof

theorem sumNonnegAddNonneg (evalEvalInProof_14 : TorsionValuationSubringCondition) (logHeightInProof_10 : IdealMvPolynomialCondition) (h5 : PolynomialIsAlgebraicCondition) : UnlikelyIntersections.HeightInequalities.CharZeroIsAlgClosedCondition_2 := by
  intro n k p hp v hvImpl
  classical
  choose δ C E hE hb using fun w => affineHeightBound_17 evalEvalInProof_14 logHeightInProof_10 h5 p hp v hvImpl w
  have hS : 0 ≤ ∑ w, ((δ w : ℝ) + |C w|) :=
    Finset.sum_nonneg fun w _ => add_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
  refine ⟨∑ w, ((δ w : ℝ) + |C w|) + 1, ⋃ w, E w, by linarith, Set.finite_iUnion hE, ?_⟩
  intro P hP hpreimageSub w
  have hMvPolynomialEqZero_2 : P ∉ E w := fun h => hpreimageSub (Set.mem_iUnion.mpr ⟨w, h⟩)
  have h1 := hb w P hP hMvPolynomialEqZero_2
  have h0 : 0 ≤ IsogenyEstimates.affineHeightImpl (P v) := UnlikelyIntersections.HeightInequalities.ISupNonnegNonemptySubtypeTheory.affineHeightNonneg _ (isAlgebraicInProof_126 p P hP v)
  have hle : (δ w : ℝ) + |C w| ≤ ∑ w, ((δ w : ℝ) + |C w|) :=
    Finset.single_le_sum (f := fun w => (δ w : ℝ) + |C w|)
      (fun w _ => add_nonneg (Nat.cast_nonneg _) (abs_nonneg _)) (Finset.mem_univ w)
  have hCwImpl := le_abs_self (C w)
  have e1 := mul_nonneg (sub_nonneg.mpr hle) (by linarith : (0 : ℝ) ≤ IsogenyEstimates.affineHeightImpl (P v) + 1)
  have e2 := mul_nonneg (abs_nonneg (C w)) h0
  have e3Impl : (0 : ℝ) ≤ δ w := Nat.cast_nonneg _
  nlinarith

end

end UnlikelyIntersections.HeightInequalities.MultisetProdMemIffExistsMemEvalTheory

namespace UnlikelyIntersections.HeightInequalities.MultisetProdMemIffExistsMemEvalTheory

theorem polynomialEval_6 : UnlikelyIntersections.HeightInequalities.CharZeroIsAlgClosedCondition_2 := sumNonnegAddNonneg UnlikelyIntersections.HeightInequalities.KrullDimLEOneIffOfNoZeroDivisorsTheory.polynomialEval_12 UnlikelyIntersections.HeightInequalities.KrullDimLEOneIffOfNoZeroDivisorsTheory.polynomialEval_9 maxSynthPendingDepthInProof_14

end UnlikelyIntersections.HeightInequalities.MultisetProdMemIffExistsMemEvalTheory

namespace UnlikelyIntersections.HeightInequalities.MultisetProdMemIffExistsMemEvalTheory

open Polynomial

noncomputable section

theorem isAlgebraicIffAlgebraicClosure (z : ℂ) : IsAlgebraic ℚ z ↔ z ∈ algebraicClosure ℚ ℂ :=
  mem_algebraicClosure_iff.symm

theorem affineHeightEqZero_3 : IsogenyEstimates.affineHeightImpl (1 : ℂ) = 0 := by
  have h := UnlikelyIntersections.HeightInequalities.ISupNonnegNonemptySubtypeTheory.affineHeightIdentity_8 (1 : ℂ) 0 isAlgebraic_one
  simpa using h

theorem affineHeightBound_10 (u : ℂ) (j : ℕ) (hu : IsAlgebraic ℚ u) : IsogenyEstimates.affineHeightImpl (u ^ j) ≤ j * IsogenyEstimates.affineHeightImpl u := by
  have h := UnlikelyIntersections.HeightInequalities.ISupNonnegNonemptySubtypeTheory.affineHeightIdentity_8 u (j : ℤ) hu
  rw [zpow_natCast] at h
  rw [h]
  simp

theorem affineHeightBound_11 (s : Multiset ℂ) (hs : ∀ z ∈ s, IsAlgebraic ℚ z) :
    IsogenyEstimates.affineHeightImpl s.prod ≤ (s.map IsogenyEstimates.affineHeightImpl).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [affineHeightEqZero_3]
  | cons a s ih =>
    have ha := hs a (Multiset.mem_cons_self a s)
    have hs' : ∀ z ∈ s, IsAlgebraic ℚ z := fun z hz => hs z (Multiset.mem_cons_of_mem hz)
    have hp : IsAlgebraic ℚ s.prod := by
      rw [isAlgebraicIffAlgebraicClosure]
      exact multiset_prod_mem s fun z hz => (isAlgebraicIffAlgebraicClosure z).1 (hs' z hz)
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons]
    have := UnlikelyIntersections.HeightInequalities.ISupNonnegNonemptySubtypeTheory.affineHeightBound_2 a s.prod ha hp
    linarith [ih hs']

theorem affineHeightLeAdd_3 (a : ℕ) : IsogenyEstimates.affineHeightImpl (a : ℂ) ≤ (a : ℝ) + 1 := by
  have h1 := UnlikelyIntersections.HeightInequalities.ISupNonnegNonemptySubtypeTheory.affineHeightEqHeight_4 (a : ℚ)
  have h2 := UnlikelyIntersections.HeightInequalities.ISupNonnegNonemptySubtypeTheory.logHeightLeFinrank_6 (a : ℤ) (a + 1) (by simp) (by omega)
  have e1 : (((a : ℚ)) : ℂ) = (a : ℂ) := Rat.cast_natCast a
  have e2 : ((a : ℤ) : ℚ) = (a : ℚ) := Int.cast_natCast a
  rw [e1] at h1
  rw [e2] at h2
  rw [h1]
  have h3 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < ((a + 1 : ℕ) : ℝ))
  push_cast at h2 h3
  linarith

theorem detLeCard_4 {m : ℕ} (M : Matrix (Fin m) (Fin m) (Polynomial ℂ)) (D : ℕ)
    (h : ∀ i j, (M i j).natDegree ≤ D) : M.det.natDegree ≤ m * D := by
  rw [Matrix.det_apply]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro σ _
  rw [Units.smul_def, zsmul_eq_mul]
  refine natDegree_mul_le.trans ?_
  rw [natDegree_intCast, zero_add]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc ∑ i, (M (σ i) i).natDegree ≤ ∑ _i : Fin m, D := Finset.sum_le_sum fun i _ => h _ _
    _ = m * D := by simp

theorem polynomialLeNatDegree_2 (f g : Polynomial (Polynomial ℂ)) (D : ℕ)
    (hf : ∀ i, (f.coeff i).natDegree ≤ D) (hg : ∀ i, (g.coeff i).natDegree ≤ D) :
    (Polynomial.resultant f g).natDegree ≤ (f.natDegree + g.natDegree) * D := by
  unfold Polynomial.resultant
  apply detLeCard_4
  intro i j
  simp only [Polynomial.sylvester, Matrix.of_apply]
  induction j using Fin.addCases with
  | left j₁ =>
    simp only [Fin.addCases_left]
    split_ifs
    · exact hg _
    · simp
  | right j₁ =>
    simp only [Fin.addCases_right]
    split_ifs
    · exact hf _
    · simp

theorem polynomialEqEvalRingHom (Φ G : Polynomial (Polynomial ℂ)) (hΦ : Φ.Monic) (a : ℂ) :
    (Polynomial.resultant Φ G).eval a =
      ((Φ.map (evalRingHom a)).roots.map fun y => evalEval a y G).prod := by
  have hm : (Φ.map (evalRingHom a)).natDegree = Φ.natDegree := hΦ.natDegree_map _
  have h1 : (evalRingHom a) (Polynomial.resultant Φ G Φ.natDegree G.natDegree) =
      Polynomial.resultant (Φ.map (evalRingHom a)) (G.map (evalRingHom a)) Φ.natDegree
        G.natDegree := (Polynomial.resultant_map_map Φ G Φ.natDegree G.natDegree _).symm
  rw [← coe_evalRingHom, h1]
  conv_lhs => rw [← hm]
  rw [Polynomial.resultant_eq_prod_eval _ _ _ natDegree_map_le (IsAlgClosed.splits _),
    (hΦ.map _).leadingCoeff, one_pow, one_mul]
  congr 1
  apply Multiset.map_congr rfl
  intro y _
  exact (polynomialIdentity_18 a y G).symm

theorem evalRingHomIffEvalEval (Φ : Polynomial (Polynomial ℂ)) (hΦ : Φ.Monic) (a y : ℂ) :
    y ∈ (Φ.map (evalRingHom a)).roots ↔ evalEval a y Φ = 0 := by
  rw [Polynomial.mem_roots (hΦ.map _).ne_zero, Polynomial.IsRoot.def, polynomialIdentity_18]

theorem polynomialEqZero_31 (Φ G : Polynomial (Polynomial ℂ)) (hΦ : Φ.Monic) (x y : ℂ)
    (h1 : evalEval x y Φ = 0) (h2 : evalEval x y G = 0) :
    (Polynomial.resultant Φ G).eval x = 0 := by
  rw [polynomialEqEvalRingHom Φ G hΦ]
  apply Multiset.prod_eq_zero
  exact Multiset.mem_map.mpr ⟨y, (evalRingHomIffEvalEval Φ hΦ x y).mpr h1, h2⟩

theorem evalEvalIdentity_6 (Φ G : Polynomial (Polynomial ℂ)) (hΦ : Φ.Monic)
    (h0 : Polynomial.resultant Φ G = 0) (a : ℂ) :
    ∃ y : ℂ, evalEval a y Φ = 0 ∧ evalEval a y G = 0 := by
  have h := polynomialEqEvalRingHom Φ G hΦ a
  rw [h0, eval_zero] at h
  obtain ⟨y, hy, hy0⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h.symm)
  exact ⟨y, (evalRingHomIffEvalEval Φ hΦ a y).mp hy, hy0⟩

theorem polynomialNeZero_24 (N : ℕ) (hN : 2 ≤ N) (Φ : Polynomial (Polynomial ℂ)) (hΦ : Φ.Monic)
    (hiff : ∀ x y : ℂ, evalEval x y Φ = 0 ↔ JInvariantUnlikelyIntersections.DiscriminantCondition N x y) :
    Polynomial.resultant Φ (Polynomial.X - Polynomial.C Polynomial.X) ≠ 0 := by
  intro h0
  have hallImpl : ∀ a : ℂ, JInvariantUnlikelyIntersections.DiscriminantCondition N a a := by
    intro a
    obtain ⟨y, h1, h2⟩ := evalEvalIdentity_6 Φ _ hΦ h0 a
    have hy : y = a := by
      simp only [evalEval_sub, evalEval_X, evalEval_C, eval_X] at h2
      exact sub_eq_zero.mp h2
    rw [hy] at h1
    exact (hiff a a).mp h1
  have hfin := JInvariantUnlikelyIntersections.C.polynomialEval_7 N hN
  have : {x : ℂ | JInvariantUnlikelyIntersections.DiscriminantCondition N x x} = Set.univ := Set.eq_univ_of_forall hallImpl
  rw [this] at hfin
  exact Set.infinite_univ hfin

end

end UnlikelyIntersections.HeightInequalities.MultisetProdMemIffExistsMemEvalTheory

namespace UnlikelyIntersections.HeightInequalities.MultisetProdMemIffExistsMemEvalTheory

open Polynomial

noncomputable section

theorem isAlgebraicLeLog (G : Polynomial (Polynomial ℂ)) (δ : ℕ)
    (halg : ∀ i j : ℕ, IsAlgebraic ℚ ((G.coeff i).coeff j)) (hdegImpl : ∀ i, (G.coeff i).natDegree ≤ δ)
    (a y : ℂ) (ha : IsAlgebraic ℚ a) (hy : IsAlgebraic ℚ y) :
    IsAlgebraic ℚ (evalEval a y G) ∧
    IsogenyEstimates.affineHeightImpl (evalEval a y G) ≤ Real.log ((G.natDegree : ℝ) + 1) +
      ((G.natDegree : ℝ) + 1) * Real.log ((δ : ℝ) + 1) +
      (∑ l ∈ Finset.range (G.natDegree + 1), ∑ j ∈ Finset.range (δ + 1),
        IsogenyEstimates.affineHeightImpl ((G.coeff l).coeff j)) +
      ((G.natDegree : ℝ) + 1) * ((δ : ℝ) + 1) * (δ * IsogenyEstimates.affineHeightImpl a + G.natDegree * IsogenyEstimates.affineHeightImpl y) := by
  classical
  set n := G.natDegree with hn
  have hIsAlgebraicIdentity_27 : ∀ l j : ℕ, IsAlgebraic ℚ ((G.coeff l).coeff j * a ^ j * y ^ l) := fun l j =>
    (isAlgebraicIffAlgebraicClosure _).2 (mul_mem (mul_mem ((isAlgebraicIffAlgebraicClosure _).1 (halg l j)) (pow_mem ((isAlgebraicIffAlgebraicClosure _).1 ha) _))
      (pow_mem ((isAlgebraicIffAlgebraicClosure _).1 hy) _))
  have hIsAlgebraic : ∀ l : ℕ, IsAlgebraic ℚ
      (∑ j ∈ Finset.range (δ + 1), (G.coeff l).coeff j * a ^ j * y ^ l) := fun l =>
    (isAlgebraicIffAlgebraicClosure _).2 (sum_mem fun j _ => (isAlgebraicIffAlgebraicClosure _).1 (hIsAlgebraicIdentity_27 l j))
  have heq : evalEval a y G = ∑ l ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (δ + 1),
      (G.coeff l).coeff j * a ^ j * y ^ l := by
    rw [polynomialIdentity_18, eval_eq_sum_range' (Nat.lt_succ_of_le natDegree_map_le)]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [coeff_map, coe_evalRingHom, eval_eq_sum_range' (Nat.lt_succ_of_le (hdegImpl l)),
      Finset.sum_mul]
  have ha0 := UnlikelyIntersections.HeightInequalities.ISupNonnegNonemptySubtypeTheory.affineHeightNonneg a ha
  have hy0 := UnlikelyIntersections.HeightInequalities.ISupNonnegNonemptySubtypeTheory.affineHeightNonneg y hy
  refine ⟨heq ▸ (isAlgebraicIffAlgebraicClosure _).2 (sum_mem fun l _ => (isAlgebraicIffAlgebraicClosure _).1 (hIsAlgebraic l)), ?_⟩
  rw [heq]
  have h1 := UnlikelyIntersections.HeightInequalities.ISupNonnegNonemptySubtypeTheory.affineHeightLeLog_3 (Finset.range (n + 1)) _ (fun l _ => hIsAlgebraic l)
  have h2 : ∀ l ∈ Finset.range (n + 1),
      IsogenyEstimates.affineHeightImpl (∑ j ∈ Finset.range (δ + 1), (G.coeff l).coeff j * a ^ j * y ^ l) ≤
        Real.log ((δ : ℝ) + 1) + ∑ j ∈ Finset.range (δ + 1),
          (IsogenyEstimates.affineHeightImpl ((G.coeff l).coeff j) + (δ * IsogenyEstimates.affineHeightImpl a + n * IsogenyEstimates.affineHeightImpl y)) := by
    intro l hl
    have h3 := UnlikelyIntersections.HeightInequalities.ISupNonnegNonemptySubtypeTheory.affineHeightLeLog_3 (Finset.range (δ + 1)) _ (fun j _ => hIsAlgebraicIdentity_27 l j)
    rw [Finset.card_range] at h3
    push_cast at h3
    refine h3.trans (add_le_add le_rfl (Finset.sum_le_sum fun j hj => ?_))
    have hl' : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have hj' : j ≤ δ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have e1 := UnlikelyIntersections.HeightInequalities.ISupNonnegNonemptySubtypeTheory.affineHeightBound_2 ((G.coeff l).coeff j * a ^ j) (y ^ l)
      ((isAlgebraicIffAlgebraicClosure _).2 (mul_mem ((isAlgebraicIffAlgebraicClosure _).1 (halg l j)) (pow_mem ((isAlgebraicIffAlgebraicClosure _).1 ha) j)))
      ((isAlgebraicIffAlgebraicClosure _).2 (pow_mem ((isAlgebraicIffAlgebraicClosure _).1 hy) l))
    have e2 := UnlikelyIntersections.HeightInequalities.ISupNonnegNonemptySubtypeTheory.affineHeightBound_2 ((G.coeff l).coeff j) (a ^ j) (halg l j)
      ((isAlgebraicIffAlgebraicClosure _).2 (pow_mem ((isAlgebraicIffAlgebraicClosure _).1 ha) j))
    have e3Impl := affineHeightBound_10 a j ha
    have e4 := affineHeightBound_10 y l hy
    have e5 : (j : ℝ) * IsogenyEstimates.affineHeightImpl a ≤ δ * IsogenyEstimates.affineHeightImpl a :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hj') ha0
    have e6 : (l : ℝ) * IsogenyEstimates.affineHeightImpl y ≤ n * IsogenyEstimates.affineHeightImpl y :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hl') hy0
    linarith
  rw [Finset.card_range] at h1
  push_cast at h1
  have h4 := Finset.sum_le_sum h2
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h4
  push_cast at h4
  nlinarith [h1, h4]

end

end UnlikelyIntersections.HeightInequalities.MultisetProdMemIffExistsMemEvalTheory

namespace UnlikelyIntersections.HeightInequalities.MultisetProdMemIffExistsMemEvalTheory

open Polynomial

noncomputable section

theorem isAlgebraicLeAffineHeight (G : Polynomial (Polynomial ℂ))
    (halg : ∀ i j : ℕ, IsAlgebraic ℚ ((G.coeff i).coeff j)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a z : ℂ, IsAlgebraic ℚ a → IsAlgebraic ℚ z →
      IsAlgebraic ℚ (evalEval a z G) ∧ IsogenyEstimates.affineHeightImpl (evalEval a z G) ≤ K * (1 + IsogenyEstimates.affineHeightImpl a + IsogenyEstimates.affineHeightImpl z) := by
  classical
  obtain ⟨δ, hdegImpl⟩ : ∃ δ : ℕ, ∀ i, (G.coeff i).natDegree ≤ δ :=
    ⟨G.support.sup fun i => (G.coeff i).natDegree, fun i => by
      by_cases hi : i ∈ G.support
      · exact Finset.le_sup (f := fun i => (G.coeff i).natDegree) hi
      · rw [Polynomial.notMem_support_iff.mp hi]
        simp⟩
  have hRangeNonneg : 0 ≤ ∑ l ∈ Finset.range (G.natDegree + 1), ∑ j ∈ Finset.range (δ + 1),
      IsogenyEstimates.affineHeightImpl ((G.coeff l).coeff j) :=
    Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun j _ =>
      UnlikelyIntersections.HeightInequalities.ISupNonnegNonemptySubtypeTheory.affineHeightNonneg _ (halg l j)
  have hn0Impl : (0 : ℝ) ≤ G.natDegree := Nat.cast_nonneg _
  have hValueNonneg : (0 : ℝ) ≤ δ := Nat.cast_nonneg _
  have hl1Impl : 0 ≤ Real.log ((G.natDegree : ℝ) + 1) := Real.log_nonneg (by linarith)
  have hl2Impl : 0 ≤ Real.log ((δ : ℝ) + 1) := Real.log_nonneg (by linarith)
  have hP : (0 : ℝ) ≤ ((G.natDegree : ℝ) + 1) * ((δ : ℝ) + 1) := by positivity
  have hX : 0 ≤ Real.log ((G.natDegree : ℝ) + 1) + ((G.natDegree : ℝ) + 1) * Real.log ((δ : ℝ) + 1) +
      ∑ l ∈ Finset.range (G.natDegree + 1), ∑ j ∈ Finset.range (δ + 1),
        IsogenyEstimates.affineHeightImpl ((G.coeff l).coeff j) := by
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ (G.natDegree : ℝ) + 1) hl2Impl
    linarith
  refine ⟨Real.log ((G.natDegree : ℝ) + 1) + ((G.natDegree : ℝ) + 1) * Real.log ((δ : ℝ) + 1) +
      (∑ l ∈ Finset.range (G.natDegree + 1), ∑ j ∈ Finset.range (δ + 1),
        IsogenyEstimates.affineHeightImpl ((G.coeff l).coeff j)) +
      ((G.natDegree : ℝ) + 1) * ((δ : ℝ) + 1) * ((δ : ℝ) + G.natDegree),
    add_nonneg hX (mul_nonneg hP (by linarith)), ?_⟩
  intro a z ha hz
  obtain ⟨h1, h2⟩ := isAlgebraicLeLog G δ halg hdegImpl a z ha hz
  refine ⟨h1, h2.trans ?_⟩
  have ha0 := UnlikelyIntersections.HeightInequalities.ISupNonnegNonemptySubtypeTheory.affineHeightNonneg a ha
  have hz0Impl := UnlikelyIntersections.HeightInequalities.ISupNonnegNonemptySubtypeTheory.affineHeightNonneg z hz
  have s1 := le_mul_of_one_le_right hX (by linarith : (1 : ℝ) ≤ 1 + IsogenyEstimates.affineHeightImpl a + IsogenyEstimates.affineHeightImpl z)
  have s2 : (δ : ℝ) * IsogenyEstimates.affineHeightImpl a + G.natDegree * IsogenyEstimates.affineHeightImpl z ≤
      ((δ : ℝ) + G.natDegree) * (1 + IsogenyEstimates.affineHeightImpl a + IsogenyEstimates.affineHeightImpl z) := by
    linarith [mul_nonneg hValueNonneg hz0Impl, mul_nonneg hn0Impl ha0]
  have s3Impl := mul_le_mul_of_nonneg_left s2 hP
  linarith [s1, s3Impl]

theorem affineHeightLePow_4 (C2Impl : ℝ) (submoduleMatrix_8 : 0 < C2Impl)
    (hH2 : ∀ (N : ℕ) (x y : ℂ), JInvariantUnlikelyIntersections.DiscriminantCondition N x y → IsAlgebraic ℚ x →
      IsogenyEstimates.affineHeightImpl y ≤ C2Impl * (IsogenyEstimates.affineHeightImpl x + Real.log (N : ℝ) + 1))
    (G : Polynomial (Polynomial ℂ)) (halg : ∀ i j : ℕ, IsAlgebraic ℚ ((G.coeff i).coeff j)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (Φ : Polynomial (Polynomial ℂ)), 1 ≤ N → Φ.Monic →
      Φ.natDegree ≤ N ^ 4 → (∀ i : ℕ, (Φ.coeff i).natDegree ≤ N ^ 4) →
      (∀ x y : ℂ, evalEval x y Φ = 0 ↔ JInvariantUnlikelyIntersections.DiscriminantCondition N x y) → Polynomial.resultant Φ G ≠ 0 →
      ∀ x y : ℂ, JInvariantUnlikelyIntersections.DiscriminantCondition N x y → evalEval x y G = 0 → IsogenyEstimates.affineHeightImpl x ≤ C * (N : ℝ) ^ 40 := by
  classical
  obtain ⟨submoduleResidueField, hClosureMembership, hlag⟩ := UnlikelyIntersections.HeightInequalities.injOnRange
  obtain ⟨δ, hdegImpl⟩ : ∃ δ : ℕ, ∀ i, (G.coeff i).natDegree ≤ δ :=
    ⟨G.support.sup fun i => (G.coeff i).natDegree, fun i => by
      by_cases hi : i ∈ G.support
      · exact Finset.le_sup (f := fun i => (G.coeff i).natDegree) hi
      · rw [Polynomial.notMem_support_iff.mp hi]
        simp⟩
  obtain ⟨K, hK0, aevalPderiv_5⟩ := isAlgebraicLeAffineHeight G halg
  obtain ⟨c0, hc0⟩ : ∃ c0 : ℝ, c0 = (1 + (G.natDegree : ℝ)) * (1 + (δ : ℝ)) := ⟨_, rfl⟩
  have hC0NeDivNeZero : 0 ≤ c0 := by rw [hc0]; positivity
  obtain ⟨A0Impl, hA0Impl⟩ : ∃ A0Impl : ℝ, A0Impl = K * (2 + 3 * C2Impl) + 1 := ⟨_, rfl⟩
  have hMvPolynomialDistinct_9 : 0 < A0Impl := by
    have := mul_nonneg hK0 (by linarith : (0 : ℝ) ≤ 2 + 3 * C2Impl)
    linarith
  refine ⟨submoduleResidueField * A0Impl * (c0 + 1) ^ 5 + (c0 + 1), by positivity, ?_⟩
  intro N Φ hN hΦ hNatDegreeLeG coeffInProof_58 hiff hR x y hxy hG
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have extInProof : (1 : ℝ) ≤ (N : ℝ) ^ 4 := one_le_pow₀ hN1
  obtain ⟨e, he⟩ : ∃ e : ℕ, e = (Φ.natDegree + G.natDegree) * max (N ^ 4) δ := ⟨_, rfl⟩
  have hDegreeLeMul : (Polynomial.resultant Φ G).natDegree ≤ e := by
    rw [he]
    exact polynomialLeNatDegree_2 Φ G _ (fun i => (coeffInProof_58 i).trans (le_max_left _ _))
      (fun i => (hdegImpl i).trans (le_max_right _ _))
  have hm : (Φ.natDegree : ℝ) ≤ (N : ℝ) ^ 4 := by exact_mod_cast hNatDegreeLeG
  have hE : (e : ℝ) ≤ c0 * ((N : ℝ) ^ 4) ^ 2 := by
    have hD : max (N ^ 4) δ ≤ N ^ 4 + δ := max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
    have hD' : ((max (N ^ 4) δ : ℕ) : ℝ) ≤ (N : ℝ) ^ 4 + δ := by exact_mod_cast hD
    have h1 : (e : ℝ) = ((Φ.natDegree : ℝ) + G.natDegree) * ((max (N ^ 4) δ : ℕ) : ℝ) := by
      rw [he]
      push_cast
      ring
    have hn0Impl : (0 : ℝ) ≤ G.natDegree := Nat.cast_nonneg _
    have hValueNonneg : (0 : ℝ) ≤ δ := Nat.cast_nonneg _
    have a1 : (Φ.natDegree : ℝ) + G.natDegree ≤ (1 + G.natDegree) * (N : ℝ) ^ 4 := by
      have := mul_le_mul_of_nonneg_left extInProof hn0Impl
      linarith
    have a2 : ((max (N ^ 4) δ : ℕ) : ℝ) ≤ (1 + δ) * (N : ℝ) ^ 4 := by
      have := mul_le_mul_of_nonneg_left extInProof hValueNonneg
      linarith
    rw [h1, hc0]
    calc ((Φ.natDegree : ℝ) + G.natDegree) * ((max (N ^ 4) δ : ℕ) : ℝ)
        ≤ ((1 + G.natDegree) * (N : ℝ) ^ 4) * ((1 + δ) * (N : ℝ) ^ 4) :=
          mul_le_mul a1 a2 (Nat.cast_nonneg _) (by positivity)
      _ = (1 + (G.natDegree : ℝ)) * (1 + (δ : ℝ)) * ((N : ℝ) ^ 4) ^ 2 := by ring
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = (N : ℝ) ^ 4 *
      (K * (1 + ((e : ℝ) + 1) + C2Impl * (((e : ℝ) + 1) + N + 1))) := ⟨_, rfl⟩
  have hb0Impl : 0 ≤ K * (1 + ((e : ℝ) + 1) + C2Impl * (((e : ℝ) + 1) + N + 1)) := by
    apply mul_nonneg hK0
    have : 0 ≤ C2Impl * (((e : ℝ) + 1) + N + 1) := mul_nonneg submoduleMatrix_8.le (by positivity)
    have : (0 : ℝ) ≤ e := Nat.cast_nonneg _
    linarith
  have hB0 : 0 ≤ B := by rw [hB]; exact mul_nonneg (by positivity) hb0Impl
  have hvalImpl : ∀ a : ℕ, a ≤ e → IsAlgebraic ℚ ((Polynomial.resultant Φ G).eval (a : ℂ)) ∧
      IsogenyEstimates.affineHeightImpl ((Polynomial.resultant Φ G).eval (a : ℂ)) ≤ B := by
    intro a hae
    have ha : IsAlgebraic ℚ (a : ℂ) := (isAlgebraicIffAlgebraicClosure _).2 (natCast_mem _ a)
    have ha1Impl : IsogenyEstimates.affineHeightImpl (a : ℂ) ≤ (e : ℝ) + 1 := by
      have h1 := affineHeightLeAdd_3 a
      have : (a : ℝ) ≤ e := by exact_mod_cast hae
      linarith
    have hLogBound_38 : Real.log (N : ℝ) ≤ N := by
      have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < N)
      linarith
    have oneLeExpExp : ∀ z ∈ (Φ.map (evalRingHom (a : ℂ))).roots, JInvariantUnlikelyIntersections.DiscriminantCondition N a z :=
      fun z hz => (hiff _ _).mp ((evalRingHomIffEvalEval Φ hΦ _ _).mp hz)
    have hIsAlgebraicIdentity_15 : ∀ z ∈ (Φ.map (evalRingHom (a : ℂ))).roots, IsAlgebraic ℚ z :=
      fun z hz => JInvariantUnlikelyIntersections.C.addGt_44 N _ _ (oneLeExpExp z hz) ha
    have hfac : ∀ z ∈ (Φ.map (evalRingHom (a : ℂ))).roots, IsAlgebraic ℚ (evalEval (a : ℂ) z G) ∧
        IsogenyEstimates.affineHeightImpl (evalEval (a : ℂ) z G) ≤
          K * (1 + ((e : ℝ) + 1) + C2Impl * (((e : ℝ) + 1) + N + 1)) := by
      intro z hz
      obtain ⟨h1, h2⟩ := aevalPderiv_5 _ _ ha (hIsAlgebraicIdentity_15 z hz)
      refine ⟨h1, h2.trans (mul_le_mul_of_nonneg_left ?_ hK0)⟩
      have hz' := hH2 N _ _ (oneLeExpExp z hz) ha
      have b2Impl : IsogenyEstimates.affineHeightImpl z ≤ C2Impl * (((e : ℝ) + 1) + N + 1) :=
        hz'.trans (mul_le_mul_of_nonneg_left (by linarith) submoduleMatrix_8.le)
      linarith
    rw [polynomialEqEvalRingHom Φ G hΦ]
    have hEvalRingHomRoots : ∀ w ∈ (Φ.map (evalRingHom (a : ℂ))).roots.map (fun z => evalEval (a : ℂ) z G),
        IsAlgebraic ℚ w := by
      intro w hw
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hw
      exact (hfac z hz).1
    refine ⟨(isAlgebraicIffAlgebraicClosure _).2 (multiset_prod_mem _ fun w hw => (isAlgebraicIffAlgebraicClosure w).1 (hEvalRingHomRoots w hw)), ?_⟩
    refine (affineHeightBound_11 _ hEvalRingHomRoots).trans ?_
    rw [Multiset.map_map]
    refine (Multiset.sum_le_card_nsmul _
      (K * (1 + ((e : ℝ) + 1) + C2Impl * (((e : ℝ) + 1) + N + 1))) ?_).trans ?_
    · intro w hw
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hw
      exact (hfac z hz).2
    · rw [Multiset.card_map, nsmul_eq_mul, hB]
      apply mul_le_mul_of_nonneg_right _ hb0Impl
      have h1 := Polynomial.card_roots' (Φ.map (evalRingHom (a : ℂ)))
      rw [hΦ.natDegree_map] at h1
      have h2 : (Multiset.card (Φ.map (evalRingHom (a : ℂ))).roots : ℝ) ≤ Φ.natDegree := by
        exact_mod_cast h1
      linarith
  have hcoefImpl := hlag e (Polynomial.resultant Φ G) B hDegreeLeMul hvalImpl
  have hx0 : (Polynomial.resultant Φ G).eval x = 0 :=
    polynomialEqZero_31 Φ G hΦ x y ((hiff x y).mpr hxy) hG
  have hx := UnlikelyIntersections.HeightInequalities.ISupNonnegNonemptySubtypeTheory.affineHeightLeRange _ hR (fun i => (hcoefImpl i).1) x hx0
  obtain ⟨toAffinePoint, hbc⟩ : ∃ toAffinePoint : ℝ, toAffinePoint = submoduleResidueField * ((e : ℝ) + 1) ^ 2 * (B + Real.log ((e : ℝ) + 2)) :=
    ⟨_, rfl⟩
  have hLogNonneg : 0 ≤ Real.log ((e : ℝ) + 2) := Real.log_nonneg (by
    have : (0 : ℝ) ≤ e := Nat.cast_nonneg _
    linarith)
  have hValuationDistinct_2 : 0 ≤ toAffinePoint := by
    rw [hbc]
    exact mul_nonneg (mul_nonneg hClosureMembership.le (by positivity)) (add_nonneg hB0 hLogNonneg)
  have hsum : ∑ i ∈ Finset.range ((Polynomial.resultant Φ G).natDegree + 1),
      IsogenyEstimates.affineHeightImpl ((Polynomial.resultant Φ G).coeff i) ≤ ((e : ℝ) + 1) * toAffinePoint := by
    refine (Finset.sum_le_card_nsmul _ _ toAffinePoint fun i _ => ?_).trans ?_
    · rw [hbc]; exact (hcoefImpl i).2
    · rw [Finset.card_range, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ hValuationDistinct_2
      have : ((Polynomial.resultant Φ G).natDegree : ℝ) ≤ e := by exact_mod_cast hDegreeLeMul
      push_cast
      linarith
  have hLogEqBy : Real.log ((Polynomial.resultant Φ G).natDegree : ℝ) ≤ e := by
    have h1 : ((Polynomial.resultant Φ G).natDegree : ℝ) ≤ e := by exact_mod_cast hDegreeLeMul
    rcases Nat.eq_zero_or_pos (Polynomial.resultant Φ G).natDegree with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero]
      exact Nat.cast_nonneg _
    · have := Real.log_le_sub_one_of_pos (by exact_mod_cast hpos :
        (0 : ℝ) < (Polynomial.resultant Φ G).natDegree)
      linarith
  have hxb : IsogenyEstimates.affineHeightImpl x ≤ ((e : ℝ) + 1) * toAffinePoint + e := by linarith
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = (c0 + 1) * ((N : ℝ) ^ 4) ^ 2 := ⟨_, rfl⟩
  have hU2Impl : (1 : ℝ) ≤ ((N : ℝ) ^ 4) ^ 2 := one_le_pow₀ extInProof
  have mvPowerSeriesPderiv_2 : ((N : ℝ) ^ 4) ^ 2 ≤ Q := by
    rw [hQ]
    exact le_mul_of_one_le_left (by positivity) (by linarith)
  have hLeTransIdentity_54 : 1 ≤ Q := hU2Impl.trans mvPowerSeriesPderiv_2
  have hE1 : (e : ℝ) + 1 ≤ Q := by
    rw [hQ]
    have : (c0 + 1) * ((N : ℝ) ^ 4) ^ 2 = c0 * ((N : ℝ) ^ 4) ^ 2 + ((N : ℝ) ^ 4) ^ 2 := by ring
    linarith
  have hAevalAevalIdentity : (N : ℝ) ^ 4 ≤ Q := by
    have : (N : ℝ) ^ 4 ≤ ((N : ℝ) ^ 4) ^ 2 := le_self_pow₀ extInProof (by norm_num)
    linarith
  have idealAbsNorm_17 : (N : ℝ) ≤ Q := by
    have : (N : ℝ) ≤ (N : ℝ) ^ 4 := by
      calc (N : ℝ) = (N : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (N : ℝ) ^ 4 := pow_le_pow_right₀ hN1 (by norm_num)
    linarith
  have hAddBound_19 : Q ≤ Q ^ 2 := le_self_pow₀ hLeTransIdentity_54 (by norm_num)
  have hIsCoprimeEqOfMulLeftRight : B ≤ K * (2 + 3 * C2Impl) * Q ^ 2 := by
    rw [hB]
    have i1Impl : 1 + ((e : ℝ) + 1) + C2Impl * (((e : ℝ) + 1) + N + 1) ≤ (2 + 3 * C2Impl) * Q := by
      have : C2Impl * (((e : ℝ) + 1) + N + 1) ≤ C2Impl * (3 * Q) :=
        mul_le_mul_of_nonneg_left (by linarith) submoduleMatrix_8.le
      have : (2 + 3 * C2Impl) * Q = 2 * Q + C2Impl * (3 * Q) := by ring
      linarith
    have i2Impl : K * (1 + ((e : ℝ) + 1) + C2Impl * (((e : ℝ) + 1) + N + 1)) ≤ K * ((2 + 3 * C2Impl) * Q) :=
      mul_le_mul_of_nonneg_left i1Impl hK0
    calc (N : ℝ) ^ 4 * (K * (1 + ((e : ℝ) + 1) + C2Impl * (((e : ℝ) + 1) + N + 1)))
        ≤ Q * (K * ((2 + 3 * C2Impl) * Q)) := mul_le_mul hAevalAevalIdentity i2Impl hb0Impl (by linarith)
      _ = K * (2 + 3 * C2Impl) * Q ^ 2 := by ring
  have hLogLePow_12 : Real.log ((e : ℝ) + 2) ≤ Q := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (e : ℝ) + 2)
    linarith
  have t1 : ((e : ℝ) + 1) ^ 2 ≤ Q ^ 2 := pow_le_pow_left₀ (by positivity) hE1 2
  have t2 : B + Real.log ((e : ℝ) + 2) ≤ A0Impl * Q ^ 2 := by
    rw [hA0Impl]
    have : (K * (2 + 3 * C2Impl) + 1) * Q ^ 2 = K * (2 + 3 * C2Impl) * Q ^ 2 + Q ^ 2 := by ring
    linarith
  have hPowEqBy_764 : toAffinePoint ≤ submoduleResidueField * (Q ^ 2 * (A0Impl * Q ^ 2)) := by
    rw [hbc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul t1 t2 (by positivity) (by positivity)) hClosureMembership.le
  have hfin : ((e : ℝ) + 1) * toAffinePoint + e ≤ Q * (submoduleResidueField * (Q ^ 2 * (A0Impl * Q ^ 2))) + Q := by
    have := mul_le_mul hE1 hPowEqBy_764 hValuationDistinct_2 (by linarith)
    linarith
  have hPowEqOneLePow_5 : Q * (submoduleResidueField * (Q ^ 2 * (A0Impl * Q ^ 2))) = submoduleResidueField * A0Impl * (c0 + 1) ^ 5 * (N : ℝ) ^ 40 := by
    rw [hQ]
    ring
  have hPowEqBy_756 : Q ≤ (c0 + 1) * (N : ℝ) ^ 40 := by
    rw [hQ]
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    calc ((N : ℝ) ^ 4) ^ 2 = (N : ℝ) ^ 8 := by ring
      _ ≤ (N : ℝ) ^ 40 := pow_le_pow_right₀ hN1 (by norm_num)
  rw [hPowEqOneLePow_5] at hfin
  have : (submoduleResidueField * A0Impl * (c0 + 1) ^ 5 + (c0 + 1)) * (N : ℝ) ^ 40 =
      submoduleResidueField * A0Impl * (c0 + 1) ^ 5 * (N : ℝ) ^ 40 + (c0 + 1) * (N : ℝ) ^ 40 := by ring
  linarith

end

end UnlikelyIntersections.HeightInequalities.MultisetProdMemIffExistsMemEvalTheory

namespace UnlikelyIntersections.HeightInequalities.MultisetProdMemIffExistsMemEvalTheory

open Polynomial UnlikelyIntersections

noncomputable section

def polynomialAlgebraicNumbers {n k : ℕ} (a b : Fin n ⊕ Fin k) : Polynomial (Polynomial JInvariantUnlikelyIntersections.AlgebraicNumbersImpl) →+* MvPolynomialAlgebraicNumbersCarrier n k :=
  Polynomial.eval₂RingHom
    (Polynomial.eval₂RingHom (algebraMap JInvariantUnlikelyIntersections.AlgebraicNumbersImpl (MvPolynomialAlgebraicNumbersCarrier n k)) (MvPolynomial.X a)) (MvPolynomial.X b)

theorem mvPolynomialEqEvalEval_2 {n k : ℕ} (a b : Fin n ⊕ Fin k) (P : Fin n ⊕ Fin k → ℂ)
    (Ψ : Polynomial (Polynomial JInvariantUnlikelyIntersections.AlgebraicNumbersImpl)) :
    MvPolynomial.aeval P (polynomialAlgebraicNumbers a b Ψ) = evalEval (P a) (P b) (JInvariantUnlikelyIntersections.C.polynomialInProof_11 JInvariantUnlikelyIntersections.AlgebraicNumbersImpl Ψ) := by
  simp only [JInvariantUnlikelyIntersections.C.polynomialInProof_11, Polynomial.coe_mapRingHom]
  rw [UnlikelyIntersections.HeightInequalities.KrullDimLEOneIffOfNoZeroDivisorsTheory.polynomialEqEval_15]
  have h := Polynomial.hom_eval₂ Ψ
    (Polynomial.eval₂RingHom (algebraMap JInvariantUnlikelyIntersections.AlgebraicNumbersImpl (MvPolynomialAlgebraicNumbersCarrier n k)) (MvPolynomial.X a))
    ((MvPolynomial.aeval P : MvPolynomialAlgebraicNumbersCarrier n k →ₐ[JInvariantUnlikelyIntersections.AlgebraicNumbersImpl] ℂ) : MvPolynomialAlgebraicNumbersCarrier n k →+* ℂ) (MvPolynomial.X b)
  simp only [RingHom.coe_coe] at h
  simp only [polynomialAlgebraicNumbers, Polynomial.coe_eval₂RingHom]
  rw [h, MvPolynomial.aeval_X]
  congr 1
  apply Polynomial.ringHom_ext
  · intro c
    simp
  · simp

theorem isAlgebraicPolynomial_3 (G : Polynomial (Polynomial JInvariantUnlikelyIntersections.AlgebraicNumbersImpl)) (i j : ℕ) :
    IsAlgebraic ℚ (((JInvariantUnlikelyIntersections.C.polynomialInProof_11 JInvariantUnlikelyIntersections.AlgebraicNumbersImpl G).coeff i).coeff j) := by
  simp only [JInvariantUnlikelyIntersections.C.polynomialInProof_11, Polynomial.coe_mapRingHom, Polynomial.coeff_map]
  exact isAlgebraicAlgebraMap _

theorem algebraMapIdentity_619 {n k : ℕ} (p : Ideal (MvPolynomialAlgebraicNumbersCarrier n k)) (v : Fin n ⊕ Fin k) (hvImpl : v ∉ setoidSmul p) :
    ∃ a : JInvariantUnlikelyIntersections.AlgebraicNumbersImpl, ∀ P ∈ algebraicNumbersMvPolynomial p, P v = algebraMap JInvariantUnlikelyIntersections.AlgebraicNumbersImpl ℂ a := by
  have hv' : ∃ a : JInvariantUnlikelyIntersections.AlgebraicNumbersImpl, (MvPolynomial.X v - MvPolynomial.C a : MvPolynomialAlgebraicNumbersCarrier n k) ∈ p := by
    by_contra hc
    push_neg at hc
    exact hvImpl hc
  obtain ⟨a, ha⟩ := hv'
  refine ⟨a, fun P hP => ?_⟩
  have h := pMembership_32 p P hP _ ha
  simp only [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C] at h
  exact sub_eq_zero.mp h

theorem irreducibleDistinct {n k : ℕ} (p : Ideal (MvPolynomialAlgebraicNumbersCarrier n k)) (hp : IsPrimeRingKrullDimCondition p)
    (a b : Fin n ⊕ Fin k) (ha : a ∈ setoidSmul p) (hb : b ∈ setoidSmul p) :
    ∃ G : Polynomial (Polynomial JInvariantUnlikelyIntersections.AlgebraicNumbersImpl), Irreducible G ∧ G.natDegree ≠ 0 ∧ polynomialAlgebraicNumbers a b G ∈ p := by
  classical
  have hpr : p.IsPrime := hp.1
  have hI : (Ideal.comap (polynomialAlgebraicNumbers a b) p).IsPrime := Ideal.comap_isPrime _ _
  have eqnsInProof_3 : (MvPolynomial.X b : MvPolynomialAlgebraicNumbersCarrier n k) ∉ p := by
    have hb' : ∀ c : JInvariantUnlikelyIntersections.AlgebraicNumbersImpl, (MvPolynomial.X b - MvPolynomial.C c : MvPolynomialAlgebraicNumbersCarrier n k) ∉ p := hb
    simpa using hb' 0
  obtain ⟨finsuppStrictBound, EvalEvalCondition, hw0, hG⟩ := UnlikelyIntersections.HeightInequalities.KrullDimLEOneIffOfNoZeroDivisorsTheory.polynomialEval_12 n k p hp a ha (MvPolynomial.X b) eqnsInProof_3
  have logHeightLeFinrank : polynomialAlgebraicNumbers a b (polynomialAlgebraicNumbers_2 finsuppStrictBound EvalEvalCondition) = Polynomial.aeval (MvPolynomial.X a : MvPolynomialAlgebraicNumbersCarrier n k) finsuppStrictBound -
      MvPolynomial.X b * evalEval (MvPolynomial.X a) (MvPolynomial.X b)
        (EvalEvalCondition.map (Polynomial.mapRingHom (algebraMap JInvariantUnlikelyIntersections.AlgebraicNumbersImpl (MvPolynomialAlgebraicNumbersCarrier n k)))) := by
    rw [UnlikelyIntersections.HeightInequalities.KrullDimLEOneIffOfNoZeroDivisorsTheory.polynomialEqEval_15]
    simp [polynomialAlgebraicNumbers, polynomialAlgebraicNumbers_2, Polynomial.aeval_def]
  have hrel : polynomialAlgebraicNumbers_2 finsuppStrictBound EvalEvalCondition ∈ Ideal.comap (polynomialAlgebraicNumbers a b) p := by
    rw [Ideal.mem_comap, logHeightLeFinrank]
    exact hG
  have hNeInProof : polynomialAlgebraicNumbers_2 finsuppStrictBound EvalEvalCondition ≠ 0 := by
    intro h0
    have h1 := congrArg (fun q => q.coeff 0) h0
    simp only [polynomialAlgebraicNumbers_2, Polynomial.coeff_sub, Polynomial.coeff_C_zero,
      Polynomial.coeff_X_mul_zero, sub_zero, Polynomial.coeff_zero] at h1
    exact hw0 h1
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hNeInProof
  have hprodImpl : (UniqueFactorizationMonoid.factors (polynomialAlgebraicNumbers_2 finsuppStrictBound EvalEvalCondition)).prod ∈
      Ideal.comap (polynomialAlgebraicNumbers a b) p := by
    have e : (UniqueFactorizationMonoid.factors (polynomialAlgebraicNumbers_2 finsuppStrictBound EvalEvalCondition)).prod =
        polynomialAlgebraicNumbers_2 finsuppStrictBound EvalEvalCondition * ↑u⁻¹ := (Units.eq_mul_inv_iff_mul_eq u).mpr hu
    rw [e]
    exact Ideal.mul_mem_right _ _ hrel
  obtain ⟨q, hq, evalRenameInProof⟩ := (hI.multiset_prod_mem_iff_exists_mem _).1 hprodImpl
  have hUniqueFactorizationMonoidIdentity_5 := UniqueFactorizationMonoid.irreducible_of_factor q hq
  refine ⟨q, hUniqueFactorizationMonoidIdentity_5, ?_, evalRenameInProof⟩
  intro hd
  have hC := Polynomial.eq_C_of_natDegree_eq_zero hd
  have hc0 : q.coeff 0 ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hC
    exact hUniqueFactorizationMonoidIdentity_5.ne_zero hC
  have hmem : polynomialAlgebraicNumbers a b (Polynomial.C (q.coeff 0)) ∈ p := by
    rw [← hC]
    exact evalRenameInProof
  have : polynomialAlgebraicNumbers a b (Polynomial.C (q.coeff 0)) = Polynomial.aeval (MvPolynomial.X a : MvPolynomialAlgebraicNumbersCarrier n k) (q.coeff 0) := by
    simp [polynomialAlgebraicNumbers, Polynomial.aeval_def]
  rw [this] at hmem
  exact polynomialNotMemP p hpr a ha _ hc0 hmem

theorem wNePolynomial_2 (G Ψ : Polynomial (Polynomial JInvariantUnlikelyIntersections.AlgebraicNumbersImpl)) (hG : Irreducible G)
    (hd : G.natDegree ≠ 0) (hnd : ¬ G ∣ Ψ) :
    ∃ (u v : Polynomial (Polynomial JInvariantUnlikelyIntersections.AlgebraicNumbersImpl)) (w : Polynomial JInvariantUnlikelyIntersections.AlgebraicNumbersImpl), w ≠ 0 ∧
      G * u + Ψ * v = Polynomial.C w := by
  obtain ⟨u, v, -, -, huv⟩ :=
    Polynomial.exists_mul_add_mul_eq_C_resultant G Ψ le_rfl le_rfl (Or.inl hd)
  refine ⟨u, v, _, ?_, huv⟩
  intro h0
  have hinj := IsFractionRing.injective (Polynomial JInvariantUnlikelyIntersections.AlgebraicNumbersImpl) (FractionRing (Polynomial JInvariantUnlikelyIntersections.AlgebraicNumbersImpl))
  have hprim := hG.isPrimitive hd
  have hIrreducibleIdentity_2 : Irreducible (G.map (algebraMap (Polynomial JInvariantUnlikelyIntersections.AlgebraicNumbersImpl)
      (FractionRing (Polynomial JInvariantUnlikelyIntersections.AlgebraicNumbersImpl)))) :=
    (hprim.irreducible_iff_irreducible_map_fraction_map
      (K := FractionRing (Polynomial JInvariantUnlikelyIntersections.AlgebraicNumbersImpl))).1 hG
  have hAlgebraMapDivisibility : ¬ (G.map (algebraMap (Polynomial JInvariantUnlikelyIntersections.AlgebraicNumbersImpl) (FractionRing (Polynomial JInvariantUnlikelyIntersections.AlgebraicNumbersImpl)))) ∣
      (Ψ.map (algebraMap (Polynomial JInvariantUnlikelyIntersections.AlgebraicNumbersImpl) (FractionRing (Polynomial JInvariantUnlikelyIntersections.AlgebraicNumbersImpl)))) :=
    fun h => hnd (hprim.dvd_of_fraction_map_dvd_fraction_map h)
  have hcop := (hIrreducibleIdentity_2.coprime_iff_not_dvd).2 hAlgebraMapDivisibility
  have hres := Polynomial.resultant_ne_zero _ _ hcop
  rw [Polynomial.natDegree_map_eq_of_injective hinj, Polynomial.natDegree_map_eq_of_injective hinj,
    Polynomial.resultant_map_map, h0, map_zero] at hres
  exact hres rfl

end

end UnlikelyIntersections.HeightInequalities.MultisetProdMemIffExistsMemEvalTheory

namespace UnlikelyIntersections.HeightInequalities.MultisetProdMemIffExistsMemEvalTheory

open Polynomial UnlikelyIntersections

noncomputable section

theorem polynomialNeZero_14 {n k : ℕ} (p : Ideal (MvPolynomialAlgebraicNumbersCarrier n k)) (evalEvalInProof_17 : IsCMInlCondition p) (i i' : Fin n)
    (hii : i ≠ i') (G : Polynomial (Polynomial JInvariantUnlikelyIntersections.AlgebraicNumbersImpl)) (hG : Irreducible G) (hd : G.natDegree ≠ 0)
    (inlInProof_58 : polynomialAlgebraicNumbers (Sum.inl i) (Sum.inl i') G ∈ p) (N : ℕ) (hN : 1 ≤ N)
    (Φ : Polynomial (Polynomial ℂ)) (hΦ : Φ.Monic)
    (hiff : ∀ x y : ℂ, evalEval x y Φ = 0 ↔ JInvariantUnlikelyIntersections.DiscriminantCondition N x y) :
    Polynomial.resultant Φ (JInvariantUnlikelyIntersections.C.polynomialInProof_11 JInvariantUnlikelyIntersections.AlgebraicNumbersImpl G) ≠ 0 := by
  intro h0
  obtain ⟨q, Ψ, hΨ⟩ := JInvariantUnlikelyIntersections.C.addGt_8 N hN
  obtain ⟨Q, hQ, hNatDegreeEqLeAntisymm⟩ := evalEvalInProof_17.2.1 i i' N hii
  have hj : ∃ j, evalEval (Q (Sum.inl i)) (Q (Sum.inl i')) (JInvariantUnlikelyIntersections.C.polynomialInProof_11 JInvariantUnlikelyIntersections.AlgebraicNumbersImpl (Ψ j)) ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact hNatDegreeEqLeAntisymm ((hΨ _ _).2 hc)
  obtain ⟨j, hj⟩ := hj
  have hnd : ¬ G ∣ Ψ j := by
    rintro ⟨c, hc⟩
    apply hj
    rw [← mvPolynomialEqEvalEval_2, hc, map_mul, map_mul, pMembership_32 p Q hQ _ inlInProof_58, zero_mul]
  obtain ⟨u, v, w, hw, huv⟩ := wNePolynomial_2 G (Ψ j) hG hd hnd
  have hallImpl : ∀ a : ℂ, (w.map (algebraMap JInvariantUnlikelyIntersections.AlgebraicNumbersImpl ℂ)).eval a = 0 := by
    intro a
    obtain ⟨y, h1, h2⟩ := evalEvalIdentity_6 Φ _ hΦ h0 a
    have hψ := (hΨ a y).mp ((hiff a y).mp h1) j
    have h3 : evalEval a y (JInvariantUnlikelyIntersections.C.polynomialInProof_11 JInvariantUnlikelyIntersections.AlgebraicNumbersImpl (G * u + Ψ j * v)) =
        evalEval a y (JInvariantUnlikelyIntersections.C.polynomialInProof_11 JInvariantUnlikelyIntersections.AlgebraicNumbersImpl (Polynomial.C w)) := by rw [huv]
    rw [map_add, map_mul, map_mul, evalEval_add, evalEval_mul, evalEval_mul, h2, hψ, zero_mul,
      zero_mul, add_zero] at h3
    have h4 : evalEval a y (JInvariantUnlikelyIntersections.C.polynomialInProof_11 JInvariantUnlikelyIntersections.AlgebraicNumbersImpl (Polynomial.C w)) =
        (w.map (algebraMap JInvariantUnlikelyIntersections.AlgebraicNumbersImpl ℂ)).eval a := by
      simp [JInvariantUnlikelyIntersections.C.polynomialInProof_11, Polynomial.evalEval_C]
    rw [← h4, ← h3]
  have hw0 : w.map (algebraMap JInvariantUnlikelyIntersections.AlgebraicNumbersImpl ℂ) = 0 :=
    Polynomial.funext (fun a => by rw [hallImpl a, eval_zero])
  exact hw ((Polynomial.map_eq_zero_iff (algebraMap JInvariantUnlikelyIntersections.AlgebraicNumbersImpl ℂ).injective).mp hw0)

theorem oneLeN {N : ℕ} {x y : ℂ} (h : JInvariantUnlikelyIntersections.DiscriminantCondition N x y) : 1 ≤ N := by
  rcases Nat.eq_zero_or_pos N with h0 | h0
  · subst h0
    exact absurd h (JInvariantUnlikelyIntersections.notImPosUpperHalfPlane x y)
  · exact h0

theorem logLePow_123 (N : ℕ) (hN : 1 ≤ N) (h0 : ℝ) (listHeightLog : 0 ≤ h0) :
    h0 + Real.log (N : ℝ) + 1 ≤ (h0 + 2) * (N : ℝ) ^ 40 := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have differentiableOnEqExp : Real.log (N : ℝ) ≤ N := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < N)
    linarith
  have hNN : (N : ℝ) ≤ (N : ℝ) ^ 40 := le_self_pow₀ hN1 (by norm_num)
  have h1 : (1 : ℝ) ≤ (N : ℝ) ^ 40 := one_le_pow₀ hN1
  have := le_mul_of_one_le_right listHeightLog h1
  linarith

theorem inlPos (h2 : IsAlgebraicAffineHeightCondition) {n k : ℕ} (p : Ideal (MvPolynomialAlgebraicNumbersCarrier n k)) (hp : IsPrimeRingKrullDimCondition p) (evalEvalInProof_17 : IsCMInlCondition p)
    (i i' : Fin n) :
    ∃ C : ℝ, 0 < C ∧ ∀ P ∈ algebraicNumbersMvPolynomial p, ∀ N : ℕ, JInvariantUnlikelyIntersections.ValuationSubmonoidCondition N (inlInProof_26 P) i i' →
      ∃ v : Fin n, (v = i ∨ v = i') ∧ Sum.inl v ∈ setoidSmul p ∧
        IsogenyEstimates.affineHeightImpl (P (Sum.inl v)) ≤ C * (N : ℝ) ^ 40 := by
  classical
  obtain ⟨C2Impl, submoduleMatrix_8, hH2⟩ := h2
  by_cases hii : i = i'
  · subst hii
    by_cases hi : Sum.inl i ∈ setoidSmul p
    · have differentiableAtInProof_33 : (Polynomial.X - Polynomial.C Polynomial.X : Polynomial (Polynomial ℂ)) =
          JInvariantUnlikelyIntersections.C.polynomialInProof_11 JInvariantUnlikelyIntersections.AlgebraicNumbersImpl (Polynomial.X - Polynomial.C Polynomial.X) := by
        simp [JInvariantUnlikelyIntersections.C.polynomialInProof_11]
      obtain ⟨C, hC, hkeyImpl⟩ := affineHeightLePow_4 C2Impl submoduleMatrix_8 hH2
        (Polynomial.X - Polynomial.C Polynomial.X) (by rw [differentiableAtInProof_33]; exact isAlgebraicPolynomial_3 _)
      refine ⟨C, hC, fun P hP N hrel => ⟨i, Or.inl rfl, hi, ?_⟩⟩
      obtain ⟨hmodImpl, hN2⟩ := hrel
      have hPowEqPowLePowRight_8 := hN2 rfl
      obtain ⟨m, Φ, hm, hmonImpl, hdegImpl, hcoefImpl, hiff⟩ :=
        UnlikelyIntersections.HeightInequalities.LeadingCoeffProdToConjActSmulTheory.polynomialNatDegree_2 N (by omega)
      exact hkeyImpl N Φ (by omega) hmonImpl (hdegImpl.trans hm) (fun j => (hcoefImpl j).trans hm) hiff
        (polynomialNeZero_24 N hPowEqPowLePowRight_8 Φ hmonImpl hiff) _ _ hmodImpl
        (by simp only [evalEval_sub, evalEval_X, evalEval_C, eval_X, inlInProof_26, sub_self])
    · obtain ⟨a, ha⟩ := algebraMapIdentity_619 p _ hi
      refine ⟨1, one_pos, fun P hP N hrel => ?_⟩
      exfalso
      obtain ⟨hmodImpl, hN2⟩ := hrel
      have hx : inlInProof_26 P i = algebraMap JInvariantUnlikelyIntersections.AlgebraicNumbersImpl ℂ a := ha P hP
      rw [hx] at hmodImpl
      have hcmImpl : JInvariantUnlikelyIntersections.IsCMImpl (algebraMap JInvariantUnlikelyIntersections.AlgebraicNumbersImpl ℂ a) := (JInvariantUnlikelyIntersections.J.hyNPos _).2 ⟨N, hN2 rfl, hmodImpl⟩
      obtain ⟨P', hP', hNeInProof⟩ := evalEvalInProof_17.1 i _ hcmImpl
      exact hNeInProof (ha P' hP')
  · by_cases hi : Sum.inl i ∈ setoidSmul p
    · by_cases hi' : Sum.inl i' ∈ setoidSmul p
      · obtain ⟨G, hG, hd, inlInProof_58⟩ := irreducibleDistinct p hp _ _ hi hi'
        obtain ⟨C, hC, hkeyImpl⟩ := affineHeightLePow_4 C2Impl submoduleMatrix_8 hH2 (JInvariantUnlikelyIntersections.C.polynomialInProof_11 JInvariantUnlikelyIntersections.AlgebraicNumbersImpl G) (isAlgebraicPolynomial_3 G)
        refine ⟨C, hC, fun P hP N hrel => ⟨i, Or.inl rfl, hi, ?_⟩⟩
        obtain ⟨hmodImpl, -⟩ := hrel
        have hN := oneLeN hmodImpl
        obtain ⟨m, Φ, hm, hmonImpl, hdegImpl, hcoefImpl, hiff⟩ := UnlikelyIntersections.HeightInequalities.LeadingCoeffProdToConjActSmulTheory.polynomialNatDegree_2 N hN
        have mvPolynomialEval_42 : evalEval (P (Sum.inl i)) (P (Sum.inl i')) (JInvariantUnlikelyIntersections.C.polynomialInProof_11 JInvariantUnlikelyIntersections.AlgebraicNumbersImpl G) = 0 := by
          rw [← mvPolynomialEqEvalEval_2]
          exact pMembership_32 p P hP _ inlInProof_58
        exact hkeyImpl N Φ hN hmonImpl (hdegImpl.trans hm) (fun j => (hcoefImpl j).trans hm) hiff
          (polynomialNeZero_14 p evalEvalInProof_17 i i' hii G hG hd inlInProof_58 N hN Φ hmonImpl hiff) _ _ hmodImpl mvPolynomialEval_42
      · obtain ⟨a', ha'⟩ := algebraMapIdentity_619 p _ hi'
        have h0 := UnlikelyIntersections.HeightInequalities.ISupNonnegNonemptySubtypeTheory.affineHeightNonneg _ (isAlgebraicAlgebraMap a')
        refine ⟨C2Impl * (IsogenyEstimates.affineHeightImpl (algebraMap JInvariantUnlikelyIntersections.AlgebraicNumbersImpl ℂ a') + 2), mul_pos submoduleMatrix_8 (by linarith),
          fun P hP N hrel => ⟨i, Or.inl rfl, hi, ?_⟩⟩
        obtain ⟨hmodImpl, -⟩ := hrel
        have hN := oneLeN hmodImpl
        have hsym := JInvariantUnlikelyIntersections.J.hyNPos_2 N _ _ hmodImpl
        have hx : inlInProof_26 P i' = algebraMap JInvariantUnlikelyIntersections.AlgebraicNumbersImpl ℂ a' := ha' P hP
        rw [hx] at hsym
        have hb := hH2 N _ _ hsym (isAlgebraicAlgebraMap a')
        have hl := logLePow_123 N hN _ h0
        calc IsogenyEstimates.affineHeightImpl (P (Sum.inl i)) ≤
            C2Impl * (IsogenyEstimates.affineHeightImpl (algebraMap JInvariantUnlikelyIntersections.AlgebraicNumbersImpl ℂ a') + Real.log (N : ℝ) + 1) := hb
          _ ≤ C2Impl * ((IsogenyEstimates.affineHeightImpl (algebraMap JInvariantUnlikelyIntersections.AlgebraicNumbersImpl ℂ a') + 2) * (N : ℝ) ^ 40) :=
            mul_le_mul_of_nonneg_left hl submoduleMatrix_8.le
          _ = C2Impl * (IsogenyEstimates.affineHeightImpl (algebraMap JInvariantUnlikelyIntersections.AlgebraicNumbersImpl ℂ a') + 2) * (N : ℝ) ^ 40 := by ring
    · obtain ⟨a, ha⟩ := algebraMapIdentity_619 p _ hi
      by_cases hi' : Sum.inl i' ∈ setoidSmul p
      · have h0 := UnlikelyIntersections.HeightInequalities.ISupNonnegNonemptySubtypeTheory.affineHeightNonneg _ (isAlgebraicAlgebraMap a)
        refine ⟨C2Impl * (IsogenyEstimates.affineHeightImpl (algebraMap JInvariantUnlikelyIntersections.AlgebraicNumbersImpl ℂ a) + 2), mul_pos submoduleMatrix_8 (by linarith),
          fun P hP N hrel => ⟨i', Or.inr rfl, hi', ?_⟩⟩
        obtain ⟨hmodImpl, -⟩ := hrel
        have hN := oneLeN hmodImpl
        have hx : inlInProof_26 P i = algebraMap JInvariantUnlikelyIntersections.AlgebraicNumbersImpl ℂ a := ha P hP
        rw [hx] at hmodImpl
        have hb := hH2 N _ _ hmodImpl (isAlgebraicAlgebraMap a)
        have hl := logLePow_123 N hN _ h0
        calc IsogenyEstimates.affineHeightImpl (P (Sum.inl i')) ≤
            C2Impl * (IsogenyEstimates.affineHeightImpl (algebraMap JInvariantUnlikelyIntersections.AlgebraicNumbersImpl ℂ a) + Real.log (N : ℝ) + 1) := hb
          _ ≤ C2Impl * ((IsogenyEstimates.affineHeightImpl (algebraMap JInvariantUnlikelyIntersections.AlgebraicNumbersImpl ℂ a) + 2) * (N : ℝ) ^ 40) :=
            mul_le_mul_of_nonneg_left hl submoduleMatrix_8.le
          _ = C2Impl * (IsogenyEstimates.affineHeightImpl (algebraMap JInvariantUnlikelyIntersections.AlgebraicNumbersImpl ℂ a) + 2) * (N : ℝ) ^ 40 := by ring
      · obtain ⟨a', ha'⟩ := algebraMapIdentity_619 p _ hi'
        refine ⟨1, one_pos, fun P hP N hrel => ?_⟩
        exfalso
        obtain ⟨hmodImpl, -⟩ := hrel
        obtain ⟨Q, hQ, hNatDegreeEqLeAntisymm⟩ := evalEvalInProof_17.2.1 i i' N hii
        apply hNatDegreeEqLeAntisymm
        have e1 : Q (Sum.inl i) = P (Sum.inl i) := (ha Q hQ).trans (ha P hP).symm
        have e2 : Q (Sum.inl i') = P (Sum.inl i') := (ha' Q hQ).trans (ha' P hP).symm
        rw [e1, e2]
        exact hmodImpl

theorem inlPosSumNonneg (h2 : IsAlgebraicAffineHeightCondition) : UnlikelyIntersections.HeightInequalities.H3Impl := by
  intro n k p hp evalEvalInProof_17
  classical
  choose C hC hb using fun ii : Fin n × Fin n => inlPos h2 p hp evalEvalInProof_17 ii.1 ii.2
  have hS : 0 ≤ ∑ ii, C ii := Finset.sum_nonneg fun ii _ => (hC ii).le
  refine ⟨∑ ii, C ii + 1, by linarith, fun P hP i i' N hrel => ?_⟩
  obtain ⟨v, hvImpl, hEvalEval_13, hh⟩ := hb (i, i') P hP N hrel
  refine ⟨v, hvImpl, hEvalEval_13, hh.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))⟩
  have := Finset.single_le_sum (f := C) (fun ii _ => (hC ii).le) (Finset.mem_univ (i, i'))
  linarith

end

end UnlikelyIntersections.HeightInequalities.MultisetProdMemIffExistsMemEvalTheory

namespace UnlikelyIntersections.HeightInequalities.MultisetProdMemIffExistsMemEvalTheory

theorem evalEvalInProof_9 : UnlikelyIntersections.HeightInequalities.H3Impl := inlPosSumNonneg UnlikelyIntersections.HeightInequalities.affineHeightLog

end UnlikelyIntersections.HeightInequalities.MultisetProdMemIffExistsMemEvalTheory
