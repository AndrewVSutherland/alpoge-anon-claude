import P.DiophantineApplications.PlaneOcticHeights.ExpInjWithZero
import P.DiophantineApplications.PlaneOcticHeights.ArithmeticCondition

noncomputable section

namespace Arithmetic.PlaneOctic

open NumberField IsDedekindDomain Height Module Arithmetic.LevelSeven Arithmetic.LevelSeven.Field Arithmetic.PadicValuationGraphs Arithmetic.TwoAdicEighthPowers

namespace notOrHc

section Basic
variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem finCasesInProof_10 {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i, P i := by
  intro i; fin_cases i <;> assumption

theorem isAlgebraicInProof_143 {t : L} {N : ℕ} (hN : 0 < N) (c : k) (h : t ^ N = algebraMap k L c) :
    IsAlgebraic k t :=
  IsAlgebraic.of_pow hN (h ▸ isAlgebraic_algebraMap c)

theorem isAlgebraicAlgebraMap_8 (c : k) {x : L} (h : IsAlgebraic k x) :
    IsAlgebraic k (algebraMap k L c * x) :=
  isAlgebraic_iff_isIntegral.mpr (isIntegral_algebraMap.mul (isAlgebraic_iff_isIntegral.mp h))

theorem notDivZeroIsAlgebraicZero {a : Fin 4 → L} {N : ℕ} (hN : 0 < N) (w : L)
    (h : ∀ i, ∃ c : k, a i ^ N = algebraMap k L c * w) : ¬ IsNonconstantTuple k a := by
  rintro ⟨i, j, hij⟩
  apply hij
  by_cases hj : a j = 0
  · rw [hj, div_zero]; exact isAlgebraic_zero
  obtain ⟨ci, hi⟩ := h i
  obtain ⟨cjImpl, hcj⟩ := h j
  have hNeInProof : algebraMap k L cjImpl * w ≠ 0 := hcj ▸ pow_ne_zero N hj
  have hw : w ≠ 0 := right_ne_zero_of_mul hNeInProof
  refine isAlgebraicInProof_143 hN (ci / cjImpl) ?_
  rw [div_pow, hi, hcj, map_div₀, mul_div_mul_right _ _ hw]

theorem mulDivMulCommMapDiv {a b : Fin 4 → L}
    (h : ∀ i, ∃ (i' : Fin 4) (κ : k), a i = algebraMap k L κ * b i') (ha : IsNonconstantTuple k a) :
    IsNonconstantTuple k b := by
  obtain ⟨i, j, hij⟩ := ha
  obtain ⟨i', injectiveInProof_276, hi⟩ := h i
  obtain ⟨j', hHcone_6, hj⟩ := h j
  refine ⟨i', j', fun hb => hij ?_⟩
  rw [hi, hj, mul_div_mul_comm, ← map_div₀]
  exact isAlgebraicAlgebraMap_8 _ hb

theorem hconeInProof_3 {a : Fin 4 → L} (σ : Equiv.Perm (Fin 4)) (ha : IsNonconstantTuple k a) :
    IsNonconstantTuple k (a ∘ σ) := by
  obtain ⟨i, j, hij⟩ := ha
  exact ⟨σ.symm i, σ.symm j, by simpa using hij⟩

theorem sumIff (a : Fin 4 → L) (σ : Equiv.Perm (Fin 4)) (x : Fin 4 → k) :
    x ∈ homogeneousZeroLocus k a ↔ x ∘ σ ∈ homogeneousZeroLocus k (a ∘ σ) := by
  unfold homogeneousZeroLocus
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hx n G hG hPolynomialEqZero_2
    have h1 := hx n (MvPolynomial.rename σ G) hG.rename_isHomogeneous
      (by rw [MvPolynomial.aeval_rename]; exact hPolynomialEqZero_2)
    rwa [MvPolynomial.eval_rename] at h1
  · intro hx n G hG hPolynomialEqZero_2
    have singleIdentity : (a ∘ σ) ∘ σ.symm = a := by funext i; simp
    have ex : (x ∘ σ) ∘ σ.symm = x := by funext i; simp
    have h1 := hx n (MvPolynomial.rename σ.symm G) hG.rename_isHomogeneous (by
      rw [MvPolynomial.aeval_rename, singleIdentity]; exact hPolynomialEqZero_2)
    rwa [MvPolynomial.eval_rename, ex] at h1

theorem mapSubMapMulGt {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (u : Fin 4 → R) :
    planeOctic (f ∘ u) = f (planeOctic u) := by
  simp only [planeOctic, octicQuartic, Function.comp_apply, map_sub, map_mul, map_add, map_pow, map_ofNat]

end Basic

theorem charZeroCharZeroOfInjectiveAlgebra_42 (hP : UnivGcdCondition_9) (h8Impl : CharZeroGenusCondition) {k L : Type} [Field k] [CharZero k]
    [IsAlgClosed k] [Field L] [Algebra k L] {N : ℕ} (hN : 7 ≤ N) (a : Fin 4 → L)
    (hc : IsCurveFunctionField k L) (hg : functionFieldGenus k L ≤ 1) (hm : IsNonconstantTuple k a) (hs : ∑ i, a i ^ N = 0)
    (h0 : a 0 = 0) : False := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  have inlInr : 0 < N := by omega
  have hz : (0 : L) ^ N = 0 := zero_pow inlInr.ne'
  rw [Fin.sum_univ_four, h0, hz, zero_add] at hs
  have K : ∀ (w : L) (c1 c2 c3Impl : k), a 1 ^ N = algebraMap k L c1 * w →
      a 2 ^ N = algebraMap k L c2 * w → a 3 ^ N = algebraMap k L c3Impl * w → False :=
    fun w c1 c2 c3Impl e1 e2 e3Impl => notDivZeroIsAlgebraicZero inlInr w
      (finCasesInProof_10 ⟨0, by simp [h0, hz]⟩ ⟨c1, e1⟩ ⟨c2, e2⟩ ⟨c3Impl, e3Impl⟩) hm
  by_cases h1 : a 1 = 0
  · exact K (a 2 ^ N) 0 1 (-1) (by simp [h1, hz]) (by simp)
      (by simp only [map_neg, map_one]; rw [h1, hz] at hs; linear_combination hs)
  by_cases h2 : a 2 = 0
  · exact K (a 1 ^ N) 1 0 (-1) (by simp) (by simp [h2, hz])
      (by simp only [map_neg, map_one]; rw [h2, hz] at hs; linear_combination hs)
  by_cases h3 : a 3 = 0
  · exact K (a 1 ^ N) 1 (-1) 0 (by simp)
      (by simp only [map_neg, map_one]; rw [h3, hz] at hs; linear_combination hs)
      (by simp [h3, hz])
  obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq (2 : k) inlInr
  obtain ⟨σ, hσ⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : k) inlInr
  have kInProof : ρ ≠ 0 := by rintro rfl; simp [zero_pow inlInr.ne'] at hρ
  obtain ⟨b, hb⟩ : ∃ b : Fin 4 → L,
      b = ![algebraMap k L ρ * a 1, algebraMap k L σ * a 1, a 2, a 3] := ⟨_, rfl⟩
  have b0Impl : b 0 = algebraMap k L ρ * a 1 := by simp [hb]
  have b1Impl : b 1 = algebraMap k L σ * a 1 := by simp [hb]
  have b2Impl : b 2 = a 2 := by simp [hb]
  have b3Impl : b 3 = a 3 := by simp [hb]
  have e0 : b 0 ^ N = 2 * a 1 ^ N := by rw [b0Impl, mul_pow, ← map_pow, hρ, map_ofNat]
  have e1 : b 1 ^ N = -a 1 ^ N := by rw [b1Impl, mul_pow, ← map_pow, hσ, map_neg, map_one]; ring
  have p1 : a 1 ^ N ≠ 0 := pow_ne_zero _ h1
  have K' : ∀ c2 c3Impl : k, a 2 ^ N = algebraMap k L c2 * a 1 ^ N →
      a 3 ^ N = algebraMap k L c3Impl * a 1 ^ N → False :=
    fun c2 c3Impl e2 e3Impl => K (a 1 ^ N) 1 c2 c3Impl (by simp) e2 e3Impl
  have hmb : IsNonconstantTuple k b := by
    refine mulDivMulCommMapDiv (a := a) (finCasesInProof_10 ⟨0, 0, by simp [h0]⟩ ⟨0, ρ⁻¹, ?_⟩
      ⟨2, 1, by simp [b2Impl]⟩ ⟨3, 1, by simp [b3Impl]⟩) hm
    rw [b0Impl, ← mul_assoc, ← map_mul, inv_mul_cancel₀ kInProof, map_one, one_mul]
  have lt : ∀ i j : Fin 4, i < j → b i ^ N + b j ^ N ≠ 0 := by
    intro i j hij hc
    fin_cases i <;> fin_cases j <;> simp at hij <;> simp only [Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, e0, e1, b2Impl, b3Impl] at hc
    · exact p1 (by linear_combination hc)
    · exact K' (-2) 1 (by simp only [map_neg, map_ofNat]; linear_combination hc)
        (by simp only [map_one]; linear_combination hs - hc)
    · exact K' 1 (-2) (by simp only [map_one]; linear_combination hs - hc)
        (by simp only [map_neg, map_ofNat]; linear_combination hc)
    · exact K' 1 (-2) (by simp only [map_one]; linear_combination hc)
        (by simp only [map_neg, map_ofNat]; linear_combination hs - hc)
    · exact K' (-2) 1 (by simp only [map_neg, map_ofNat]; linear_combination hs - hc)
        (by simp only [map_one]; linear_combination hc)
    · exact p1 (by linear_combination hs - hc)
  have hpr : IsNondegenerateZeroSum fun i => b i ^ N := by
    refine ⟨?_, fun i => pow_ne_zero _ ?_, fun i j hij => ?_⟩
    · simp only [Fin.sum_univ_four, e0, e1, b2Impl, b3Impl]; linear_combination hs
    · refine finCasesInProof_10 (P := fun i => b i ≠ 0) ?_ ?_ ?_ ?_ i
      · rw [b0Impl]; exact mul_ne_zero ((algebraMap k L).injective.ne kInProof |>.trans_eq (map_zero _))
          h1
      · rw [b1Impl]; refine mul_ne_zero ?_ h1
        rw [ne_eq, map_eq_zero]; rintro rfl; simp [zero_pow inlInr.ne'] at hσ
      · rwa [b2Impl]
      · rwa [b3Impl]
    · rcases lt_or_gt_of_ne hij with h | h
      · exact lt i j h
      · rw [add_comm]; exact lt j i h
  have hPowIdentity_36 := hP k L N b hN hc hg hmb hpr
  have htrImpl := (h8Impl k L N b hN hc hg hmb hpr.1 hPowIdentity_36).2 0 1 (by decide)
  apply htrImpl
  rw [b0Impl, b1Impl, mul_div_mul_right _ _ h1, ← map_div₀]
  exact isAlgebraic_algebraMap _


theorem matrixIdentity_3 {k L : Type} [Field k] [Field L] [Algebra k L] (hc : IsCurveFunctionField k L) {N : ℕ}
    (hN : 0 < N) {u v : L} (hvImpl : v ≠ 0) (h : u ^ N + v ^ N = 0) :
    ∃ ζ : k, ζ ^ N = -1 ∧ u = ζ • v := by
  have ht : (u / v) ^ N = algebraMap k L (-1) := by
    rw [div_pow, map_neg, map_one, div_eq_iff (pow_ne_zero _ hvImpl)]; linear_combination h
  obtain ⟨ζ, hζ⟩ := hc.2 _ (isAlgebraicInProof_143 hN (-1) ht)
  refine ⟨ζ, (algebraMap k L).injective ?_, ?_⟩
  · rw [map_pow, hζ, ht]
  · rw [Algebra.smul_def, hζ, div_mul_cancel₀ _ hvImpl]

theorem conjIdentityIdentity_26 : (∀ j, pairSwap j 0 = 0) ∧ pairSwap 0 1 = 1 ∧ pairSwap 1 1 = 2 ∧
    pairSwap 2 1 = 3 := by
  decide

theorem intermediateFieldGt (hP : UnivGcdCondition_9) (h8Impl : CharZeroGenusCondition) (ratFuncRatFunc : CharZeroIsAlgClosedCondition_78) (valuationCondition_92 : SubMatrixLowRelEqCases)
    (locInProof_62 : ConeCondition_12) (hqcImpl : CharZeroIsAlgClosedCondition_71) {k L : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Field L] [Algebra k L] {N : ℕ} (hN : 7 ≤ N) (a : Fin 4 → L) (hc : IsCurveFunctionField k L)
    (hg : functionFieldGenus k L ≤ 1) (hm : IsNonconstantTuple k a) (hs : ∑ i, a i ^ N = 0) :
    homogeneousZeroLocus k a ∈ (if N = 8 then fermatLines k N ∪ octicExtraCurves k else fermatLines k N) := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  have inlInr : 0 < N := by omega
  have hnz : ∀ i, a i ≠ 0 := by
    intro m hm0
    exact charZeroCharZeroOfInjectiveAlgebra_42 hP h8Impl hN (a ∘ Equiv.swap 0 m) hc hg (hconeInProof_3 _ hm)
      ((Equiv.sum_comp (Equiv.swap 0 m) (fun i => a i ^ N)).trans hs) (by simp [hm0])
  have line : ∀ j : Fin 3, (a ∘ pairSwap j) 0 ^ N + (a ∘ pairSwap j) 1 ^ N = 0 →
      homogeneousZeroLocus k a ∈ fermatLines k N := by
    intro j h01Impl
    have hsj : ∑ i, (a ∘ pairSwap j) i ^ N = 0 :=
      (Equiv.sum_comp (pairSwap j) (fun i => a i ^ N)).trans hs
    rw [Fin.sum_univ_four] at hsj
    obtain ⟨ζ, hζ, e0⟩ := matrixIdentity_3 hc inlInr (hnz _) h01Impl
    have h23 : (a ∘ pairSwap j) 2 ^ N + (a ∘ pairSwap j) 3 ^ N = 0 := by
      linear_combination hsj - h01Impl
    obtain ⟨η, hη, e2⟩ := matrixIdentity_3 hc inlInr (hnz _) h23
    have hcone := locInProof_62 k L ζ η (a ∘ pairSwap j) (hconeInProof_3 _ hm) ⟨e0, e2⟩
    exact ⟨j, ζ, η, hζ, hη, Set.ext fun x =>
      (sumIff a (pairSwap j) x).trans (Set.ext_iff.mp hcone (x ∘ pairSwap j))⟩
  by_cases hpr : IsNondegenerateZeroSum fun i => a i ^ N
  · have hPowIdentity_36 := hP k L N a hN hc hg hm hpr
    obtain ⟨rfl, -⟩ := h8Impl k L N a hN hc hg hm hs hPowIdentity_36
    have hY := ratFuncRatFunc (AlgebraicClosure L) (fun i => algebraMap L (AlgebraicClosure L) (a i ^ 8))
      (by have := congrArg (algebraMap L (AlgebraicClosure L)) hs; rwa [map_sum, map_zero] at this)
      (by
        obtain ⟨j, hj⟩ := hPowIdentity_36
        exact ⟨j, (mapSubMapMulGt (algebraMap L (AlgebraicClosure L))
          ((fun i => a i ^ 8) ∘ pairSwap j)).trans (by rw [hj, map_zero])⟩)
    obtain ⟨j, δ, β, γ, hδ, hβ, hγ, hq⟩ := valuationCondition_92 k L a hY
    have hcone := hqcImpl k L δ β γ (a ∘ pairSwap j) hδ hβ hγ (hconeInProof_3 _ hm) hq
    simp only [↓reduceIte]
    exact Or.inr ⟨j, δ, β, γ, hδ, hβ, hγ, Set.ext fun x =>
      (sumIff a (pairSwap j) x).trans (Set.ext_iff.mp hcone (x ∘ pairSwap j))⟩
  · have key : ∃ j : Fin 3, (a ∘ pairSwap j) 0 ^ N + (a ∘ pairSwap j) 1 ^ N = 0 := by
      by_contra hNeInProof
      rw [not_exists] at hNeInProof
      obtain ⟨q0, q1Impl, q2Impl, q3Impl⟩ := conjIdentityIdentity_26
      have pairIdentity : a 0 ^ N + a 1 ^ N ≠ 0 := by simpa [q0, q1Impl] using hNeInProof 0
      have f1 : a 0 ^ N + a 2 ^ N ≠ 0 := by simpa [q0, q2Impl] using hNeInProof 1
      have f2 : a 0 ^ N + a 3 ^ N ≠ 0 := by simpa [q0, q3Impl] using hNeInProof 2
      have hSBound_4 := hs
      rw [Fin.sum_univ_four] at hSBound_4
      refine hpr ⟨hs, fun i => pow_ne_zero _ (hnz i), fun i j hij hc => ?_⟩
      fin_cases i <;> fin_cases j <;> simp at hij <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hc <;>
        first
        | exact pairIdentity (by linear_combination hc)
        | exact pairIdentity (by linear_combination hSBound_4 - hc)
        | exact f1 (by linear_combination hc)
        | exact f1 (by linear_combination hSBound_4 - hc)
        | exact f2 (by linear_combination hc)
        | exact f2 (by linear_combination hSBound_4 - hc)
    obtain ⟨j, hj⟩ := key
    split_ifs
    · exact Or.inl (line j hj)
    · exact line j hj

theorem valueEqZero_244 {k L : Type} [Field k] [Field L] [Algebra k L] {N : ℕ}
    (σ : Equiv.Perm (Fin 4)) (b : Fin 4 → L) (hc : IsCurveFunctionField k L) (hg : functionFieldGenus k L ≤ 1)
    (hm : IsNonconstantTuple k b) (hs : ∑ i, b i ^ N = 0) (S : Set (Fin 4 → k)) (hS : homogeneousZeroLocus k b = S) :
    {x | x ∘ σ ∈ S} ∈ lowGenusCurves k N := by
  have e : (b ∘ σ.symm) ∘ σ = b := by funext i; simp
  refine ⟨L, inferInstance, inferInstance, b ∘ σ.symm, hc, hg, hconeInProof_3 _ hm,
    (Equiv.sum_comp σ.symm (fun i => b i ^ N)).trans hs, ?_⟩
  ext x
  show x ∘ σ ∈ S ↔ x ∈ homogeneousZeroLocus k (b ∘ σ.symm)
  rw [sumIff (b ∘ σ.symm) σ x, e, hS]

theorem fromColsBound (locInProof_62 : ConeCondition_12) (hqcImpl : CharZeroIsAlgClosedCondition_71) (hQP : CharZeroIsAlgClosedCondition_87) {k : Type} [Field k]
    [CharZero k] [IsAlgClosed k] {N : ℕ} {C : Set (Fin 4 → k)}
    (hC : C ∈ (if N = 8 then fermatLines k N ∪ octicExtraCurves k else fermatLines k N)) : C ∈ lowGenusCurves k N := by
  obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_pow_nat_eq (-2 : k) (by norm_num : 0 < 2)
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq (4 : k) (by norm_num : 0 < 8)
  obtain ⟨L, _, _, b, hc, hg, hm, -, -⟩ := hQP k δ β β hδ hβ hβ
  have hLogBound_36 : C ∈ fermatLines k N → C ∈ lowGenusCurves k N := by
    rintro ⟨j, ζ, η, hζ, hη, rfl⟩
    obtain ⟨i, i', ht⟩ := hm
    obtain ⟨y, hy⟩ : ∃ y : Fin 4 → L,
        y = ![ζ • (b i / b i'), b i / b i', η • (1 : L), 1] := ⟨_, rfl⟩
    have subringIdentity_57 : IsNonconstantTuple k y := ⟨1, 3, by simpa [hy] using ht⟩
    have hsy : ∑ i, y i ^ N = 0 := by
      simp [hy, Fin.sum_univ_four, smul_pow, hζ, hη]
    have hcone := locInProof_62 k L ζ η y subringIdentity_57 (by simp [IsOnPairedLine, hy])
    exact valueEqZero_244 (pairSwap j) y hc hg.le subringIdentity_57 hsy _ hcone
  split_ifs at hC with h8Impl
  · subst h8Impl
    rcases hC with hC | ⟨j, δ', β', γ', hLe_2, hβ', hγ', rfl⟩
    · exact hLogBound_36 hC
    · obtain ⟨L', _, _, b', hc', hg', hm', hq', hs'⟩ := hQP k δ' β' γ' hLe_2 hβ' hγ'
      exact valueEqZero_244 (pairSwap j) b' hc' hg'.le hm' hs' _
        (hqcImpl k L' δ' β' γ' b' hLe_2 hβ' hγ' hm' hq')
  · exact hLogBound_36 hC

end notOrHc

theorem notOrHc : ArithmeticCondition_168 := by
  intro hP h8Impl ratFuncRatFunc valuationCondition_92 locInProof_62 hqcImpl hQP k _ _ _ N hN
  ext C
  constructor
  · rintro ⟨L, _, _, a, hc, hg, hm, hs, rfl⟩
    exact notOrHc.intermediateFieldGt hP h8Impl ratFuncRatFunc valuationCondition_92 locInProof_62 hqcImpl hN a hc hg hm hs
  · exact notOrHc.fromColsBound locInProof_62 hqcImpl hQP

end Arithmetic.PlaneOctic
