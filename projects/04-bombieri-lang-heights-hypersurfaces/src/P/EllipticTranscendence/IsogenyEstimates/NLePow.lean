import Mathlib
import P.EllipticTranscendence.IsogenyEstimates.SubmoduleToAffineCondition
import P.EllipticTranscendence.DifferentialElimination.MultiplicativeIff
import P.EllipticTranscendence.IsogenyEstimates.SubmoduleToAffine
import P.EllipticTranscendence.IsogenyEstimates.SubmodulePointSubmodule2
import P.EllipticTranscendence.IsogenyEstimates.AddValuationWithTop4
import P.EllipticTranscendence.IsogenyEstimates.ExistsIsUnitFactorial
import P.EllipticTranscendence.IsogenyEstimates.SubmoduleAddValuation
import P.EllipticTranscendence.IsogenyEstimates.SubmoduleHcardLinearCombination

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.L.ZmultiplesFiniteZmultiplesTheory

open Polynomial IntermediateField WeierstrassCurve.Affine

noncomputable section

section TotalDegreeTopCondition

theorem mvPolynomialLeTotalDegree_17 (G : MvPolynomial (Fin 2) ℚ) {K : Type} [Field K] [CharZero K] (c : K) :
    (MvPolynomial.aeval ![Polynomial.C c, Polynomial.X] G).natDegree ≤ G.totalDegree := by
  conv_lhs => rw [G.as_sum]
  rw [map_sum]
  refine natDegree_sum_le_of_forall_le _ _ fun s hs => ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  refine (natDegree_mul_le).trans ?_
  have h1 : (algebraMap ℚ K[X] (G.coeff s)).natDegree = 0 := by
    rw [Polynomial.algebraMap_apply]; exact natDegree_C _
  have h2 : (Polynomial.C c ^ s 0 * X ^ s 1).natDegree ≤ s 1 := by
    rw [← C_pow]; exact (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le _)
  have h3 := MvPolynomial.le_totalDegree hs
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at h3
  omega

theorem mvPolynomialNeZero_80 (G : MvPolynomial (Fin 2) ℚ) (hG : G ≠ 0) {K : Type} [Field K] [CharZero K] (c : K)
    (hc : Transcendental ℚ c) : MvPolynomial.aeval ![Polynomial.C c, Polynomial.X] G ≠ 0 := by
  intro h
  apply hG
  apply MvPolynomial.funext
  intro x
  rw [map_zero]
  set g : ℚ[X] := MvPolynomial.aeval ![Polynomial.X, Polynomial.C (x 1)] G
  have e1 : Polynomial.aeval c g = MvPolynomial.aeval ![c, ((x 1 : ℚ) : K)] G := by
    rw [show Polynomial.aeval c g = (Polynomial.aeval c : ℚ[X] →ₐ[ℚ] K) g from rfl,
      MvPolynomial.comp_aeval_apply]
    have hf : (fun i => (Polynomial.aeval c : ℚ[X] →ₐ[ℚ] K) (![Polynomial.X, Polynomial.C (x 1)] i)) =
        ![c, ((x 1 : ℚ) : K)] := by
      funext i; fin_cases i <;> simp
    rw [hf]
  have e2 : MvPolynomial.aeval ![c, ((x 1 : ℚ) : K)] G =
      ((Polynomial.aeval ((x 1 : ℚ) : K)).restrictScalars ℚ : K[X] →ₐ[ℚ] K)
        (MvPolynomial.aeval ![Polynomial.C c, Polynomial.X] G) := by
    rw [MvPolynomial.comp_aeval_apply]
    have hf : (fun i => ((Polynomial.aeval ((x 1 : ℚ) : K)).restrictScalars ℚ : K[X] →ₐ[ℚ] K)
        (![Polynomial.C c, Polynomial.X] i)) = ![c, ((x 1 : ℚ) : K)] := by
      funext i; fin_cases i <;> simp
    rw [hf]
  have hg : Polynomial.aeval c g = 0 := by rw [e1, e2, h, map_zero]
  have hg0 : g = 0 := (transcendental_iff_injective.1 hc) (hg.trans (map_zero _).symm)
  have e3Impl : MvPolynomial.eval x G = (Polynomial.aeval (x 0) : ℚ[X] →ₐ[ℚ] ℚ) g := by
    rw [MvPolynomial.comp_aeval_apply]
    have hf : (fun i => (Polynomial.aeval (x 0) : ℚ[X] →ₐ[ℚ] ℚ) (![Polynomial.X, Polynomial.C (x 1)] i)) =
        x := by
      funext i; fin_cases i <;> simp
    rw [hf]; rfl
  rw [e3Impl, hg0, map_zero]

variable {F E : Type} [Field F] [CharZero F] [Field E] [CharZero E] [Algebra F E]

theorem transcendentalAdjoinSimple {l : E} (hl : Transcendental F l) : Transcendental ℚ (AdjoinSimple.gen F l) := by
  intro h
  apply hl
  have h1 : IsAlgebraic ℚ l := by
    have := h.algHom (IsScalarTower.toAlgHom ℚ F⟮l⟯ E)
    simpa [AdjoinSimple.coe_gen] using this
  exact h1.tower_top F

theorem isIntegralLeTotalDegree {l : E} (hl : Transcendental F l) (G : MvPolynomial (Fin 2) ℚ) (hG : G ≠ 0)
    (v : E) (hvImpl : MvPolynomial.aeval ![l, v] G = 0) :
    IsIntegral F⟮l⟯ v ∧ Module.finrank F⟮l⟯ F⟮l⟯⟮v⟯ ≤ G.totalDegree := by
  set H : F⟮l⟯[X] := MvPolynomial.aeval ![Polynomial.C (AdjoinSimple.gen F l), Polynomial.X] G
  have hH0 : H ≠ 0 := mvPolynomialNeZero_80 G hG _ (transcendentalAdjoinSimple hl)
  have hHEqSpan : Polynomial.aeval v H = 0 := by
    have := MvPolynomial.comp_aeval_apply (![Polynomial.C (AdjoinSimple.gen F l), Polynomial.X])
      ((Polynomial.aeval v : F⟮l⟯[X] →ₐ[F⟮l⟯] E).restrictScalars ℚ) G
    have hf : (fun i => ((Polynomial.aeval v : F⟮l⟯[X] →ₐ[F⟮l⟯] E).restrictScalars ℚ)
        (![Polynomial.C (AdjoinSimple.gen F l), Polynomial.X] i)) = ![l, v] := by
      funext i; fin_cases i <;> simp [AdjoinSimple.coe_gen]
    rw [hf] at this
    rw [← hvImpl, ← this]; rfl
  have hint : IsIntegral F⟮l⟯ v := (show IsAlgebraic F⟮l⟯ v from ⟨H, hH0, hHEqSpan⟩).isIntegral
  refine ⟨hint, ?_⟩
  rw [IntermediateField.adjoin.finrank hint]
  exact (natDegree_le_of_dvd (minpoly.dvd _ _ hHEqSpan) hH0).trans (mvPolynomialLeTotalDegree_17 G _)

end TotalDegreeTopCondition

section Int

variable {F E : Type} [Field F] [CharZero F] [Field E] [CharZero E] [DecidableEq E] [Algebra F E]

theorem valuationEqOne_153 (V : ValuationSubring E) (hF : ∀ c : F, algebraMap F E c ∈ V) (c : F) (hc : c ≠ 0) :
    V.valuation (algebraMap F E c) = 1 := by
  have h1 := (V.valuation_le_one_iff _).2 (hF c)
  have h2 := (V.valuation_le_one_iff _).2 (hF c⁻¹)
  have hm : V.valuation (algebraMap F E c) * V.valuation (algebraMap F E c⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
  exact le_antisymm h1 (hm ▸ mul_le_of_le_one_right' h2)

theorem valuationLeMax_7 (V : ValuationSubring E) (hF : ∀ c : F, algebraMap F E c ∈ V) {l : E} (hAlgebraMapNeZero : l ≠ 0)
    (hl1Impl : l ≠ 1) (T : (weierstrassCurveSubmodule l).toAffine.Point) (n : ℕ) (hn : 0 < n) (hLogBound_39 : n • T = 0) (hT : T ≠ 0) :
    V.valuation (pointSubmodule T) ≤ max 1 (V.valuation l) := by
  have h := IsogenyEstimates.C.submodulePointSubmodule E V.ValueGroup V.valuation l hAlgebraMapNeZero hl1Impl T n hn hLogBound_39 hT
  have hn1 : V.valuation (n : E) = 1 := by
    have := valuationEqOne_153 V hF (n : F) (by exact_mod_cast hn.ne')
    simpa using this
  rwa [hn1, one_pow, mul_one] at h

theorem pointSubmoduleMemPow (V : ValuationSubring E) {l : E} (hDepEqAlgebraMap : l ∈ V) (T : (weierstrassCurveSubmodule l).toAffine.Point)
    (hx : pointSubmodule T ∈ V) : IsogenyEstimates.V.pointSubmodule_2 T ∈ V := by
  cases T with
  | zero => exact V.zero_mem
  | some x y h =>
    have heq := h.1
    rw [WeierstrassCurve.Affine.equation_iff] at heq
    simp only [weierstrassCurveSubmodule, arrIdentity, zero_mul, add_zero] at heq
    have hxV : x ∈ V := hx
    have hy2 : y ^ 2 ∈ V := by
      rw [heq]
      exact add_mem (add_mem (pow_mem hxV 3) (mul_mem (neg_mem (add_mem (one_mem V) hDepEqAlgebraMap))
        (pow_mem hxV 2))) (mul_mem hDepEqAlgebraMap hxV)
    have hvImpl := (V.valuation_le_one_iff _).2 hy2
    rw [map_pow] at hvImpl
    exact (V.valuation_le_one_iff _).1 (pow_le_one_iff_of_nonneg zero_le (by norm_num) |>.1 hvImpl)

end Int

section Main

theorem ofSurjectiveAddSubgroup {G H : Type} [AddGroup G] [AddGroup H] (C : AddSubgroup G) [Finite C] (m : G →+ H) :
    Finite (C.map m) :=
  Finite.of_surjective (fun x : C => (⟨m x, AddSubgroup.mem_map_of_mem m x.2⟩ : C.map m))
    (by rintro ⟨_, x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩)

theorem addSubgroupIdentity_9 {Ω : Type} [Field Ω] [CharZero Ω] [DecidableEq Ω] {l1 l2Impl : Ω} (h : l1 = l2Impl)
    (hAlgebraMapNeZero : l2Impl ≠ 0) (hl1Impl : l2Impl ≠ 1) (C1 addSubgroupToAffine_4 : AddSubgroup (weierstrassCurveSubmodule l1).toAffine.Point) [Finite C1]
    (h01Impl : addSubgroupToAffine_4 ≤ C1) (T2Impl : (weierstrassCurveSubmodule l2Impl).toAffine.Point) [Finite (AddSubgroup.zmultiples T2Impl)]
    (addSubgroupInProof_79 : AddSubgroup (weierstrassCurveSubmodule l2Impl).toAffine.Point) (hAddSubgroupBound : addSubgroupInProof_79 ≤ AddSubgroup.zmultiples T2Impl)
    (hordImpl : valuationIdentity l1 C1 = valuationIdentity l2Impl (AddSubgroup.zmultiples T2Impl))
    (hElimGtIdentity : elimGt l1 C1 = elimGt l2Impl (AddSubgroup.zmultiples T2Impl))
    (hc : Nat.card addSubgroupToAffine_4 = Nat.card addSubgroupInProof_79) :
    MvPolynomialIsHomogeneousCondition_2 l1 C1 = MvPolynomialIsHomogeneousCondition_2 l2Impl (AddSubgroup.zmultiples T2Impl) ∧ MvPolynomialIsHomogeneousCondition_2 l1 addSubgroupToAffine_4 = MvPolynomialIsHomogeneousCondition_2 l2Impl addSubgroupInProof_79 := by
  subst h
  have hC := IsogenyEstimates.V.submoduleMonic_2 Ω l1 hAlgebraMapNeZero hl1Impl C1 (AddSubgroup.zmultiples T2Impl) hordImpl hElimGtIdentity
  subst hC
  exact ⟨rfl, by rw [h1EqH2 T2Impl addSubgroupToAffine_4 addSubgroupInProof_79 h01Impl hAddSubgroupBound hc]⟩

variable {F E : Type} [Field F] [CharZero F] [Field E] [CharZero E] [DecidableEq E] [Algebra F E]

theorem valueEqZero_670 {l : E} (hAlgebraMapNeZero : l ≠ 0) : 2 • toAffinePoint_6 l hAlgebraMapNeZero = 0 := by
  have hneg : -toAffinePoint_6 l hAlgebraMapNeZero = toAffinePoint_6 l hAlgebraMapNeZero := by
    rw [toAffinePoint_6, Point.neg_some]
    congr 1
    simp [negY, weierstrassCurveSubmodule]
  rw [two_nsmul]
  nth_rewrite 1 [← hneg]
  exact neg_add_cancel _

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem nLePow_11 {l : E} (hl : Transcendental F l) (T : (weierstrassCurveSubmodule l).toAffine.Point) (N M : ℕ)
    (hN : addOrderOf T = N) (inlInr : 0 < N) (hT0Impl : T ≠ 0)
    (hgen : IntermediateField.adjoin F {l, pointSubmodule T, IsogenyEstimates.V.pointSubmodule_2 T} = ⊤)
    (hG : ∀ i ∈ ({2, 3, 4} : Finset (Fin 5)), ∃ G : MvPolynomial (Fin 2) ℚ, G ≠ 0 ∧
      G.totalDegree ≤ M ∧ MvPolynomial.aeval ![l, elimGt l (AddSubgroup.zmultiples T) i] G = 0) :
    N ≤ 16 * M ^ 9 := by
  classical
  have hAlgebraMapNeZero := lNeZero hl
  have hl1Impl := lNeOne hl
  set C := AddSubgroup.zmultiples T with hCdef
  have cardInProof_125 : N • T = 0 := hN ▸ addOrderOf_nsmul_eq_zero T
  haveI : Finite C :=
    (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨N, inlInr, cardInProof_125⟩).finite_zmultiples
  have hordC : valuationIdentity l C = N := by rw [valuationIdentity, Nat.card_zmultiples, hN]
  obtain ⟨G2, hG2Impl, hd2Impl, hv2Impl⟩ := hG 2 (by decide)
  obtain ⟨MvPolynomialIdealCondition, hG3, hD3EqAdd, hOneIdentity_14⟩ := hG 3 (by decide)
  obtain ⟨subgroupInProof_6, subgroupInProof_13, distInProof_14, hPowEqAlgebraMap⟩ := hG 4 (by decide)
  obtain ⟨-, hf2⟩ := isIntegralLeTotalDegree hl G2 hG2Impl _ hv2Impl
  obtain ⟨-, hf3Impl⟩ := isIntegralLeTotalDegree hl MvPolynomialIdealCondition hG3 _ hOneIdentity_14
  obtain ⟨-, hf4Impl⟩ := isIntegralLeTotalDegree hl subgroupInProof_6 subgroupInProof_13 _ hPowEqAlgebraMap
  set TopIsAlgebraicCondition : IntermediateField F⟮l⟯ E := F⟮l⟯⟮elimGt l C 2⟯ ⊔ F⟮l⟯⟮elimGt l C 3⟯ ⊔ F⟮l⟯⟮elimGt l C 4⟯ with hFMemDep
  have hδ : Module.finrank F⟮l⟯ TopIsAlgebraicCondition ≤ M ^ 3 := by
    refine (IntermediateField.finrank_sup_le _ _).trans ?_
    refine (Nat.mul_le_mul_right _ (IntermediateField.finrank_sup_le _ _)).trans ?_
    calc _ ≤ M * M * M := Nat.mul_le_mul (Nat.mul_le_mul (hf2.trans hd2Impl) (hf3Impl.trans hD3EqAdd)) (hf4Impl.trans distInProof_14)
      _ = M ^ 3 := by ring
  have hByIdentity_400 : l ∈ TopIsAlgebraicCondition := by
    have := TopIsAlgebraicCondition.algebraMap_mem (AdjoinSimple.gen F l)
    simpa [AdjoinSimple.coe_gen] using this
  have hElimGtEqBy : ∀ i, elimGt l C i ∈ TopIsAlgebraicCondition := by
    intro i
    fin_cases i
    · simpa [elimGt] using hByIdentity_400
    · simp only [elimGt, a, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      exact div_mem (one_mem _) (mul_mem (mul_mem (ofNat_mem _ 2) hByIdentity_400) (sub_mem hByIdentity_400 (one_mem _)))
    · exact (le_sup_left.trans le_sup_left : F⟮l⟯⟮elimGt l C 2⟯ ≤ TopIsAlgebraicCondition) (mem_adjoin_simple_self _ _)
    · exact (le_sup_right.trans le_sup_left : F⟮l⟯⟮elimGt l C 3⟯ ≤ TopIsAlgebraicCondition) (mem_adjoin_simple_self _ _)
    · exact (le_sup_right : F⟮l⟯⟮elimGt l C 4⟯ ≤ TopIsAlgebraicCondition) (mem_adjoin_simple_self _ _)
  have hxV : ∀ V : ValuationSubring E, (∀ c : F, algebraMap F E c ∈ V) → l ∈ V → pointSubmodule T ∈ V := by
    intro V hF hDepEqAlgebraMap
    have h := valuationLeMax_7 V hF hAlgebraMapNeZero hl1Impl T N inlInr cardInProof_125 hT0Impl
    rw [max_eq_left ((V.valuation_le_one_iff l).2 hDepEqAlgebraMap)] at h
    exact (V.valuation_le_one_iff _).1 h
  have hxI : IsIntegral F⟮l⟯ (pointSubmodule T) := (isIntegralAdjoin_2 hxV).tower_top
  have hyI : IsIntegral F⟮l⟯ (IsogenyEstimates.V.pointSubmodule_2 T) :=
    (isIntegralAdjoin_2 fun V hF hDepEqAlgebraMap => pointSubmoduleMemPow V hDepEqAlgebraMap T (hxV V hF hDepEqAlgebraMap)).tower_top
  haveI hfin : FiniteDimensional F⟮l⟯ E := by
    have h1 : FiniteDimensional F⟮l⟯ (IntermediateField.adjoin F⟮l⟯ ({pointSubmodule T, IsogenyEstimates.V.pointSubmodule_2 T} : Set E)) :=
      IntermediateField.finiteDimensional_adjoin (by
        intro x hx
        rcases hx with rfl | rfl
        · exact hxI
        · exact hyI)
    have h2 : IntermediateField.adjoin F⟮l⟯ ({pointSubmodule T, IsogenyEstimates.V.pointSubmodule_2 T} : Set E) = ⊤ := by
      apply IntermediateField.restrictScalars_injective F
      rw [IntermediateField.adjoin_adjoin_left, IntermediateField.restrictScalars_top, Set.singleton_union]
      exact hgen
    rw [h2] at h1
    exact (IntermediateField.topEquiv (F := F⟮l⟯) (E := E)).toLinearEquiv.finiteDimensional
  obtain ⟨w, hAlgebraMapNeZero_2, hw, hPosIffNeZeroIdentity⟩ := polynomialEqZero_2 hl hfin
  obtain ⟨z, hz⟩ := evalIdentity_13 (w := w) hAlgebraMapNeZero
  have hz0Impl : 0 < z := by rw [hz] at hPosIffNeZeroIdentity; exact_mod_cast hPosIffNeZeroIdentity
  set wl := z.toNat
  have hwl : w l = ((wl : ℤ) : WithTop ℤ) := by rw [hz, Int.toNat_of_nonneg hz0Impl.le]
  have hWlPos : 0 < wl := by omega
  obtain ⟨e, he0, hvalImpl, π, hK0Membership, hValueNeZero, hπ⟩ := idealLeI hw hwl hWlPos TopIsAlgebraicCondition
  have hdesc : ∀ C0 : AddSubgroup (weierstrassCurveSubmodule l).toAffine.Point, C0 ≤ C →
      ∀ i, (MvPolynomialIsHomogeneousCondition_2 l C).coeff i ∈ TopIsAlgebraicCondition ∧ (MvPolynomialIsHomogeneousCondition_2 l C0).coeff i ∈ TopIsAlgebraicCondition := by
    intro C0 hC0Impl i
    haveI : Algebra.IsAlgebraic F⟮l⟯ E := Algebra.IsAlgebraic.of_finite F⟮l⟯ E
    haveI : Algebra.IsAlgebraic F⟮l⟯ (AlgebraicClosure E) :=
      Algebra.IsAlgebraic.trans F⟮l⟯ E (AlgebraicClosure E)
    haveI : IsAlgClosure F⟮l⟯ (AlgebraicClosure E) := ⟨inferInstance, inferInstance⟩
    haveI : IsGalois F⟮l⟯ (AlgebraicClosure E) := IsAlgClosure.isGalois F⟮l⟯ (AlgebraicClosure E)
    let ι : E →+* AlgebraicClosure E := algebraMap E (AlgebraicClosure E)
    let intermediateFieldAlgebraicClosure_7 : IntermediateField F⟮l⟯ (AlgebraicClosure E) :=
      TopIsAlgebraicCondition.map (IsScalarTower.toAlgHom F⟮l⟯ E (AlgebraicClosure E))
    obtain ⟨baseChangeAlgebraicClosure_2, hInjectiveEqIsFractionRing, hAlgebraicClosure_17⟩ := IsogenyEstimates.C.submoduleToAffine E (AlgebraicClosure E) ι l
    haveI : Finite C0 := Finite.Set.subset (C : Set _) hC0Impl
    have key : ∀ p : E[X], (∀ σ : AlgebraicClosure E ≃ₐ[F⟮l⟯] AlgebraicClosure E,
        σ ∈ intermediateFieldAlgebraicClosure_7.fixingSubgroup → (p.map ι).map (σ : AlgebraicClosure E →+* AlgebraicClosure E) =
          p.map ι) → ∀ j, p.coeff j ∈ TopIsAlgebraicCondition := by
      intro p hp j
      have hmem : ι (p.coeff j) ∈ intermediateFieldAlgebraicClosure_7 := by
        rw [← InfiniteGalois.fixedField_fixingSubgroup intermediateFieldAlgebraicClosure_7, IntermediateField.mem_fixedField_iff]
        intro σ hσ
        have := congrArg (fun q => q.coeff j) (hp σ hσ)
        simpa [Polynomial.coeff_map] using this
      obtain ⟨y, hy, hyeq⟩ := (IntermediateField.mem_map TopIsAlgebraicCondition).1 hmem
      have : y = p.coeff j := ι.injective (by simpa using hyeq)
      exact this ▸ hy
    have hσ : ∀ σ : AlgebraicClosure E ≃ₐ[F⟮l⟯] AlgebraicClosure E, σ ∈ intermediateFieldAlgebraicClosure_7.fixingSubgroup →
        ((MvPolynomialIsHomogeneousCondition_2 l C).map ι).map (σ : AlgebraicClosure E →+* AlgebraicClosure E) = (MvPolynomialIsHomogeneousCondition_2 l C).map ι ∧
        ((MvPolynomialIsHomogeneousCondition_2 l C0).map ι).map (σ : AlgebraicClosure E →+* AlgebraicClosure E) = (MvPolynomialIsHomogeneousCondition_2 l C0).map ι := by
      intro σ hσ
      have hfix : ∀ z ∈ TopIsAlgebraicCondition, σ (ι z) = ι z := fun z hz =>
        (IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ _ ((IntermediateField.mem_map TopIsAlgebraicCondition).2 ⟨z, hz, rfl⟩)
      obtain ⟨hMem_34, hInjectiveIdentity_4, hPtIdentity⟩ := IsogenyEstimates.C.submoduleToAffine (AlgebraicClosure E) (AlgebraicClosure E)
        (σ : AlgebraicClosure E →+* AlgebraicClosure E) (ι l)
      have hAddBound_26 : (σ : AlgebraicClosure E →+* AlgebraicClosure E) (ι l) = ι l := hfix l hByIdentity_400
      have hMapNeZeroDistinct_16 : ι l ≠ 0 := (map_ne_zero ι).2 hAlgebraMapNeZero
      have hInjectiveDistinct_4 : ι l ≠ 1 := fun h => hl1Impl (ι.injective (by rw [h, map_one]))
      haveI : Finite (C.map baseChangeAlgebraicClosure_2) := ofSurjectiveAddSubgroup C baseChangeAlgebraicClosure_2
      haveI : Finite ((C.map baseChangeAlgebraicClosure_2).map hMem_34) := ofSurjectiveAddSubgroup _ hMem_34
      haveI : Finite (C0.map baseChangeAlgebraicClosure_2) := ofSurjectiveAddSubgroup C0 baseChangeAlgebraicClosure_2
      haveI : Finite ((C0.map baseChangeAlgebraicClosure_2).map hMem_34) := ofSurjectiveAddSubgroup _ hMem_34
      have hCInclusion : C.map baseChangeAlgebraicClosure_2 = AddSubgroup.zmultiples (baseChangeAlgebraicClosure_2 T) := AddMonoidHom.map_zmultiples baseChangeAlgebraicClosure_2 T
      haveI : Finite (AddSubgroup.zmultiples (baseChangeAlgebraicClosure_2 T)) := hCInclusion ▸ ofSurjectiveAddSubgroup C baseChangeAlgebraicClosure_2
      have hordImpl : valuationIdentity ((σ : AlgebraicClosure E →+* AlgebraicClosure E) (ι l)) ((C.map baseChangeAlgebraicClosure_2).map hMem_34) =
          valuationIdentity (ι l) (AddSubgroup.zmultiples (baseChangeAlgebraicClosure_2 T)) := by
        rw [valuationIdentityEqComapDistinct _ _ hMem_34 hInjectiveIdentity_4, hCInclusion]
      have hElimGtIdentity : elimGt ((σ : AlgebraicClosure E →+* AlgebraicClosure E) (ι l)) ((C.map baseChangeAlgebraicClosure_2).map hMem_34) =
          elimGt (ι l) (AddSubgroup.zmultiples (baseChangeAlgebraicClosure_2 T)) := by
        funext i
        rw [elimGtIdentity _ _ hMem_34 hPtIdentity hInjectiveIdentity_4, ← hCInclusion, elimGtIdentity _ _ baseChangeAlgebraicClosure_2 hAlgebraicClosure_17 hInjectiveEqIsFractionRing]
        exact hfix _ (hElimGtEqBy i)
      have hcard : Nat.card ((C0.map baseChangeAlgebraicClosure_2).map hMem_34) = Nat.card (C0.map baseChangeAlgebraicClosure_2) :=
        AddSubgroup.card_map_of_injective hInjectiveIdentity_4
      obtain ⟨h1, h2⟩ := addSubgroupIdentity_9 hAddBound_26 hMapNeZeroDistinct_16 hInjectiveDistinct_4 ((C.map baseChangeAlgebraicClosure_2).map hMem_34) ((C0.map baseChangeAlgebraicClosure_2).map hMem_34)
        (AddSubgroup.map_mono (AddSubgroup.map_mono hC0Impl)) (baseChangeAlgebraicClosure_2 T) (C0.map baseChangeAlgebraicClosure_2)
        (hCInclusion ▸ AddSubgroup.map_mono hC0Impl) hordImpl hElimGtIdentity hcard
      rw [← hCInclusion, unfoldFinprodMemImageEq _ _ hMem_34 hPtIdentity hInjectiveIdentity_4, unfoldFinprodMemImageEq _ _ baseChangeAlgebraicClosure_2 hAlgebraicClosure_17 hInjectiveEqIsFractionRing] at h1
      rw [unfoldFinprodMemImageEq _ _ hMem_34 hPtIdentity hInjectiveIdentity_4, unfoldFinprodMemImageEq _ _ baseChangeAlgebraicClosure_2 hAlgebraicClosure_17 hInjectiveEqIsFractionRing] at h2
      exact ⟨h1, h2⟩
    exact ⟨key _ (fun σ hσ' => (hσ σ hσ').1) i, key _ (fun σ hσ' => (hσ σ hσ').2) i⟩
  have hValuationIdentityIdentity_17 : w (2 * (valuationIdentity l C : E)) = 0 := by
    have := hw.1 (2 * (N : F)) (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.2 inlInr.ne'))
    rw [map_mul, map_ofNat, map_natCast] at this
    rw [hordC]; exact this
  obtain ⟨C0, hC0Impl, hMvPolynomialToSubfield, hNe⟩ := IsogenyEstimates.C.mvPolynomialInProof_291 E w l hAlgebraMapNeZero hl1Impl C TopIsAlgebraicCondition.toSubfield e wl hValuationIdentityIdentity_17 hwl
    hWlPos hByIdentity_400 (fun i => (hdesc ⊥ bot_le i).1) hvalImpl
  have hHTIdentity_2 : C0 ≤ C := fun T' hT' => ((hC0Impl T').1 hT').1
  haveI : Finite C0 := Finite.Set.subset (C : Set _) hHTIdentity_2
  set γ := IsogenyEstimates.V.gam l C0
  have hToSubfieldIdentity : γ ∈ TopIsAlgebraicCondition := IsogenyEstimates.C.submoduleMulMem E l hAlgebraMapNeZero hl1Impl C0 hMvPolynomialToSubfield TopIsAlgebraicCondition.toSubfield hByIdentity_400
    (fun i => (hdesc C0 hHTIdentity_2 i).2)
  have hMulIdentity_98 : w γ = valuationIdentity l C0 • w l := IsogenyEstimates.C.submoduleAddValuation E w l hAlgebraMapNeZero hl1Impl C0
    (fun T' hT' => ((hC0Impl T').1 hT'.1).2.resolve_left hT'.2)
  have hValuationIdentityIdentity_56 : w γ = (((valuationIdentity l C0 * wl : ℕ) : ℤ) : WithTop ℤ) := by
    rw [hMulIdentity_98, hwl, ← WithTop.coe_nsmul, nsmul_eq_mul]; norm_cast
  have hValueNonneg_24 : γ ≠ 0 := by
    intro h; rw [h, AddValuation.map_zero] at hValuationIdentityIdentity_56; exact WithTop.top_ne_coe hValuationIdentityIdentity_56
  have aevalInProof_90 : γ = _ := IsogenyEstimates.C.submoduleToFinset E l hAlgebraMapNeZero hl1Impl C0 hMvPolynomialToSubfield
  have hstar : ∀ T' ∈ toAffinePoint_12 l C0, T' + toAffinePoint_6 l hAlgebraMapNeZero ≠ 0 ∧ (2 * N) • (T' + toAffinePoint_6 l hAlgebraMapNeZero) = 0 := by
    intro T' hT'
    have hZmultiples_2 : N • T' = 0 := by
      obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 (hHTIdentity_2 hT'.1)
      rw [smul_comm, cardInProof_125, smul_zero]
    refine ⟨fun h => hMvPolynomialToSubfield ?_, ?_⟩
    · rw [eq_neg_of_add_eq_zero_right h]; exact neg_mem hT'.1
    · rw [smul_add, ← smul_smul, hZmultiples_2, smul_zero, zero_add, mul_comm, ← smul_smul, valueEqZero_670, smul_zero]
  have hN2 : 0 < 2 * N := by omega
  have hint : IsIntegral (Algebra.adjoin F {l}) γ := by
    refine isIntegralAdjoin_2 fun V hF hDepEqAlgebraMap => ?_
    have hxs : ∀ T' ∈ toAffinePoint_12 l C0, pointSubmodule (T' + toAffinePoint_6 l hAlgebraMapNeZero) ∈ V := by
      intro T' hT'
      have h := valuationLeMax_7 V hF hAlgebraMapNeZero hl1Impl _ (2 * N) hN2 (hstar T' hT').2 (hstar T' hT').1
      rw [max_eq_left ((V.valuation_le_one_iff l).2 hDepEqAlgebraMap)] at h
      exact (V.valuation_le_one_iff _).1 h
    rw [aevalInProof_90]
    refine add_mem (mul_mem (by simpa using hF (ord l C0 : F)) hDepEqAlgebraMap) ?_
    refine finsum_mem_induction (· ∈ V) (zero_mem V) (fun _ _ => add_mem) fun T' hT' => ?_
    have ha2Impl : arrIdentity l ∈ V := by simpa [arrIdentity] using neg_mem (add_mem (one_mem V) hDepEqAlgebraMap)
    exact add_mem (mul_mem (mul_mem (ofNat_mem V 2) ha2Impl) (hxs T' hT'))
      (mul_mem (ofNat_mem V 3) (pow_mem (hxs T' hT') 2))
  have hint' : IsIntegral (Algebra.adjoin F {l⁻¹}) (l⁻¹ ^ 2 * γ) := by
    refine isIntegralAdjoin_2 fun V hF zmultiplesInProof_7 => ?_
    have hLinearIndependentEqMatrix := (V.valuation_le_one_iff _).2 zmultiplesInProof_7
    have hprodImpl : V.valuation l * V.valuation l⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hAlgebraMapNeZero, map_one]
    have hxs : ∀ T' ∈ toAffinePoint_12 l C0, pointSubmodule (T' + toAffinePoint_6 l hAlgebraMapNeZero) * l⁻¹ ∈ V := by
      intro T' hT'
      have h := valuationLeMax_7 V hF hAlgebraMapNeZero hl1Impl _ (2 * N) hN2 (hstar T' hT').2 (hstar T' hT').1
      refine (V.valuation_le_one_iff _).1 ?_
      rw [map_mul]
      calc V.valuation (pointSubmodule (T' + toAffinePoint_6 l hAlgebraMapNeZero)) * V.valuation l⁻¹
          ≤ max 1 (V.valuation l) * V.valuation l⁻¹ := by gcongr
        _ ≤ 1 := by
          rcases le_total 1 (V.valuation l) with h' | h'
          · rw [max_eq_right h', hprodImpl]
          · rw [max_eq_left h', one_mul]; exact hLinearIndependentEqMatrix
    have ha2Impl : arrIdentity l * l⁻¹ ∈ V := by
      have : arrIdentity l * l⁻¹ = -(l⁻¹ + 1) := by rw [arrIdentity]; field_simp
      rw [this]; exact neg_mem (add_mem zmultiplesInProof_7 (one_mem V))
    have hToAffineEqSubset := subsetToFinite_2 l C0
    have e2 : l⁻¹ ^ 2 * γ = (valuationIdentity l C0 : E) * l⁻¹ + ∑ᶠ T' ∈ toAffinePoint_12 l C0,
        (2 * (arrIdentity l * l⁻¹) * (pointSubmodule (T' + toAffinePoint_6 l hAlgebraMapNeZero) * l⁻¹) + 3 * (pointSubmodule (T' + toAffinePoint_6 l hAlgebraMapNeZero) * l⁻¹) ^ 2) := by
      rw [aevalInProof_90, mul_add, mul_finsum_mem]
      congr 1
      · field_simp
      · refine finsum_mem_congr rfl fun T' _ => ?_
        field_simp
    rw [e2]
    refine add_mem (mul_mem (by simpa using hF (ord l C0 : F)) zmultiplesInProof_7) ?_
    refine finsum_mem_induction (· ∈ V) (zero_mem V) (fun _ _ => add_mem) fun T' hT' => ?_
    exact add_mem (mul_mem (mul_mem (ofNat_mem V 2) ha2Impl) (hxs T' hT'))
      (mul_mem (ofNat_mem V 3) (pow_mem (hxs T' hT') 2))
  have hα := multiplicativeIff hl hw hwl hWlPos γ hValueNonneg_24 hint hint' (valuationIdentity l C0) hValuationIdentityIdentity_56
  have hminImpl : (minpoly F⟮l⟯ γ).natDegree ≤ Module.finrank F⟮l⟯ TopIsAlgebraicCondition := by
    have := minpoly.natDegree_le (A := F⟮l⟯) (B := TopIsAlgebraicCondition) ⟨γ, hToSubfieldIdentity⟩
    rwa [IntermediateField.minpoly_eq] at this
  have hValuationEqBy_2 := withTopIntermediateField hw hwl hWlPos TopIsAlgebraicCondition e he0 hvalImpl π hK0Membership hValueNeZero hπ
  set δ := Module.finrank F⟮l⟯ TopIsAlgebraicCondition
  have hα' : valuationIdentity l C0 ≤ 2 * δ := hα.trans (by omega)
  have h1 : N * e ≤ 16 * δ ^ 3 * e := by
    calc N * e = valuationIdentity l C * e := by rw [hordC]
      _ ≤ 4 * wl * Nat.card C0 ^ 2 :=   hNe
      _ ≤ 4 * (e * δ) * (2 * δ) ^ 2     := by
        gcongr
        exact hα'
      _ = 16 * δ ^ 3 * e := by ring
  have h2 : N ≤ 16 * δ ^ 3 := Nat.le_of_mul_le_mul_right h1 he0
  calc N ≤ 16 * δ ^ 3 := h2
    _ ≤ 16 * (M ^ 3) ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hδ 3)
    _ = 16 * M ^ 9 := by ring

end Main

end

end IsogenyEstimates.L.ZmultiplesFiniteZmultiplesTheory
