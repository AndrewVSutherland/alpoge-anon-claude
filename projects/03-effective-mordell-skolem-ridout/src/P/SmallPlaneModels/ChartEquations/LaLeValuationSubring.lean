module
public import P.SmallPlaneModels.ChartEquations.AddMembership
public import P.SmallPlaneModels.ChartEquations.LeRflOneBound
public import P.SmallPlaneModels.ChartEquations.ValuationIdentityEqZero

@[expose] public section

noncomputable section

open AlgebraicFunctionFields.V FunctionFieldDifferentials Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [submoduleInProof_4 k L]
variable {io : Type} [Fintype io] {A : Dv k L} {n c : ℕ} {e : io → L}

omit [IsAlgClosed k] [submoduleInProof_4 k L] in
private theorem coeffLeD_3 {G : k[X][Y]} {d : ℕ} (h : CoeffCondition_5 d G) (j : ℕ) :
    (G.coeff j).natDegree ≤ d :=
  natDegree_le_iff_coeff_eq_zero.2 fun i hi => by
    by_contra hNeInProof
    have := h i j hNeInProof
    omega

private theorem aevalEqEval_66 (P : valuationSubringInProof k L) {x : L} (hx : P.1 x ≤ 1) (N : k[X]) :
    P.1 (aeval x N) ≤ 1 ∧ P.ev (aeval x N) = N.eval (P.ev x) := by
  induction N using Polynomial.induction_on with
  | C a =>
    rw [aeval_C, eval_C]
    exact ⟨algebraMapLeOne P a, P.optionEquivLeftEqAeval (by simp)⟩
  | add p q hp hq =>
    rw [map_add, eval_add]
    exact ⟨P.1.map_add_le hp.1 hq.1, by rw [P.addIdentity_16 hp.1 hq.1, hp.2, hq.2]⟩
  | monomial m a h =>
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X, eval_mul, eval_X]
    exact ⟨(map_mul P.1 _ _).trans_le (mul_le_one' h.1 hx), by rw [P.searchProcedureMvPolynomial h.1 hx, h.2]⟩

private theorem subBound_82 (hA : A.degree = n) (hg : 2 * genusImpl k L + 1 ≤ n)
    (P : valuationSubringInProof k L) : ¬pImpl A ≤ pImpl (A - mvPolynomialEqAeval P) := by
  intro h
  have h₁ := canonicalHeightsEqDegree (D := A) (by omega)
  have h₂ := canonicalHeightsEqDegree (D := A - mvPolynomialEqAeval P) (by rw [map_sub, Finsupp.degree_single]; omega)
  have hle : A - mvPolynomialEqAeval P ≤ A := sub_le_self _ (Finsupp.single_nonneg.2 zero_le_one)
  rw [canonicalHeights_2, le_antisymm (withZeroExpLeExpLe hle) h, ← canonicalHeights_2, map_sub, Finsupp.degree_single] at h₂
  omega

private theorem addMembership_45 (hA : A.degree = n) (hg : 2 * genusImpl k L + 1 ≤ n)
    (hc : ArithmeticCondition_17 k c) (he : Submodule.span k (Set.range e) = pImpl A) (T : Finset (valuationSubringInProof k L))
    (hT : T.card ≤ c) : ∃ la : io → Fin (c + 1), ∀ P ∈ T, WithZeroExpCondition A (arithmeticInProof_28 e la) P := by
  obtain ⟨la, hla⟩ := addMembership_14 hc e T hT (fun P => pImpl (A - mvPolynomialEqAeval P)) fun P _ => by
    rw [he]
    exact subBound_82 hA hg P
  exact ⟨la, fun P hP => (subIff_34 (he ▸ submoduleMembership_41 e la)).2 (hla P hP)⟩

omit [IsAlgClosed k] [submoduleInProof_4 k L] in
private theorem finCasesEq_36 (finiteIndexInProof_46 la₁ la₂ : io → Fin (c + 1)) :
    arithmeticInProof_11 e ![finiteIndexInProof_46, la₁, la₂] = ![arithmeticInProof_28 e finiteIndexInProof_46, arithmeticInProof_28 e la₁, arithmeticInProof_28 e la₂] := by
  funext i
  fin_cases i <;> rfl

theorem addMembership_38 {n₀ : ℕ} (hA : A.degree = n) (hg : 2 * genusImpl k L + 1 ≤ n)
    (hc : ArithmeticCondition_17 k c) (hn₀ : 1 ≤ n₀) (hcnImpl : n₀ * n + n ≤ c)
    (he : Submodule.span k (Set.range e) = pImpl A) (T : Finset (valuationSubringInProof k L)) (hcard : T.card ≤ n₀) :
    ∃ (la : Fin 3 → io → Fin (c + 1)) (G : k[X][Y]), CoeffConditionNatDegreeMvData A (arithmeticInProof_11 e la) G ∧
      ∀ P ∈ T, MvPolynomialSubtypeCondition (arithmeticInProof_6 (arithmeticInProof_11 e la)) (arithmeticInProof_10 (arithmeticInProof_11 e la)) G P := by
  classical
  obtain ⟨T', hT', hcardImpl, hsub⟩ :
      ∃ T' : Finset (valuationSubringInProof k L), T'.Nonempty ∧ T'.card ≤ n₀ ∧ T ⊆ T' := by
    rcases T.eq_empty_or_nonempty with rfl | hT
    · obtain ⟨P⟩ := (instInfiniteValuationSubring (k := k) (F := L)).nonempty
      exact ⟨{P}, Finset.singleton_nonempty P, by simpa using hn₀, Finset.empty_subset _⟩
    · exact ⟨T, hT, hcard, subset_rfl⟩
  have hLa_2 : n₀ ≤ c := by nlinarith
  obtain ⟨finiteIndexInProof_46, hAddMembershipHcard⟩ := addMembership_45 hA hg hc he T' (hcardImpl.trans hLa_2)
  obtain ⟨la₁, la₂, G, hG, hgood⟩ := addMembership_24 hA hg hc hcnImpl he T' hT' hcardImpl
    (he ▸ submoduleMembership_41 e finiteIndexInProof_46) hAddMembershipHcard
  refine ⟨![finiteIndexInProof_46, la₁, la₂], G, by rw [finCasesEq_36]; exact hG, fun P hP => ?_⟩
  rw [finCasesEq_36]
  exact hgood P (hsub hP)

theorem valuationIdentityLeOne_2 (hA : A.degree = n) (hg : 2 * genusImpl k L + 1 ≤ n)
    (hc : ArithmeticCondition_17 k c) (hcnImpl : 8 * n ^ 4 ≤ c) (he : Submodule.span k (Set.range e) = pImpl A) :
    ∃ (la : Fin 3 → io → Fin (c + 1)) (G : k[X][Y]), CoeffConditionNatDegreeMvData A (arithmeticInProof_11 e la) G ∧
      ∀ P, P.valuationIdentity (arithmeticInProof_11 e la 0) + A P ≤ 1 := by
  classical
  have hn : 1 ≤ n := by omega
  have ltTransPolynomialIdentityLt : n ^ 3 ≤ n ^ 4 := Nat.pow_le_pow_right hn (by norm_num)
  have zModCastHom_3 : n ^ 2 ≤ n ^ 4 := Nat.pow_le_pow_right hn (by norm_num)
  have depCondition_6 : n ≤ n ^ 4 := by simpa using Nat.pow_le_pow_right hn (by norm_num : 1 ≤ 4)
  obtain ⟨la, G, hG, -⟩ := addMembership_38 (c := 2 * n) (n₀ := 1) (T := ∅) hA hg
    (hc.mono (by omega)) le_rfl (by omega) he (by simp)
  have hPolynomialDvdG : G.natDegree = n := by have := hG.natDegreeEqDegree; omega
  have inlInr := hG.finsuppEqAdd.resultantDerivativeNeZero hG.mvPolynomialInProof_17
  have hTotalDegreeLeD : (resultantDerivative G.natDegree G).natDegree ≤ 2 * n ^ 2 := by
    rw [← hPolynomialDvdG]
    exact resultantDerivativeLePow (coeffLeD_3 hG.coeffConditionNatDegree)
  obtain ⟨a, ha⟩ : ∃ a : Fin (2 * n ^ 2 + 1), (resultantDerivative G.natDegree G).eval (-((a : ℕ) : k)) ≠ 0 := by
    by_contra! H
    have hinj := (hc.mono (by omega : 2 * n ^ 2 ≤ c)).injectiveAlgebraMap
    have hsub : (Finset.univ.image fun a : Fin (2 * n ^ 2 + 1) => -((a : ℕ) : k)) ⊆
        (resultantDerivative G.natDegree G).roots.toFinset := fun r hr => by
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hr
      exact Multiset.mem_toFinset.2 ((mem_roots inlInr).2 (H a))
    have h₁ := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ fun a b h => hinj (neg_injective h), Finset.card_univ,
      Fintype.card_fin] at h₁
    have h₂ := (Multiset.toFinset_card_le _).trans (card_roots' (resultantDerivative G.natDegree G))
    omega
  set s := arithmeticInProof_11 e la with hs
  set b : k := ((a : ℕ) : k) with hb
  obtain ⟨hs0, -⟩ := hG.lamNeZero
  have hbdImpl : ∀ i, (la 1 i : ℕ) + a * la 0 i < c + 1 := fun i => by
    have h₁ := (la 1 i).isLt
    have h₀ := (la 0 i).isLt
    have hlt := a.isLt
    calc (la 1 i : ℕ) + a * la 0 i ≤ 2 * n + 2 * n ^ 2 * (2 * n) := by gcongr <;> omega
      _ < c + 1 := by nlinarith
  let finiteIndexInProof_46 : io → Fin (c + 1) := fun i => ⟨la 1 i + a * la 0 i, hbdImpl i⟩
  have hs₀ : arithmeticInProof_28 e finiteIndexInProof_46 = (arithmeticInProof_6 s + algebraMap k L b) * s 0 := by
    rw [add_mul, arithmeticInProof_6, div_mul_cancel₀ _ hs0]
    simp only [arithmeticInProof_28, finiteIndexInProof_46, hs, arithmeticInProof_11, hb, map_natCast, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    ring
  have hxb : arithmeticInProof_6 s + algebraMap k L b ≠ 0 := fun h =>
    transcendentalIffRange.1 hG.transcendental ⟨-b, by rw [map_neg]; exact (eq_neg_of_add_eq_zero_left h).symm⟩
  have hNeInProof : arithmeticInProof_28 e finiteIndexInProof_46 ≠ 0 := by rw [hs₀]; exact mul_ne_zero hxb hs0
  have hbound : ∀ P : valuationSubringInProof k L, P.valuationIdentity (arithmeticInProof_28 e finiteIndexInProof_46) + A P ≤ 1 := by
    intro P
    by_cases h0 : WithZeroExpCondition A (s 0) P
    · have hx : P.1 (arithmeticInProof_6 s) ≤ 1 := (hG.iffMaxIdentityFinsupp P).2 h0
      have hxa : P.valuationIdentity (arithmeticInProof_6 s + algebraMap k L b) ≤ 1 := by
        by_cases hlt : P.1 (arithmeticInProof_6 s + algebraMap k L b) < 1
        · have logHeightLeFinrank : P.ev (arithmeticInProof_6 s) = -b := P.optionEquivLeftEqAeval (by rwa [map_neg, sub_neg_eq_add])
          have hMvPolynomialIdentity_3 := aevalEqEval_66 P hx (resultantDerivative G.natDegree G)
          have isIntegralInProof_183 : P.1 (aeval (arithmeticInProof_6 s) (resultantDerivative G.natDegree G)) = 1 := by
            refine le_antisymm hMvPolynomialIdentity_3.1 (not_lt.1 fun hlt' => ha ?_)
            rw [← logHeightLeFinrank, ← hMvPolynomialIdentity_3.2]
            exact (P.valuationIff_7 hMvPolynomialIdentity_3.1).2 hlt'
          have h1 := (hG.finsuppEqAdd.leRflOneBound hx isIntegralInProof_183).valuationIdentityEqOne_2 hG.finsuppEqAdd.monic
            hG.finsuppEqAdd.aeval_eq_zero hG.finsuppEqAdd.intermediateFieldEqTop
          rw [logHeightLeFinrank, map_neg, sub_neg_eq_add] at h1
          exact h1.le
        · have h₁ : 0 ≤ P.valuationIdentity (arithmeticInProof_6 s + algebraMap k L b) :=
            (P.vAddIffValuation _).2 (P.1.map_add_le hx (algebraMapLeOne P b))
          have h₂ : ¬0 < P.valuationIdentity (arithmeticInProof_6 s + algebraMap k L b) := fun h => hlt ((P.valuationIdentityPos hxb).1 h)
          omega
      rw [hs₀, P.orderIdentity_2 hxb hs0, (valuationIdentityIff_6 hs0).1 h0]
      omega
    · have h1 : WithZeroExpCondition A (s 1) P := (hG.free P).resolve_left h0
      have hlt : P.1 (algebraMap k L b * s 0) < P.1 (s 1) := by
        rw [map_mul, h1]
        exact (mul_le_of_le_one_left' (algebraMapLeOne P b)).trans_lt
          (lt_of_le_of_ne (withZeroIff.1 (hG.mem 0) P) h0)
      have hex : WithZeroExpCondition A (arithmeticInProof_28 e finiteIndexInProof_46) P := by
        rw [hs₀, add_mul, arithmeticInProof_6, div_mul_cancel₀ _ hs0, WithZeroExpCondition,
          P.1.map_add_eq_of_lt_left hlt]
        exact h1
      rw [(valuationIdentityIff_6 hNeInProof).1 hex]
      omega
  obtain ⟨Z, -, hZImpl⟩ := cardIff_3 (he ▸ submoduleMembership_41 e finiteIndexInProof_46) hNeInProof
  obtain ⟨P₀, hP₀⟩ := Infinite.exists_notMem_finset Z
  obtain ⟨la₁, la₂, G', hG', -⟩ := addMembership_24 (n₀ := 1) hA hg hc (by omega) he {P₀}
    (Finset.singleton_nonempty _) (by simp) (he ▸ submoduleMembership_41 e finiteIndexInProof_46) fun P hP => by
      rw [Finset.mem_singleton.1 hP]
      by_contra h
      exact hP₀ ((hZImpl P₀).2 h)
  exact ⟨![finiteIndexInProof_46, la₁, la₂], G', by rw [finCasesEq_36]; exact hG', hbound⟩

theorem CoeffConditionNatDegreeMvData.valuationSubringIdentity_42 {s : Fin 3 → L} {G : k[X][Y]} (h : CoeffConditionNatDegreeMvData A s G)
    (hA : A.degree = n) (hg : 2 * genusImpl k L + 1 ≤ n) (hc : ArithmeticCondition_17 k c) (hcnImpl : 8 * n ^ 4 ≤ c)
    (he : Submodule.span k (Set.range e) = pImpl A) :
    ∃ (la : Fin 3 → io → Fin (c + 1)) (G' : k[X][Y]), CoeffConditionNatDegreeMvData A (arithmeticInProof_11 e la) G' ∧
      ∀ P : valuationSubringInProof k L, (P.1 (arithmeticInProof_6 s) ≤ 1 ∧ P.1 (aeval (arithmeticInProof_6 s) (resultantDerivative n G)) = 1) ∨
        MvPolynomialSubtypeCondition (arithmeticInProof_6 (arithmeticInProof_11 e la)) (arithmeticInProof_10 (arithmeticInProof_11 e la)) G' P := by
  classical
  have hn : 1 ≤ n := by omega
  have zModCastHom_3 : n ^ 2 ≤ n ^ 4 := Nat.pow_le_pow_right hn (by norm_num)
  have depCondition_6 : n ≤ n ^ 4 := by simpa using Nat.pow_le_pow_right hn (by norm_num : 1 ≤ 4)
  have hPolynomialDvdG : G.natDegree = n := by have := h.natDegreeEqDegree; omega
  have inlInr : resultantDerivative n G ≠ 0 := hPolynomialDvdG ▸ h.finsuppEqAdd.resultantDerivativeNeZero h.mvPolynomialInProof_17
  have hTotalDegreeLeD : (resultantDerivative n G).natDegree ≤ 2 * n ^ 2 :=
    resultantDerivativeLePow (hPolynomialDvdG ▸ coeffLeD_3 h.coeffConditionNatDegree)
  obtain ⟨hs0, -⟩ := h.lamNeZero
  obtain ⟨Z₀, dependsOnInProof_13, hCardIffMem⟩ := cardIff_3 (h.mem 0) hs0
  have hInrEqElim : ∀ r : k, ∃ Z : Finset (valuationSubringInProof k L), Z.card ≤ n ∧
      ∀ P, P.1 (arithmeticInProof_6 s) ≤ 1 → P.1 (arithmeticInProof_6 s - algebraMap k L r) < 1 → P ∈ Z := by
    intro r
    have hfac : s 1 - algebraMap k L r * s 0 = (arithmeticInProof_6 s - algebraMap k L r) * s 0 := by
      rw [sub_mul, arithmeticInProof_6, div_mul_cancel₀ _ hs0]
    have hmem : s 1 - algebraMap k L r * s 0 ∈ pImpl A := by
      rw [← Algebra.smul_def]
      exact sub_mem (h.mem 1) (Submodule.smul_mem _ r (h.mem 0))
    have hxr : arithmeticInProof_6 s - algebraMap k L r ≠ 0 := fun h' =>
      transcendentalIffRange.1 h.transcendental ⟨r, (sub_eq_zero.1 h').symm⟩
    obtain ⟨Z, hZImpl, hZ'⟩ := cardIff_3 hmem (by rw [hfac]; exact mul_ne_zero hxr hs0)
    refine ⟨Z, by omega, fun P hx hlt => (hZ' P).2 fun hex => hlt.ne ?_⟩
    rw [WithZeroExpCondition, hfac, map_mul, (h.iffMaxIdentityFinsupp P).1 hx] at hex
    exact mul_right_cancel₀ WithZero.exp_ne_zero (hex.trans (one_mul _).symm)
  choose AevalMatrixCondition hInrEqElim using hInrEqElim
  let T := Z₀ ∪ (resultantDerivative n G).roots.toFinset.biUnion AevalMatrixCondition
  have hT : T.card ≤ 2 * n ^ 3 + n :=
    calc T.card ≤ Z₀.card + ((resultantDerivative n G).roots.toFinset.biUnion AevalMatrixCondition).card :=
          Finset.card_union_le _ _
      _ ≤ n + (resultantDerivative n G).roots.toFinset.card * n :=
          add_le_add (by omega) (Finset.card_biUnion_le_card_mul _ _ _ fun r _ => (hInrEqElim r).1)
      _ ≤ n + 2 * n ^ 2 * n := by
          gcongr
          exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans hTotalDegreeLeD)
      _ = 2 * n ^ 3 + n := by ring
  obtain ⟨la, G', hG', hgood⟩ := addMembership_38 (n₀ := 2 * n ^ 3 + n) hA hg hc (by omega)
    (by nlinarith) he T hT
  refine ⟨la, G', hG', fun P => ?_⟩
  by_cases hP : P ∈ T
  · exact Or.inr (hgood P hP)
  · have h0 : WithZeroExpCondition A (s 0) P := by
      by_contra h0
      exact hP (Finset.mem_union_left _ ((hCardIffMem P).2 h0))
    have hx := (h.iffMaxIdentityFinsupp P).2 h0
    have logHeightLeFinrank := aevalEqEval_66 P hx (resultantDerivative n G)
    refine Or.inl ⟨hx, le_antisymm logHeightLeFinrank.1 (not_lt.1 fun hlt => hP ?_)⟩
    have hr : (resultantDerivative n G).eval (P.ev (arithmeticInProof_6 s)) = 0 := logHeightLeFinrank.2 ▸ (P.valuationIff_7 logHeightLeFinrank.1).2 hlt
    exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨_,
      Multiset.mem_toFinset.2 ((mem_roots inlInr).2 hr), (hInrEqElim _).2 P hx (P.specMapIdentity hx)⟩)

theorem laLeValuationSubring (hA : A.degree = n) (hg : 2 * genusImpl k L + 1 ≤ n) (hc : ArithmeticCondition_17 k c)
    (hcnImpl : 8 * n ^ 4 ≤ c) (he : Submodule.span k (Set.range e) = pImpl A) :
    ∃ (la la' : Fin 3 → io → Fin (c + 1)) (G G' : k[X][Y]), CoeffConditionNatDegreeMvData A (arithmeticInProof_11 e la) G ∧
      CoeffConditionNatDegreeMvData A (arithmeticInProof_11 e la') G' ∧ (∀ P, P.valuationIdentity (arithmeticInProof_11 e la 0) + A P ≤ 1) ∧
      (∀ P : valuationSubringInProof k L, (P.1 (arithmeticInProof_6 (arithmeticInProof_11 e la)) ≤ 1 ∧
          P.1 (aeval (arithmeticInProof_6 (arithmeticInProof_11 e la)) (resultantDerivative n G)) = 1) ∨
        MvPolynomialSubtypeCondition (arithmeticInProof_6 (arithmeticInProof_11 e la')) (arithmeticInProof_10 (arithmeticInProof_11 e la')) G' P) ∧
      ∀ P, MvPolynomialSubtypeCondition (arithmeticInProof_6 (arithmeticInProof_11 e la)) (arithmeticInProof_10 (arithmeticInProof_11 e la)) G P ∨
        MvPolynomialSubtypeCondition (arithmeticInProof_6 (arithmeticInProof_11 e la')) (arithmeticInProof_10 (arithmeticInProof_11 e la')) G' P := by
  obtain ⟨la, G, hG, fMembership⟩ := valuationIdentityLeOne_2 hA hg hc hcnImpl he
  obtain ⟨la', G', hG', sinInProof_4⟩ := hG.valuationSubringIdentity_42 hA hg hc hcnImpl he
  have hPolynomialDvdG : G.natDegree = n := by have := hG.natDegreeEqDegree; omega
  refine ⟨la, la', G, G', hG, hG', fMembership, sinInProof_4, fun P => (sinInProof_4 P).imp_left fun hP => ?_⟩
  exact hG.finsuppEqAdd.leRflOneBound hP.1 (by rw [hPolynomialDvdG]; exact hP.2)

end Arithmetic.CurveReduction
