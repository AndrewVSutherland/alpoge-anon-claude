module
public import P.SmallPlaneModels.SectionLatticeNorms.NatDegreeMonomialLeAsSumRange
public import P.SmallPlaneModels.ChartEquations.DegreeLtDegreeCoeffConditionLaData
public import P.SmallPlaneModels.ChartEquations.SpecCommRingCatCondition
public import P.SmallPlaneModels.ChartEquations.NatDegreeEqMatrixCharpoly
public import P.SmallPlaneModels.ChartEquations.ResultantDerivativeNeMonic
public import P.SmallPlaneModels.ChartEquations.LeRflOneBound
public import P.SmallPlaneModels.ChartEquations.Polynomial

@[expose] public section

noncomputable section

open NumberField Polynomial AlgebraicFunctionFields.V FunctionFieldDifferentials
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

namespace subringInProof_31

variable {Ω : Type} {F : Ω → Type} [∀ o, Field (F o)] [∀ o, NumberField (F o)] {H : Ω → ℝ}

theorem oMembership_7 (q : ℚ) : (fun o => (q : F o)) ∈ subringInProof_31 F H := by
  have h1 := intCast_mem (subringInProof_31 F H) q.num
  have h2 := detDistinct (_root_.natCast_mem (subringInProof_31 F H) q.den)
  convert (subringInProof_31 F H).mul_mem h1 h2 using 1
  funext o
  simp [Rat.cast_def, div_eq_mul_inv]

theorem mvPolynomialMemSubring_3 {ι : Type} (b : ι → ∀ o, F o) (hb : ∀ i, b i ∈ subringInProof_31 F H) (p : MvPolynomial ι ℚ) :
    (fun o => MvPolynomial.aeval (fun i => b i o) p) ∈ subringInProof_31 F H := by
  induction p using MvPolynomial.induction_on with
  | C q =>
    convert oMembership_7 (F := F) (H := H) q using 1
    funext o
    simp
  | add p q hp hq =>
    convert (subringInProof_31 F H).add_mem hp hq using 1
    funext o
    simp
  | mul_X p i hp =>
    convert (subringInProof_31 F H).mul_mem hp (hb i) using 1
    funext o
    simp

theorem valueMembership_2 (D : (subringInProof_31 F H)[X]) (N i : ℕ) :
    (fun o => (natDegreeLeadingCoeff N (D.map (valueImpl o))).coeff i) ∈ subringInProof_31 F H := by
  refine yMemSubring (α := Fin (D.natDegree + 1) × Fin (D.natDegree + 1))
    (fun differentiableOnIdentity => ⟨fun o => (D.coeff differentiableOnIdentity.1).1 o * ((D.coeff differentiableOnIdentity.2).1 o)⁻¹,
      (subringInProof_31 F H).mul_mem (D.coeff differentiableOnIdentity.1).2 (detDistinct (D.coeff differentiableOnIdentity.2).2)⟩) fun o => ?_
  rw [natDegreeLeadingCoeff, coeff_X_pow_mul', coeff_mul_C]
  split_ifs with h
  · by_cases hk : i - (N - (D.map (valueImpl o)).natDegree) ≤ D.natDegree
    · refine Or.inr ⟨(⟨_, Nat.lt_succ_of_le hk⟩,
        ⟨(D.map (valueImpl o)).natDegree, Nat.lt_succ_of_le natDegree_map_le⟩), ?_⟩
      rw [leadingCoeff, coeff_map, coeff_map]
      rfl
    · refine Or.inl ?_
      rw [coeff_eq_zero_of_natDegree_lt (natDegree_map_le.trans_lt (not_le.1 hk)), zero_mul]
  · exact Or.inl rfl

theorem matrixCharpolyMembership {r : ℕ} (B : ∀ o, (F o)[X]) (hB : ∀ o, (B o).Monic) (hr : ∀ o, (B o).natDegree = r)
    (hc : ∀ i, (fun o => (B o).coeff i) ∈ subringInProof_31 F H) :
    (∀ j, (fun o => (matrixCharpoly r (B o)).coeff j) ∈ subringInProof_31 F H) ∧
      ∀ i, (fun o => consMatrixCharpoly r (B o) i) ∈ subringInProof_31 F H := by
  obtain ⟨p, a, hpa⟩ := natDegreeEqMatrixCharpoly r
  refine ⟨fun j => ?_, fun i => ?_⟩
  · convert mvPolynomialMemSubring_3 (fun i : Fin r => fun o => (B o).coeff i) (fun i => hc i) (p j) using 1
    funext o
    exact (hpa (F o) (B o) (hB o) (hr o)).1 j
  · convert mvPolynomialMemSubring_3 (fun i : Fin r => fun o => (B o).coeff i) (fun i => hc i) (a i) using 1
    funext o
    exact (hpa (F o) (B o) (hB o) (hr o)).2 i

end subringInProof_31

theorem injectiveIdentity_7 {N : ℕ} (p : Fin N → Fin N → Prop) :
    ∃ (r : ℕ) (first : Fin r → Fin N), ∀ (K : Type) (v : Fin N → K), (∀ i j, p i j ↔ v i = v j) →
      Function.Injective (fun k => v (first k)) ∧ ∀ i, ∃ k, v (first k) = v i := by
  classical
  set T : Finset (Fin N) := Finset.univ.filter fun i => ∀ j, p j i → i ≤ j
  refine ⟨T.card, fun k => (T.equivFin.symm k).1, fun K v hvImpl => ⟨fun k k' hkkImpl => ?_, fun i => ?_⟩⟩
  · have h1 := (Finset.mem_filter.1 (T.equivFin.symm k).2).2
    have h2 := (Finset.mem_filter.1 (T.equivFin.symm k').2).2
    have hle := h2 _ ((hvImpl _ _).2 hkkImpl)
    have hgeImpl := h1 _ ((hvImpl _ _).2 hkkImpl.symm)
    exact T.equivFin.symm.injective (Subtype.ext (le_antisymm hgeImpl hle))
  · have hNeInProof : (Finset.univ.filter fun j => p j i).Nonempty := ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, (hvImpl i i).2 rfl⟩⟩
    set j := (Finset.univ.filter fun j => p j i).min' hNeInProof
    have hj : p j i := (Finset.mem_filter.1 (Finset.min'_mem _ hNeInProof)).2
    have hjT : j ∈ T := Finset.mem_filter.2 ⟨Finset.mem_univ _, fun j' hj' => Finset.min'_le (Finset.univ.filter fun j => p j i) j'
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, (hvImpl _ _).2 (((hvImpl _ _).1 hj').trans ((hvImpl _ _).1 hj))⟩)⟩
    refine ⟨T.equivFin ⟨j, hjT⟩, ?_⟩
    simp only [Equiv.symm_apply_apply]
    exact (hvImpl _ _).1 hj

namespace BaseRedAlgebraMapOnFunData

variable {g d c : ℕ} {X : BaseRedAlgebraMapOnFunData g d} {α : Type} [Fintype α] {e : α → X.K} {la : Fin 3 → α → Fin (c + 1)}
  {G : X.F[X][Y]}

theorem AlgebraMapMapRingHomCondition.resultantDerivativeEqPow (hg : 2 ≤ g) (h : X.AlgebraMapMapRingHomCondition e la G) :
    (natDegreeLeadingCoeff (2 * (8 * g - 8) ^ 2) (resultantDerivative (8 * g - 8) G)).Monic ∧
      (natDegreeLeadingCoeff (2 * (8 * g - 8) ^ 2) (resultantDerivative (8 * g - 8) G)).natDegree = 2 * (8 * g - 8) ^ 2 := by
  have hc : CoeffConditionNatDegreeMvData _ _ _ := h
  obtain ⟨-, hMatrixBound_2, hBd, -⟩ := hc.finsuppEqAdd.resultantDerivativeNeMonic (h.natDegreeEqDegree hg) (h.coeffCondition_5 hg) rfl
  exact ⟨hMatrixBound_2, hBd⟩

theorem AlgebraMapMapRingHomCondition.valuationIdentityEqOne_12 (hg : 2 ≤ g) (h : X.AlgebraMapMapRingHomCondition e la G) {ι : Type} {a : ι → X.F}
    (ha : ∀ i, ∃ k, a k = consMatrixCharpoly (2 * (8 * g - 8) ^ 2)
      (natDegreeLeadingCoeff (2 * (8 * g - 8) ^ 2) (resultantDerivative (8 * g - 8) G)) i) :
    CoeffNatDegreeCondition (2 * (8 * g - 8) ^ 2).factorial
        (matrixCharpoly (2 * (8 * g - 8) ^ 2) (natDegreeLeadingCoeff (2 * (8 * g - 8) ^ 2) (resultantDerivative (8 * g - 8) G))) ∧
      ∀ t : X.L, t = algebraMap X.K X.L (aeval (arithmeticInProof_6 (arithmeticInProof_11 e la))
        (matrixCharpoly (2 * (8 * g - 8) ^ 2) (natDegreeLeadingCoeff (2 * (8 * g - 8) ^ 2) (resultantDerivative (8 * g - 8) G)))) →
      ∀ P : valuationSubringInProof X.existsCharZeroIsAlgClosed_2 X.L, P.1 (algebraMap X.K X.L (arithmeticInProof_6 (arithmeticInProof_11 e la))) ≤ 1 →
        (∀ i, P.ev t ≠ algebraMap X.F X.existsCharZeroIsAlgClosed_2 (a i)) → P.valuationIdentity (t - algebraMap X.existsCharZeroIsAlgClosed_2 X.L (P.ev t)) = 1 := by
  have hc : CoeffConditionNatDegreeMvData _ _ _ := h
  have hp := hc.finsuppEqAdd
  rw [show arithmeticInProof_6 (fun i => algebraMap X.K X.L (arithmeticInProof_11 e la i)) = algebraMap X.K X.L (arithmeticInProof_6 (arithmeticInProof_11 e la))
      from (map_div₀ _ _ _).symm,
    show arithmeticInProof_10 (fun i => algebraMap X.K X.L (arithmeticInProof_11 e la i)) = algebraMap X.K X.L (arithmeticInProof_10 (arithmeticInProof_11 e la))
      from (map_div₀ _ _ _).symm] at hp
  obtain ⟨-, -, -, hSubringGtMvPolynomial, hNatDegreeLeN, hspec⟩ := hp.resultantDerivativeNeMonic (h.natDegreeEqDegree hg) (h.coeffCondition_5 hg) rfl
  refine ⟨coeffNatDegreeLeRfl hSubringGtMvPolynomial hNatDegreeLeN, fun t ht P hx ha' => ?_⟩
  have hPolynomialDvdG : (G.map (mapRingHom (algebraMap X.F X.existsCharZeroIsAlgClosed_2))).natDegree = 8 * g - 8 := by
    rw [natDegree_map_eq_of_injective (map_injective _ (algebraMap X.F X.existsCharZeroIsAlgClosed_2).injective), h.natDegreeEqDegree hg]
  have hae : aeval (algebraMap X.K X.L (arithmeticInProof_6 (arithmeticInProof_11 e la)))
      ((matrixCharpoly (2 * (8 * g - 8) ^ 2) (natDegreeLeadingCoeff (2 * (8 * g - 8) ^ 2) (resultantDerivative (8 * g - 8) G))).map
        (algebraMap X.F X.existsCharZeroIsAlgClosed_2)) = t := by
    rw [aeval_map_algebraMap, aeval_algebraMap_apply, ht]
  have key := hp.aevalEqValuationIdentity_2 (a := fun i => algebraMap X.F X.existsCharZeroIsAlgClosed_2
    (consMatrixCharpoly (2 * (8 * g - 8) ^ 2) (natDegreeLeadingCoeff (2 * (8 * g - 8) ^ 2) (resultantDerivative (8 * g - 8) G)) i))
    (fun b hb => hspec b (by rwa [hPolynomialDvdG] at hb)) hx (fun i => by
      obtain ⟨k, hk⟩ := ha i
      rw [hae, ← hk]
      exact ha' k)
  rw [hae] at key
  exact key.2.2

end BaseRedAlgebraMapOnFunData

theorem BaseRedAlgebraMapOnFunData.matrixCharpolyIdentity {s : BasisBranchData} {d : ℕ} {X : BaseRedAlgebraMapOnFunData s.σ.g d}
    {e : Fin (corollariesLogCotangent s.σ.g d) → X.K} (γ : s.σ.Γ → TendstoFinsetSumCondition s.σ.g d) (hchart : ∀ c, ∃ G, X.AlgebraMapMapRingHomCondition e (γ c) G)
    {G₀ G₁ : X.F[X][Y]} (h₀ : X.AlgebraMapMapRingHomCondition e (γ s.σ.chartSize) G₀) (h₁ : X.AlgebraMapMapRingHomCondition e (γ (s.σ.base 1)) G₁)
    (hcov : X.ElimCondition_2 e (γ (s.σ.base 0)) (γ (s.σ.base 1)) G₀ G₁)
    (hAevalGtElim_2 : ∀ P : valuationSubringInProof X.existsCharZeroIsAlgClosed_2 X.L,
      P.valuationIdentity (algebraMap X.K X.L (arithmeticInProof_11 e (γ s.σ.chartSize) 0)) + X.singleEqMul_2 P ≤ 1)
    (hd : s.β.d = (2 * (8 * s.σ.g - 8) ^ 2).factorial) (hr : 2 ≤ s.β.r) {a : Fin s.β.r → X.F}
    (ha : Function.Injective a)
    (hvalImpl : ∀ i, ∃ k, a k = consMatrixCharpoly (2 * (8 * s.σ.g - 8) ^ 2)
      (natDegreeLeadingCoeff (2 * (8 * s.σ.g - 8) ^ 2) (resultantDerivative (8 * s.σ.g - 8) G₀)) i)
    (sinInProof_4 : ∀ l (hl : l ∉ X.S), ∃ c c' : s.σ.Γ, X.IntermediateFieldReductionCondition e (X.place l hl) (γ c) (γ c')) :
    ∃ C : PairHeightOneSpectrumRangeLaData γ X e, C.π = matrixCharpoly (2 * (8 * s.σ.g - 8) ^ 2)
      (natDegreeLeadingCoeff (2 * (8 * s.σ.g - 8) ^ 2) (resultantDerivative (8 * s.σ.g - 8) G₀)) ∧ C.a = a := by
  classical
  choose G hG using hchart
  have hG₀ : G (s.σ.base 0) = G₀ := (hG _).fieldIdentity_2.isomorphicImpl h₀.fieldIdentity_2
  have hG₁ : G (s.σ.base 1) = G₁ := (hG _).fieldIdentity_2.isomorphicImpl h₁.fieldIdentity_2
  obtain ⟨hmonImpl, hbrImpl⟩ := h₀.valuationIdentityEqOne_12 s.σ.two_le hvalImpl
  refine ⟨⟨G, matrixCharpoly (2 * (8 * s.σ.g - 8) ^ 2)
      (natDegreeLeadingCoeff (2 * (8 * s.σ.g - 8) ^ 2) (resultantDerivative (8 * s.σ.g - 8) G₀)), a,
    fun l => if hl : l ∈ X.S then (s.σ.chartSize, s.σ.chartSize) else
      ((sinInProof_4 l hl).choose, (sinInProof_4 l hl).choose_spec.choose), hG, ?_, hAevalGtElim_2, ?_, hr, ha, hbrImpl, fun l hl => ?_⟩,
    rfl, rfl⟩
  · rw [hG₀, hG₁]
    exact hcov
  · rw [hd]
    exact hmonImpl
  · simp only [hl, ↓reduceDIte]
    exact (sinInProof_4 l hl).choose_spec.choose_spec

end Arithmetic.CurveReduction
