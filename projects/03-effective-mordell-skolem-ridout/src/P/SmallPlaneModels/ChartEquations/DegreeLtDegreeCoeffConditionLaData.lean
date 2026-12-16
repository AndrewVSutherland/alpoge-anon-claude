module
public import P.SmallPlaneModels.SectionLatticeNorms.ReductionIsPushout
public import P.SmallPlaneModels.ChartEquations.SubmoduleEqAlgebraMap
public import P.SmallPlaneModels.ChartEquations.LaLeValuationSubring
public import P.SmallPlaneModels.ChartEquations.AlgebraicIndependentGtIdeal

@[expose] public section

noncomputable section

namespace Arithmetic.CurveReduction

open NumberField AbcStatement Polynomial AlgebraicFunctionFields.V FunctionFieldDifferentials
open scoped Polynomial.Bivariate

namespace BaseRedAlgebraMapOnFunData

variable {g d : ℕ} (X : BaseRedAlgebraMapOnFunData g d) {c : ℕ}

abbrev singleEqMul_2 : Dv X.existsCharZeroIsAlgClosed_2 X.L := ((4 : ℕ) : ℤ) • supportValuationSubring X.existsCharZeroIsAlgClosed_2 (algebraMap X.K X.L X.x)

def AlgebraMapMapRingHomCondition {α : Type} [Fintype α] (e : α → X.K) (la : Fin 3 → α → Fin (c + 1)) (G : X.F[X][Y]) : Prop :=
  CoeffConditionNatDegreeMvData X.singleEqMul_2 (fun i => algebraMap X.K X.L (arithmeticInProof_11 e la i))
    (G.map (mapRingHom (algebraMap X.F X.existsCharZeroIsAlgClosed_2)))

def ElimCondition_2 {α : Type} [Fintype α] (e : α → X.K) (la la' : Fin 3 → α → Fin (c + 1)) (G G' : X.F[X][Y]) : Prop :=
  ∀ P : valuationSubringInProof X.existsCharZeroIsAlgClosed_2 X.L,
    MvPolynomialSubtypeCondition (algebraMap X.K X.L (arithmeticInProof_6 (arithmeticInProof_11 e la))) (algebraMap X.K X.L (arithmeticInProof_10 (arithmeticInProof_11 e la)))
      (G.map (mapRingHom (algebraMap X.F X.existsCharZeroIsAlgClosed_2))) P ∨
    MvPolynomialSubtypeCondition (algebraMap X.K X.L (arithmeticInProof_6 (arithmeticInProof_11 e la'))) (algebraMap X.K X.L (arithmeticInProof_10 (arithmeticInProof_11 e la')))
      (G'.map (mapRingHom (algebraMap X.F X.existsCharZeroIsAlgClosed_2))) P

structure DegreeLtDegreeCoeffConditionLaData (u v : X.K) (G : X.F[X][Y]) (k : ℕ) (s : X.K) (N : X.F[X][Y]) : Prop where
  degree_lt : N.degree < (8 * g - 8 : ℕ)
  coeffCondition_5 : CoeffCondition_5 (k * (8 * g - 8) ^ 2) N
  eq : aevalAeval u v N * derivationRatFunc X.F X.x u ^ k = s * aevalAeval u v (derivative G) ^ (k * (8 * g - 8))

variable {X} {α : Type} [Fintype α] {e : α → X.K} {la la' : Fin 3 → α → Fin (c + 1)} {G G' : X.F[X][Y]}

private theorem injectiveGtMapRingHom :
    Function.Injective fun G : X.F[X][Y] => G.map (mapRingHom (algebraMap X.F X.existsCharZeroIsAlgClosed_2)) :=
  map_injective _ (map_injective _ (algebraMap X.F X.existsCharZeroIsAlgClosed_2).injective)

private theorem aevalAevalEqAlgebraMap_2 (u v : X.K) (q : X.F[X][Y]) :
    aevalAeval (algebraMap X.K X.L u) (algebraMap X.K X.L v) (q.map (mapRingHom (algebraMap X.F X.existsCharZeroIsAlgClosed_2))) =
      algebraMap X.K X.L (aevalAeval u v q) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.map_add, map_add, hp, hq]
  | monomial n p =>
    simp [← C_mul_X_pow_eq_monomial, aeval_map_algebraMap, aeval_algebraMap_apply]

private theorem algebraMapIdentity_431 (s : Fin 3 → X.K) :
    algebraMap X.K X.L (arithmeticInProof_6 s) = arithmeticInProof_6 fun i => algebraMap X.K X.L (s i) :=
  map_div₀ _ _ _

private theorem algebraMapIdentity_571 (s : Fin 3 → X.K) :
    algebraMap X.K X.L (arithmeticInProof_10 s) = arithmeticInProof_10 fun i => algebraMap X.K X.L (s i) :=
  map_div₀ _ _ _

private theorem algebraMapInProof_81 : CoeffSubfieldCondition X.existsCharZeroIsAlgClosed_2 (algebraMap X.K X.L X.x) :=
  algebraMapInProof_13 X.existsCharZeroIsAlgClosed_2 X.L X.transcendental

theorem degreeEqMul (hg : 2 ≤ g) : X.singleEqMul_2.degree = (8 * g - 8 : ℕ) := by
  have hd := (degreeEqGenus (algebraMapInProof_81 (X := X))).1
  rw [X.genusIdentity] at hd
  rw [singleEqMul_2, map_zsmul, hd, smul_eq_mul, Nat.cast_sub (by omega)]
  push_cast
  ring

theorem algebraMapIdentity_267 (i : Fin 3) :
    algebraMap X.K X.L (arithmeticInProof_11 e la i) = arithmeticInProof_11 (fun a => algebraMap X.K X.L (e a)) la i := by
  simp [arithmeticInProof_11, arithmeticInProof_28, map_sum]

theorem mapRingHomIdentity_12 {G₁ : X.existsCharZeroIsAlgClosed_2[X][Y]}
    (h : CoeffConditionNatDegreeMvData X.singleEqMul_2 (arithmeticInProof_11 (fun a => algebraMap X.K X.L (e a)) la) G₁) :
    ∃ G : X.F[X][Y], G.map (mapRingHom (algebraMap X.F X.existsCharZeroIsAlgClosed_2)) = G₁ ∧ X.AlgebraMapMapRingHomCondition e la G := by
  have hm : arithmeticInProof_11 (fun a => algebraMap X.K X.L (e a)) la = fun i => algebraMap X.K X.L (arithmeticInProof_11 e la i) :=
    funext fun i => (algebraMapIdentity_267 i).symm
  rw [hm] at h
  have hp := h.finsuppEqAdd
  rw [← algebraMapIdentity_431, ← algebraMapIdentity_571] at hp
  obtain ⟨G₀, hG₀, -⟩ := hp.algebraicIndependentGtIdeal (F := X.F)
  exact ⟨G₀, hG₀, by rw [AlgebraMapMapRingHomCondition, hG₀]; exact h⟩

theorem AlgebraMapMapRingHomCondition.fieldIdentity_2 (h : X.AlgebraMapMapRingHomCondition e la G) :
    TranscendentalTranscendentalMonic (arithmeticInProof_6 (arithmeticInProof_11 e la)) (arithmeticInProof_10 (arithmeticInProof_11 e la)) G := by
  have hc : CoeffConditionNatDegreeMvData _ _ _ := h
  have hp := hc.finsuppEqAdd
  rw [← algebraMapIdentity_431, ← algebraMapIdentity_571] at hp
  obtain ⟨G₀, hG₀, h₀⟩ := hp.algebraicIndependentGtIdeal (F := X.F)
  rwa [injectiveGtMapRingHom hG₀] at h₀

theorem AlgebraMapMapRingHomCondition.natDegreeEqDegree (hg : 2 ≤ g) (h : X.AlgebraMapMapRingHomCondition e la G) : G.natDegree = 8 * g - 8 := by
  have hc : CoeffConditionNatDegreeMvData _ _ _ := h
  have := hc.natDegreeEqDegree
  rw [natDegree_map_eq_of_injective (map_injective _ (algebraMap X.F X.existsCharZeroIsAlgClosed_2).injective),
    degreeEqMul hg] at this
  exact_mod_cast this

theorem AlgebraMapMapRingHomCondition.coeffCondition_5 (hg : 2 ≤ g) (h : X.AlgebraMapMapRingHomCondition e la G) : CoeffCondition_5 (8 * g - 8) G := by
  have hc : CoeffConditionNatDegreeMvData _ _ _ := h
  have ht := hc.coeffConditionNatDegree
  rw [natDegree_map_eq_of_injective (map_injective _ (algebraMap X.F X.existsCharZeroIsAlgClosed_2).injective),
    h.natDegreeEqDegree hg] at ht
  exact ht.keyMvPolynomial (algebraMap X.F X.existsCharZeroIsAlgClosed_2).injective

theorem AlgebraMapMapRingHomCondition.lamNeZero (h : X.AlgebraMapMapRingHomCondition e la G) : arithmeticInProof_11 e la 0 ≠ 0 ∧
    aevalAeval (arithmeticInProof_6 (arithmeticInProof_11 e la)) (arithmeticInProof_10 (arithmeticInProof_11 e la)) (derivative G) ≠ 0 ∧
    derivationRatFunc X.F X.x (arithmeticInProof_6 (arithmeticInProof_11 e la)) ≠ 0 := by
  have hc : CoeffConditionNatDegreeMvData _ _ _ := h
  have hy := hc.finsuppEqAdd.aevalAevalIff.2 hc.mvPolynomialInProof_17
  rw [← algebraMapIdentity_431, ← algebraMapIdentity_571, derivative_map, aevalAevalEqAlgebraMap_2] at hy
  have hx := (iffMulIdentityOneIdentity algebraMapInProof_81).1 hc.mvPolynomialInProof_17
  rw [← algebraMapIdentity_431, ← algebraMapIdentity_25 X.existsCharZeroIsAlgClosed_2 X.L X.transcendental] at hx
  refine ⟨fun h0 => hc.lamNeZero.1 (by rw [h0, map_zero]), fun h0 => hy (by rw [h0, map_zero]),
    fun h0 => hx (by rw [h0, map_zero])⟩

theorem laLeOne (hg : 2 ≤ g) (hc : 8 * (8 * g - 8) ^ 4 ≤ c)
    (he : Submodule.span X.F (Set.range e) = X.bijectiveKer 4) :
    ∃ (la la' : Fin 3 → α → Fin (c + 1)) (G G' : X.F[X][Y]), X.AlgebraMapMapRingHomCondition e la G ∧ X.AlgebraMapMapRingHomCondition e la' G' ∧
      X.ElimCondition_2 e la la' G G' ∧
      ∀ P : valuationSubringInProof X.existsCharZeroIsAlgClosed_2 X.L, P.valuationIdentity (algebraMap X.K X.L (arithmeticInProof_11 e la 0)) + X.singleEqMul_2 P ≤ 1 := by
  have hm (la : Fin 3 → α → Fin (c + 1)) : arithmeticInProof_11 (fun a => algebraMap X.K X.L (e a)) la =
      fun i => algebraMap X.K X.L (arithmeticInProof_11 e la i) := funext fun i => (algebraMapIdentity_267 i).symm
  have heImpl : Submodule.span X.existsCharZeroIsAlgClosed_2 (Set.range fun a => algebraMap X.K X.L (e a)) = pImpl X.singleEqMul_2 :=
    submoduleEqAlgebraMap_2 X.transcendental he
  have hg' : 2 * genusImpl X.existsCharZeroIsAlgClosed_2 X.L + 1 ≤ 8 * g - 8 := by rw [X.genusIdentity]; omega
  obtain ⟨la, la', G₁, hScIdentity, h₁, h₁', valuationWithZero_4, -, hcov⟩ :=
    laLeValuationSubring (degreeEqMul hg) hg' (castNeZeroNe_6 _ c) hc heImpl
  obtain ⟨G, hG, hCoeffMemSubring⟩ := mapRingHomIdentity_12 h₁
  obtain ⟨G', hG', hInrInlIdentity⟩ := mapRingHomIdentity_12 h₁'
  refine ⟨la, la', G, G', hCoeffMemSubring, hInrInlIdentity, fun P => ?_, fun P => ?_⟩
  · simpa only [hG, hG', hm, algebraMapIdentity_431, algebraMapIdentity_571] using hcov P
  · rw [algebraMapIdentity_267]
    exact valuationWithZero_4 P

theorem AlgebraMapMapRingHomCondition.evalEqDerivative (hg : 2 ≤ g) (h : X.AlgebraMapMapRingHomCondition e la G) {s : X.K} (hs : s ∈ X.bijectiveKer 4) :
    ∃ A : X.F[X][Y], A.degree < (8 * g - 8 : ℕ) ∧ CoeffCondition_5 (8 * g - 8) A ∧
      s / arithmeticInProof_11 e la 0 * aevalAeval (arithmeticInProof_6 (arithmeticInProof_11 e la)) (arithmeticInProof_10 (arithmeticInProof_11 e la)) (derivative G) =
        aevalAeval (arithmeticInProof_6 (arithmeticInProof_11 e la)) (arithmeticInProof_10 (arithmeticInProof_11 e la)) A := by
  have hc : CoeffConditionNatDegreeMvData _ _ _ := h
  have hinj := map_injective _ (algebraMap X.F X.existsCharZeroIsAlgClosed_2).injective
  have hs' : algebraMap X.K X.L s ∈ pImpl (((1 : ℕ) : ℤ) • X.singleEqMul_2) := by
    rw [Nat.cast_one, one_smul]
    exact hs
  obtain ⟨q, hNatDegreeStrictBound, hqt, hq⟩ :=
    hc.finsuppEqAdd.degreeEqAevalAeval hc.coeffConditionNatDegree hc.mvPolynomialInProof_17 ((hc.placeIff 1 _).1 hs')
  have hp := hc.finsuppEqAdd
  rw [natDegree_map_eq_of_injective hinj, h.natDegreeEqDegree hg, Nat.add_sub_cancel_left] at hqt
  rw [← algebraMapIdentity_431, ← algebraMapIdentity_571] at hp hq
  rw [derivative_map, aevalAevalEqAlgebraMap_2, pow_one, ← map_div₀, ← map_mul] at hq
  obtain ⟨A, hA, hMem_22⟩ := hp.existsBaseChangeToAffine (F := X.F) hNatDegreeStrictBound hq.symm
  subst hA
  refine ⟨A, ?_, hqt.keyMvPolynomial (algebraMap X.F X.existsCharZeroIsAlgClosed_2).injective, hMem_22.symm⟩
  rw [degree_map_eq_of_injective hinj, natDegree_map_eq_of_injective hinj, h.natDegreeEqDegree hg] at hNatDegreeStrictBound
  exact hNatDegreeStrictBound

end BaseRedAlgebraMapOnFunData

end Arithmetic.CurveReduction
