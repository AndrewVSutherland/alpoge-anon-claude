import P.ArithmeticMiyaokaYau.PlaceIntegrality.SchemeFrame

noncomputable section

namespace Arithmetic.Parshin.ConeFintypeDecEqLabelData

open Module FunctionFieldCurves IntermediateField NumberField DynamicalSetting PluricanonicalDegree Polynomial
open SmoothCurve (embeddingInProof IsPullbackSpecCondition CoeffConditionCondition supportLogHeight)
open scoped Classical

namespace finiteDimensionalIntermediateField_3

variable {k K : Type} [Field k] [Field K] [Algebra k K] [IrreducibleSubmoduleCondition k K]

theorem algebraMapIff_3 (hM : PlaceValuationIdentityCondition_2) (hR : PlaceCondition_3) (Q : PlaceImpl k K) {a : K} (ha : a ≠ 0) :
    Q.oneLeFinrank 1 a ↔ a ∈ Q.R ∧ a⁻¹ ∉ Q.R := by
  rw [hR k K Q a, hR k K Q a⁻¹, Q.valuationIdentityIff ha, Q.valuationIdentityIff ha, Q.valuationIdentityIff (inv_ne_zero ha),
    Q.orderIdentity hM ha]
  omega

theorem cardMembership_11 (hM : PlaceValuationIdentityCondition_2) (Q : PlaceImpl k K) {ι : Type} (s : Finset ι) (f : ι → K)
    (h : ∀ i ∈ s, Q.oneLeFinrank 0 (f i)) : Q.oneLeFinrank 0 (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => exact Or.inr (by simp [Q.valuationIdentityIffExp hM])
  | insert j s hj ih =>
    rw [Finset.prod_insert hj]
    have := Q.algebraMapInProof_3 hM (h j (Finset.mem_insert_self j s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    rwa [add_zero] at this

theorem succPowSucc_2 (hM : PlaceValuationIdentityCondition_2) (Q : PlaceImpl k K) {n : ℤ} {a : K} (ha : Q.oneLeFinrank n a) (m : ℕ) :
    Q.oneLeFinrank (m * n) (a ^ m) := by
  induction m with
  | zero => exact Or.inr (by simp [Q.valuationIdentityIffExp hM])
  | succ m ih =>
    rw [pow_succ]
    have := Q.algebraMapInProof_3 hM ih ha
    convert this using 1
    push_cast
    ring

theorem leTransInProof_13 (hM : PlaceValuationIdentityCondition_2) (Q : PlaceImpl k K) {a : K} (ha : Q.oneLeFinrank 1 a) {m : ℕ} (hm : 0 < m) :
    Q.oneLeFinrank 1 (a ^ m) := by
  have h1 : (1 : ℤ) ≤ m := by exact_mod_cast hm
  exact Q.leTransInProof (by linarith) (succPowSucc_2 hM Q ha m)

theorem existsCard_3 (hZImpl : PlaceValuationIdentityCondition_6) (hD : ArithmeticCondition_127) (hP : AlgebraMapFiniteDimensionalCondition) {a : K}
    (ha : ∀ c : k, a ≠ algebraMap k K c) : ∃ Q : PlaceImpl k K, Q.oneLeFinrank 1 a := by
  have ha0 : a ≠ 0 := by simpa using ha 0
  by_contra hno
  have hle : ∀ Q : PlaceImpl k K, Q.valuationIdentity a ≤ 0 := fun Q => by
    by_contra hpos
    exact hno ⟨Q, (Q.valuationIdentityIff ha0).2 (by omega)⟩
  obtain ⟨hfin, valuationWithZero_4⟩ := hP k K a ha
  have hdegImpl := hD k K a ha0
  have h1 : (FunctionFieldCurves.evalLePow k a).sumMax = -(FunctionFieldCurves.evalLePow k a).asIdealEqP := by
    unfold FunctionFieldCurves.EqnLocallyOpensToBaseData.sumMax FunctionFieldCurves.EqnLocallyOpensToBaseData.asIdealEqP
    rw [Finsupp.sum, Finsupp.sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun Q _ => ?_
    rw [valuationIdentityIdentity_4 hZImpl ha0 Q]
    exact max_eq_right (by linarith [hle Q])
  have h2 : 0 < Module.finrank (IntermediateField.adjoin k {a}) K := Module.finrank_pos
  omega

theorem addZeroFinsupp (hC : CardInjectiveSupportMonomialPrimes) (hV : Val.ModelCondition) (X : Frame k K) {s : ℕ} (b : Fin s → k)
    (hB : AnalyticOnNhdSubfieldCondition X b) {w : ℕ} (hw : 0 < w) {φ : K} (hφ : φ ∈ X.R w 0) (l : Fin s)
    (y : PlaceImpl k K) (hy : y.oneLeFinrank 1 (X.x - algebraMap k K (b l))) : y.oneLeFinrank 1 (φ * endInProof_2 X b ^ w) := by
  obtain ⟨htrImpl, -, -, -, hO⟩ := hV.cardIffValuationIdentity k K X s b hB
  obtain ⟨-, -, hK, -, hConstantZeroIdentity⟩ := (hO y).2 (b l) hy
  have hContDiffAtIdentity_3 := (hC.placeCondition k K _ φ).1 hφ y
  simp only [add_zero, Finsupp.smul_apply, smul_eq_mul] at hContDiffAtIdentity_3
  rw [hK] at hContDiffAtIdentity_3
  have hNeInProof : X.x - algebraMap k K (b l) ≠ 0 := by
    intro h
    apply htrImpl
    rw [sub_eq_zero.mp h]
    exact isAlgebraic_algebraMap _
  have he : 1 ≤ y.valuationIdentity (X.x - algebraMap k K (b l)) := (y.valuationIdentityIff hNeInProof).1 hy
  have hdel : endInProof_2 X b = (X.x - algebraMap k K (b l)) *
      ∏ j ∈ Finset.univ.erase l, (X.x - algebraMap k K (b j)) :=
    (Finset.mul_prod_erase _ (fun i => X.x - algebraMap k K (b i)) (Finset.mem_univ l)).symm
  have hd : y.oneLeFinrank (y.valuationIdentity (X.x - algebraMap k K (b l))) (endInProof_2 X b) := by
    rw [hdel]
    have := y.algebraMapInProof_3 hC.unfoldVAdd (Or.inr le_rfl : y.oneLeFinrank (y.valuationIdentity (X.x - algebraMap k K (b l))) _)
      (cardMembership_11 hC.unfoldVAdd y (Finset.univ.erase l) (fun j => X.x - algebraMap k K (b j)) fun j hj =>
        Or.inr (hConstantZeroIdentity (b j) fun h => (Finset.ne_of_mem_erase hj) (hB.inj h)).symm.le)
    rwa [add_zero] at this
  have := y.algebraMapInProof_3 hC.unfoldVAdd hContDiffAtIdentity_3 (succPowSucc_2 hC.unfoldVAdd y hd w)
  refine y.leTransInProof ?_ this
  have hw1 : (1 : ℤ) ≤ w := by exact_mod_cast hw
  have hring : -((w : ℤ) * (y.valuationIdentity (X.x - algebraMap k K (b l)) - 1)) +
      (w : ℤ) * y.valuationIdentity (X.x - algebraMap k K (b l)) = w := by ring
  omega

end finiteDimensionalIntermediateField_3

theorem finiteDimensionalIntermediateField_3 : ArithmeticCondition_48 := by
  intro hC hV K _ _ _ X s b hB w i hw hi φ hφ l
  classical
  obtain ⟨htrImpl, hfd, -, -, -⟩ := hV.cardIffValuationIdentity AlgebraicClosureCarrier K X s b hB
  have : FiniteDimensional (IntermediateField.adjoin AlgebraicClosureCarrier {X.x}) K := hfd
  have hIntermediateFieldNeBot : IntermediateField.adjoin AlgebraicClosureCarrier {X.x} ≠ ⊥ := by
    intro h
    have hx : X.x ∈ IntermediateField.adjoin AlgebraicClosureCarrier {X.x} :=
      IntermediateField.mem_adjoin_simple_self AlgebraicClosureCarrier X.x
    rw [h, IntermediateField.mem_bot] at hx
    obtain ⟨c, hc⟩ := hx
    exact htrImpl (hc ▸ isAlgebraic_algebraMap c)
  have : IrreducibleSubmoduleCondition AlgebraicClosureCarrier (IntermediateField.adjoin AlgebraicClosureCarrier {X.x}) :=
    (hC.ratFunc_19 AlgebraicClosureCarrier K _ hIntermediateFieldNeBot).1
  have ha0 : ∀ c : AlgebraicClosureCarrier, X.x - algebraMap AlgebraicClosureCarrier K (b l) ≠ algebraMap AlgebraicClosureCarrier K c := by
    intro c hc
    apply htrImpl
    have : X.x = algebraMap AlgebraicClosureCarrier K (c + b l) := by rw [map_add, ← hc]; ring
    rw [this]
    exact isAlgebraic_algebraMap _
  have hane : X.x - algebraMap AlgebraicClosureCarrier K (b l) ≠ 0 := by simpa using ha0 0
  obtain ⟨Q, hQ⟩ := finiteDimensionalIntermediateField_3.existsCard_3 hC.ratFunc_4 hC.arithmeticCondition_2 hC.sumMax ha0
  let g := IntermediateField.AdjoinSimple.gen AlgebraicClosureCarrier X.x
  let u : IntermediateField.adjoin AlgebraicClosureCarrier {X.x} := g - algebraMap AlgebraicClosureCarrier _ (b l)
  have hu : algebraMap (IntermediateField.adjoin AlgebraicClosureCarrier {X.x}) K u =
      X.x - algebraMap AlgebraicClosureCarrier K (b l) := by
    simp only [u, g, map_sub, IntermediateField.AdjoinSimple.algebraMap_gen]
    rw [← IsScalarTower.algebraMap_apply]
  have hu0 : u ≠ 0 := by
    intro h
    rw [h, map_zero] at hu
    exact hane hu.symm
  let P := Q.finitePlaceEqFinrank (IntermediateField.adjoin AlgebraicClosureCarrier {X.x})
  have hQmem := (finiteDimensionalIntermediateField_3.algebraMapIff_3 hC.unfoldVAdd hC.placeCondition_2 Q hane).1 hQ
  have hoverImpl : ∀ Q' : PlaceImpl AlgebraicClosureCarrier K, Q'.finitePlaceEqFinrank (IntermediateField.adjoin AlgebraicClosureCarrier {X.x}) = P →
      Q'.oneLeFinrank 1 (X.x - algebraMap AlgebraicClosureCarrier K (b l)) := by
    intro Q' hQ'
    have hR : ∀ z : IntermediateField.adjoin AlgebraicClosureCarrier {X.x},
        algebraMap _ K z ∈ Q'.R ↔ algebraMap _ K z ∈ Q.R := by
      intro z
      have : z ∈ (Q'.finitePlaceEqFinrank (IntermediateField.adjoin AlgebraicClosureCarrier {X.x})).R ↔ z ∈ P.R := by rw [hQ']
      simpa [P, PlaceImpl.finitePlaceEqFinrank, ValuationSubring.mem_comap] using this
    rw [finiteDimensionalIntermediateField_3.algebraMapIff_3 hC.unfoldVAdd hC.placeCondition_2 Q' hane, ← hu, ← map_inv₀, hR, hR, map_inv₀,
      hu]
    exact hQmem
  have huP : P.oneLeFinrank 1 u := by
    rw [finiteDimensionalIntermediateField_3.algebraMapIff_3 hC.unfoldVAdd hC.placeCondition_2 P hu0]
    have h1 : u ∈ P.R ↔ algebraMap _ K u ∈ Q.R := by
      simp [P, PlaceImpl.finitePlaceEqFinrank, ValuationSubring.mem_comap]
    have h2 : u⁻¹ ∈ P.R ↔ algebraMap _ K u⁻¹ ∈ Q.R := by
      simp [P, PlaceImpl.finitePlaceEqFinrank, ValuationSubring.mem_comap]
    rw [h1, h2, map_inv₀, hu]
    exact hQmem
  have hψ : ∀ Q' : PlaceImpl AlgebraicClosureCarrier K, Q'.finitePlaceEqFinrank (IntermediateField.adjoin AlgebraicClosureCarrier {X.x}) = P →
      Q'.oneLeFinrank 1 ((φ * endInProof_2 X b ^ w) ^ i) := fun Q' h =>
    finiteDimensionalIntermediateField_3.leTransInProof_13 hC.unfoldVAdd Q'
      (finiteDimensionalIntermediateField_3.addZeroFinsupp hC hV X b hB hw hφ l Q' (hoverImpl Q' h)) hi
  have hvalImpl : ∀ Q' : PlaceImpl AlgebraicClosureCarrier K, Q'.finitePlaceEqFinrank (IntermediateField.adjoin AlgebraicClosureCarrier {X.x}) = P →
      Q'.val ((φ * endInProof_2 X b ^ w) ^ i) = 0 := fun Q' h =>
    Q'.aevalEqC hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2
      (by rw [map_zero, sub_zero]; exact hψ Q' h)
  obtain ⟨S, hS, hcoefImpl, hprodImpl⟩ := hC.ratFunc_35 AlgebraicClosureCarrier (IntermediateField.adjoin AlgebraicClosureCarrier {X.x}) K P
    ((φ * endInProof_2 X b ^ w) ^ i) (fun Q' h => Q'.leTransInProof (by norm_num) (hψ Q' h))
  have hd : 0 < Module.finrank (IntermediateField.adjoin AlgebraicClosureCarrier {X.x}) K := Module.finrank_pos
  have hnatImpl : (LinearMap.mulLeft (IntermediateField.adjoin AlgebraicClosureCarrier {X.x})
      ((φ * endInProof_2 X b ^ w) ^ i)).charpoly.natDegree =
      Module.finrank (IntermediateField.adjoin AlgebraicClosureCarrier {X.x}) K := LinearMap.charpoly_natDegree _
  have hmonImpl := LinearMap.charpoly_monic (LinearMap.mulLeft (IntermediateField.adjoin AlgebraicClosureCarrier {X.x})
      ((φ * endInProof_2 X b ^ w) ^ i))
  have hrhs : ∏ Q' ∈ S, (Polynomial.X - Polynomial.C (Q'.val ((φ * endInProof_2 X b ^ w) ^ i))) ^
      Q'.hasDerivAtEqEta (IntermediateField.adjoin AlgebraicClosureCarrier {X.x}) =
      (Polynomial.X : AlgebraicClosureCarrier[X]) ^ ∑ Q' ∈ S, Q'.hasDerivAtEqEta (IntermediateField.adjoin AlgebraicClosureCarrier {X.x}) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun Q' hQ' => ?_
    rw [hvalImpl Q' ((hS Q').2 hQ'), map_zero, sub_zero]
  rw [hrhs] at hprodImpl
  have hcoImpl : ∀ j, j ≤ Module.finrank (IntermediateField.adjoin AlgebraicClosureCarrier {X.x}) K →
      P.val ((LinearMap.mulLeft (IntermediateField.adjoin AlgebraicClosureCarrier {X.x})
        ((φ * endInProof_2 X b ^ w) ^ i)).charpoly.coeff j) =
      ((Polynomial.X : AlgebraicClosureCarrier[X]) ^
        ∑ Q' ∈ S, Q'.hasDerivAtEqEta (IntermediateField.adjoin AlgebraicClosureCarrier {X.x})).coeff j := by
    intro j hj
    have := congrArg (fun p : AlgebraicClosureCarrier[X] => p.coeff j) hprodImpl
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq,
      Finset.mem_range, hnatImpl] at this
    rw [ite_eq_left (by omega)] at this
    exact this
  have htop := hcoImpl _ le_rfl
  rw [← hnatImpl, hmonImpl.coeff_natDegree, hnatImpl, Polynomial.coeff_X_pow] at htop
  have honeImpl : P.val (1 : IntermediateField.adjoin AlgebraicClosureCarrier {X.x}) = 1 := by
    have := P.algebraMapEqC hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 (1 : AlgebraicClosureCarrier)
    rwa [map_one] at this
  rw [honeImpl] at htop
  have hm : Module.finrank (IntermediateField.adjoin AlgebraicClosureCarrier {X.x}) K =
      ∑ Q' ∈ S, Q'.hasDerivAtEqEta (IntermediateField.adjoin AlgebraicClosureCarrier {X.x}) := by
    by_contra hNeInProof
    rw [ite_eq_right hNeInProof] at htop
    exact one_ne_zero htop
  have hsub := hcoImpl (Module.finrank (IntermediateField.adjoin AlgebraicClosureCarrier {X.x}) K - 1) (by omega)
  rw [Polynomial.coeff_X_pow, ite_eq_right (by omega)] at hsub
  have htrace : Algebra.trace (IntermediateField.adjoin AlgebraicClosureCarrier {X.x}) K ((φ * endInProof_2 X b ^ w) ^ i) =
      -(LinearMap.mulLeft (IntermediateField.adjoin AlgebraicClosureCarrier {X.x})
        ((φ * endInProof_2 X b ^ w) ^ i)).charpoly.coeff
          (Module.finrank (IntermediateField.adjoin AlgebraicClosureCarrier {X.x}) K - 1) := by
    have : Nonempty (Fin (Module.finrank (IntermediateField.adjoin AlgebraicClosureCarrier {X.x}) K)) :=
      ⟨⟨0, hd⟩⟩
    rw [Algebra.trace_apply, LinearMap.trace_eq_matrix_trace _ (Module.finBasis _ K),
      Matrix.trace_eq_neg_charpoly_coeff, LinearMap.charpoly_toMatrix, Fintype.card_fin]
    rfl
  have hc1 := P.algebraMapInProof_8 hC.ratFunc_2
    (hcoefImpl (Module.finrank (IntermediateField.adjoin AlgebraicClosureCarrier {X.x}) K - 1))
  rw [hsub, map_zero, sub_zero] at hc1
  have hTrdegIdentity : P.oneLeFinrank 1 (Algebra.trace (IntermediateField.adjoin AlgebraicClosureCarrier {X.x}) K
      ((φ * endInProof_2 X b ^ w) ^ i)) := by
    rw [htrace]
    exact P.unfoldMapNeg hC.unfoldVAdd hc1
  have hMvPolynomialIdentity_50 := (hV.mvPolynomialInProof_55 AlgebraicClosureCarrier K X s b hB w φ hφ i).1
  obtain ⟨q, hq⟩ :=
    Polynomial.X_sub_C_dvd_sub_C_eval (a := b l) (p := algebraicIndependentEqZero X ((φ * endInProof_2 X b ^ w) ^ i))
  have hrel : Polynomial.aeval g (algebraicIndependentEqZero X ((φ * endInProof_2 X b ^ w) ^ i)) -
      algebraMap AlgebraicClosureCarrier _ ((algebraicIndependentEqZero X ((φ * endInProof_2 X b ^ w) ^ i)).eval (b l)) =
        u * Polynomial.aeval g q := by
    have := congrArg (Polynomial.aeval g) hq
    simpa [u, map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X] using this
  have hMulBound_24 : g ∈ P.R := by
    have hu' : u ∈ P.R := (hC.placeCondition_2 AlgebraicClosureCarrier _ P u).2 (P.leTransInProof (by norm_num) huP)
    have : g = u + algebraMap AlgebraicClosureCarrier _ (b l) := by simp [u]
    rw [this]
    exact add_mem hu' (P.hAlgebraMapMemR (b l))
  have hMulLeM : Polynomial.aeval g q ∈ P.R := by
    rw [Polynomial.aeval_eq_sum_range]
    refine sum_mem fun j _ => ?_
    rw [Algebra.smul_def]
    exact mul_mem (P.hAlgebraMapMemR _) (pow_mem hMulBound_24 _)
  have hPolynomialEqBy_2 : P.oneLeFinrank 1 (u * Polynomial.aeval g q) := by
    have := P.algebraMapInProof_3 hC.unfoldVAdd huP ((hC.placeCondition_2 AlgebraicClosureCarrier _ P _).1 hMulLeM)
    rwa [add_zero] at this
  rw [← hrel] at hPolynomialEqBy_2
  have hPolynomialIdentity_40 : Polynomial.aeval g (algebraicIndependentEqZero X ((φ * endInProof_2 X b ^ w) ^ i)) =
      Algebra.trace (IntermediateField.adjoin AlgebraicClosureCarrier {X.x}) K ((φ * endInProof_2 X b ^ w) ^ i) := hMvPolynomialIdentity_50
  rw [hPolynomialIdentity_40] at hPolynomialEqBy_2
  have hfin := P.subEqAddNeg hC.unfoldVAdd hC.addValuationWithTop hTrdegIdentity hPolynomialEqBy_2
  rw [sub_sub_cancel] at hfin
  exact P.cEqZero_2 hC.ratFunc hfin

end Arithmetic.Parshin.ConeFintypeDecEqLabelData
