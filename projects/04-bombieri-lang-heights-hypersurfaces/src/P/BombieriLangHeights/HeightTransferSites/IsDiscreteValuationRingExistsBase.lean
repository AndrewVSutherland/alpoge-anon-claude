import P.BombieriLangHeights.HeightTransferSites.LiftCondition

noncomputable section

namespace Arithmetic.Brody

open MvPolynomial NumberField Module Height V V.EffectiveForm HeightTransfer Hyperbolic MilnorWood.Cone MilnorWood.TupleHeightInequality

namespace isDiscreteValuationRingExists

variable {M : ℕ} (X : Site M)

abbrev Base : IntermediateField ℚ X.K := IntermediateField.adjoin ℚ (Set.range (X.x ∘ X.T))

def rankLeMinpoly (i : Fin X.n) : Base X :=
  ⟨X.x (X.T i), IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩

theorem mvPolynomialEqAlgebraMap_2 (y : X.K) (H : MvPolynomial (Option (Fin X.n)) ℤ) :
    Polynomial.aeval y ((optionEquivLeft ℤ (Fin X.n) H).map (aeval (rankLeMinpoly X)).toRingHom) =
      aeval (fun o : Option (Fin X.n) => o.elim y (X.x ∘ X.T)) H := by
  let f1 : MvPolynomial (Option (Fin X.n)) ℤ →+* X.K :=
    (Polynomial.aeval y).toRingHom.comp ((Polynomial.mapRingHom (aeval (rankLeMinpoly X)).toRingHom).comp
      (optionEquivLeft ℤ (Fin X.n)).toRingEquiv.toRingHom)
  let f2 : MvPolynomial (Option (Fin X.n)) ℤ →+* X.K :=
    (aeval (fun o : Option (Fin X.n) => o.elim y (X.x ∘ X.T))).toRingHom
  have h : f1 = f2 := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [f1, f2]
    · intro o
      cases o with
      | none => simp [f1, f2, optionEquivLeft_X_none]
      | some i => simp [f1, f2, optionEquivLeft_X_some, rankLeMinpoly]
  exact congrArg (fun f => f H) h

theorem finrankBound_9 {g : ℕ} (hX : X.CardNatAbsCondition g) (b : Fin (M + 1)) :
    finrank (Base X) (IntermediateField.adjoin (Base X) {X.x b}) ≤ g := by
  obtain ⟨H, hH0, ⟨hdegImpl, -⟩, logHeightLeFinrank⟩ := hX b
  set P : Polynomial (Base X) :=
    (optionEquivLeft ℤ (Fin X.n) H).map (aeval (rankLeMinpoly X)).toRingHom with hPdef
  have hP : Polynomial.aeval (X.x b) P = 0 := by
    rw [hPdef, mvPolynomialEqAlgebraMap_2]
    exact logHeightLeFinrank
  have hP0 : P ≠ 0 := by
    intro h
    apply hH0
    have h' : optionEquivLeft ℤ (Fin X.n) H = 0 := by
      ext k : 1
      have hk := congrArg (fun p : Polynomial (Base X) => p.coeff k) h
      simp only [hPdef, Polynomial.coeff_map, Polynomial.coeff_zero] at hk
      set c := (optionEquivLeft ℤ (Fin X.n) H).coeff k
      have hc : aeval (X.x ∘ X.T) c = 0 := by
        have := congrArg (algebraMap (Base X) X.K) hk
        rw [map_zero] at this
        rw [← this]
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        rw [← MvPolynomial.aeval_algebraMap_apply]
        congr 1
      have hm : aeval (X.x ∘ X.T) (MvPolynomial.map (algebraMap ℤ ℚ) c) = 0 := by
        rw [MvPolynomial.aeval_map_algebraMap]
        exact hc
      have hm0 : MvPolynomial.map (algebraMap ℤ ℚ) c = 0 :=
        X.basis.1 (by rw [hm, map_zero])
      have hinj : Function.Injective (MvPolynomial.map (σ := Fin X.n) (algebraMap ℤ ℚ)) :=
        MvPolynomial.map_injective _ (by
          rw [algebraMap_int_eq]
          exact Int.cast_injective)
      simpa using hinj (hm0.trans (map_zero _).symm)
    simpa using h'
  have hint : IsIntegral (Base X) (X.x b) :=
    (show IsAlgebraic (Base X) (X.x b) from ⟨P, hP0, hP⟩).isIntegral
  rw [IntermediateField.adjoin.finrank hint]
  refine (Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero _ _ hP0 hP)).trans ?_
  refine (Polynomial.natDegree_map_le).trans ?_
  rw [natDegree_optionEquivLeft]
  exact (degreeOf_le_totalDegree H none).trans hdegImpl

theorem finrankLeCard_13 {g : ℕ} (hX : X.CardNatAbsCondition g) (s : Finset (Fin (M + 1))) :
    finrank (Base X) ↥(s.sup fun b => (IntermediateField.adjoin (Base X) {X.x b} :
      IntermediateField (Base X) X.K)) ≤ g ^ s.card := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty, IntermediateField.finrank_bot]
    simp
  | insert a s ha ih =>
    rw [Finset.sup_insert, Finset.card_insert_of_notMem ha, pow_succ']
    exact (IntermediateField.finrank_sup_le _ _).trans (Nat.mul_le_mul (finrankBound_9 X hX a) ih)

theorem univEqTop_3 :
    (Finset.univ.sup fun b => (IntermediateField.adjoin (Base X) {X.x b} :
      IntermediateField (Base X) X.K)) = ⊤ := by
  rw [eq_top_iff]
  intro y _
  have hy : y ∈ IntermediateField.adjoin ℚ (Set.range X.x) := X.top ▸ IntermediateField.mem_top
  have hle : IntermediateField.adjoin ℚ (Set.range X.x) ≤
      (Finset.univ.sup fun b => IntermediateField.adjoin (Base X) {X.x b}).restrictScalars ℚ := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨b, rfl⟩
    exact (Finset.le_sup (f := fun b => IntermediateField.adjoin (Base X) {X.x b})
      (Finset.mem_univ b)) (IntermediateField.mem_adjoin_simple_self (Base X) (X.x b))
  exact hle hy

end isDiscreteValuationRingExists

theorem isDiscreteValuationRingExists : DegSubSummableDegData := by
  intro g M X hX
  have h := isDiscreteValuationRingExists.finrankLeCard_13 X hX Finset.univ
  rw [isDiscreteValuationRingExists.univEqTop_3, IntermediateField.finrank_top', Finset.card_univ,
    Fintype.card_fin] at h
  exact h

end Arithmetic.Brody
