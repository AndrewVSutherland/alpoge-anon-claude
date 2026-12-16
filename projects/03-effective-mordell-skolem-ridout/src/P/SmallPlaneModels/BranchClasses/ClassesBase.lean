module
public import P.SmallPlaneModels.BranchClasses.LeadingDenominatorConditionMap
public import P.SmallPlaneModels.BranchClasses.UnionLcInv

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {s : BasisBranchData} {R S : Type} [CommRing R] [CommRing S] {ψ φ : Type}

namespace BaseClassesPairLcInvData

variable (t : BaseClassesPairLcInvData s ψ φ R) (c : PivotSecondPowerLcInvData s ψ φ)

theorem polynomialMapMapEq {T : Type} [CommRing T] (f : R →+* S) (g : S →+* T) :
    (t.toFunAdditive f).toFunAdditive g = t.toFunAdditive (g.comp f) := by
  simp only [toFunAdditive, CoreBranchComputableGtBranchData.polynomialMapMapEq, PadicValNatData.polynomialMapMapEq, ModelMvPolynomialDualIsHomogeneous.polynomialMapMapEq,
    RingHom.comp_apply]

theorem smallIdentity_2 (f : R →+* S) (i : φ) : (t.toFunAdditive f).small c i = f (t.small c i) := by
  unfold small
  split_ifs <;> rfl

theorem baseIdentity_8 (f : R →+* S) (i : φ) : (t.toFunAdditive f).baseInProof_7 c i = f (t.baseInProof_7 c i) := by
  unfold baseInProof_7
  split_ifs <;> rfl

theorem pivotIdentity (i : ψ ⊕ φ) : (t.cardLeN c i).Finite := by
  rcases i with i | i
  · exact ModelMvPolynomialDualIsHomogeneous.pivotIdentity _ _ _ _
  · exact ((((t.classes.pivotIdentity _ _ i).union ((Set.toFinite _).image _)).union (Set.finite_range _)).union
      (Set.finite_range _)).insert _

theorem monicCoreEq (f : R →+* S) (i : ψ ⊕ φ) : (t.toFunAdditive f).cardLeN c i = f '' t.cardLeN c i := by
  rcases i with i | i
  · exact ModelMvPolynomialDualIsHomogeneous.monicCoreEq _ _ _ _ f
  · simp only [cardLeN, Set.image_insert_eq, Set.image_union, smallIdentity_2]
    rw [← PadicValNatData.monicCoreEq, ← Set.range_comp, ← Set.range_comp, Set.image_image]
    simp only [Function.comp_def, ← CoreBranchComputableGtBranchData.matrixIdentityIdentity_9]
    rfl

theorem finInfIdentity_3 (f : R →+* S) (i : ψ ⊕ φ) : (t.toFunAdditive f).finInf c i = f (t.finInf c i) := by
  rcases i with i | i
  · rfl
  · simp only [finInf, baseIdentity_8, map_mul, map_pow]
    rfl

theorem subringEqP_2 [Finite ψ] [Finite φ] : ∃ Z : Set R, Z.Finite ∧ ∀ A : Subring R, Z ⊆ A →
    ∃ t' : BaseClassesPairLcInvData s ψ φ A, t'.toFunAdditive A.subtype = t := by
  rcases t with ⟨b, k, P, u, v⟩
  obtain ⟨subringInProof_16, insertOnePoint, hb⟩ := b.subringEqP_2
  obtain ⟨fractionRing_11, hPowEqPowAdd, hk⟩ := k.subringEqP_2
  choose subringMvPolynomial_4 hZP hP using fun i => (P i).subringEqP_2
  refine ⟨subringInProof_16 ∪ fractionRing_11 ∪ (⋃ i, subringMvPolynomial_4 i) ∪ Set.range (fun x : φ × Fin s.β.r × Fin s.β.r => u x.1 x.2.1 x.2.2) ∪
    Set.range (fun x : φ × Fin s.β.r × Fin s.β.r => v x.1 x.2.1 x.2.2),
    (((insertOnePoint.union hPowEqPowAdd).union (Set.finite_iUnion hZP)).union (Set.finite_range _)).union (Set.finite_range _),
    fun A hA => ?_⟩
  obtain ⟨b', hb'⟩ := hb A fun x hx => hA (by simp [hx])
  obtain ⟨k', hk'⟩ := hk A fun x hx => hA (by simp [hx])
  choose P' hP' using fun i => hP i A fun x hx => hA (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.2 ⟨i, hx⟩))))
  refine ⟨⟨b', k', P', fun x i j => ⟨u x i j, hA (Or.inl (Or.inr ⟨(x, i, j), rfl⟩))⟩,
    fun x i j => ⟨v x i j, hA (Or.inr ⟨(x, i, j), rfl⟩)⟩⟩, ?_⟩
  simp only [toFunAdditive, hb', hk', hP']
  rfl

variable {t c}

theorem LeadingDenominatorCondition.smallEqOne (h : t.LeadingDenominatorCondition c) (i : φ) : t.small c i * t.baseInProof_7 c i = 1 := by
  unfold small baseInProof_7
  split_ifs
  · exact h.base.hMulEqOne
  · rw [mul_comm]; exact h.base.hMulEqOne

theorem LeadingDenominatorCondition.isUnitFinInf (h : t.LeadingDenominatorCondition c) (i : ψ ⊕ φ) : IsUnit (t.finInf c i) := by
  rcases i with i | i
  · exact IsUnit.of_mul_eq_one t.base.U (by rw [mul_comm]; exact h.base.hMulEqOne)
  · exact (IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact h.smallEqOne i)).mul
      ((IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact h.base.hComputableGtEqOne)).pow _)

theorem LeadingDenominatorCondition.map (h : t.LeadingDenominatorCondition c) (f : R →+* S) : (t.toFunAdditive f).LeadingDenominatorCondition c where
  base := h.base.map f
  classes := h.classes.map h.base f
  pair i := (h.pair i).map f
  updateInverse i := by
    change f _ = f _ ^ _
    rw [h.updateInverse, map_pow]
  hLe_32 i k hk := by
    change f _ = f _ ^ _
    rw [h.hLe_32 i k hk, map_pow]
  part i j k hjk := by
    rw [smallIdentity_2, show (t.toFunAdditive f).base = t.base.toFunAdditive f from rfl, CoreBranchComputableGtBranchData.valueIdentity_17,
      CoreBranchComputableGtBranchData.valueIdentity_17]
    change (f _ - f _) * _ = _ * f _
    rw [← map_sub, ← map_pow, ← map_pow, ← map_mul, ← map_mul, h.part i j k hjk]
  hPartEqSmall i j k hjk := by
    rw [smallIdentity_2]
    change f _ * f _ = _
    rw [← map_mul, h.hPartEqSmall i j k hjk]

theorem LeadingDenominatorCondition.polynomialMonic {Ω : Type*} {T : Ω → Type} [∀ o, CommRing (T o)] {f : ∀ o, R →+* T o}
    (hf : LiftsIffSetRangeCondition f) (h : ∀ o, (t.toFunAdditive (f o)).LeadingDenominatorCondition c) : t.LeadingDenominatorCondition c := by
  have hb : t.base.LeadingDenominatorCondition := CoreBranchComputableGtBranchData.LeadingDenominatorCondition.polynomialMonic hf fun o => (h o).base
  refine ⟨hb, PadicValNatData.LeadingDenominatorCondition.polynomialMonic hf hb fun o => (h o).classes,
    fun i => ModelMvPolynomialDualIsHomogeneous.LeadingDenominatorCondition.polynomialMonic hf fun o => (h o).pair i, fun i => hf.eq fun o => ?_,
    fun i k hk => hf.eq fun o => ?_, fun i j k hjk => hf.eq fun o => ?_, fun i j k hjk => hf.eq fun o => ?_⟩
  · have := (h o).updateInverse i
    rw [map_pow]
    exact this
  · have := (h o).hLe_32 i k hk
    rw [map_pow]
    exact this
  · have := (h o).part i j k hjk
    rw [smallIdentity_2, show (t.toFunAdditive (f o)).base = t.base.toFunAdditive (f o) from rfl, CoreBranchComputableGtBranchData.valueIdentity_17,
      CoreBranchComputableGtBranchData.valueIdentity_17] at this
    rw [map_mul, map_mul, map_sub, map_pow, map_pow]
    exact this
  · have := (h o).hPartEqSmall i j k hjk
    rw [smallIdentity_2] at this
    rw [map_mul]
    exact this

end BaseClassesPairLcInvData

end Arithmetic.CurveReduction
