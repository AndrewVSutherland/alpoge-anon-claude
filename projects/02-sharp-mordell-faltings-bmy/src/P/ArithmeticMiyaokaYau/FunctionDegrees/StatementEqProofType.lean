import P.ArithmeticMiyaokaYau.FunctionDegrees.ArithmeticEffectiveFormCondition

noncomputable section

namespace Arithmetic.EffectiveFormImpl

open MvPolynomial FunctionFieldCurves

namespace ExistsMemFactorsOfDvdIrreducibleOfTheory

def NameSpanChartKindData (n : ℕ) (C : FieldAlgTopParData) (y : ℕ × ℕ → ℂ) : Prop :=
  (Irreducible (mNePolynomial n y) ∧ (mNePolynomial n y).totalDegree ≤ n) ∧ aeval C.z (mNePolynomial n y) = 0

theorem coeffEqF_4 (pl : MvPolynomialDegreeOfCoeffParData) {G : MvPolynomial (Fin 2) ℂ} {n : ℕ} (h : G.totalDegree ≤ n) : ∃ y, mNePolynomial n y = G :=
  ⟨_, pl.gEqInl G n fun j => (degreeOf_le_totalDegree G j).trans h⟩

theorem existsHGHd (pl : MvPolynomialDegreeOfCoeffParData) {n : ℕ} {C : FieldAlgTopParData} (h : C.TotalDegreeTopCondition n) : ∃ y, NameSpanChartKindData n C y := by
  obtain ⟨G, h0, hd, hG⟩ := h
  obtain ⟨G', hi, hRangeNotMem, hG'⟩ := pl.vanishingIdealEqIdeal C G h0 hG
  have hd' : G'.totalDegree ≤ n := (totalDegree_le_of_dvd_of_isDomain hRangeNotMem h0).trans hd
  obtain ⟨y, rfl⟩ := coeffEqF_4 pl hd'
  exact ⟨y, ⟨hi, hd'⟩, hG'⟩

theorem NameSpanChartKindData.asIdealEqP {n : ℕ} {C : FieldAlgTopParData} {y} (h : NameSpanChartKindData n C y) : C.TotalDegreeTopCondition n := ⟨_, h.1.1.ne_zero, h.1.2, h.2⟩

abbrev etaleCoordinates (pl : MvPolynomialDegreeOfCoeffParData) (Γ : EtaleCoordinates) (n : Γ.P → ℕ) : EtaleCoordinates :=
  Γ.ext (fun π _ => {C : FieldAlgTopParData // C.TotalDegreeTopCondition (n π)}) (fun _ => ℕ × ℕ) (fun π _ a y => NameSpanChartKindData (n π) a.1 y)
    fun _ _ a => existsHGHd pl a.2

def swap (pl : MvPolynomialDegreeOfCoeffParData) (Γ : EtaleCoordinates) (n : Γ.P → ℕ) :
    Hom ((etaleCoordinates pl Γ n).ackBound fun _ => Fin 2) (etaleCoordinates pl (Γ.ackBound fun _ => Fin 2) n) :=
  ⟨fun p => p, lamInProof.id', fun x => ⟨(x.1.1, x.2), x.1.2⟩,
    fun _ => Sum.elim (Sum.elim (fun v => .inl (.inl v)) .inr) (fun w => .inl (.inr w)),
    fun _ _ _ hy => ⟨⟨hy.1.1, hy.2⟩, hy.1.2⟩⟩

theorem expMemC (dl : PureEtaleCoordinatesSubmoduleData) (tendstoGtCoeff : GraphEtaleCoordinatesSubmoduleData) (pl : MvPolynomialDegreeOfCoeffParData) (Γ : EtaleCoordinates) {n : Γ.P → ℕ} (matrixInProof_26 : lamInProof n) :
    submonoidEnd (etaleCoordinates pl Γ n) fun _ x => x.2.1 := by
  refine ⟨⟨n, matrixInProof_26, fun _ x => x.2.2⟩, ?_⟩
  have E := dl.complexInProof_4 (Γ := Γ.ackBound fun _ => Fin 2) (Y := fun π _ => {C : FieldAlgTopParData // C.TotalDegreeTopCondition (n π)})
    (W := fun _ => ℕ × ℕ) (r := fun π _ a y => NameSpanChartKindData (n π) a.1 y) (h := fun _ _ a => existsHGHd pl a.2)
    (R := fun _ x a => a.1.subringInProof_3 x.2) (R' := fun π x y => eval x.2 (mNePolynomial (n π) y) = 0) ?_ ?_
  · exact submoduleInProof_43.pull E (swap pl Γ n)
  · exact tendstoGtCoeff.eq (pl.matrixGtCoeff (Γ := (Γ.ackBound fun _ => Fin 2).ackBound fun _ => ℕ × ℕ) matrixInProof_26 (dl.var _)
      ((dl.var (Γ := Γ) fun _ => Fin 2).pull (Hom.ackBound_11 (Γ.ackBound fun _ => Fin 2) fun _ => ℕ × ℕ))) tendstoGtCoeff.zero
  · intro π x a y hr
    exact pl.on a.1 _ hr.1.1 hr.2 _

theorem statement_eq_proof_type (dl : PureEtaleCoordinatesSubmoduleData) (tendstoGtCoeff : GraphEtaleCoordinatesSubmoduleData) (pl : MvPolynomialDegreeOfCoeffParData) {G : MvPolynomial (Fin 2) ℂ} (hi : Irreducible G)
    {C C' : FieldAlgTopParData} (h : aeval C.z G = 0) (h' : aeval C'.z G = 0) (Γ : EtaleCoordinates) (R) (hR : EtaleCoordinatesSubmonoidEnd Γ R) (π x) :
    R π x C ↔ R π x C' := by
  obtain ⟨y, hy⟩ := coeffEqF_4 pl (le_refl G.totalDegree)
  have N : NameSpanChartKindData G.totalDegree C y := by unfold NameSpanChartKindData; rw [hy]; exact ⟨⟨hi, le_rfl⟩, h⟩
  have N' : NameSpanChartKindData G.totalDegree C' y := by unfold NameSpanChartKindData; rw [hy]; exact ⟨⟨hi, le_rfl⟩, h'⟩
  obtain ⟨c, -, hc⟩ := hR (etaleCoordinates pl Γ fun _ => G.totalDegree) (Hom.idInl Γ _ _ _ _) _
    (expMemC dl tendstoGtCoeff pl Γ (.const G.totalDegree))
  obtain ⟨R', -, hR'⟩ := hc π
  obtain ⟨y0Impl, h0⟩ := Γ.ex π x
  exact (hR' ⟨x, ⟨C, N.asIdealEqP⟩⟩ (Sum.elim y0Impl y) ⟨h0, N⟩).trans (hR' ⟨x, ⟨C', N'.asIdealEqP⟩⟩ (Sum.elim y0Impl y) ⟨h0, N'⟩).symm

end ExistsMemFactorsOfDvdIrreducibleOfTheory

open ExistsMemFactorsOfDvdIrreducibleOfTheory

theorem matrixSubmodule_9 : ArithmeticEffectiveFormCondition_14 := by
  intro dl tendstoGtCoeff pl
  constructor
  · intro Γ R n matrixInProof_26 hR
    refine submoduleInProof_43.congr (dl.hSubmoduleGt (Γ := Γ) (Y := fun π _ => {C : FieldAlgTopParData // C.TotalDegreeTopCondition (n π)})
      (W := fun _ => ℕ × ℕ) (r := fun π _ a y => NameSpanChartKindData (n π) a.1 y) (h := fun _ _ a => existsHGHd pl a.2)
      (R := fun π x a => R π x a.1) ?_ ?_)
      fun π x => ⟨fun ⟨C, hC, h⟩ => ⟨⟨C, hC⟩, h⟩, fun ⟨a, h⟩ => ⟨a.1, a.2, h⟩⟩
    · refine submoduleInProof_43.congr (pl.lamInProof_48 (Γ := Γ.ackBound fun _ => ℕ × ℕ) matrixInProof_26 (dl.var _))
        fun π x => ⟨fun ⟨_, h⟩ => h.1, fun h => ?_⟩
      obtain ⟨C, hC⟩ := pl.aevalEqAlgebraMap _ h.1
      exact ⟨⟨C, NameSpanChartKindData.asIdealEqP ⟨h, hC⟩⟩, h, hC⟩
    · exact hR (etaleCoordinates pl Γ n) (Hom.idInl Γ _ _ _ _) _ (expMemC dl tendstoGtCoeff pl Γ matrixInProof_26)
  · intro G h0
    let l := (UniqueFactorizationMonoid.factors G).toList
    have hl : ∀ i : Fin l.length, Irreducible (l.get i) := fun i =>
      UniqueFactorizationMonoid.irreducible_of_factor _ (Multiset.mem_toList.1 (List.get_mem l i))
    choose T hT using fun i => pl.aevalEqAlgebraMap _ (hl i)
    refine ⟨l.length, T, fun C hC => ?_⟩
    obtain ⟨G', hi, hRangeNotMem, hG'⟩ := pl.vanishingIdealEqIdeal C G h0 hC
    obtain ⟨q, hq, ha⟩ := UniqueFactorizationMonoid.exists_mem_factors_of_dvd h0 hi hRangeNotMem
    obtain ⟨i, rfl⟩ := List.mem_iff_get.1 (Multiset.mem_toList.2 hq : q ∈ l)
    obtain ⟨u, hu⟩ := ha
    exact ⟨i, statement_eq_proof_type dl tendstoGtCoeff pl (hl i) (by rw [← hu, map_mul, hG', zero_mul]) (hT i)⟩
  · intro P _ n matrixInProof_26
    exact ⟨etaleCoordinates pl (.algebraMapIdentity P) n, Hom.idInl _ _ _ _ _, _, expMemC dl tendstoGtCoeff pl (.algebraMapIdentity P) matrixInProof_26, fun π => π, lamInProof.id',
      fun _ => rfl, fun π C₀ h => ⟨⟨PUnit.unit, ⟨C₀, h⟩⟩, rfl⟩⟩

end Arithmetic.EffectiveFormImpl
