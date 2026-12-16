module
public import P.SmallPlaneModels.BranchClasses.SizeLePow

@[expose] public section

noncomputable section

open Arithmetic.V.EffectiveForm Polynomial
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {R : Type} [CommRing R] {ν : ProjectiveVarietiesCondition_2 R} {G : ℕ → ℕ} (hG : ValuationCondition G) {i b : ℕ} {s : BasisBranchData} {ψ φ : Type}
include hG

theorem ProjectiveVarietiesCondition_2.sizeLePow_64 {q : R[X]} (hq : ν.starRingEndEqPadicAlgCl.size q ≤ G^[i] b) {z : R} (hz : z ∈ biUnionSupport q) :
    ν.size z ≤ G^[i + 1] b := by
  obtain ⟨k, rfl⟩ := hz
  exact ν.aevalIdentityLeMax hG hq k

theorem ProjectiveVarietiesCondition_2.sizeLePow_62 {q : R[X][Y]} (hq : ν.finsuppEqAdd.size q ≤ G^[i] b) {z : R} (hz : z ∈ rangeCoeff_4 q) :
    ν.size z ≤ G^[i + 2] b := by
  obtain ⟨⟨k, l⟩, rfl⟩ := hz
  exact ν.aevalIdentityLeMax hG (ν.starRingEndEqPadicAlgCl.aevalIdentityLeMax hG hq l) k

private theorem sizeLePow_67 {x : R} {n : ℕ} (hx : ν.size x ≤ G^[i] b) (hn : n ≤ 1) :
    ν.size (x ^ n) ≤ G^[i + 2] b :=
  ν.derivIdealSheafIterate_pow_le hG (i := i + 1) (hG.up hx (by omega)) (hn.trans hG.logBound_2)

theorem PadicValNatData.SizePolyCentreClassesData.sizeLePow_33 {t : PadicValNatData s φ R} {u : CoreBranchComputableGtBranchData s R} (ht : t.SizePolyCentreClassesData ν (G^[i] b))
    (hu : u.SizePolyCentreClassesData ν (G^[i] b)) (c : LinesBranchData s φ) (f : φ) : ∀ z ∈ t.cardLeN c u f, ν.size z ≤ G^[i + 3] b := by
  intro z hz
  simp only [PadicValNatData.cardLeN, NumData.matrixInProof_74, Set.mem_insert_iff, Set.mem_union, Set.mem_iUnion] at hz
  rcases hz with rfl | ⟨η, -, ⟨c', hz⟩ | ⟨γ, hz⟩⟩
  · exact hG.up (sizeLePow_67 hG hu.computableGt_4 (c.cardDepLe f)) (by omega)
  · exact hG.up (ProjectiveVarietiesCondition_2.sizeLePow_62 hG ((ht.table f η).eqn c') hz) (by omega)
  · exact hG.up (ProjectiveVarietiesCondition_2.sizeLePow_64 hG ((ht.table f η).trace γ) hz) (by omega)

theorem ModelMvPolynomialDualIsHomogeneous.SizePolyCentreClassesData.sizeLePow_33 {P : ModelMvPolynomialDualIsHomogeneous R} {u : CoreBranchComputableGtBranchData s R} (hP : P.SizePolyCentreClassesData ν (G^[i] b))
    (hu : u.SizePolyCentreClassesData ν (G^[i] b)) (hs : s.SizePolyCentreClassesData (G^[i] b)) (A : s.σ.Γ) {e : ℕ} (he : e ≤ G^[i] b) :
    ∀ z ∈ P.cardLeN u A e, ν.size z ≤ G^[i + 22] b := by
  intro z hz
  have hE := CoreBranchComputableGtBranchData.SizePolyCentreClassesData.sizeLePow_8 hG hu hs A
  simp only [ModelMvPolynomialDualIsHomogeneous.cardLeN, Set.mem_insert_iff, Set.mem_union, Set.mem_iUnion, or_assoc] at hz
  rcases hz with rfl | h | h | h | h | h | h | h | h | ⟨k, h⟩
  · exact hG.up hu.U (by omega)
  · exact hG.up (ProjectiveVarietiesCondition_2.sizeLePow_62 hG hE h) (by omega)
  · exact hG.up (ProjectiveVarietiesCondition_2.sizeLePow_62 hG hP.num h) (by omega)
  · exact hG.up (ProjectiveVarietiesCondition_2.sizeLePow_62 hG hP.den h) (by omega)
  · exact hG.up (ProjectiveVarietiesCondition_2.sizeLePow_62 hG hP.hSizeLeN_2 h) (by omega)
  · exact hG.up (ProjectiveVarietiesCondition_2.sizeLePow_62 hG hP.hSizeLeN_3 h) (by omega)
  · exact hG.up (ProjectiveVarietiesCondition_2.sizeLePow_64 hG hP.poly h) (by omega)
  · exact hG.up (ProjectiveVarietiesCondition_2.sizeLePow_64 hG hP.inverse h) (by omega)
  · have hN := ν.starRingEndEqPadicAlgCl.derivIdealSheafIterate_pow_le hG (i := i + 2) (ModelMvPolynomialDualIsHomogeneous.SizePolyCentreClassesData.sizeLePow_13 hG hP) (hG.up he (by omega))
    exact hG.up (ProjectiveVarietiesCondition_2.sizeLePow_64 hG hN h) (by omega)
  · have hM := ν.starRingEndEqPadicAlgCl.sizeLePow_7 hG (CoreBranchComputableGtBranchData.SizePolyCentreClassesData.sizeLePow_9 hG hu hs A (s.basis k)) hE
    exact hG.up (ProjectiveVarietiesCondition_2.sizeLePow_62 hG hM h) (by omega)

theorem BaseClassesClassesData.SizePolyCentreClassesData.sizeLePow_33 {t : BaseClassesClassesData s φ R} (ht : t.SizePolyCentreClassesData ν (G^[i] b)) (c : PivotLineConeClassesData s φ) (f : φ) :
    ∀ z ∈ t.cardLeN c f, ν.size z ≤ G^[i + 3] b := by
  intro z hz
  simp only [BaseClassesClassesData.cardLeN, Set.mem_union, Set.mem_range] at hz
  rcases hz with (hz | ⟨a, rfl⟩) | ⟨a, rfl⟩
  · exact PadicValNatData.SizePolyCentreClassesData.sizeLePow_33 hG ht.classes ht.base c.toLinesBranchData f z hz
  · exact hG.up (ht.quotient f a) (by omega)
  · exact hG.up (ht.matrix f a) (by omega)

theorem BaseClassesClassesData.SizePolyCentreClassesData.multiplicityBound {t : BaseClassesClassesData s φ R} (ht : t.SizePolyCentreClassesData ν (G^[i] b)) (c : PivotLineConeClassesData s φ) (f : φ) :
    ν.size (t.finInf c f) ≤ G^[i + 3] b :=
  ν.mulLeMax hG (i := i + 2) (hG.up ht.base.hSizeLeN (by omega)) (sizeLePow_67 hG ht.base.computableGt_4 (c.cardDepLe f))

theorem BaseClassesPairLcInvData.SizePolyCentreClassesData.sqrtBound_6 {t : BaseClassesPairLcInvData s ψ φ R} (ht : t.SizePolyCentreClassesData ν (G^[i] b)) (c : PivotSecondPowerLcInvData s ψ φ) (f : φ) :
    ν.size (t.small c f) ≤ G^[i] b :=
  ν.sizeLePow_10 hG ht.base.U ht.base.hSizeLeN

theorem BaseClassesPairLcInvData.SizePolyCentreClassesData.sizeLePow_33 {t : BaseClassesPairLcInvData s ψ φ R} (ht : t.SizePolyCentreClassesData ν (G^[i] b)) (hs : s.SizePolyCentreClassesData (G^[i] b))
    {c : PivotSecondPowerLcInvData s ψ φ} (hc : c.SizePolyCentreClassesData (G^[i] b)) (f : ψ ⊕ φ) : ∀ z ∈ t.cardLeN c f, ν.size z ≤ G^[i + 22] b := by
  intro z hz
  rcases f with f | f
  · exact ModelMvPolynomialDualIsHomogeneous.SizePolyCentreClassesData.sizeLePow_33 hG (ht.pair f) ht.base hs (c.first f) hc.power z hz
  · simp only [BaseClassesPairLcInvData.cardLeN, Set.mem_insert_iff, Set.mem_union, Set.mem_image, Set.mem_range, or_assoc] at hz
    rcases hz with rfl | h | ⟨q, -, rfl⟩ | ⟨⟨k, l⟩, rfl⟩ | ⟨⟨k, l⟩, rfl⟩
    · exact hG.up (BaseClassesPairLcInvData.SizePolyCentreClassesData.sqrtBound_6 hG ht c f) (by omega)
    · exact hG.up (PadicValNatData.SizePolyCentreClassesData.sizeLePow_33 hG ht.classes ht.base c.toLinesBranchData f z h) (by omega)
    · exact hG.up (CoreBranchComputableGtBranchData.SizePolyCentreClassesData.logHeightBound_3 hG ht.base q) (by omega)
    · exact hG.up (ht.part f k l) (by omega)
    · exact hG.up (ht.hPartEqSmall f k l) (by omega)

theorem BaseClassesPairLcInvData.SizePolyCentreClassesData.multiplicityBound {t : BaseClassesPairLcInvData s ψ φ R} (ht : t.SizePolyCentreClassesData ν (G^[i] b)) (c : PivotSecondPowerLcInvData s ψ φ)
    (f : ψ ⊕ φ) : ν.size (t.finInf c f) ≤ G^[i + 3] b := by
  rcases f with f | f
  · exact hG.up ht.base.hSizeLeN (by omega)
  · have h₁ : ν.size (t.baseInProof_7 c f) ≤ G^[i + 2] b := hG.up (ν.sizeLePow_10 hG ht.base.hSizeLeN ht.base.U) (by omega)
    exact ν.mulLeMax hG (i := i + 2) h₁ (sizeLePow_67 hG ht.base.computableGt_4 (c.cardDepLe f))

end Arithmetic.CurveReduction
