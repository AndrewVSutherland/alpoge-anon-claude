module
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.Bounded

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent.AevalMvPowerSeriesTheory
open NumberField Height Module MvPolynomial Arithmetic.V.EffectiveForm

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def matrixMvPolynomial_11 {A : Type} [CommRing A] [Algebra ℤ A] (T : Finset ι) (mvPolynomialInProof_19 : ι → MvPolynomial ι ℤ)
    (x : ι → A) :
    Matrix {i // i ∉ T} {i // i ∉ T} A :=
  Matrix.of fun i l => aeval x (pderiv l.1 (mvPolynomialInProof_19 i.1))

private lemma aevalIdentity_43 {σ A B : Type} [CommRing A] [CommRing B] [Algebra ℤ A]
    [Algebra ℤ B] (φ : A →+* B) (w : σ → A) (p : MvPolynomial σ ℤ) :
    aeval (φ ∘ w) p = φ (aeval w p) := by
  rw [aeval_def, aeval_def, eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

private lemma sumIdentity_479 {M : Type} [AddCommMonoid M] (T : Finset ι)
    (f : ι → M) (hf : ∀ l ∈ T, f l = 0) :
    ∑ l, f l = ∑ l : {l // l ∉ T}, f l := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun l => l ∈ T) f,
    Finset.sum_eq_zero (fun l _ => hf l.1 l.2), zero_add]

private lemma aevalIff_34 {F : Type} [Field F] [Algebra ℤ F] (T : Finset ι)
    (mvPolynomialInProof_19 : ι → MvPolynomial ι ℤ) (x : ι → F) :
    AevalPderivCondition T mvPolynomialInProof_19 x ↔ (∀ i ∉ T, aeval x (mvPolynomialInProof_19 i) = 0) ∧ (matrixMvPolynomial_11 T mvPolynomialInProof_19 x).det ≠ 0 := by
  refine and_congr_right fun _ => ⟨fun h hdetImpl => ?_, fun hdetImpl v hvImpl hs => ?_⟩
  · obtain ⟨u, hu0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetImpl
    let v : ι → F := fun l => if h : l ∈ T then 0 else u ⟨l, h⟩
    have hvImpl : v = 0 := by
      refine h v (fun l hl => by simp [v, hl]) (fun i hi => ?_)
      rw [sumIdentity_479 T _ (fun l hl => by simp [v, hl])]
      have := congrFun hu ⟨i, hi⟩
      simp only [Matrix.mulVec, dotProduct, matrixMvPolynomial_11, Matrix.of_apply, Pi.zero_apply] at this
      rw [← this]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp [v, l.2, mul_comm]
    exact hu0 (funext fun d => by simpa [v, d.2] using congrFun hvImpl d.1)
  · by_contra hNeInProof
    let u : {i // i ∉ T} → F := fun d => v d.1
    have hu : (matrixMvPolynomial_11 T mvPolynomialInProof_19 x).mulVec u = 0 := by
      funext i
      have := hs i.1 i.2
      rw [sumIdentity_479 T _ (fun l hl => by simp [hvImpl l hl])] at this
      simp only [Matrix.mulVec, dotProduct, matrixMvPolynomial_11, Matrix.of_apply, Pi.zero_apply, u]
      rw [← this]
      exact Finset.sum_congr rfl fun l _ => mul_comm _ _
    have hu0 : u ≠ 0 := by
      intro h0
      refine hNeInProof (funext fun l => ?_)
      by_cases hl : l ∈ T
      · exact hvImpl l hl
      · exact congrFun h0 ⟨l, hl⟩
    exact hdetImpl (Matrix.exists_mulVec_eq_zero_iff.mp ⟨u, hu0, hu⟩)

theorem mvPolynomialGtAlgebraMap {ι F : Type} [Fintype ι] [Field F] (T : Finset ι)
    (mvPolynomialInProof_19 : ι → MvPolynomial ι ℤ) (x : ι → F) (hx : AevalPderivCondition T mvPolynomialInProof_19 x) (w : ι → MvPowerSeries T F)
    (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l) (hw : ∀ i ∉ T, aeval w (mvPolynomialInProof_19 i) = 0) :
    AevalPderivCondition T mvPolynomialInProof_19
      (fun i => algebraMap (MvPowerSeries T F) (FractionRing (MvPowerSeries T F)) (w i)) := by
  classical
  set φ := algebraMap (MvPowerSeries T F) (FractionRing (MvPowerSeries T F))
  have hW : (fun i => φ (w i)) = φ ∘ w := rfl
  have hx0 : (MvPowerSeries.constantCoeff : MvPowerSeries T F →+* F) ∘ w = x := funext hw0
  rw [aevalIff_34] at hx ⊢
  refine ⟨fun i hi => by rw [hW, aevalIdentity_43, hw i hi, map_zero], ?_⟩
  have hjW : matrixMvPolynomial_11 T mvPolynomialInProof_19 (φ ∘ w) = φ.mapMatrix (matrixMvPolynomial_11 T mvPolynomialInProof_19 w) := by
    ext i l
    simp [matrixMvPolynomial_11, aevalIdentity_43]
  have hAlgebraMapIdentity_12 : (MvPowerSeries.constantCoeff : MvPowerSeries T F →+* F).mapMatrix
      (matrixMvPolynomial_11 T mvPolynomialInProof_19 w) = matrixMvPolynomial_11 T mvPolynomialInProof_19 x := by
    ext i l
    simp [matrixMvPolynomial_11, ← hx0, aevalIdentity_43]
  rw [hW, hjW, ← RingHom.map_det]
  intro h0
  apply hx.2
  have hinj := IsFractionRing.injective (MvPowerSeries T F) (FractionRing (MvPowerSeries T F))
  rw [← hAlgebraMapIdentity_12, ← RingHom.map_det, hinj (h0.trans (map_zero φ).symm), map_zero]

end Corollaries.GeneratedCotangent.AevalMvPowerSeriesTheory
