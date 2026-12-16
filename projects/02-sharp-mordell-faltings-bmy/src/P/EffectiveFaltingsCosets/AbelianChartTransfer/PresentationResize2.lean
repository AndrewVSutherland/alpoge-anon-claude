import P.EffectiveFaltingsCosets.AbelianChartTransfer.AbelianSettingCondition
import P.EffectiveFaltingsCosets.AbelianChartTransfer.AevalIdentity2
import P.EffectiveFaltingsCosets.GroupSchemeLogForms.Hqhom
import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

namespace AbelianSetting

open CategoryTheory AlgebraicGeometry MonObj NumberField Height Module MvPolynomial Corollaries.LogCotangent
  Arithmetic.V.EffectiveForm

namespace AbelianSettingCondition

theorem cardLePow {G G' : ℕ → ℕ} (hJImpl : ClosedConditionDimCondition 1 G G') (g : ℕ) : G (G g) ≤ G' g :=
  hJImpl.lift.le (i := 2) le_rfl (by norm_num)

theorem sqrtLeExp {G G' : ℕ → ℕ} (hJImpl : ClosedConditionDimCondition 1 G G') {g d e : ℕ} {h Z L : ℝ} (hh : 0 ≤ h) (hL : 1 ≤ L)
    (hz : ((e : ℝ) - 1 / ((G g : ℕ) + 1 : ℝ)) * h ≤ Z + (atSum G (G g) d : ℝ) * L) :
    ((e : ℝ) - 1 / (g + 1 : ℝ)) * h ≤ Z + (G' (g + d) : ℝ) * L := by
  have hG := hJImpl.1
  have hDerivativeIdentity_2 : (g : ℝ) ≤ (G g : ℕ) := by exact_mod_cast (hG.valuationStrictBound_2 g).le
  have hε : 1 / ((G g : ℕ) + 1 : ℝ) ≤ 1 / (g + 1 : ℝ) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have hc : atSum G (G g) d ≤ G' (g + d) := by
    have h1 : G g ≤ G^[1] (g + d) := hG.1 (by omega)
    have h2 : d ≤ G^[1] (g + d) := (hG.bLePow 1 (g + d)).trans' (by omega)
    have h3 : G (G g + d) ≤ G^[3] (g + d) := hG.powBoundInProof_4 (hG.add_memInProof h1 h2)
    exact hJImpl.lift.le h3 (by norm_num)
  have hc' : (atSum G (G g) d : ℝ) ≤ G' (g + d) := by exact_mod_cast hc
  calc ((e : ℝ) - 1 / (g + 1 : ℝ)) * h ≤ ((e : ℝ) - 1 / ((G g : ℕ) + 1 : ℝ)) * h :=
        mul_le_mul_of_nonneg_right (by linarith) hh
    _ ≤ Z + (atSum G (G g) d : ℝ) * L := hz
    _ ≤ Z + (G' (g + d) : ℝ) * L := by gcongr

theorem oneLeLog_20 (F : Type) [Field F] [NumberField F] : 1 ≤ 1 + Real.log |(discr F : ℝ)| := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h
  linarith

end AbelianSettingCondition

open SubgroupOfCondition_2 SubgroupOfCondition AbelianSettingCondition ResizeOfMulInvTheory in
theorem presentationResize_3 : AbelianSettingCondition := by
  intro aevalAevalInProof presentation abelianSetting formsMvPolynomial continuousPlaceEq G G' hJImpl resize elimInProof_3 g K _ θ A r c hc s e hs hsS hNeInProof hred
  obtain ⟨n, ρ, ω, G₁, f, _, _, _, _, _, hρ, span, closed, hΛ, hdata, _, _, hf⟩ :=
    aevalIdentity_60 aevalAevalInProof presentation abelianSetting resize hc
  have hirr := algebraicInProof abelianSetting hρ hΛ hf
  obtain ⟨FractionRingMvPolynomialCarrier, _, _, o, ξ, applyNonneg_2, aevalInProof_92, hadj, hξ⟩ := ncardEqAlgebraMap (E := Algebraic) hρ hirr
  have mvPolynomialInProof_1029 : ∀ (q : MvPolynomial (Fin (r + 1)) K) (m : ℕ), q.IsHomogeneous m →
      (aeval ξ q = 0 ↔ ∀ y : Fin (r + 1) → Algebraic, AevalCondition_5 ρ y → aeval y q = 0) :=
    fun q m hq => aevalEqZero_10 hρ hirr applyNonneg_2 hξ hq
  have hgen := formsInProof_4 (ω := ω) hρ hΛ applyNonneg_2 aevalInProof_92 hadj mvPolynomialInProof_1029
  have hcoImpl := etaleCoordinatesIffAevalCondition hρ hΛ hf
  have hEvalDistinct_6 : aeval ξ s ≠ 0 := by
    obtain ⟨P, y, hy, hsy⟩ := hNeInProof
    exact fun h => hsy ((mvPolynomialInProof_1029 s e hs).1 h y ((hcoImpl y).1 ⟨P, hy⟩))
  have hCompInProof_13 : ω.MatrixIsSymmHermiteHermiteData ξ s := fun b _ hb => ringHomGtMvPolynomial_2 hρ (hξ b hb) hs fun g m hg hgs j => by
    obtain ⟨t, ht⟩ := hred g m hg (fun P y hy hsy => hgs y ((hcoImpl y).1 ⟨P, hy⟩) hsy) j
    exact ⟨t, fun y hy hyjImpl => by obtain ⟨P, hP⟩ := (hcoImpl y).2 hy; exact ht P y hP hyjImpl⟩
  have hSpanIdentity_7 := formsMvPolynomial K r (Fin n) ρ hρ ω G₁ span closed FractionRingMvPolynomialCarrier o ξ hgen hΛ Unit (fun _ => s) (fun _ => ⟨e, hs⟩)
    ⟨(), hEvalDistinct_6⟩
  have hSpanIdentity_12 := continuousPlaceEq K r (Fin n) ρ hρ ω G₁ span closed FractionRingMvPolynomialCarrier o ξ hgen hΛ
  obtain ⟨q, m, hqS, hq, hAevalIdentity_21, h⟩ := elimInProof_3 (G g) K θ r (Fin n) ρ hρ ω G₁ span closed hdata FractionRingMvPolynomialCarrier o ξ hgen hSpanIdentity_12 s e hs
    (sizedInProof (hJImpl.1.valuationStrictBound_2 g).le hsS) hCompInProof_13 hSpanIdentity_7
  refine ⟨q, m, sizedInProof (cardLePow hJImpl g) hqS, hq, ?_, fun F _ hKLeF P z hz => ?_⟩
  · by_contra hno
    push_neg at hno
    exact hAevalIdentity_21 ((mvPolynomialInProof_1029 q m hq).2 fun y hy => by obtain ⟨P, hP⟩ := (hcoImpl y).2 hy; exact hno P y hP)
  letI : Algebra K F := (IntermediateField.inclusion hKLeF).toRingHom.toAlgebra
  haveI : IsScalarTower K F Algebraic := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsAlgClosure F Algebraic := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) F⟩
  rcases h F Algebraic z (f (.ofMul P)) ((hf P _).2 hz) with ⟨H, hH, hb⟩ | hz'
  · refine .inl ⟨preimageImpl f H, ?_, fun b hb' y hy => ?_⟩
    · exact Infinite.of_injective (β := H) (fun h => ⟨(f.symm h.1).toMul, by simp [mem_preimageImpl, h.2]⟩)
        fun h h' e => Subtype.ext (f.symm.injective (by simpa using congrArg (fun x => Additive.ofMul x.1) e))
    · have hPb := hb _ ((mem_preimageImpl f H b).1 hb')
      rw [← map_add, ← ofMul_mul] at hPb
      exact (aevalIff_14 ((hf _ _).2 hy) hq).1 (hPb ())
  · rw [valueEqZero_145 hΛ, mul_zero, add_zero] at hz'
    exact .inr (sqrtLeExp hJImpl (logHeight_nonneg z) (oneLeLog_20 F) hz')

end AbelianSetting
