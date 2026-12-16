import Mathlib
import P.EllipticTranscendence.UnlikelyIntersections.IdealMvPolynomialCondition
import P.EllipticTranscendence.UnlikelyIntersections.BinaryPolynomial
import P.EllipticTranscendence.IsogenyEstimates.Subfield
import P.EllipticTranscendence.DifferentialElimination.IsAlgebraicAlgebraMap
import P.EllipticTranscendence.UnlikelyIntersections.SubmoduleField
import P.EllipticTranscendence.UnlikelyIntersections.CoefficientNorm2
import P.EllipticTranscendence.UnlikelyIntersections.Zmultiples
import P.EllipticTranscendence.UnlikelyIntersections.FractOrderOf

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace DimFinrankCondition_2.ModelSpecCondition

noncomputable section

theorem heightBound_25 {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] (ξ : ι → K) :
    Height.logHeight (IsogenyEstimates.G.elimInProof_31 ξ) ≤ ∑ i, Height.logHeight₁ (ξ i) := by
  classical
  have hx : ∀ a : ι, (![ξ a, 1] : Fin 2 → K) ≠ 0 := fun a h => by simpa using congrFun h 1
  have finiteIndexInProof_17 := Height.logHeight_fun_prod_eq (x := fun a : ι => (![ξ a, 1] : Fin 2 → K)) hx
  let f : Option ι → (ι → Fin 2) := fun o => o.elim (fun _ => 1) (fun i a => if a = i then 0 else 1)
  have hcomp : IsogenyEstimates.G.elimInProof_31 ξ =
      (fun I : ι → Fin 2 => ∏ a, (fun a : ι => (![ξ a, 1] : Fin 2 → K)) a (I a)) ∘ f := by
    funext o
    cases o with
    | none => simp [IsogenyEstimates.G.elimInProof_31, f]
    | some i => simp [IsogenyEstimates.G.elimInProof_31, f, apply_ite, Finset.prod_ite_eq']
  rw [hcomp]
  calc _ ≤ _ := Height.logHeight_comp_le f _
    _ = ∑ a, Height.logHeight ((fun a : ι => (![ξ a, 1] : Fin 2 → K)) a) := finiteIndexInProof_17
    _ = ∑ a, Height.logHeight₁ (ξ a) := by simp [Height.logHeight₁_eq_logHeight]

theorem isAlgClosedLift_3 : DimFinrankCondition_2.IntermediateFieldFiniteDimensional_3 := by
  intro F _ _ _
  classical
  let φ : F →ₐ[ℚ] ℂ := IsAlgClosed.lift
  have hφ : ∀ x : F, IsogenyEstimates.affineHeightImpl (φ x) = IsogenyEstimates.affineHeightImpl x := fun x => IsogenyEstimates.G.coreInProof_30 F ℂ (φ : F →+* ℂ) x
  have halg : ∀ x : F, IsAlgebraic ℚ (φ x) := fun x => (Algebra.IsAlgebraic.isAlgebraic x).algHom φ
  obtain ⟨hSubmoduleField_2, hSubmoduleField, hSubmoduleField_3, -, -, -⟩ := UnlikelyIntersections.HeightInequalities.submoduleField_9
  have hAffineHeightIdentity_3 : IsogenyEstimates.affineHeightImpl (1 : ℂ) = 0 := by
    have h := hSubmoduleField_3 1 2 isAlgebraic_one
    rw [one_zpow] at h
    norm_num at h
    linarith
  have hAffineHeightIdentity_4 : IsogenyEstimates.affineHeightImpl (-1 : ℂ) = 0 := by
    have h := hSubmoduleField_3 (-1) 2 (by simpa using halg (-1))
    have e : ((-1 : ℂ) ^ (2 : ℤ)) = 1 := by norm_num
    rw [e, hAffineHeightIdentity_3] at h
    norm_num at h
    linarith
  have hEvalEqBy_2 : IsogenyEstimates.affineHeightImpl (1 : F) = 0 := by rw [← hφ, map_one, hAffineHeightIdentity_3]
  have hmul : ∀ u v : F, IsogenyEstimates.affineHeightImpl (u * v) ≤ IsogenyEstimates.affineHeightImpl u + IsogenyEstimates.affineHeightImpl v := by
    intro u v
    have h := hSubmoduleField_2 (φ u) (φ v) (halg u) (halg v)
    rw [← map_mul, hφ, hφ, hφ] at h
    exact h
  have hpowImpl : ∀ (u : F) (r : ℤ), IsogenyEstimates.affineHeightImpl (u ^ r) = |(r : ℝ)| * IsogenyEstimates.affineHeightImpl u := by
    intro u r
    have h := hSubmoduleField_3 (φ u) r (halg u)
    rw [← map_zpow₀, hφ, hφ] at h
    exact h
  have hnn : ∀ x : F, 0 ≤ IsogenyEstimates.affineHeightImpl x := fun x => UnlikelyIntersections.HeightInequalities.AbsLogHeightAbsMulHeightTheory_3.affineHeightNonneg_2 x
  have hprodImpl : ∀ {ι : Type} (s : Finset ι) (g : ι → F),
      IsogenyEstimates.affineHeightImpl (∏ i ∈ s, g i) ≤ ∑ i ∈ s, IsogenyEstimates.affineHeightImpl (g i) := by
    intro ι s g
    induction s using Finset.induction_on with
    | empty => simp [hEvalEqBy_2]
    | insert j s hj ih =>
      rw [Finset.prod_insert hj, Finset.sum_insert hj]
      exact le_trans (hmul _ _) (by linarith)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u v
    refine ⟨hnn u, hmul u v, ?_, ?_, hpowImpl u⟩
    · have e2 : IsogenyEstimates.affineHeightImpl ((φ v)⁻¹) = IsogenyEstimates.affineHeightImpl v := by
        have h := hSubmoduleField_3 (φ v) (-1) (halg v)
        rw [zpow_neg_one] at h
        rw [h, hφ]
        norm_num
      have h := hSubmoduleField_2 (φ u) ((φ v)⁻¹) (halg u) (by rw [← map_inv₀]; exact halg v⁻¹)
      rw [e2, hφ, ← map_inv₀, ← map_mul, hφ, ← div_eq_mul_inv] at h
      exact h
    · have h := hSubmoduleField (φ u) (-1) (halg u) (by simpa using halg (-1))
      have e : φ u + -1 = φ (u - 1) := by simp [sub_eq_add_neg]
      rw [e, hφ, hφ, hAffineHeightIdentity_4] at h
      have := Real.log_two_lt_d9
      linarith
  · intro ι _ y G
    let K : IntermediateField ℚ F := IntermediateField.adjoin ℚ (Set.range y)
    haveI : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin
      (fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral)
    haveI : NumberField K := {}
    let ξ : ι → K := fun i => ⟨y i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩
    have hAevalIdentity_60 : y = algebraMap K F ∘ ξ := rfl
    have hd : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := by
      have := Module.finrank_pos (R := ℚ) (M := K); exact_mod_cast this
    have logHeightLeFinrank : IsogenyEstimates.affineHeightImpl (MvPolynomial.aeval y G) = IsogenyEstimates.affineHeightImpl (MvPolynomial.aeval ξ G) := by
      rw [hAevalIdentity_60, MvPolynomial.aeval_algebraMap_apply]
      exact IsogenyEstimates.G.coreInProof_30 K F (algebraMap K F) _
    have hξ : ∀ i, IsogenyEstimates.affineHeightImpl (ξ i) = IsogenyEstimates.affineHeightImpl (y i) := fun i =>
      (IsogenyEstimates.G.coreInProof_30 K F (algebraMap K F) (ξ i)).symm
    have coefficientNormInProof_5 := IsogenyEstimates.G.heightLogHeightEqLogMulHeight K ι G ξ
    rw [IsogenyEstimates.G.coreInProof_45 K] at coefficientNormInProof_5
    have hpj := heightBound_25 ξ
    have hsum : ∑ i, Height.logHeight₁ (ξ i) = (Module.finrank ℚ K : ℝ) * DimFinrankCondition_2.evalIdentity_7 y := by
      unfold DimFinrankCondition_2.evalIdentity_7
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [IsogenyEstimates.G.coreInProof_45 K, hξ]
    have differentiableOnEqExp : Real.log (IsogenyEstimates.G.l1InProof_2 G : ℝ) ≤ (IsogenyEstimates.G.l1InProof_2 G : ℝ) :=
      Real.log_le_self (Nat.cast_nonneg _)
    have hdegImpl : (0 : ℝ) ≤ (G.totalDegree : ℝ) := Nat.cast_nonneg _
    rw [logHeightLeFinrank]
    have h1 : (Module.finrank ℚ K : ℝ) * IsogenyEstimates.affineHeightImpl (MvPolynomial.aeval ξ G) ≤
        (Module.finrank ℚ K : ℝ) * ((G.totalDegree : ℝ) * DimFinrankCondition_2.evalIdentity_7 y + (IsogenyEstimates.G.l1InProof_2 G : ℝ)) := by
      have h2 : (G.totalDegree : ℝ) * Height.logHeight (IsogenyEstimates.G.elimInProof_31 ξ) ≤
          (G.totalDegree : ℝ) * ((Module.finrank ℚ K : ℝ) * DimFinrankCondition_2.evalIdentity_7 y) := by
        rw [← hsum]; exact mul_le_mul_of_nonneg_left hpj hdegImpl
      have h3 : (Module.finrank ℚ K : ℝ) * Real.log (IsogenyEstimates.G.l1InProof_2 G : ℝ) ≤
          (Module.finrank ℚ K : ℝ) * (IsogenyEstimates.G.l1InProof_2 G : ℝ) :=
        mul_le_mul_of_nonneg_left differentiableOnEqExp hd.le
      nlinarith
    exact le_of_mul_le_mul_left h1 hd
  · intro ι _ y a T ha
    unfold DimFinrankCondition_2.aevalEqZero DimFinrankCondition_2.evalIdentity_7
    calc IsogenyEstimates.affineHeightImpl (∏ i, y i ^ a i) ≤ ∑ i, IsogenyEstimates.affineHeightImpl (y i ^ a i) := hprodImpl _ _
      _ = ∑ i, |(a i : ℝ)| * IsogenyEstimates.affineHeightImpl (y i) := Finset.sum_congr rfl fun i _ => hpowImpl _ _
      _ ≤ ∑ i, T * IsogenyEstimates.affineHeightImpl (y i) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (ha i) (hnn _)
      _ = T * ∑ i, IsogenyEstimates.affineHeightImpl (y i) := (Finset.mul_sum _ _ _).symm
  · intro n y a H Q hy fractionInProof ha0 ha1Impl hQ
    let P : Fin 0 ⊕ Fin n → ℂ := fun s => Sum.elim (fun i : Fin 0 => Fin.elim0 i) (fun j => φ (y j)) s
    have hPj : ∀ j, P (Sum.inr j) = φ (y j) := fun j => rfl
    have hyP : ∀ b : Fin n → ℤ, UnlikelyIntersections.inrInProof_13 b P = φ (DimFinrankCondition_2.aevalEqZero b y) := by
      intro b
      unfold UnlikelyIntersections.inrInProof_13 DimFinrankCondition_2.aevalEqZero
      rw [map_prod]
      exact Finset.prod_congr rfl fun j _ => by rw [hPj, map_zpow₀]
    have hP0 : ∀ j, P (Sum.inr j) ≠ 0 := fun j => by
      rw [hPj]; exact (map_ne_zero φ).mpr (hy j)
    have hIsAlgebraicIdentity_11 : ∀ j, IsAlgebraic ℚ (P (Sum.inr j)) := fun j => by rw [hPj]; exact halg _
    have coeffInProof_61 : ∀ j, IsogenyEstimates.affineHeightImpl (P (Sum.inr j)) ≤ H := fun j => by rw [hPj, hφ]; exact fractionInProof j
    have hPa : UnlikelyIntersections.inrInProof_13 a P = 1 := by rw [hyP, ha1Impl, map_one]
    refine ⟨?_, ?_⟩
    · obtain ⟨b, hb0Impl, hBMemRoots, hbz, -, tendstoInProof_16⟩ :=
        UnlikelyIntersections.HeightInequalities.AbsLogHeightAbsMulHeightTheory_3.fractRange 0 n P a H Q hP0 hIsAlgebraicIdentity_11 coeffInProof_61 ha0 hPa hQ
      refine ⟨b, hb0Impl, hBMemRoots, hbz, ?_⟩
      rw [hyP, hφ] at tendstoInProof_16
      exact tendstoInProof_16
    · intro hCardIdentity_19
      let K : IntermediateField ℚ F := IntermediateField.adjoin ℚ (Set.range y)
      haveI : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin
        (fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral)
      let K' : IntermediateField ℚ ℂ := K.map φ
      let eK : K ≃ₐ[ℚ] K' := IntermediateField.equivMap K φ
      haveI : FiniteDimensional ℚ K' := LinearEquiv.finiteDimensional eK.toLinearEquiv
      have hr : Module.finrank ℚ K' = DimFinrankCondition_2.ringHomEqSupport y := (LinearEquiv.finrank_eq eK.toLinearEquiv).symm
      have overInProof_24 : ∀ j, P (Sum.inr j) ∈ K' := fun j => by
        rw [hPj]
        exact ⟨y j, IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩, rfl⟩
      obtain ⟨c, hc0, hc1, hcb, hcz, -⟩ :=
        UnlikelyIntersections.HeightInequalities.AbsLogHeightAbsMulHeightTheory_3.nNRealLipschitzOnWith UnlikelyIntersections.HeightInequalities.coefficientNormInProof_2 UnlikelyIntersections.HeightInequalities.zmultiplesInProof 0 n P a H Q (DimFinrankCondition_2.ringHomEqSupport y) K'
          inferInstance hr.le overInProof_24 hP0 coeffInProof_61 ha0 hPa hQ hCardIdentity_19
      refine ⟨c, hc0, ?_, hcb, hcz⟩
      rw [hyP] at hc1
      exact φ.toRingHom.injective (by simpa using hc1)

end

end DimFinrankCondition_2.ModelSpecCondition
