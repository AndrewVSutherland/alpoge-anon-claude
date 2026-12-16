import P.GaussianGeometryMethod.DependencyLiftSteps.BirationalData
import P.GaussianGeometryMethod.DependencyLiftSteps.MulBound
import P.GaussianGeometryMethod.RandomIntegerVariables.ArithmeticElimInr2
import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ICondition

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits ArithmeticProofFramework.ResidueGeometry
open Arithmetic.E (submoduleInProof_16 LocMeasureCondition subalgebraMvPolynomial submoduleInProof_21)
open Arithmetic.E.RuleSystemTransfer (eNNRealIdentity)

namespace SubmoduleSubgroupEquivCondition_2

private theorem inlInrEqMul {A : SubmoduleMaskElimMaskData} {n : ℕ} (S : SubReadSurjReadData A n) {σ : Type} [Fintype σ]
    [DecidableEq σ] (a : σ × Fin n → ℝ≥0) :
    valuationLtOne S (inlInr_5 a a) 0 = √2 * valuationLtOne S a 0 := by
  unfold valuationLtOne singleIdentityLeD
  rw [← Real.sqrt_mul (by norm_num)]
  congr 1
  simp [Fintype.sum_prod_type, Fintype.sum_sum_type, inlInr_5, cardEqT]
  ring

private theorem arithmeticAllDegreesForm_14 {τ : Type} [Fintype τ] (Z : τ → submoduleInProof_16) : subalgebraMvPolynomial Z Z 0 := by
  simp [subalgebraMvPolynomial, ResidueGeometry.eventProbability]

private theorem matrixCondition_42 {A : SubmoduleMaskElimMaskData} {𝒜 𝒜' σ σ' : Type} (P : A.PrImpl) (w : σ → 𝒜 → A.idealMvPowerSeries)
    (w' : σ' → 𝒜' → A.idealMvPowerSeries) (hw : MatrixCondition_2 P w) (hw' : MatrixCondition_2 P w') : MatrixCondition_2 P (inlInr_4 w w') := by
  unfold MatrixCondition_2 OrthonormalCondition at *
  let f := (LinearEquiv.sumArrowLequivProdArrow 𝒜 𝒜' (ResidueGeometry.PrimeFieldClosure (P.1 : ℕ))
    (ResidueGeometry.PrimeFieldClosure (P.1 : ℕ))).symm.toLinearMap
  have key := (linearIndependent_inl_union_inr' hw hw').map' f (LinearEquiv.ker _)
  convert key using 1
  funext α l
  rcases α with α | α <;> rcases l with l | l <;> simp [f, inlInr_4]

private theorem inlElimEqInlInr {R 𝒮 𝒜 σ : Type} [Zero R] (w : σ → 𝒮 ⊕ 𝒜 → R) :
    (fun α => inlElim w α ∘ Sum.inr) =
      inlInr_4 (fun α => w α ∘ Sum.inr) (fun α => w α ∘ Sum.inr) := by
  funext α l
  rcases α with α | α <;> rcases l with l | l <;> rfl

private theorem matrixConditionGtInlElim {A : SubmoduleMaskElimMaskData} {𝒮 𝒜 σ : Type} (P : A.PrImpl) (w : σ → 𝒮 ⊕ 𝒜 → A.idealMvPowerSeries)
    (h : MatrixCondition_2 P fun α => w α ∘ Sum.inr) : MatrixCondition_2 P fun α => inlElim w α ∘ Sum.inr := by
  rw [inlElimEqInlInr]
  exact matrixCondition_42 P _ _ h h

private theorem matrixConditionInlElim {A : SubmoduleMaskElimMaskData} {𝒮 𝒜 σ : Type} (P : A.PrImpl) (w : σ → 𝒮 ⊕ 𝒜 → A.idealMvPowerSeries)
    (h : MatrixCondition_2 P fun α => w α ∘ Sum.inr) : MatrixCondition_2 P (inlElim w) := by
  have h2 := matrixConditionGtInlElim P w h
  unfold MatrixCondition_2 OrthonormalCondition at h2 ⊢
  exact LinearIndependent.of_comp
    (LinearMap.funLeft (ResidueGeometry.PrimeFieldClosure (P.1 : ℕ)) (ResidueGeometry.PrimeFieldClosure (P.1 : ℕ)) (Sum.inr : 𝒜 ⊕ 𝒜 → 𝒮 ⊕ 𝒜 ⊕ 𝒜)) h2

private theorem elimGt_14 {R 𝒮 𝒜 σ : Type} [CommRing R] [Fintype 𝒮] [Fintype 𝒜] (w : σ → 𝒮 ⊕ 𝒜 → R) :
    TopBotCondition (fun v : 𝒮 ⊕ 𝒜 ⊕ 𝒜 → ℤ => Sum.elim (fun s => v (.inl s)) (fun α => v (.inr (.inl α))))
      w (inlElim w ∘ Sum.inl) := by
  refine ⟨⟨fun _ _ => ?_, fun u => ⟨Sum.elim (fun s => u (.inl s)) (Sum.elim (fun α => u (.inr α)) 0), ?_⟩⟩,
    fun α v => ?_⟩
  · funext l; rcases l with l | l <;> rfl
  · funext l; rcases l with l | l <;> rfl
  · simp [natDegreeIdentity, Fintype.sum_sum_type, inlElim]

private theorem elimGt_28 {R 𝒮 𝒜 σ : Type} [CommRing R] [Fintype 𝒮] [Fintype 𝒜] (w : σ → 𝒮 ⊕ 𝒜 → R) :
    TopBotCondition (fun v : 𝒮 ⊕ 𝒜 ⊕ 𝒜 → ℤ => Sum.elim (fun s => v (.inl s)) (fun α => v (.inr (.inr α))))
      w (inlElim w ∘ Sum.inr) := by
  refine ⟨⟨fun _ _ => ?_, fun u => ⟨Sum.elim (fun s => u (.inl s)) (Sum.elim 0 (fun α => u (.inr α))), ?_⟩⟩,
    fun α v => ?_⟩
  · funext l; rcases l with l | l <;> rfl
  · funext l; rcases l with l | l <;> rfl
  · simp [natDegreeIdentity, Fintype.sum_sum_type, inlElim]

end SubmoduleSubgroupEquivCondition_2

theorem transferArithmetic : HeightTransferDepConditionCondition_6 := by
  intro finishInProof transfer finishInProof_4 finishInProof_3 arithmeticCondition A n K hK 𝒮 𝒜 σ _ _ _ _ _ _ Z₀ Z z₀ z I₀ I w a y e i c
    hZImpl hIooIdentity dependsOnInProof_13 submoduleSize_26 hLinearIndependentGt hy hc
  obtain ⟨hSubmoduleConditionIdentity, hrep⟩ := hy
  obtain ⟨hComp, -, -, -, -, -, -, uXYInProof, hArithmetic_4, -, -, hHCompArithmetic, -⟩ := Arithmetic.E.arithmeticElimInr
  obtain ⟨V, I'', hIInProof_2, hV⟩ := uXYInProof (I₀ ∪ I) z
  have hDepPos_3 : ∀ β, DependsOn (Sum.elim Z₀ Z β) ((I₀ ∪ I : Finset MixedAlphabetIndex) : Set MixedAlphabetIndex) := by
    rintro (s | α)
    · exact (dependsOnInProof_13 s).mono (Finset.coe_subset.2 Finset.subset_union_left)
    · exact (submoduleSize_26 α).mono (Finset.coe_subset.2 Finset.subset_union_right)
  have elimInProof_171 : LocMeasureCondition (Sum.elim Z₀ (Sum.elim Z V)) (Sum.elim z₀ (Sum.elim z z)) 0 := by
    have h := hArithmetic_4 (Sum.elim Z₀ Z) (Sum.elim z₀ z) 0 0 V (fun _ _ => 0) z (fun _ => 0) (I₀ ∪ I) I''
      hV hIInProof_2 (fun _ => (dependsOn_const (0 : ℤ)).mono (Set.empty_subset _)) hDepPos_3 hZImpl (fun _ => le_rfl)
      (by simp [eventProbability])
    have h2 : LocMeasureCondition (Sum.elim (Sum.elim Z₀ Z) V) (Sum.elim (Sum.elim z₀ z) z) 0 := by simpa using h
    have h3 := hComp _ _ _ h2 (Equiv.sumAssoc 𝒮 𝒜 𝒜).symm.toEmbedding
    convert h3 using 1 <;> funext x <;> rcases x with s | α | α <;> first | rfl | simp [Equiv.sumAssoc]
  have hZc : LocMeasureCondition Z z 0 := hComp _ _ _ hZImpl Function.Embedding.inr
  obtain ⟨g, hAevalIdentity_4, hoff⟩ := hHCompArithmetic Z V (I ∪ I'') 0
    (fun α => (submoduleSize_26 α).mono (Finset.coe_subset.2 Finset.subset_union_left))
    (fun α => (hV.1 α).mono (Finset.coe_subset.2 Finset.subset_union_right))
    (by rw [hV.2]; exact hZc.2)
  have hComapIdentity_6 : Disjoint I₀ (I ∪ I'') :=
    Finset.disjoint_union_right.2 ⟨hIooIdentity, hIInProof_2.mono_left Finset.subset_union_left⟩
  have edgeInProof_6 : DifferentiableOnIccCondition I₀ g :=
    ResidueGeometry.Renaming.zIdentity_2 hAevalIdentity_4 hComapIdentity_6.symm (ResidueGeometry.ExportDependsOnTheory.dependsOnSubmoduleSize I₀)
  have hk0Impl : ∀ s, moveVar g (Z₀ s) = Z₀ s := fun s => ResidueGeometry.Renaming.zIdentity_2 hAevalIdentity_4 hComapIdentity_6.symm (dependsOnInProof_13 s)
  have hDependsOnEqBy_5 : ∀ α, DependsOn (Sum.elim Z V α) ((I ∪ I'' : Finset MixedAlphabetIndex) : Set MixedAlphabetIndex) := by
    rintro (α | α)
    · exact (submoduleSize_26 α).mono (Finset.coe_subset.2 Finset.subset_union_left)
    · exact (hV.1 α).mono (Finset.coe_subset.2 Finset.subset_union_right)
  have existsMatrixPts : ∀ {τ : Type} [Fintype τ] (X : τ → submoduleInProof_16), submoduleInProof_21 1 X = X :=
    fun X => funext fun _ => ResidueGeometry.ILeSqrtOfSqLeTheory.locEqZ_2 _
  have hQ : c ≤ K.Q ^ 200 := by
    have relIndexInProof_2 : K.Q ^ 60 ≤ K.Q ^ 200 := Nat.pow_le_pow_right (by linarith [hK.hLe_4]) (by norm_num)
    omega
  have bGt := arithmeticCondition K hK
  have hSubmoduleConditionEqBGt : K.SubmoduleCondition_8 c (g • y) := (bGt.mv g y hSubmoduleConditionIdentity.1).2.2.1 c hSubmoduleConditionIdentity
  have ht := transfer K.S y (g • y) (bGt.low c y hSubmoduleConditionIdentity hQ) (bGt.low c (g • y) hSubmoduleConditionEqBGt hQ)
  refine ⟨g, V, I ∪ I'', edgeInProof_6, hComapIdentity_6, hDependsOnEqBy_5, fun P => SubmoduleSubgroupEquivCondition_2.matrixConditionGtInlElim P w (hLinearIndependentGt P), elimInProof_171, ⟨?_, ?_⟩,
    SubmoduleSubgroupEquivCondition_2.inlInrEqMul K.S a⟩
  · have h := bGt.box c c y (g • y) hSubmoduleConditionIdentity hSubmoduleConditionEqBGt (by omega)
    rwa [show c + c + 1 = 2 * c + 1 by omega] at h
  · refine (finishInProof K.S).mono ((finishInProof K.S).and hrep ht.2.2) ?_ ?_
    · push_cast
      nlinarith [hK.leMulOfOneLeLeftMulLeMulOfNonnegLe, hK.valueNonneg_10]
    · rintro P hP ⟨hR, -, hd, -⟩
      have hF := SubmoduleSubgroupEquivCondition_2.matrixConditionInlElim P w (hLinearIndependentGt P)
      have mk := finishInProof_3 K.S P (Sum.elim Z₀ Z) w a y e (i * K.π) hP hR
      have hl : K.S.MatrixConditionZModCondition P (Sum.elim Z₀ (Sum.elim Z V)) (inlElim w ∘ Sum.inl) a y e (i * K.π) := by
        have happ : eNNRealIdentity (fun v : 𝒮 ⊕ 𝒜 ⊕ 𝒜 → ℤ => Sum.elim (fun s => v (.inl s)) (fun α => v (.inr (.inl α))))
            (Sum.elim Z₀ (Sum.elim Z V)) = Sum.elim Z₀ Z := by
          funext β ω; rcases β with s | α <;> rfl
        have := mk.carry (Sum.elim Z₀ (Sum.elim Z V)) _ _ 1 0 hZImpl.1
          (by rw [existsMatrixPts, happ]; exact SubmoduleSubgroupEquivCondition_2.arithmeticAllDegreesForm_14 _) (SubmoduleSubgroupEquivCondition_2.elimGt_14 w)
        simpa only [one_smul, sub_zero] using this
      have hr : K.S.MatrixConditionZModCondition P (Sum.elim Z₀ (Sum.elim Z V)) (inlElim w ∘ Sum.inr) a (g • y) e (i * K.π) := by
        have hoff' : subalgebraMvPolynomial (submoduleInProof_21 g (Sum.elim Z₀ Z))
            (eNNRealIdentity (fun v : 𝒮 ⊕ 𝒜 ⊕ 𝒜 → ℤ => Sum.elim (fun s => v (.inl s)) (fun α => v (.inr (.inr α))))
              (Sum.elim Z₀ (Sum.elim Z V))) 0 := by
          have logHeightLeFinrank : (fun ω => ∃ β, submoduleInProof_21 g (Sum.elim Z₀ Z) β ω ≠
              eNNRealIdentity (fun v : 𝒮 ⊕ 𝒜 ⊕ 𝒜 → ℤ => Sum.elim (fun s => v (.inl s)) (fun α => v (.inr (.inr α))))
                (Sum.elim Z₀ (Sum.elim Z V)) β ω) = fun ω => ∃ α, submoduleInProof_21 g Z α ω ≠ V α ω := by
            funext ω
            apply propext
            constructor
            · rintro ⟨s | α, h⟩
              · exact (h (congrFun (hk0Impl s) ω)).elim
              · exact ⟨α, h⟩
            · rintro ⟨α, h⟩
              exact ⟨.inr α, h⟩
          unfold subalgebraMvPolynomial
          rw [logHeightLeFinrank]
          exact hoff
        have := mk.carry (Sum.elim Z₀ (Sum.elim Z V)) _ _ g 0 hZImpl.1 hoff' (SubmoduleSubgroupEquivCondition_2.elimGt_28 w)
        simpa only [sub_zero] using this
      have hL : K.S.MatrixConditionZModCondition P (Sum.elim Z₀ (Sum.elim Z V)) (inlElim w)
          (inlInr_5 a (0 : σ × Fin n → ℝ≥0)) y e (i * K.π) := by
        refine ⟨hF, fun E hE => ?_⟩
        rw [((finishInProof_4 K.S P (inlElim w) E hP hF hE.1).sub Sum.inl _ a Sum.inl_injective
          (fun _ _ => rfl) ?_).2]
        · exact hl.2 E hE
        · rintro ⟨α | α, j⟩ hx
          · exact absurd ⟨α, rfl⟩ hx
          · rfl
      have hR' : K.S.MatrixConditionZModCondition P (Sum.elim Z₀ (Sum.elim Z V)) (inlElim w)
          (inlInr_5 (0 : σ × Fin n → ℝ≥0) a) (g • y) e (i * K.π) := by
        refine ⟨hF, fun E hE => ?_⟩
        rw [((finishInProof_4 K.S P (inlElim w) E hP hF hE.1).sub Sum.inr _ a Sum.inr_injective
          (fun _ _ => rfl) ?_).2]
        · exact hr.2 E hE
        · rintro ⟨α | α, j⟩ hx
          · rfl
          · exact absurd ⟨α, rfl⟩ hx
      have hsum := (finishInProof_3 K.S P _ _ _ y e (i * K.π) hP hL).box _ (g • y) e K.S.algebraicIndependentEqZero hR' hd
      have hw : inlInr_5 a (0 : σ × Fin n → ℝ≥0) + inlInr_5 0 a = inlInr_5 a a := by
        funext x
        rcases x with ⟨α | α, j⟩ <;> simp [inlInr_5]
      rw [hw] at hsum
      exact (finishInProof_3 K.S P _ _ _ _ _ _ hP hsum).isOpenMemTarget _ _ _
        (by rw [dist_self]; linarith [hK.oneBound_26]) le_rfl

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
