import P.SiegelSubdomainBounds.SiegelReductionTheory.ToCMulLeftInj

set_option autoImplicit false
noncomputable section
namespace SymplecticEmbeddingZilberPink.ToCConjOfRealTheory
open Matrix Complex SubdomainZilberPink Finset SymplecticEmbeddingZilberPink.B SymplecticEmbeddingZilberPink.ToROfAssociativeAlgebraTheory
open SiegelModularVarieties (Pt matrixSymplecticGroup submoduleAddSubmonoid Lie idealMvPowerSeries_2 arithmeticActionImpl den OfRealFromRowsCondition existsSurjectiveMapRingHom pNeEval ofRealIdentity toR derivationInProof IntegralIdentityLogCondition minpolyIdentity submoduleInProof_2 normLeSingle SubringIsHomogeneousOneData coefficientNormImpl TendstoFilterCondition SubmoduleFinrankCondition ModelSequenceOfBlowupsCondition matrixInProof_17 SubSubmoduleCondition submoduleSubmodule)
open PureShimura (LieLattice ad isKillingDistinct pts hermitianDomain complexDimension FrameMatrix IsFrame ArithmeticActionCondition_2 DimCondition)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n m : ℕ} {L : LieLattice n} {J₀ : Fin n → ℝ}

open SiegelModularVarieties (toC xiImpl complexOrderIsSymm co grpOverComplexOrder grpOver slice matrixInProof_37 matrixInProof_36)

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {x : E} {κ μ ν ι : Type}
def subringInProof_2 (f : E → Matrix κ μ ℂ) (x : E) : Prop := ∀ i j, AnalyticAt ℂ (fun y => f y i j) x
theorem subringInProof_2.const (A : Matrix κ μ ℂ) : subringInProof_2 (fun _ => A) x := fun _ _ => analyticAt_const
theorem subringInProof_2.add {f f' : E → Matrix κ μ ℂ} (h : subringInProof_2 f x) (h' : subringInProof_2 f' x) : subringInProof_2 (fun y => f y + f' y) x :=
  fun i j => (h i j).add (h' i j)
theorem subringInProof_2.intermediateFieldGt {f f' : E → Matrix κ μ ℂ} (h : subringInProof_2 f x) (h' : subringInProof_2 f' x) : subringInProof_2 (fun y => f y - f' y) x :=
  fun i j => (h i j).sub (h' i j)
theorem subringInProof_2.smul {f : E → Matrix κ μ ℂ} (z : ℂ) (h : subringInProof_2 f x) : subringInProof_2 (fun y => z • f y) x :=
  fun i j => (analyticAt_const (v := z)).mul (h i j)
theorem subringInProof_2.mul [Fintype μ] {f : E → Matrix κ μ ℂ} {f' : E → Matrix μ ν ℂ} (h : subringInProof_2 f x) (h' : subringInProof_2 f' x) :
    subringInProof_2 (fun y => f y * f' y) x := fun i j => Finset.analyticAt_fun_sum _ fun k _ => (h i k).mul (h' k j)
theorem subringInProof_2.idImpl [Fintype κ] [Fintype μ] (x : κ → μ → ℂ) : subringInProof_2 (fun y : κ → μ → ℂ => of y) x := fun i j =>
  ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) j).comp
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => μ → ℂ) i)).analyticAt x
theorem subringInProof_2.productSubmodules [Fintype κ] [Fintype μ] {f : E → Matrix κ μ ℂ} (h : subringInProof_2 f x) : AnalyticAt ℂ (fun y i j => f y i j) x :=
  AnalyticAt.pi fun i => AnalyticAt.pi fun j => h i j
theorem subringInProof_2.natDegreeNeEval [Fintype κ] [Fintype μ] (l : Matrix κ μ ℂ →ₗ[ℂ] Matrix ν ι ℂ) {f : E → Matrix κ μ ℂ} (h : subringInProof_2 f x) :
    subringInProof_2 (fun y => l (f y)) x := fun i j => ((LinearMap.toContinuousLinearMap ((entryLinearMap ℂ ℂ i j ∘ₗ l) ∘ₗ
      (Matrix.ofLinearEquiv ℂ).toLinearMap)).analyticAt _).comp h.productSubmodules
variable [Fintype κ] [DecidableEq κ] {f : E → Matrix κ κ ℂ}
theorem subringInProof_2.det (h : subringInProof_2 f x) : AnalyticAt ℂ (fun y => (f y).det) x := by
  simp only [det_apply']
  exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => h _ _)
theorem subringInProof_2.fderivIdentity (h : subringInProof_2 f x) (d : (f x).det ≠ 0) : subringInProof_2 (fun y => (f y)⁻¹) x := fun i j => by
  have e : ∀ A : Matrix κ κ ℂ, A.det⁻¹ * (A.updateRow j (Pi.single i 1)).det = A⁻¹ i j := fun A => by
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, adjugate_apply]; rfl
  refine ((h.det.inv d).mul (subringInProof_2.det (f := fun u => (f u).updateRow j (Pi.single i 1)) fun a b => ?_)).congr
    (Filter.Eventually.of_forall fun u => e _)
  by_cases u : a = j
  · exact (analyticAt_const (v := (Pi.single i 1 : κ → ℂ) b)).congr
      (Filter.Eventually.of_forall fun _ => (updateRow_apply.trans (if_pos u)).symm)
  · exact (h a b).congr (Filter.Eventually.of_forall fun _ => (updateRow_apply.trans (if_neg u)).symm)
end

theorem E3 (h : J₀ ∈ pts L) : EEImpl L J₀ * (EEImpl L J₀ * EEImpl L J₀) = -EEImpl L J₀ := by
  have := congrArg ofRealHom.mapMatrix h.1
  rw [pow_three, map_mul, map_mul, map_neg] at this
  rw [EEImpl, ← castEqToC]
  exact this

theorem valuationEqOne_4 (h : J₀ ∈ pts L) : ∃ (B : Matrix (Fin n) (Fin (complexDimension L J₀)) ℂ) (C : Matrix (Fin (complexDimension L J₀)) (Fin n) ℂ),
    C * B = 1 ∧ ∀ v, EEImpl L J₀ *ᵥ v = I • v ↔ ∃ w, B *ᵥ w = v := by
  let F := LinearMap.ker ((EEImpl L J₀).mulVecLin - I • LinearMap.id)
  have hF : ∀ v, v ∈ F ↔ EEImpl L J₀ *ᵥ v = I • v := fun v => sub_eq_zero
  have re : ∀ (l : ℂ →ₗ[ℝ] ℝ) (v : Fin n → ℂ), (ad L ℝ J₀ *ᵥ fun i => l (v i)) = fun i => l ((EEImpl L J₀ *ᵥ v) i) :=
    fun l v => funext fun i => by
      rw [EEImpl, ← castEqToC]
      simp only [mulVec, dotProduct, map_sum, map_apply]
      exact sum_congr rfl fun k _ => (l.map_smul _ _).symm.trans (congrArg l real_smul)
  let ψ : F →ₗ[ℝ] (Fin n → ℝ) := (imLm.compLeft (Fin n)).comp (F.subtype.restrictScalars ℝ)
  have i1Impl : Function.Injective ψ := (injective_iff_map_eq_zero _).2 fun v e => Subtype.ext (funext fun i => by
    have a := congrFun (re imLm v.1) i
    rw [show (fun i => imLm (v.1 i)) = 0 from e, mulVec_zero, (hF _).1 v.2] at a
    exact Complex.ext (by simpa using a.symm) (congrFun e i))
  have i2Impl : ψ.range = (ad L ℝ J₀).mulVecLin.range := le_antisymm (by
    rintro _ ⟨v, rfl⟩
    refine ⟨fun i => (-reLm) (v.1 i), (re _ _).trans (funext fun i => ?_)⟩
    rw [(hF _).1 v.2]
    show _ = (v.1 i).im
    simp) (by
    rintro _ ⟨y, rfl⟩
    have subIffAsIdeal : ∀ y : Fin n → ℝ, (EEImpl L J₀ *ᵥ fun i => (y i : ℂ)) = fun i => ((ad L ℝ J₀ *ᵥ y) i : ℂ) := fun y =>
      funext fun i => by rw [EEImpl, ← castEqToC]; simp [mulVec, dotProduct]
    refine ⟨⟨EEImpl L J₀ *ᵥ EEImpl L J₀ *ᵥ (fun i => (y i : ℂ)) + I • EEImpl L J₀ *ᵥ fun i => (y i : ℂ), (hF _).2 ?_⟩, funext fun i => ?_⟩
    · rw [mulVec_add, mulVec_smul, smul_add, smul_smul, I_mul_I, neg_one_smul, add_comm, mulVec_mulVec, mulVec_mulVec,
        E3 h, neg_mulVec]
    · show ((EEImpl L J₀ *ᵥ EEImpl L J₀ *ᵥ (fun i => (y i : ℂ)) + I • EEImpl L J₀ *ᵥ fun i => (y i : ℂ)) i).im = _
      rw [subIffAsIdeal, subIffAsIdeal]
      simp)
  have d : Module.finrank ℂ F = complexDimension L J₀ := by
    rw [complexDimension, Matrix.rank, ← i2Impl, LinearMap.finrank_range_of_inj i1Impl, finrank_real_of_complex]
    omega
  let b := (Module.finBasisOfFinrankEq ℂ F d).equivFun.symm
  obtain ⟨l, hl⟩ := (F.subtype ∘ₗ b.toLinearMap).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (Subtype.val_injective.comp b.injective))
  refine ⟨LinearMap.toMatrix' (F.subtype ∘ₗ b.toLinearMap), LinearMap.toMatrix' l, by
    rw [← LinearMap.toMatrix'_comp, hl, LinearMap.toMatrix'_id], fun v => ?_⟩
  simp only [LinearMap.toMatrix'_mulVec, ← hF]
  exact ⟨fun u => ⟨b.symm ⟨v, u⟩, congrArg Subtype.val (b.apply_symm_apply _)⟩, fun ⟨w, e⟩ => e ▸ (b w).2⟩

theorem aEqB_2 {k l : Type} [Fintype l] [DecidableEq l] {A B : Matrix k l ℂ} (h : ∀ v, A *ᵥ v = B *ᵥ v) : A = B :=
  Matrix.ext fun i j => by simpa using congrFun (h (Pi.single j 1)) i

theorem vEqZero (pt : FamIsAlgClosedCondition) (gEqInl : ForAllDataFrameCondition_2) : MatrixIsHomogeneousCondition := by
  intro g n m L J₀ c h
  obtain ⟨B, C, cbImpl, hB⟩ := valuationEqOne_4 h
  have e0 : EEImpl L J₀ * B = I • B := aEqB_2 fun v => by rw [← mulVec_mulVec, smul_mulVec]; exact (hB _).2 ⟨v, rfl⟩
  obtain ⟨l, hl⟩ := (continuousLinearMapProj_2 ℂ c).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (injectiveInProof_30 c))
  obtain ⟨ζ, hζ⟩ : ∃ ζ : Pt g →ₗ[ℂ] (Fin n → ℂ), ∀ s ∈ slice c.prodMemF c.τ₀, continuousLinearMapProj_2 ℂ c (ζ s) = xiImpl c.τ₀ s ∧
      EEImpl L J₀ *ᵥ ζ s = -(I • ζ s) :=
    ⟨l ∘ₗ mulRightLinearMap _ ℂ (matrixInProof_36 (grpOver c.τ₀)) ∘ₗ mulLeftLinearMap _ ℂ (matrixInProof_37 (grpOver c.τ₀)), fun s hs => by
      obtain ⟨-, z, _, r, -, -, -, e⟩ := split c hs
      obtain rfl : l (xiImpl c.τ₀ s) = z := (congrArg l r.symm).trans (LinearMap.congr_fun hl z)
      exact ⟨r, e⟩⟩
  have vIdentity_4 : isKillingDistinct L ℂ * EEImpl L J₀ = -((EEImpl L J₀)ᵀ * isKillingDistinct L ℂ) := eq_neg_of_add_eq_zero_right (addEqZero _)
  obtain ⟨μ, hμ⟩ := ((mulRightLinearMap _ ℂ B ∘ₗ matrixInProof_14 L ℂ ∘ₗ ζ).domRestrict (slice c.prodMemF c.τ₀)).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.2 fun s e => by
      obtain ⟨r, z⟩ := hζ s.1 s.2
      have a : ∀ v, ζ s.1 ⬝ᵥ isKillingDistinct L ℂ *ᵥ EEImpl L J₀ *ᵥ v = I * ζ s.1 ⬝ᵥ isKillingDistinct L ℂ *ᵥ v := fun v => by
        rw [mulVec_mulVec, vIdentity_4, neg_mulVec, ← mulVec_mulVec, dotProduct_neg, dotProduct_mulVec, vecMul_transpose, z,
          neg_dotProduct, neg_neg, smul_dotProduct, smul_eq_mul]
      have b : ∀ v, ζ s.1 ⬝ᵥ isKillingDistinct L ℂ *ᵥ v = 0 := fun v => by
        obtain ⟨w, u⟩ := (hB (EEImpl L J₀ *ᵥ EEImpl L J₀ *ᵥ v + I • EEImpl L J₀ *ᵥ v)).1 (by
          rw [mulVec_add, mulVec_smul, smul_add, smul_smul, I_mul_I, neg_one_smul, add_comm, mulVec_mulVec, mulVec_mulVec,
            E3 h, neg_mulVec])
        have z0 : ad L ℂ (ζ s.1) *ᵥ B *ᵥ w = 0 := by rw [mulVec_mulVec, show ad L ℂ (ζ s.1) * B = 0 from e, zero_mulVec]
        have z1Impl := a (B *ᵥ w)
        rw [mulVecDotProductEq, mulVec_neg, mulVec_mulVec, eq_neg_of_add_eq_zero_right (addEqZero (B *ᵥ w)), neg_mulVec, neg_neg,
          ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, mulVecDotProductEq, z0, neg_zero, zero_dotProduct, u, mulVec_add,
          mulVec_smul, dotProduct_add, dotProduct_smul, a, a, smul_eq_mul] at z1Impl
        linear_combination (-I / 2) * z1Impl - (I ^ 2 - 1) * (ζ s.1 ⬝ᵥ isKillingDistinct L ℂ *ᵥ v) * I_sq
      have z2Impl : ζ s.1 = 0 := eq_zero_of_vecMul_eq_zero (detNeZero h) (funext fun i => by
        have := b (Pi.single i 1)
        rwa [dotProduct_mulVec, dotProduct_single_one] at this)
      rw [z2Impl, map_zero] at r
      exact Subtype.ext (((SiegelModularVarieties.addIdentity_50 g _ c.mem).2.1 0 (zero_mem _) (by simp [SubringIsHomogeneousOneData])).unique
        ⟨(split c s.2).1, by rw [complexOrderIsSymm, ← r]; exact Matrix.ext fun _ _ => by simp⟩
        ⟨isSymm_zero, Matrix.ext fun _ _ => by simp [complexOrderIsSymm, xiImpl]⟩))
  obtain ⟨l1, l2Impl, expLeNorm, -⟩ := SiegelModularVarieties.sIdentityIsUnitIffNeZero g _ c.mem
  let U : FrameMatrix L J₀ → Matrix (Fin (complexDimension L J₀)) (Fin (complexDimension L J₀)) ℂ := fun F =>
    C * (-(2 : ℂ)⁻¹ • (EEImpl L J₀ * EEImpl L J₀ + I • EEImpl L J₀)) * of F
  let S : FrameMatrix L J₀ → Pt g := fun F => ((slice c.prodMemF c.τ₀).subtype ∘ₗ μ) ((1 + EEImpl L J₀ * EEImpl L J₀) * of F * (U F)⁻¹)
  have b0Impl : matrixInProof_52 L (ζ (co c.τ₀ c.τ₀)) * B = B := by
    rw [expLeNorm, map_zero, matrixInProof_52, matrixIdentity_13, map_zero, mul_zero, smul_zero, add_zero, add_zero, Matrix.one_mul]
  have key : ∀ τ x, c.subringMvPolynomial_3 τ x → IsFrame L J₀ x (matrixInProof_52 L (ζ (co c.τ₀ τ)) * B :) ∧
      Bᴴ * isKillingDistinct L ℂ * (matrixInProof_52 L (ζ (co c.τ₀ τ)) * B) = Bᴴ * isKillingDistinct L ℂ * B ∧ ∀ F, IsFrame L J₀ x F → S F = co c.τ₀ τ ∧
        (U F).det ≠ 0 ∧ of F = matrixInProof_52 L (ζ (co c.τ₀ τ)) * B * U F := fun τ x o => by
    obtain ⟨hs, hc⟩ := chartImpl o
    obtain ⟨r, z⟩ := hζ _ hs
    obtain ⟨i1Impl, hc⟩ := hc _ r
    have mu : ((slice c.prodMemF c.τ₀).subtype ∘ₗ μ) (ad L ℂ (ζ (co c.τ₀ τ)) * B) = co c.τ₀ τ :=
      congrArg Subtype.val (LinearMap.congr_fun hμ ⟨_, hs⟩)
    have cm : EEImpl L J₀ * ad L ℂ (ζ (co c.τ₀ τ)) = ad L ℂ (ζ (co c.τ₀ τ)) * EEImpl L J₀ - I • ad L ℂ (ζ (co c.τ₀ τ)) := by
      rw [sub_eq_add_neg, ← sub_eq_iff_eq_add', ← mulIdentity_3, z, matrixIdentity_13, matrixIdentity_13, map_neg, map_smul]
    have ex : matrixInProof_52 L (ζ (co c.τ₀ τ)) * B = B + ad L ℂ (ζ (co c.τ₀ τ)) * B +
        (2 : ℂ)⁻¹ • (ad L ℂ (ζ (co c.τ₀ τ)) * (ad L ℂ (ζ (co c.τ₀ τ)) * B)) := by
      rw [matrixInProof_52, Matrix.add_mul, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_assoc]
    have e1 : EEImpl L J₀ * (ad L ℂ (ζ (co c.τ₀ τ)) * B) = 0 := by
      rw [← Matrix.mul_assoc, cm, Matrix.sub_mul, Matrix.mul_assoc, e0, Matrix.mul_smul, Matrix.smul_mul, sub_self]
    generalize ad L ℂ (ζ (co c.τ₀ τ)) * B = B₁ at mu ex e1
    have e2 : EEImpl L J₀ * (ad L ℂ (ζ (co c.τ₀ τ)) * B₁) = -I • (ad L ℂ (ζ (co c.τ₀ τ)) * B₁) := by
      rw [← Matrix.mul_assoc, cm, Matrix.sub_mul, Matrix.mul_assoc, e1, Matrix.mul_zero, Matrix.smul_mul, zero_sub, neg_smul]
    generalize ad L ℂ (ζ (co c.τ₀ τ)) * B₁ = B₂ at ex e2
    generalize matrixInProof_52 L (-ζ (co c.τ₀ τ)) = X' at i1Impl
    generalize matrixInProof_52 L (ζ (co c.τ₀ τ)) = X at i1Impl hc ex
    have p1 : (-(2 : ℂ)⁻¹ • (EEImpl L J₀ * EEImpl L J₀ + I • EEImpl L J₀)) * (X * B) = B := by
      simp only [ex, Matrix.smul_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, Matrix.mul_smul, e0, e1, e2,
        Matrix.mul_zero]
      ext p q
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
      linear_combination (-B p q) * I_mul_I
    have p0 : (1 + EEImpl L J₀ * EEImpl L J₀) * (X * B) = B₁ := by
      simp only [ex, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, Matrix.mul_smul, e0, e1, e2, Matrix.mul_zero,
        Matrix.one_mul]
      ext p q
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
      linear_combination (B p q + 2⁻¹ * B₂ p q) * I_mul_I
    have bkImpl : Bᴴ * isKillingDistinct L ℂ * EEImpl L J₀ = I • (Bᴴ * isKillingDistinct L ℂ) := by
      rw [Matrix.mul_assoc, vIdentity_4, Matrix.mul_neg, ← Matrix.mul_assoc, show (EEImpl L J₀)ᵀ = (EEImpl L J₀)ᴴ by
        rw [EEImpl, ← castEqToC]; exact Matrix.ext fun _ _ => (conj_ofReal _).symm, ← conjTranspose_mul, e0, conjTranspose_smul,
        Matrix.smul_mul, ← neg_smul, star_def, conj_I, neg_neg]
    refine ⟨⟨(pt g n m L J₀ c h τ o.1).elim fun y u => injectiveMatrix_4 c (u.2.2.symm.trans o.2) ▸ u.1, ?_, ?_⟩, ?_, fun F f => ?_⟩
    · show (ad L ℝ x).map ofReal * (X * B) = I • (X * B)
      exact aEqB_2 fun v => by
        rw [castEqToC, smul_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]; exact (hc _).1 ((hB _).2 ⟨v, rfl⟩)
    · refine le_antisymm (rank_le_width (X * B)) (le_trans ?_ (rank_mul_le_right (C * X') (X * B)))
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc X', mul_eq_one_comm.1 i1Impl, Matrix.one_mul, cbImpl, rank_one, Fintype.card_fin]
    · refine Eq.trans (Eq.symm ?_) (congrArg (fun M => Bᴴ * isKillingDistinct L ℂ * M) p1)
      beta_reduce
      generalize X * B = Z
      generalize Bᴴ * isKillingDistinct L ℂ = K at bkImpl
      rw [← Matrix.mul_assoc, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_smul, ← Matrix.mul_assoc K, bkImpl,
        Matrix.smul_mul I K, bkImpl, ← two_smul ℂ, smul_smul, smul_smul, smul_smul,
        show -(2 : ℂ)⁻¹ * 2 * I * I = 1 by linear_combination -I_mul_I, one_smul]
    have matrixLog : ∀ v, X *ᵥ X' *ᵥ v = v := fun v => by rw [mulVec_mulVec, i1Impl, one_mulVec]
    have f1 : of F = X * B * (C * X' * of F) := aEqB_2 fun v => by
      obtain ⟨w, u⟩ := (hB _).1 ((hc (X' *ᵥ of F *ᵥ v)).2 (by
        rw [matrixLog, mulVec_mulVec, EEImpl, ← castEqToC, f.2.1, smul_mulVec]))
      simp only [← mulVec_mulVec]
      rw [← u, mulVec_mulVec w C, cbImpl, one_mulVec, u, matrixLog]
    generalize C * X' * of F = u at f1
    have f2 : U F = u := by
      show C * _ * of F = u
      rw [f1, Matrix.mul_assoc, ← Matrix.mul_assoc _ (X * B), p1, ← Matrix.mul_assoc, cbImpl, Matrix.one_mul]
    have f3Impl : u.det ≠ 0 := fun e => by
      obtain ⟨v, v1, v2⟩ := exists_mulVec_eq_zero_iff.2 e
      have := equivEqZero f.2.2 (u := vecMulVec v v) (v := 0) (by
        rw [f1, Matrix.mul_assoc, mul_vecMulVec, v2, zero_vecMulVec, Matrix.mul_zero, Matrix.mul_zero])
      exact v1 (funext fun i => mul_self_eq_zero.1 (congrFun (congrFun this i) i))
    refine ⟨Eq.trans ?_ mu, f2.symm ▸ f3Impl, f2.symm ▸ f1⟩
    show ((slice c.prodMemF c.τ₀).subtype ∘ₗ μ) (_ * of F * (U F)⁻¹) = _
    rw [f2, f1, ← Matrix.mul_assoc, p0, mul_nonsing_inv_cancel_right _ _ f3Impl.isUnit]
  have valueNeZero_26 : ∀ F, subringInProof_2 U F := fun F => (subringInProof_2.const _).mul (subringInProof_2.idImpl F)
  refine ⟨fun τ => (matrixInProof_52 L (ζ (co c.τ₀ τ)) * B :), fun F => grpOverComplexOrder c.τ₀ (S F), fun F => (U F).det, fun p q τ u => ?_,
    fun F ⟨x, f⟩ => ?_, fun F _ => (valueNeZero_26 F).det.analyticWithinAt, fun τ x o => ⟨(key τ x o).1, ?_, fun F f => ?_⟩⟩
  · have d : (of τ - grpOver c.τ₀).det ≠ 0 := fun e => (l2Impl _ (l1 _ u.1).1).2.2 (by
      rw [co, add_sub_cancel, det_nonsing_inv, e, Ring.inverse_zero])
    have a := subringInProof_2.natDegreeNeEval (matrixInProof_14 L ℂ ∘ₗ ζ) (((((subringInProof_2.idImpl τ).intermediateFieldGt (subringInProof_2.const _)).fderivIdentity d)).intermediateFieldGt (subringInProof_2.const (c.τ₀ - grpOver c.τ₀)⁻¹))
    exact (((((subringInProof_2.const 1).add a).add ((a.mul a).smul (2 : ℂ)⁻¹)).mul (subringInProof_2.const B)) p q).differentiableAt.differentiableWithinAt
  · obtain ⟨τ, o⟩ := gEqInl g n m L J₀ c h x f.1
    obtain ⟨e1, e2, -⟩ := (key τ x o).2.2 F f
    have a : subringInProof_2 S F := subringInProof_2.natDegreeNeEval _ (((subringInProof_2.const _).mul (subringInProof_2.idImpl F)).mul ((valueNeZero_26 F).fderivIdentity e2))
    exact ((subringInProof_2.const (grpOver c.τ₀)).add (((subringInProof_2.const _).add a).fderivIdentity
      (by rw [e1]; exact (l2Impl _ (l1 _ o.1.1).1).2.2))).productSubmodules.analyticWithinAt
  · show (matrixInProof_52 L _ * B)ᴴ * _ * (matrixInProof_52 L _ * B) = (matrixInProof_52 L _ * B)ᴴ * _ * (matrixInProof_52 L _ * B)
    rw [b0Impl]
    exact (key τ x o).2.1
  · obtain ⟨e1, e2, e3Impl⟩ := (key τ x o).2.2 F f
    exact ⟨(congrArg (grpOverComplexOrder c.τ₀) e1).trans (l1 _ o.1.1).2, _, e2, e3Impl, rfl⟩

end SymplecticEmbeddingZilberPink.ToCConjOfRealTheory
