import P.SpecialClosureComplexity.AdicCongruenceSubgroups.FlipCondition
import P.SpecialClosureComplexity.AdicRootDecompositions.FullCondition

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open PureShimuraBounds.X
set_option autoImplicit false
noncomputable section
namespace PureShimura.AdicIndexBounds
open Matrix
section memCentralizerIff
variable {n : ℕ} {L : LieLattice n} {K : Type} [Field K] [CharZero K]
section str
variable {X Y : FlipCondition n K} {u0 u1 primrecGtUnpair : MatrixMvPolynomialCondition n K}
end str
section triangular
variable {x E F : MatrixMvPolynomialCondition n K} (hZImpl : Zd L 2 x) (hE : E ∈ wt L x 2) (hF : F ∈ wt L x (-2))
  (hEF : ad L K E *ᵥ F = x)
end triangular
end memCentralizerIff
theorem xIdentityTwo [PureShimuraBounds.T.Sc] (xIdentity_6 : PureShimura.AdicIndexBounds.T.MvPolynomialSubgroupCondition_2) : PureShimura.AdicIndexBounds.T.MvPolynomialSubgroupCondition_23 := by
  intro c
  obtain ⟨C, hC⟩ := xIdentity_6 c
  refine ⟨0, fun _ _ => ⟨0, ?_⟩⟩
  intro n L l _inst a β B δ w t d hB
  obtain ⟨hIdealIdentityNotMem, -, hex⟩ := hC n L ℚ_[l] (subIffIdeal l) (l ^ β) d.ok.1
  have ty := d.ty.1
  obtain ⟨-, hE2Impl, hMap_2, hEF, -⟩ := ty.two hB
  obtain ⟨-, hZ2, -, idealSpan_49, isHomogeneousInProof_97⟩ := ty.cardIdentityEqZero
  have hl : (l : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
  obtain ⟨μ, fractionalIdeal_5⟩ : ∃ μ : ℚ_[l], μ = (l : ℚ_[l]) ^ a := ⟨_, rfl⟩
  have hμ : μ ≠ 0 := by rw [fractionalIdeal_5]; exact pow_ne_zero _ hl
  have E3 := powEqZero_19 hZ2 hE2Impl
  have hscalarImpl := powEqZero_21 hZ2 hMap_2
  have inlInProof_2 : ∀ c : ℚ_[l], ∃ g : GL (Fin n) ℚ_[l], g.1 = flipCondition_3 (ad L ℚ_[l] d.E) c ∧ matrixInProof_7 L (c • d.E) g := fun c => by
    have hn : IsNilpotent (ad L ℚ_[l] (c • d.E)) := ⟨3, by rw [PureShimura.L.matrixMapSmulEq, smul_pow, E3, smul_zero]⟩
    obtain ⟨g, hg, -⟩ := hex _ hn
    exact ⟨g, by rw [hg.2, PureShimura.L.matrixMapSmulEq, isNilpotentIdentity_3 E3], hg⟩
  have equivFinInProof : ∀ c : ℚ_[l], ∃ g : GL (Fin n) ℚ_[l], g.1 = flipCondition_3 (ad L ℚ_[l] d.F) c ∧ matrixInProof_7 L (c • d.F) g := fun c => by
    have hn : IsNilpotent (ad L ℚ_[l] (c • d.F)) := ⟨3, by rw [PureShimura.L.matrixMapSmulEq, smul_pow, hscalarImpl, smul_zero]⟩
    obtain ⟨g, hg, -⟩ := hex _ hn
    exact ⟨g, by rw [hg.2, PureShimura.L.matrixMapSmulEq, isNilpotentIdentity_3 hscalarImpl], hg⟩
  choose hLocEqVIdentity hMatrixIdentity_50 using inlInProof_2
  choose hConeIdentity hConstantHGenus using equivFinInProof
  have submoduleZMod_6 : ∀ c, (hLocEqVIdentity c).1 = flipCondition_3 (ad L ℚ_[l] d.E) c := fun c => (hMatrixIdentity_50 c).1
  have zMod_25 : ∀ c, (hConeIdentity c).1 = flipCondition_3 (ad L ℚ_[l] d.F) c := fun c => (hConstantHGenus c).1
  have matrixSumApply : ∀ c, hLocEqVIdentity c ∈ subgroupInProof_27 L ℚ_[l] := fun c => Subgroup.subset_closure ⟨_, (hMatrixIdentity_50 c).2⟩
  have mF : ∀ c, hConeIdentity c ∈ subgroupInProof_27 L ℚ_[l] := fun c => Subgroup.subset_closure ⟨_, (hConstantHGenus c).2⟩
  have hT : d.t₀ = hLocEqVIdentity μ * hConeIdentity (-μ⁻¹) * hLocEqVIdentity μ * hLocEqVIdentity (-1) * hConeIdentity 1 * hLocEqVIdentity (-1) := by
    refine Units.ext ?_
    simp only [Units.val_mul, submoduleZMod_6, zMod_25]
    refine aEqB_34 hZ2 fun i hi y hy => ?_
    rw [d.tt.2.2 i y hy]
    change _ = flipCondition_4 (ad L _ d.E) (ad L _ d.F) μ *ᵥ y
    rw [powIdentity_374 hZ2 hE2Impl hMap_2 hEF hμ hi hy, fractionalIdeal_5, ← _root_.zpow_natCast, ← _root_.zpow_mul]
  have hSubgroupEqBy : t ∈ subgroupInProof_27 L ℚ_[l] := by
    rw [d.tt.2.1 hB, hT]
    exact mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (matrixSumApply _) (mF _)) (matrixSumApply _)) (matrixSumApply _)) (mF _)) (matrixSumApply _)
  obtain ⟨s, hs⟩ : ∃ s, s = hLocEqVIdentity 1 * hConeIdentity (-1) * hLocEqVIdentity 1 := ⟨_, rfl⟩
  have hsG : s ∈ G L ℚ_[l] := hIdealIdentityNotMem (by rw [hs]; exact mul_mem (mul_mem (matrixSumApply _) (mF _)) (matrixSumApply _))
  have hInrEqInl_2 : s.1 = flipCondition_3 (ad L ℚ_[l] d.E) 1 * flipCondition_3 (ad L ℚ_[l] d.F) (-1) * flipCondition_3 (ad L ℚ_[l] d.E) 1 := by
    rw [hs]; simp only [Units.val_mul, submoduleZMod_6, zMod_25]
  have hXIdentity_6 : ad L ℚ_[l] d.E *ᵥ d.x = -((2 : ℚ_[l]) • d.E) := by
    rw [PureShimura.L.mulVecDotProductEq, iffEndMemEigenspaceIff_3.1 hE2Impl]; norm_num
  have hXE : ad L ℚ_[l] d.E *ᵥ d.E = 0 := PureShimura.L.valueEqZero_5 _
  have hStarIdentity_2 : ad L ℚ_[l] d.F *ᵥ d.x = (2 : ℚ_[l]) • d.F := by
    rw [PureShimura.L.mulVecDotProductEq, iffEndMemEigenspaceIff_3.1 hMap_2]; norm_num
  have hYE : ad L ℚ_[l] d.F *ᵥ d.E = -d.x := by rw [PureShimura.L.mulVecDotProductEq, hEF]
  have edgeInProof_8 : ad L ℚ_[l] d.F *ᵥ d.F = 0 := PureShimura.L.valueEqZero_5 _
  have hsx : s.1 *ᵥ d.x = -d.x := by
    have s1 : flipCondition_3 (ad L ℚ_[l] d.E) 1 *ᵥ d.x = d.x - (2 : ℚ_[l]) • d.E := by
      rw [powIdentity_360]; simp only [hXIdentity_6, hXE, mulVec_neg, mulVec_smul, smul_zero, neg_zero]; module
    have s2 : flipCondition_3 (ad L ℚ_[l] d.F) (-1) *ᵥ (d.x - (2 : ℚ_[l]) • d.E) = -d.x - (2 : ℚ_[l]) • d.E := by
      rw [powIdentity_360]; simp only [mulVec_sub, mulVec_add, mulVec_neg, mulVec_smul, hStarIdentity_2, hYE, edgeInProof_8, smul_zero]; module
    have s3Impl : flipCondition_3 (ad L ℚ_[l] d.E) 1 *ᵥ (-d.x - (2 : ℚ_[l]) • d.E) = -d.x := by
      rw [powIdentity_360]; simp only [mulVec_sub, mulVec_neg, mulVec_smul, hXIdentity_6, hXE, smul_zero, neg_zero, sub_zero]; module
    rw [hInrEqInl_2, ← mulVec_mulVec, ← mulVec_mulVec, s1, s2, s3Impl]
  have hHs : PureShimura.L.MvPolynomialIsHomogeneousCondition L s.1 := hsG.1.1
  have hMulMemAdjoin : ∀ {i : ℤ} {y : MatrixMvPolynomialCondition n ℚ_[l]}, y ∈ wt L d.x i → s.1 *ᵥ y ∈ wt L d.x (-i) := fun {i y} hy => by
    have e := congrArg (· *ᵥ y) (hHs d.x)
    simp only [← mulVec_mulVec, hsx, PureShimura.L.matrixMapNegEq, neg_mulVec, iffEndMemEigenspaceIff_3.1 hy, mulVec_smul] at e
    rw [iffEndMemEigenspaceIff_3, Int.cast_neg, neg_smul, e, neg_neg]
  have hMvPolynomialIdentity_7 : ad L ℚ_[l] d.E *ᵥ d.h = 0 := by rw [PureShimura.L.mulVecDotProductEq, iffEndMemEigenspaceIff_3.1 idealSpan_49]; simp
  have hLogHeightIdentity_2 : ad L ℚ_[l] d.F *ᵥ d.h = 0 := by rw [PureShimura.L.mulVecDotProductEq, iffEndMemEigenspaceIff_3.1 isHomogeneousInProof_97]; simp
  have hsh : s.1 *ᵥ d.h = d.h := by
    rw [hInrEqInl_2, ← mulVec_mulVec, ← mulVec_mulVec, uIdentity_18 hMvPolynomialIdentity_7, uIdentity_18 hLogHeightIdentity_2, uIdentity_18 hMvPolynomialIdentity_7]
  have hRangeIdentityIdentity_2 : s ∈ rangeIdentity_2 d.h := ⟨hsh, by
    change (s⁻¹).1 *ᵥ d.h = d.h
    conv_lhs => rw [← hsh]
    rw [mulVec_mulVec, Units.inv_mul, one_mulVec]⟩
  have hMemCentralizerIff_2 : d.e₁ *ᵥ d.E = d.E := by
    rw [← ty.mem.2.1, mulVec_mulVec, d.cut.2.2.1]
  have hMemCentralizerIff : d.e₁ *ᵥ d.F = d.F := by
    rw [← ty.mem.2.2.1, mulVec_mulVec, d.cut.2.2.1]
  have hXe : ad L ℚ_[l] d.E * (1 - d.e₁) = 0 := by
    rw [mul_sub, mul_one, mulIdentity_568 d.cut.1 hMemCentralizerIff_2, sub_self]
  have hDifferentiableOnIdentity : ad L ℚ_[l] d.F * (1 - d.e₁) = 0 := by
    rw [mul_sub, mul_one, mulIdentity_568 d.cut.1 hMemCentralizerIff, sub_self]
  have hMulEqSub : s.1 * (1 - d.e₁) = 1 - d.e₁ := by
    rw [hInrEqInl_2, mul_assoc, mul_assoc, mulEqQ_3 hXe, mulEqQ_3 hDifferentiableOnIdentity, mulEqQ_3 hXe]
  have hsδ : s ∈ comapIffValuation_2 {δ.1} := (d.ww.2.2 s hsG).1 hMulEqSub hRangeIdentityIdentity_2
  have hAevalEqAlgebraMap_4 : PureShimura.L.MvPolynomialIsHomogeneousCondition L w.1 := d.ww.1.1.1
  have hwE : w.1 *ᵥ d.E = d.E := by rw [← ty.mem.2.1, mulVec_mulVec, d.ww.2.1]
  have withZeroInProof : w.1 *ᵥ d.F = d.F := by rw [← ty.mem.2.2.1, mulVec_mulVec, d.ww.2.1]
  have hValuationIdentity_7 : Commute w.1 (ad L ℚ_[l] d.E) := by
    show w.1 * ad L ℚ_[l] d.E = ad L ℚ_[l] d.E * w.1
    rw [hAevalEqAlgebraMap_4 d.E, hwE]
  have hLamIdentity_11 : Commute w.1 (ad L ℚ_[l] d.F) := by
    show w.1 * ad L ℚ_[l] d.F = ad L ℚ_[l] d.F * w.1
    rw [hAevalEqAlgebraMap_4 d.F, withZeroInProof]
  have hws : Commute w.1 s.1 := by
    rw [hInrEqInl_2]; exact ((commuteInProof_40 hValuationIdentity_7 1).mul_right (commuteInProof_40 hLamIdentity_11 (-1))).mul_right (commuteInProof_40 hValuationIdentity_7 1)
  have hByIdentity_177 : s ∈ comapIffValuation_2 {δ.1, w.1} := by
    obtain ⟨h1, h2⟩ := hsδ
    have h1Impl : (s : FlipCondition n ℚ_[l]) ∈ Submonoid.centralizer {δ.1} := h1
    have h2' : ((s⁻¹ : GL (Fin n) ℚ_[l]) : FlipCondition n ℚ_[l]) ∈ Submonoid.centralizer {δ.1} := h2
    refine ⟨show (s : FlipCondition n ℚ_[l]) ∈ Submonoid.centralizer {δ.1, w.1} from
      Submonoid.mem_centralizer_iff.2 fun g hg => ?_,
      show ((s⁻¹ : GL (Fin n) ℚ_[l]) : FlipCondition n ℚ_[l]) ∈ Submonoid.centralizer {δ.1, w.1} from
      Submonoid.mem_centralizer_iff.2 fun g hg => ?_⟩
    · rcases hg with rfl | rfl
      · exact Submonoid.mem_centralizer_iff.1 h1Impl _ (Set.mem_singleton _)
      · exact hws.eq
    · rcases hg with rfl | rfl
      · exact Submonoid.mem_centralizer_iff.1 h2' _ (Set.mem_singleton _)
      · exact hws.units_inv_right.eq
  refine ⟨hSubgroupEqBy, s, ⟨hsG, hByIdentity_177⟩, ?_⟩
  rw [d.tt.2.1 hB, mul_inv_eq_iff_eq_mul, eq_inv_mul_iff_mul_eq]
  refine Units.ext ?_
  simp only [Units.val_mul]
  refine aEqB_34 hZ2 fun i _ y hy => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, d.tt.2.2 i y hy, mulVec_smul, mulVec_smul, d.tt.2.2 (-i) _ (hMulMemAdjoin hy),
    smul_smul, ← _root_.zpow_add₀ hl, show (a : ℤ) * i + a * -i = 0 by ring, _root_.zpow_zero, one_smul]
end PureShimura.AdicIndexBounds
