module
public import P.SmallPlaneModels.AdmissibleFamilies.DenMinpolyCondition
public import P.SmallPlaneModels.AdmissibleFamilies.ComputableGtIdentity2
public import P.SmallPlaneModels.SectionLatticeNorms.SubringEqSubmodule

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField AlgebraicFunctionFields.V FunctionFieldDifferentials
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

private theorem InfiniteGoodLinesPivotData.evalIffIdentity_18 {s : BasisBranchData} {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (t : InfiniteGoodLinesPivotData s) (A : ℕ) (tendstoGt_10 : BranchCarrier s.σ.g → R) (computableGt_4 : R) (i : BranchCarrierCarrier s.σ.g) :
    φ (t.evalIff A tendstoGt_10 computableGt_4 i) = t.evalIff A (fun j => φ (tendstoGt_10 j)) (φ computableGt_4) i := by
  rcases i with i | (_ | _) <;> simp only [InfiniteGoodLinesPivotData.evalIff] <;> (try split_ifs) <;> simp

variable {hT : LogConditionLeafData} {s : BasisBranchData} {d : ℕ} {Ω : Type} {V : LamLogCardBoundAdmissibleData hT s d Ω} {pivot : Fin (branchInProof s.σ.g 4)} {A : ℕ} {c δ : ℝ}
  {Λ : Set (InfiniteGoodLinesPivotData s)}

private theorem LamLogCardBoundAdmissibleData.evalIdentity_95 (V : LamLogCardBoundAdmissibleData hT s d Ω) (x : ∀ o, (V.X o).F)
    (hx : ∀ o, ht (x o) ≤ c * V.J o) : ∃ y : V.SubringCarrier, ∀ o, V.valueImpl o y = x o := by
  refine ⟨⟨x, subringInProof_31.ringHomIffBind.mpr ⟨max c 0, fun o => (hx o).trans ?_⟩⟩, fun o => rfl⟩
  have h1 := V.toSizeLeSizeAdmissibleAdmissibleData.logBound_2 o
  calc c * V.J o ≤ max c 0 * V.J o := mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
    _ ≤ max c 0 * max 1 (V.J o) := mul_le_mul_of_nonneg_left (le_max_right _ _) (le_max_right _ _)

private theorem LamLogCardBoundAdmissibleData.matrixEqMul_5 (V : LamLogCardBoundAdmissibleData hT s d Ω) (x : V.SubringCarrier) :
    ∃ y : V.SubringCarrier, ∀ o, V.valueImpl o y = (V.valueImpl o x)⁻¹ :=
  ⟨⟨_, subringInProof_31.detDistinct x.2⟩, fun _ => rfl⟩

theorem PivotHeightOneSpectrumInfiniteData.existsValuePivot (hs : s.LinearIndependentCondition) (h : ∀ o, PivotHeightOneSpectrumInfiniteData V pivot A c δ o)
    (hΛ : ∀ o, (h o).onePointInfinite = Λ) :
    ∃ D : BaseClassesClassesData s Λ V.SubringCarrier, ∀ o, (D.toFunAdditive (V.valueImpl o)).LeadingDenominatorCondition (InfiniteGoodLinesPivotData.cNePolynomial Λ A pivot) ∧
      (h o).DenMinpolyCondition (D.toFunAdditive (V.valueImpl o)) := by
  classical
  obtain ⟨U, hSizeNonneg⟩ := V.evalIdentity_95 (c := c) (fun o => ((h o).U : (V.X o).F)) fun o =>
    (logBound_10 _).trans (h o).logLeB
  obtain ⟨q, hqv⟩ := V.evalIdentity_95 (c := c) (fun o => ((h o).q : (V.X o).F)) fun o =>
    (logBound_10 _).trans (h o).logBound_14
  obtain ⟨hSizeLeN, hUinv⟩ := V.matrixEqMul_5 U
  obtain ⟨computableGt_4, hInvLtOneOfOneLtIdentity⟩ := V.matrixEqMul_5 q
  choose t htv using fun i => V.evalIdentity_95 (c := c) (fun o => (h o).t i) fun o => (h o).hMulBound_12 i
  choose tendstoGt_10 hAlgOfSizeIdentity using fun i => V.matrixEqMul_5 (t i)
  simp only [hSizeNonneg, hqv, htv] at hUinv hInvLtOneOfOneLtIdentity hAlgOfSizeIdentity
  have hAddGt : U * hSizeLeN = 1 := Subtype.ext <| funext fun o => by
    change V.valueImpl o (U * hSizeLeN) = V.valueImpl o 1
    rw [map_mul, map_one, hSizeNonneg, hUinv, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (h o).hUPos.ne')]
  have hqqImpl : q * computableGt_4 = 1 := Subtype.ext <| funext fun o => by
    change V.valueImpl o (q * computableGt_4) = V.valueImpl o 1
    rw [map_mul, map_one, hqv, hInvLtOneOfOneLtIdentity, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (h o).q_pos.ne')]
  obtain ⟨b, hbUImpl, hPivot_4, hbq, hPivot_3, hb⟩ := V.computableGtIdentity_2 hs hAddGt hqqImpl
  let sc : Λ → BranchCarrierCarrier s.σ.g → V.SubringCarrier := fun f => f.1.evalIff A tendstoGt_10 computableGt_4
  have hscImpl : ∀ o (f : Λ) i, V.valueImpl o (sc f i) = (h o).evalIff f.1 i := fun o f i => by
    simp only [sc, InfiniteGoodLinesPivotData.evalIffIdentity_18, hAlgOfSizeIdentity, hInvLtOneOfOneLtIdentity]
  obtain ⟨cl, hclImpl, hcert, hcan⟩ := V.scaleEqValue hb sc
  let B : Λ → Matrix (Fin (branchInProof s.σ.g 4)) (Fin (branchInProof s.σ.g 4)) V.SubringCarrier := fun f =>
    Matrix.of fun l a => ((cl.table f (f.1.line l)).τ (f.1.contDiffEqFderiv l a)).coeff (f.1.index l)
  have hB : ∀ o (f : Λ), (B f).map (V.valueImpl o) = (V.C o).matrixInProof_319 (V.f o) f.1 ((h o).evalIff f.1) := by
    intro o f
    ext l a
    have := (hcan o f (f.1.line l)).trace (f.1.contDiffEqFderiv l a)
    simp only [PadicValNatData.toFunAdditive, NumData.toFunAdditive, hscImpl] at this
    simp only [B, Matrix.map_apply, Matrix.of_apply, PairHeightOneSpectrumRangeLaData.matrixInProof_319, ← this, Polynomial.coeff_map]
  have hinv : ∀ o (f : Λ), ∃ N : Matrix (Fin (branchInProof s.σ.g 4)) (Fin (branchInProof s.σ.g 4)) (V.X o).F, N * (V.C o).matrixInProof_319 (V.f o) f.1 ((h o).evalIff f.1) = 1 := by
    intro o f
    have hf : f.1 ∈ (h o).onePointInfinite := (hΛ o).symm ▸ f.2
    rcases hf with ⟨l, hl⟩ | ⟨v, hvImpl⟩
    · obtain ⟨N, hN, -⟩ := ((h o).pivotInProof_2 l).inverse
      exact ⟨N, by rw [← hl]; exact hN⟩
    · obtain ⟨N, hN, -⟩ := ((h o).infinitePlaceInProof_5 v).inverse
      exact ⟨N, by rw [← hvImpl]; exact hN⟩
  have hleft : ∀ f : Λ, ∃ N : Matrix _ _ V.SubringCarrier, N * B f = 1 := fun f =>
    subringInProof_31.aIdentity_18 (B f) fun o => by
      rw [Matrix.linearIndependent_cols_iff_isUnit]
      change IsUnit ((B f).map (V.valueImpl o))
      rw [hB o f]
      obtain ⟨N, hN⟩ := hinv o f
      exact (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_left_inverse hN)
  choose N' hN' using hleft
  let θ : Λ → Fin (branchInProof s.σ.g 4) → V.SubringCarrier := fun f a =>
    if f.1.infinite then t ⟨ValuationSubringNeZeroUnitGermData.castAddEqV s.σ.g s.σ.two_le, a⟩ * computableGt_4 ^ 8 else 1
  let M : Λ → Fin (branchInProof s.σ.g 4) → V.SubringCarrier := fun f j =>
    U * q ^ (8 * f.1.kindInProof) * sc f (s.inlTwoLe pivot) * N' f pivot j
  have hSpanGtWithLp : ∀ (f : Λ) a, ∑ l, M f l * B f l a =
      if a = pivot then U * q ^ (8 * f.1.kindInProof) * sc f (s.inlTwoLe a) else 0 := by
    intro f a
    have := congr_fun (congr_fun (hN' f) pivot) a
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    simp only [M, mul_assoc, ← Finset.mul_sum, this]
    by_cases ha : a = pivot
    · subst ha
      simp
    · simp [ha, Ne.symm ha]
  have hValueIdentity : ∀ o (f : Λ), V.valueImpl o (cl.scale f (.inr true)) = 1 := fun o f => by
    rw [hclImpl, hscImpl]
    simp [InfiniteGoodLinesPivotData.evalIff]
  refine ⟨⟨b, cl, θ, M⟩, fun o => ⟨⟨(hb o).fieldIdentityChart, hcert o _, fun f => hValueIdentity o f, fun f a => ?_,
    fun f i hi hi' => ?_, fun f a => ?_⟩, ⟨?_, ?_, fun f η => ?_, fun f a => ?_, fun f N hN j => ?_⟩⟩⟩
  · change V.valueImpl o (θ f a) * V.valueImpl o (cl.scale f (s.inlTwoLe a)) = V.valueImpl o b.computableGt_4 ^ (8 * f.1.kindInProof)
    rw [hclImpl, hscImpl, hPivot_3, hInvLtOneOfOneLtIdentity]
    simp only [θ, InfiniteGoodLinesPivotData.evalIff, InfiniteGoodLinesPivotData.kindInProof, ValuationSubringNeZeroUnitGermData.castAddEqV]
    split_ifs with hinf
    · rw [map_mul, map_pow, htv, hInvLtOneOfOneLtIdentity, mul_one, mul_assoc, mul_left_comm,
        mul_inv_cancel₀ ((h o).singleNeZero _), mul_one]
    · simp
  · change V.valueImpl o (cl.scale f (.inl i)) = V.valueImpl o b.computableGt_4 ^ (A * f.1.kindInProof)
    rw [hclImpl, hscImpl, hPivot_3, hInvLtOneOfOneLtIdentity]
    simp only [InfiniteGoodLinesPivotData.evalIff, InfiniteGoodLinesPivotData.kindInProof]
    split_ifs with hinf h4
    · omega
    · simp
    · simp
  · have := congrArg (V.valueImpl o) (hSpanGtWithLp f a)
    simp only [map_sum, map_mul, map_pow, apply_ite (V.valueImpl o), map_zero] at this
    change ∑ l, V.valueImpl o (M f l) * (((cl.table f (f.1.line l)).τ (f.1.contDiffEqFderiv l a)).map (V.valueImpl o)).coeff
        (f.1.index l) = if a = pivot then V.valueImpl o b.U * V.valueImpl o b.q ^ (8 * f.1.kindInProof) *
          V.valueImpl o (cl.scale f (s.inlTwoLe a)) else 0
    rw [hbUImpl, hbq, hclImpl]
    simpa only [B, Matrix.of_apply, Polynomial.coeff_map] using this
  · change V.valueImpl o b.hSizeLeN = _
    rw [hPivot_4, hUinv]
  · change V.valueImpl o b.computableGt_4 = _
    rw [hPivot_3, hInvLtOneOfOneLtIdentity]
  · have := hcan o f η
    simp only [hscImpl] at this
    exact this
  · change V.valueImpl o (θ f a) = _
    simp only [θ]
    split_ifs
    · rw [map_mul, map_pow, htv, hInvLtOneOfOneLtIdentity]
    · exact map_one _
  · have hmapImpl : (N' f).map (V.valueImpl o) * (V.C o).matrixInProof_319 (V.f o) f.1 ((h o).evalIff f.1) = 1 := by
      rw [← hB o f, ← Matrix.map_mul, hN' f, Matrix.map_one _ (map_zero _) (map_one _)]
    have hNLeM := Matrix.left_inv_eq_left_inv hN hmapImpl
    change V.valueImpl o (M f j) = _
    rw [hNLeM]
    simp only [M, map_mul, map_pow, hSizeNonneg, hqv, hscImpl, Matrix.map_apply]

end Arithmetic.CurveReduction
