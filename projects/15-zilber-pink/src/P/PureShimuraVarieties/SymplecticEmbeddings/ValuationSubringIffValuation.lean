import P.PureShimuraVarieties.SymplecticEmbeddings.CoreConditionSubmoduleCondition
import P.PureShimuraVarieties.SymplecticEmbeddings.NormLePadicAlgCl
import P.PureShimuraVarieties.ShimuraDatumOperations.EvalDistinctEqComapSubmodule
import P.PureShimuraVarieties.AdelicGaloisAction.FractionRingAlgebraMap

set_option autoImplicit false
noncomputable section
namespace PureShimura.AdelicGaloisAction.arithmeticActionSubring
open Matrix SymplecticEmbeddingZilberPink.B Module
open SiegelModularVarieties (matrixSymplecticGroup Pt idealMvPowerSeries_2 submoduleAddSubmonoid SubringIsHomogeneousOneData pNeEval ofRealIdentity derivationInProof toR CoreCondition)
open ShimuraDatumOperations in
theorem mvPolynomialIffMatrix (f3Impl : hscalarImpl) (addBound_3 : F.LieSubmoduleCondition) (m0 : modelInProof_2) (k : K) (addBound_2 : TorsionValuationSubringCondition) (canonicalHeights_4 : TypCondition) {D D' : Dt} {T : ExpSymYData D} {T' : ExpSymYData D'} {σ U α y u y₁ v}
    (pa : Pair T T') (r : subalgebraInProof_9 D D' U α y y₁) (m : T.SrcTgtCoreConditionToRData σ y y u) (m' : T'.SrcTgtCoreConditionToRData σ y₁ y₁ v) : MatrixCastCondition_2 u v U α α := by
  obtain ⟨E, e, P, h, i, co⟩ := pa
  obtain ⟨g1, -, continuousLinearMapInProof⟩ := canonicalHeights_4 D D' E e h
  obtain ⟨G, g⟩ := g1 U α
  obtain ⟨u', w, -⟩ := (m0 D T σ y y u m).1
  obtain ⟨v', w', -⟩ := (m0 D' T' σ y₁ y₁ v m').1
  have mp := (i σ _ _ fun N => fromBlocksIdentity e (u N) (v N)).2 ⟨y, y, u, y₁, y₁, v, m, m', rfl, rfl, fun _ _ => expSym_3⟩
  have c := CountGeneralPositionCondition.valuationPrimesExpSym f3Impl addBound_3 m0 k addBound_2 co mp (((continuousLinearMapInProof U α G g).2.2 y y₁).2 r)
  rw [iffMulLeExacts (P.wf _ _ _ _ mp).2.2.2.1, surjectiveExactsGt] at c
  refine (idealSpanIff_2 w.c w'.c).2 fun z a => And.right (a := mvPolynomialIsHomogeneous_2 u *ᵥ z ∈ mvPolynomialBound_2 U) ?_
  rw [← idealSpanIff_3 g, ← surjectiveMulVecEq]
  exact c _ ((idealSpanIff_3 g).2 ⟨a, rfl⟩)

theorem valuationSubringIffValuation (f3Impl : hscalarImpl) (addBound_3 : F.LieSubmoduleCondition) (m0 : modelInProof_2) (k : K) (addBound_2 : TorsionValuationSubringCondition) (canonicalHeights_4 : TypCondition) (sp : DerivationCondition_3) (smImpl : SubringSpanBoundCondition) (psImpl : submoduleInProof_10) : SymplecticEmbeddings.CoreConditionSubmoduleCondition := by
  rintro S D g U ρ σ y u τ v ⟨r1, r2, addBound, zMod_4, r, hboundaryEq, hideal⟩ m m' c
  obtain ⟨E, _, π, s⟩ := sp g
  obtain ⟨b, rfl, h⟩ := rangeInclusionIdentity s
  obtain ⟨T, t, ex⟩ := smImpl g E _ π s
  obtain ⟨w, toSubmoduleInProof_3, a⟩ := ex σ τ τ v m' c
  obtain ⟨l, hl⟩ := (rangeInclusion ℚ b).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 h.injectiveRangeInclusion)
  obtain ⟨α, e⟩ : ∃ α : Matrix (Fin E.n) (Fin D.n) ℚ, ∀ x ∈ U, rangeInclusion ℚ b (α *ᵥ x) = ρ x := ⟨LinearMap.toMatrix' (l ∘ₗ ρ), fun x p => by
    obtain ⟨z, q⟩ := h.rangeInclusionEqA (zMod_4 x p).1
    rw [← toLin'_apply, toLin'_toMatrix', LinearMap.comp_apply, ← q]
    exact congrArg _ (LinearMap.congr_fun hl z)⟩
  have e' : ∀ z ∈ submoduleInProof_2 U, rangeInclusion ℝ b (matrixInProof_4 α *ᵥ z) = r z := fun z => submoduleEqIsLocalRing (f := rangeInclusion ℝ b ∘ₗ (matrixInProof_4 α).mulVecLin) fun x p => by
    rw [hboundaryEq, ← e x p, toREqRangeInclusion, matrixIdentity_113]; rfl
  obtain ⟨d, A₀, B₀, d0, eA, eB, q⟩ := mvPolynomialIffMatrix f3Impl addBound_3 m0 k addBound_2 canonicalHeights_4 (α := α) (psImpl g E _ π s T t D _)
    ⟨r1, h.bij.1 r2, fun x p => ⟨fun x' p' => h.injectiveRangeInclusion (by rw [h.colIdentity, e x p, e x' p', e _ (r1.1.2.1 x p x' p'), (zMod_4 x p).2 x' p']),
      h.injectiveRangeInclusion (smul_right_injective _ (two_ne_zero (α := ℝ)) (by
        have o : isAdicCompleteIdeal x ∈ submoduleInProof_2 U := Submodule.subset_span ⟨x, p, rfl⟩
        change (2 : ℝ) • _ = (2 : ℝ) • _
        rw [e' _ (r1.1.2.2 x p), ← hideal _ o, h.colIdentity, matrixIdentity_113, e' _ o, h.ofRealIdentity τ r2, smul_sub, smul_mul_assoc, mul_smul_comm]))⟩⟩ m toSubmoduleInProof_3
  obtain ⟨u', wf, -⟩ := (m0 D (linExpSym (S.C D)) σ y y u m).1
  refine ⟨d, d0, fun N o x x' A B p p' z hA hB => ?_⟩
  · refine SiegelModularVarieties.colIdentityMemValuationSubring.coreCondition_3 (a N o (A₀ *ᵥ x) A _ (by rw [hA, castRingHomMapMulVecEq eA, map_smul, e _ p]) (derivationEqRangeInclusion _))
      (SiegelModularVarieties.colIdentityMemValuationSubring.matrixIffMulAssoc ?_ (SiegelModularVarieties.colIdentityMemValuationSubring.coreCondition_2 _ _))
    obtain rfl : B = rangeInclusion ℤ b (B₀ *ᵥ x') := injectiveInProof_6 (by rw [hB, derivationEqRangeInclusion, castRingHomMapMulVecEq eB, map_smul, e _ p'])
    have j : ∀ i, (N : ℤ) ∣ (w N *ᵥ A₀ *ᵥ x - B₀ *ᵥ x') i := fun i => by
      rw [show w N *ᵥ A₀ *ᵥ x - B₀ *ᵥ x' = (w N * A₀ - B₀ * u N) *ᵥ x + B₀ *ᵥ ((u N - u (d * N)) *ᵥ x + (u (d * N) *ᵥ x - x')) by
        simp only [sub_mulVec, ← mulVec_mulVec, mulVec_add, mulVec_sub]; abel]
      refine dvd_add (q N o x p i) (Finset.dvd_sum (s := Finset.univ) (f := fun j => B₀ i j * _) fun j _ => Dvd.dvd.mul_left ?_ _)
      exact dvd_add (Finset.dvd_sum (s := Finset.univ) (f := fun l => (u N - u (d * N)) j l * x l) fun l _ =>
        ((wf.zModIdentity N _ (Nat.mul_pos d0 o) (Dvd.intro_left _ rfl)).1 j l).mul_right _)
        ((Int.natCast_dvd_natCast.2 (Dvd.intro_left _ rfl)).trans (z j))
    intro i i'
    rw [← map_sub, rangeInclusionCast, Matrix.sum_apply]
    exact Finset.dvd_sum fun l _ => (j l).mul_right _

end PureShimura.AdelicGaloisAction.arithmeticActionSubring
