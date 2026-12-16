import P.MixedShimuraVarieties.MixedSiegelBounds.SubringConditionCondition

set_option autoImplicit false
noncomputable section
namespace MixedSiegelBounds
open SiegelModularVarieties OptimalSubvarieties SiegelOptimalBounds
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem MatrixPosCardBitsData.mono {g r M R R' : ℕ} {𝔲 : Sub r} {D : distLeAdd g r M 𝔲} (h : MatrixPosCardBitsData D R) (l : R ≤ R') : MatrixPosCardBitsData D R' :=
  ⟨⟨h.1.1.trans l, h.1.2.trans l⟩, h.2.1.trans l, fun i => (h.2.2.1 i).trans l, h.2.2.2.trans (Submodule.span_mono
    fun _ ⟨a, B, b, c⟩ => ⟨a, B, fun i j => (b i j).trans (Nat.cast_le.2 l), c⟩)⟩
theorem prodLeDegree {g r N N' : ℕ} {𝔥 : Lie (g + r)} (h : TotalDegreeCondition 𝔥 N) (l : N ≤ N') : TotalDegreeCondition 𝔥 N' :=
  let ⟨γ, a, b⟩ := h
  ⟨γ, a, b.trans (Submodule.span_mono fun _ ⟨a, B, b, c⟩ => ⟨a, B, fun i j => (b i j).trans (Nat.cast_le.2 l), c⟩)⟩

def SubringCharZeroCondition_3 : Prop := ∀ g M, subringInProof 9 g M → ContainsSpecialLinearImpl M ∧ subringInProof 7 g M ∧ ∀ r 𝔲 (D : distLeAdd g r M 𝔲),
  F.Spec (detEqUniv g r) D.θ D.subMembershipSubalgebra D.aevalIdentity_2 D.EncArrTopEncData (mvPolynomialInProof_7 M) ∧ ∀ R, repEqTop g r M R → D.EncArrTopEncData (detEqUniv g r) (E 9 R)

theorem containsSpecialLinearMono (memSupportIffCoeffSum : LieSubmoduleSubmoduleCondition_2) (mvPolynomialEqAeval_2 : SubringCharZeroCondition_3) (pt : SubringConditionAevalIdentity) (dg : SubringConditionNcardCondition) (all : ModelSpecCondition_3) : SubringConditionCondition := by
  intro g M lv r 𝔲 D R finiteTypeEqSpec
  obtain ⟨bM, powerSeriesCardLe, s⟩ := mvPolynomialEqAeval_2 g M lv
  have hAckBound : ContainsSpecialLinearImpl R := (bM.E 95).mono finiteTypeEqSpec.1.1
  have finsuppAntidiagIffDegree : ∀ S N N', N ≤ N' → D.EncArrTopEncData S N → D.EncArrTopEncData S N' := fun S N N' l ⟨𝔥, T, a, b, c⟩ => ⟨𝔥, T, a, prodLeDegree b l, c⟩
  have p := pt g M lv r 𝔲 D _ (finiteTypeEqSpec.mono (rBound 1 R))
  beta_reduce at p
  rw [addIdentity_3] at p
  have l : ∀ {k}, k ≤ 30 → E k R ≤ E (600 * ((g + r) ^ 2 + 2) + 1) R := fun h => monotoneNatOfLeSuccXBoundLe (by omega) R
  have h := all _ _ _ _ _ _ _ _ _ R _ D.model (s r 𝔲 D).1 hAckBound (by simpa using finiteTypeEqSpec.2.1) (rBound _ R)
    (finsuppAntidiagIffDegree _ _ _ (l (by norm_num)) ((s r 𝔲 D).2 R finiteTypeEqSpec.1))
    (fun S ⟨𝔥, T, a, _, c⟩ => let ⟨N, b⟩ := (memSupportIffCoeffSum g r).1 𝔥; ⟨N, 𝔥, T, a, b, c⟩) finsuppAntidiagIffDegree (fun N => by
      have u := Nat.pow_le_pow_right (show 0 < N + 2 by omega) (l le_rfl)
      obtain ⟨a, b⟩ := dg g M powerSeriesCardLe r 𝔲 D R finiteTypeEqSpec N
      refine ⟨a.trans u, fun S x y c => ?_⟩
      obtain ⟨P, p1, ⟨⟨k, k1Impl, k2Impl⟩, p2⟩, p3Impl⟩ := b S x y c
      exact ⟨P, p1, ⟨⟨k, k1Impl.trans u, k2Impl⟩, p2⟩, p3Impl⟩) p
  rw [addIdentity_3] at h
  intro μ hμ 𝒢 h𝒢 a d H ha
  obtain ⟨ω, a1, a2⟩ := h μ hμ 𝒢 h𝒢 a d H ha
  refine ⟨ω, a1.trans (pow_le_pow_right₀ ?_ (monotoneNatOfLeSuccXBoundLe (by omega) R)), a2⟩
  obtain ⟨k, _, y, -, -, h⟩ := ha
  have : 0 ≤ ThetaGaloisOrbits.ht y := div_nonneg (Finset.sum_nonneg fun i _ => Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  linarith [Nat.cast_nonneg (α := ℝ) d]

end MixedSiegelBounds
