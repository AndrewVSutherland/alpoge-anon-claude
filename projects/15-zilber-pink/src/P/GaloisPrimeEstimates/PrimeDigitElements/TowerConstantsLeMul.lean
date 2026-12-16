module
public import P.GaloisPrimeEstimates.PrimeDigitElements.Submodule
public import P.GaloisPrimeEstimates.PrimeDigitElements.DNotMemAdjoin
public import P.GaloisPrimeEstimates.PrimeDigitElements.Submodule2
public import P.GaloisPrimeEstimates.PrimeDigitElements.DistLeMul
import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.IsRatExt
import P.GaloisPrimeEstimates.PrimeDigitElements.SmallBound
import P.GaloisPrimeEstimates.PrimeDigitElements.LocIdentity

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.BasisPrimesNeZeroData
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem towerConstantsLeMul_2 (hR : ZeroFreeHalfPlane.Field.QuantitativeImpl.PrimesCardCondition L) : ∃ c : ℕ, ∀ (w : ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData L) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition)
    (p₀ : valuationSubringInProof L) (τ₀ τ₁ : L ≃ₐ[ℚ] L) (G : BasisPrimesNeZeroData (w.linearIndependentMemSubmodule 1) w.algebraMapInProof)
    (C : MvPolynomialReflMoveIntegerCases g sc.n G.n τ₀ τ₁ (((G.q₀ : ℕ) : ℝ) * (1 - 1 / sc.T))) (G₀ e₀ ε₀ : ℝ),
    G.SignIdentityWittVectorCondition w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀ →
    ∀ (submoduleSubmoduleZMod : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.NeZeroSubmoduleZModDigitsData sc.ω τ' (G.submoduleInProof_18 k) sc.n (C.S r τ').of_applyInProof G₀ G₀ e₀ sc.τ ε₀)
      (Jm : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.NeZeroSubmoduleZModDigitsData sc.ω τ' (G.M k) sc.n (C.S r τ').of_applyInProof G₀ G₀ e₀ sc.τ ε₀),
      dist ((w.surjectiveIffValuation p₀).isUnitIffEval (g.β.toNNReal • G.spanRange_11 w (fun r τ' => (C.S r τ').of_applyInProof) Jm))
          ((w.surjectiveIffValuation p₀).isUnitIffEval (g.β.toNNReal • G.toAffinePoint_7 w (fun r τ' => (C.S r τ').of_applyInProof) submoduleSubmoduleZMod)) ≤
        G.n * g.β / sc.T := by
  obtain ⟨c, hc⟩ := submoduleIdentity_26 hR
  exact ⟨c, fun w sc g p₀ τ₀ τ₁ G C G₀ e₀ ε₀ hF submoduleSubmoduleZMod Jm => distLeMul_13 w G C hF G.factorialBound G.M submoduleSubmoduleZMod Jm
    (fun j hj => G.factorialBoundGt hj.le) (fun j hj => G.factorialBoundIdentity_2 hj.le)
    (fun k hk => (hc w sc g p₀ τ₀ τ₁ G C G₀ e₀ ε₀ hF k hk).1)⟩

theorem towerConstantsLeMul (hR : ZeroFreeHalfPlane.Field.QuantitativeImpl.PrimesCardCondition L) : ∃ c : ℕ, ∀ (w : ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData L) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition)
    (p₀ : valuationSubringInProof L) (τ₀ τ₁ : L ≃ₐ[ℚ] L) (G : BasisPrimesNeZeroData (w.linearIndependentMemSubmodule 1) w.algebraMapInProof)
    (C : MvPolynomialReflMoveIntegerCases g sc.n G.n τ₀ τ₁ (((G.q₀ : ℕ) : ℝ) * (1 - 1 / sc.T))) (G₀ e₀ ε₀ : ℝ),
    G.SignIdentityWittVectorCondition w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀ →
    ∀ (submoduleSubmoduleZMod : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.NeZeroSubmoduleZModDigitsData sc.ω τ' (G.submoduleInProof_18 k) sc.n (C.S r τ').of_applyInProof G₀ G₀ e₀ sc.τ ε₀)
      (γ : mixedRenamingGroup),
      (∀ k < G.n, moveVar γ (G.X k) = w.submoduleSubfieldZMod 1 (G.X k) fun o => G.icoInProof k * w.submoduleInProof_5 1 G.R o) →
      dist ((w.surjectiveIffValuation p₀).isUnitIffEval (g.β.toNNReal • (γ • G.toAffinePoint_7 w (fun r τ' => (C.S r τ').of_applyInProof) submoduleSubmoduleZMod)))
          ((w.surjectiveIffValuation p₀).isUnitIffEval (g.β.toNNReal • G.toAffinePoint_7 w (fun r τ' => (C.S r τ').of_applyInProof) submoduleSubmoduleZMod)) ≤
        2 * G.n * g.β / sc.T + 20 * G.n * sc.e * g.β := by
  obtain ⟨c, hc⟩ := submoduleIdentity_26 hR
  refine ⟨c, fun w sc g p₀ τ₀ τ₁ G C G₀ e₀ ε₀ hF submoduleSubmoduleZMod γ hγ => ?_⟩
  classical
  rcases Nat.eq_zero_or_pos G.n with hn0Impl | hnpos
  · have h0 : G.toAffinePoint_7 w (fun r τ' => (C.S r τ').of_applyInProof) submoduleSubmoduleZMod = 0 := by simp [toAffinePoint_7, hn0Impl, boxSum]
    rw [h0, valueEqZero_4]
    simp [hn0Impl]
  obtain ⟨γ₀, hLocIdentity_76, -, -, -, hLocIdentity_77⟩ := G.locIdentity_10
  let ν : w.W.M.F → (w.surjectiveIffValuation p₀).T.toLatticeSystem.X := fun y => (w.surjectiveIffValuation p₀).isUnitIffEval (g.β.toNNReal • y)
  have hHnpos : ∀ (h : mixedRenamingGroup) (y : w.W.M.F), ν (h • y) = (w.aevalEqValuationSubring p₀).shiftBoundSubtype h (ν y) := by
    intro h y
    show (w.surjectiveIffValuation p₀).isUnitIffEval (g.β.toNNReal • h • y) = (w.aevalEqValuationSubring p₀).shiftBoundSubtype h ((w.surjectiveIffValuation p₀).isUnitIffEval (g.β.toNNReal • y))
    rw [GaussianGeometry.arithmeticActionLeftMulMatrix, ← GaussianGeometry.subgroupEquivNatAbsEq]
    exact w.toSubmoduleMaskElimMaskData.artinLSeriesEq p₀ h (g.β.toNNReal • y)
  let x₀ := G.toAffinePoint_7 w (fun r τ' => (C.S r τ').of_applyInProof) submoduleSubmoduleZMod
  let S₀ := boxSum (Finset.range G.n ×ˢ Finset.univ) fun mulZeroInProof_2 : ℕ × (L ≃ₐ[ℚ] L) =>
    (submoduleSubmoduleZMod (G.n - mulZeroInProof_2.1) mulZeroInProof_2.1 mulZeroInProof_2.2).Y fun o => expIdentity_2 (w.linearIndependentMemSubmodule 1) (G.submoduleInProof_18 mulZeroInProof_2.1) (G.small (G.submoduleInProof_73 0) mulZeroInProof_2.1 o)
  let S₁ := boxSum (Finset.range G.n ×ˢ Finset.univ) fun mulZeroInProof_2 : ℕ × (L ≃ₐ[ℚ] L) =>
    (submoduleSubmoduleZMod (G.n - mulZeroInProof_2.1) mulZeroInProof_2.1 mulZeroInProof_2.2).Y fun o => expIdentity_2 (w.linearIndependentMemSubmodule 1) (G.submoduleInProof_18 mulZeroInProof_2.1) (G.small (G.submoduleInProof_73 1) mulZeroInProof_2.1 o)
  let P₁ := boxSum (Finset.range G.n ×ˢ Finset.univ) fun mulZeroInProof_2 : ℕ × (L ≃ₐ[ℚ] L) =>
    (submoduleSubmoduleZMod (G.n - mulZeroInProof_2.1) mulZeroInProof_2.1 mulZeroInProof_2.2).Y (moveVar γ₀ (moveVar γ (G.X mulZeroInProof_2.1)))
  have hTopEqPosOfNeZero : G.small (G.submoduleInProof_73 0) = G.small (fun _ => 0) := by
    congr 1
    funext o
    simp [submoduleInProof_73]
  have hCardIdentity_4 : γ₀ • x₀ = S₀ := by
    show γ₀ • boxSum _ _ = _
    rw [spanIdentity_2]
    refine spanIdentity fun mulZeroInProof_2 hAevalDistinct_4 => ?_
    have hk' : mulZeroInProof_2.1 < G.n := Finset.mem_range.1 (Finset.mem_product.1 hAevalDistinct_4).1
    rw [(submoduleSubmoduleZMod (G.n - mulZeroInProof_2.1) mulZeroInProof_2.1 mulZeroInProof_2.2).eqv γ₀ (G.X mulZeroInProof_2.1) (G.unpairPairValuationIdentity hk'), hLocIdentity_76 mulZeroInProof_2.1 hk', hTopEqPosOfNeZero]
  have hP₁ : γ₀ • γ • x₀ = P₁ := by
    show γ₀ • γ • boxSum _ _ = _
    rw [spanIdentity_2, spanIdentity_2]
    refine spanIdentity fun mulZeroInProof_2 hAevalDistinct_4 => ?_
    have hu := G.unpairPairValuationIdentity (Finset.mem_range.1 (Finset.mem_product.1 hAevalDistinct_4).1)
    rw [(submoduleSubmoduleZMod (G.n - mulZeroInProof_2.1) mulZeroInProof_2.1 mulZeroInProof_2.2).eqv γ (G.X mulZeroInProof_2.1) hu, (submoduleSubmoduleZMod (G.n - mulZeroInProof_2.1) mulZeroInProof_2.1 mulZeroInProof_2.2).eqv γ₀ _ (hu.locInProof γ)]
  have iso : dist (ν (γ • x₀)) (ν x₀) = dist (ν P₁) (ν S₀) := by
    rw [← hP₁, ← hCardIdentity_4, hHnpos γ₀ (γ • x₀), hHnpos γ₀ x₀]
    exact (((w.aevalEqValuationSubring p₀).isometryInProof_3 γ₀).dist_eq _ _).symm
  have finsuppSingle_53 : ∀ c' : ℤ, (c' = 0 ∨ c' = 1) →
      dist (ν (boxSum (Finset.range G.n ×ˢ Finset.univ) fun mulZeroInProof_2 : ℕ × (L ≃ₐ[ℚ] L) =>
        (submoduleSubmoduleZMod (G.n - mulZeroInProof_2.1) mulZeroInProof_2.1 mulZeroInProof_2.2).Y fun o => expIdentity_2 (w.linearIndependentMemSubmodule 1) (G.submoduleInProof_18 mulZeroInProof_2.1) (G.small (G.submoduleInProof_73 c') mulZeroInProof_2.1 o)))
        (ν x₀) ≤ G.n * g.β / sc.T := by
    intro c' hc'
    let v : ℕ → MixedSampleSpace → 𝓞 L := fun j =>
      if j = G.n then fun o => lieLeNorm (w.linearIndependentMemSubmodule 1) (G.R o) else G.small (G.submoduleInProof_73 c') j
    have hvImpl : ∀ j < G.n, v j = G.small (G.submoduleInProof_73 c') j := fun j hj => if_neg (by omega)
    have key := distLeMul_13 w G C hF v G.submoduleInProof_18 submoduleSubmoduleZMod submoduleSubmoduleZMod
      (fun j hj => by rw [hvImpl j hj]; exact G.submoduleGt_9 hc' hj)
      (fun j hj => by rw [hvImpl j hj]; exact G.submoduleEqSmall hc' hj)
      (fun k hk x x' h1 h2 => (hc w sc g p₀ τ₀ τ₁ G C G₀ e₀ ε₀ hF k hk).2 c' hc' x x' h1
        (by rw [hvImpl k hk] at h2; exact h2))
    rwa [spanIdentity fun mulZeroInProof_2 hAevalDistinct_4 => by
      rw [hvImpl mulZeroInProof_2.1 (Finset.mem_range.1 (Finset.mem_product.1 hAevalDistinct_4).1)]] at key
  have spanUniv_33 : ∀ y : w.W.M.F, y = P₁ ∨ y = S₁ → (g.β.toNNReal • y).firstMoment = 0 := by
    rintro y (rfl | rfl) <;> rw [L2Filtration.mulIdentity_2, spanEqZero_7 _ _ fun mulZeroInProof_2 hAevalDistinct_4 => ?_, mul_zero]
    · exact (submoduleSubmoduleZMod _ _ _).eNNRealLeBall w (((G.unpairPairValuationIdentity (Finset.mem_range.1 (Finset.mem_product.1 hAevalDistinct_4).1)).locInProof γ).locInProof γ₀)
    · exact (submoduleSubmoduleZMod _ _ _).eNNRealLeBall w (G.submoduleGt_9 (Or.inr rfl) (Finset.mem_range.1 (Finset.mem_product.1 hAevalDistinct_4).1))
  have hβ : (g.β.toNNReal : ℝ) = g.β := Real.coe_toNNReal _ g.hValuePos.le
  have hd : (1 : ℝ) ≤ Fintype.card w.D := by
    have := (w.linearIndependentMemSubmodule 1).index_nonempty
    exact_mod_cast Fintype.card_pos
  have hLocDistinct : ∀ k < G.n, eventProbability (fun o => w.submoduleInProof_5 1 (moveVar γ₀ (w.submoduleSubfieldZMod 1 (G.X k) fun o => G.icoInProof k * w.submoduleInProof_5 1 G.R o)) o ≠
      G.small (w.submoduleInProof_5 1 G.R) k o) ≤ 2 * (G.n : ℝ) * (Fintype.card w.D : ℝ) / (G.u : ℝ) := by
    intro k hk
    refine (hLocIdentity_77 k hk).trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
    have : (0 : ℝ) ≤ 2 * G.n := by positivity
    nlinarith
  have hnuImpl : dist (ν P₁) (ν S₁) ≤ g.β * (20 * sc.e) := by
    have h1 := ((w.surjectiveIffValuation p₀).integralIdentityIdentity (g.β.toNNReal • P₁) (g.β.toNNReal • S₁)).1
    have hctr : ∀ y : w.W.M.F, y.firstMoment = 0 → y.shiftByNegFirstMoment = y := fun y hy => by
      unfold L2Filtration.shiftByNegFirstMoment
      rw [hy, neg_zero, L2Filtration.natAbsEqX]
    rw [hctr _ (spanUniv_33 _ (Or.inl rfl)), hctr _ (spanUniv_33 _ (Or.inr rfl)), RadialMetricAction.distIdentity, hβ] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (distLeMul_15 w G C hF hnpos submoduleSubmoduleZMod γ γ₀ hγ hLocDistinct) g.hValuePos.le)
  have h1 := finsuppSingle_53 1 (Or.inr rfl)
  have h0 := finsuppSingle_53 0 (Or.inl rfl)
  have hn1 : (1 : ℝ) ≤ G.n := by exact_mod_cast hnpos
  have he : 0 ≤ sc.e := sc.valuePos.le
  have hBEqMul : 0 ≤ g.β := g.hValuePos.le
  calc dist (ν (γ • x₀)) (ν x₀) = dist (ν P₁) (ν S₀) := iso
    _ ≤ dist (ν P₁) (ν S₁) + dist (ν S₁) (ν x₀) + dist (ν x₀) (ν S₀) := dist_triangle4 _ _ _ _
    _ ≤ g.β * (20 * sc.e) + G.n * g.β / sc.T + G.n * g.β / sc.T := by
        rw [dist_comm (ν x₀) (ν S₀)]
        gcongr
    _ ≤ 2 * G.n * g.β / sc.T + 20 * G.n * sc.e * g.β := by
        have : g.β * (20 * sc.e) ≤ 20 * G.n * sc.e * g.β := by nlinarith [mul_nonneg he hBEqMul]
        have e2 : 2 * G.n * g.β / sc.T = G.n * g.β / sc.T + G.n * g.β / sc.T := by ring
        linarith

end ZeroFreeHalfPlane.Field.BasisPrimesNeZeroData
