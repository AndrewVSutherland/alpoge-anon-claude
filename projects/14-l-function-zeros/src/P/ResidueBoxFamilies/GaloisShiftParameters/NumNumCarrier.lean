module

public import P.ResidueBoxFamilies.GaloisShiftParameters.ArtinLSeries
public import P.GaloisReductionEstimates.EquivariantFamilies.AlgebraMapGt
public import P.ResidueBoxFamilies.GaloisShiftParameters.MatrixEqLog
public import P.GaloisReductionEstimates.EquivariantFamilies.HXSubmoduleIndep

@[expose] public section

namespace ArtinLSeries.SubTranscendentalCondition

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field.QuantitativeImpl
open scoped NNReal

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem finMean {w : PairMemDomUpperData L} {σ : Type} [Fintype σ] [DecidableEq σ] {sc : UltrafilterTendstoAtTopRepData} {q : σ → ℕ}
    [∀ α, NeZero (q α)] {a : σ → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {J : ∀ α, w.MulSemiringActionCarrier sc (q α) (a α)}
    {R R' D D' ε ε' : ℝ} (hJImpl : SubmoduleExpIdentityCondition_2 w J R D ε) (hR : R ≤ R') (hD : D ≤ D') (hε : ε ≤ ε') :
    SubmoduleExpIdentityCondition_2 w J R' D' ε' := by
  intro X hX
  obtain ⟨y, hy, hd⟩ := hJImpl X hX
  exact ⟨y, ⟨hy.fin, hy.mean, hy.range.mono hR, hy.ht.trans hD⟩,
    hd.trans (mul_le_mul_of_nonneg_right hε (Real.sqrt_nonneg _))⟩

noncomputable def expInProof_57 (h η : ℝ) (K s naturalInProof_56 : ℕ) : ℝ :=
  h * Real.exp ((((K : ℤ) - s - naturalInProof_56 : ℤ) : ℝ) * η)

theorem matrixIdentity_1238 {K s naturalInProof_56 : ℕ} {h η : ℝ} (hh : 0 < h) (hη : 0 < η) (G : ℤ → ℕ)
    (hG : ∀ k, G k ≠ 0 → 0 ≤ k ∧ k < naturalInProof_56) (hs : s + naturalInProof_56 ≤ K) :
    MatrixInProof.of_applyInProof (MatrixInProof.matrixInProof_42 (toNatInProof_2 K s (evalEqZero_8 naturalInProof_56 G))) h η =
      MatrixInProof.of_applyInProof (MatrixInProof.matrixInProof_42 G) (expInProof_57 h η K s naturalInProof_56) η := by
  have e : evalEqZero_8 naturalInProof_56 G = fun j : ℕ => G ((naturalInProof_56 : ℤ) - 1 - j) := rfl
  rw [e, subIdentity_95 K s naturalInProof_56 G hG hs, expInProof_57, ← ofApplyEqShift (MatrixInProof.matrixInProof_42 G) hh hη]
  rfl

theorem matrixIdentity_1023 (D : InjectiveNumData F) (e : ι → F) (num start : ι → ℕ) (lab : ι → (L ≃ₐ[ℚ] L))
    {K naturalInProof_56 : ℕ} {h η : ℝ} (hh : 0 < h) (hη : 0 < η)
    (hg : ∀ n t k, D.g n t k ≠ 0 → 0 ≤ k ∧ k < naturalInProof_56) (hg' : ∀ n t b k, D.g' n t b k ≠ 0 → 0 ≤ k ∧ k < naturalInProof_56)
    (hs : ∀ k, start k + naturalInProof_56 ≤ K) (k : ι) (a : F) (r : Fin (D.Q (num k)))
    (ν : Fin (D.CutOutInWeightContainsSpecial (num k)) ⊕ Fin (D.Bc (num k))) (τ' : L ≃ₐ[ℚ] L) :
    MatrixInProof.of_applyInProof (MatrixInProof.matrixInProof_42 (toNatInProof_2 K (start k) (numCarrierNum L D num lab naturalInProof_56 ⟨k, a, r, ν⟩ τ'))) h η =
      MatrixInProof.of_applyInProof (MatrixInProof.matrixInProof_42 (inlInr_24 L (D.g (num k)) (D.g' (num k)) (lab k) ν τ'))
        (expInProof_57 h η K (start k) naturalInProof_56) η := by
  have hG : ∀ i, inlInr_24 L (D.g (num k)) (D.g' (num k)) (lab k) ν τ' i ≠ 0 → 0 ≤ i ∧ i < naturalInProof_56 := by
    intro i hi
    rcases ν with t | t
    · simp only [inlInr_24] at hi
      split_ifs at hi with hτ
      · exact hg _ _ _ hi
      · exact absurd rfl hi
    · exact hg' _ _ _ _ hi
  have hJImpl : numCarrierNum L D num lab naturalInProof_56 ⟨k, a, r, ν⟩ τ' =
      evalEqZero_8 naturalInProof_56 (inlInr_24 L (D.g (num k)) (D.g' (num k)) (lab k) ν τ') := by
    rcases ν with t | t
    · simp only [numCarrierNum, inlInr_24]
      split_ifs <;> rfl
    · rfl
  rw [hJImpl]
  exact matrixIdentity_1238 hh hη _ hG (hs k)

def numNumCarrier (D : InjectiveNumData F) (num : ι → ℕ) :
    (Σ b : (Σ k : ι, F × Fin (D.Q (num k))), Fin (D.CutOutInWeightContainsSpecial (num b.1)) ⊕ Fin (D.Bc (num b.1))) ≃ NumCarrier D num where
  toFun p := ⟨p.1.1, p.1.2.1, p.1.2.2, p.2⟩
  invFun n := ⟨⟨n.1, n.2.1, n.2.2.1⟩, n.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem artinLSeries_75 {w : PairMemDomUpperData L} {σ : Type} [Fintype σ] [DecidableEq σ] {sc : UltrafilterTendstoAtTopRepData} {q : σ → ℕ}
    [∀ α, NeZero (q α)] {a a' : σ → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (haaImpl : a = a') {R D ε : ℝ}
    (hP : ∀ J' : ∀ α, w.MulSemiringActionCarrier sc (q α) (a' α), SubmoduleExpIdentityCondition_2 w J' R D ε) (J : ∀ α, w.MulSemiringActionCarrier sc (q α) (a α)) :
    SubmoduleExpIdentityCondition_2 w J R D ε := by
  subst haaImpl
  exact hP J

theorem algebraMapCard_2 (D : InjectiveNumData F) (e : ι → F) (num start : ι → ℕ) (lab : ι → (L ≃ₐ[ℚ] L))
    {K naturalInProof_56 : ℕ} {h η : ℝ} (hh : 0 < h) (hη : 0 < η)
    (hg : ∀ n t k, D.g n t k ≠ 0 → 0 ≤ k ∧ k < naturalInProof_56) (hg' : ∀ n t b k, D.g' n t b k ≠ 0 → 0 ≤ k ∧ k < naturalInProof_56)
    (hs : ∀ k, start k + naturalInProof_56 ≤ K) (w : PairMemDomUpperData L) (sc : UltrafilterTendstoAtTopRepData) (q : ℕ) [NeZero q] {R ε : ℝ}
    (mvPowerSeries_7 : ι → ℝ)
    (hcol : ∀ k, ∀ J : ∀ ν : Fin (D.CutOutInWeightContainsSpecial (num k)) ⊕ Fin (D.Bc (num k)), w.MulSemiringActionCarrier sc ((fun _ => q) ν)
        fun τ' => MatrixInProof.of_applyInProof (MatrixInProof.matrixInProof_42 (inlInr_24 L (D.g (num k)) (D.g' (num k)) (lab k) ν τ'))
          (expInProof_57 h η K (start k) naturalInProof_56) η,
      SubmoduleExpIdentityCondition_2 w J R (mvPowerSeries_7 k) ε)
    (hR : 1 ≤ R) (hε : 0 ≤ ε)
    (hRT : (Fintype.card (Σ k : ι, F × Fin (D.Q (num k))) : ℝ) * R ≤ sc.T)
    (hN : (Fintype.card (NumCarrier D num) : ℝ) ≤ sc.T) (hAlgebraMapLeT : w.algebraMapInProof ^ 10 ≤ sc.T)
    (hΛ : sc.T ^ 40 ≤ sc.ω.Λ)
    (J : ∀ n : NumCarrier D num, w.MulSemiringActionCarrier sc ((fun _ => q) n) fun τ' =>
      MatrixInProof.of_applyInProof (MatrixInProof.matrixInProof_42 (toNatInProof_2 K (start n.1) (numCarrierNum L D num lab naturalInProof_56 n τ'))) h η) :
    SubmoduleExpIdentityCondition_2 w J (2 * w.algebraMapInProof * Fintype.card (Σ k : ι, F × Fin (D.Q (num k))) * R + 1)
      (∑ k, (Fintype.card F * D.Q (num k) : ℕ) * mvPowerSeries_7 k + w.algebraMapInProof * sc.T ^ 3)
      (4 * w.algebraMapInProof * (ε + 1 / sc.T)) := by
  have hb : ∀ b : (Σ k : ι, F × Fin (D.Q (num k))),
      SubmoduleExpIdentityCondition_2 w (fun ν : Fin (D.CutOutInWeightContainsSpecial (num b.1)) ⊕ Fin (D.Bc (num b.1)) => J (numNumCarrier D num ⟨b, ν⟩)) R (mvPowerSeries_7 b.1) ε := by
    rintro ⟨k, x, r⟩
    refine artinLSeries_75 L (a' := fun ν τ' => MatrixInProof.of_applyInProof (MatrixInProof.matrixInProof_42
      (inlInr_24 L (D.g (num k)) (D.g' (num k)) (lab k) ν τ')) (expInProof_57 h η K (start k) naturalInProof_56) η) ?_ (hcol k) _
    funext ν τ'
    exact matrixIdentity_1023 L D e num start lab hh hη hg hg' hs k x r ν τ'
  have hN' : (Fintype.card (Σ b : (Σ k : ι, F × Fin (D.Q (num k))),
      Fin (D.CutOutInWeightContainsSpecial (num b.1)) ⊕ Fin (D.Bc (num b.1))) : ℝ) ≤ sc.T := by
    rw [Fintype.card_congr (numNumCarrier D num)]
    exact hN
  have hS := algebraMapGt_18 w (fun b ν => J (numNumCarrier D num ⟨b, ν⟩)) (fun b => mvPowerSeries_7 b.1) hR hε hRT hN' hAlgebraMapLeT hΛ hb
  have hsum : ∑ b : (Σ k : ι, F × Fin (D.Q (num k))), mvPowerSeries_7 b.1 =
      ∑ k, ((Fintype.card F * D.Q (num k) : ℕ) : ℝ) * mvPowerSeries_7 k := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum] at hS
  exact PiCongrLeftMapUnivEquivTheory_2.hXSubmoduleIndep_2 (numNumCarrier D num) J hS

end ArtinLSeries.SubTranscendentalCondition
