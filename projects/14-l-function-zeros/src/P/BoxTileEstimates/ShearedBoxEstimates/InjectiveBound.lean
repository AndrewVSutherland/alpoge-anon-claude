module
public import P.BoxTileEstimates.ShearedBoxEstimates.Unblock

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxNeZeroTheory_2

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.BoxShearEstimates ArtinLSeries.BoxTileEstimates ArtinLSeries.BoxTileEstimates.BoxDepthTheory

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

theorem injectiveBound_4 (hS : NeZeroMeasurableConditionCondition) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), ParWidthFactorialBoundTestData c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl rInProof_4 σ : Type} [Fintype Pl] [Fintype rInProof_4] [Fintype σ] [DecidableEq σ] (e : InjectiveElimCondition Pl rInProof_4 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PrimePrimeLogPosTilesData c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (J : ∀ α, w.AtTopMeasureCondition sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ) (hν : Function.Injective ν), 3 ≤ k →
      (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ v, (|ν v| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' →
      ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ R : ℕ, (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ s : ℤ, FamilyOperations.GcdCondition ν (s, 1) → (|s| : ℝ) ≤ H →
    ∀ X : MixedSampleSpace → Box Q, IsUniformLocal X →
      radius ((FamilyOperations.aevalEqAlgebraMap hν (s, 1) σ' R fun v => famBox e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν v)).Y X) ≤
        √(∑ π, radius ((FamilyOperations.aevalEqAlgebraMap hν (s, 1) σ' R fun v =>
              famBox emptyInProof (fun i => (J (inlInProof_15 e π i)).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν v)).Y
              (fun o i => X o (inlInProof_15 e π i))) ^ 2 +
          ∑ i, radius ((J (e (Sum.inr i))).Y (fun o => X o (e (Sum.inr i)))) ^ 2) +
          (sc.T ^ c₁)⁻¹ + 60 * Fintype.card σ / σ' := by
  refine ⟨c₁ + 4, ?_⟩
  intro c hc w sc g isLtInProof_6 hG Pl rInProof_4 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo hi hst hhi hLoLeHi_2 J k ν hν hk hkT
    realInProof_57 σ' hσ1 realInProof_65 hMulLeCard hΛ R hR1 hR2Impl s hs realInProof_43 X hX
  classical
  have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hIndepGt : sc.T ≤ sc.G := sc.maxBound
  have he0 : 0 < sc.e := sc.valuePos
  have hEBound : sc.e ≤ (sc.T ^ c)⁻¹ := isLtInProof_6.1.1
  have hEquivMapDomain : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have algebraMapInProof_146 : (0 : ℝ) < σ' := by linarith
  have hSpaceMvPolynomial : (0 : ℝ≥0) < σ' := by exact_mod_cast algebraMapInProof_146
  have hk0Impl : 0 < k := by omega
  have hCardIdentity_8 : Fintype.card (Pl ⊕ rInProof_4) ≤ Fintype.card σ := by
    rw [← Fintype.card_congr e, Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    omega
  have hTr : sc.T ^ ((1 : ℝ) / 100) ≤ sc.T := by
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hCardEqCardLe_2 : (Fintype.card σ : ℝ) ≤ sc.T := hC.card_le.trans hTr
  set M := max 1 (Fintype.card (Pl ⊕ rInProof_4)) with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  have seqInProof : (M : ℝ) ≤ sc.G := by
    have : (M : ℝ) ≤ max 1 (Fintype.card σ : ℝ) := by
      rw [hM, Nat.cast_max, Nat.cast_one]
      exact max_le_max le_rfl (by exact_mod_cast hCardIdentity_8)
    exact this.trans (max_le (by linarith) (by linarith))
  set R' := R / M with hR'
  have hCardLeR : Fintype.card (Pl ⊕ rInProof_4) * R' ≤ R :=
    (Nat.mul_le_mul_right _ (le_max_right _ _)).trans (by rw [mul_comm]; exact Nat.div_mul_le_self R M)
  have hDivLeSelfIdentity : R' ≤ R := Nat.div_le_self R M
  have hMulEqBy_152 : 2 * sc.G ≤ (R' : ℝ) / σ' := by
    rw [le_div_iff₀ algebraMapInProof_146]
    have hScEqLeTrans : 100 ≤ sc.G := by linarith
    have hlt : (R : ℝ) < R' * M + M := by exact_mod_cast Nat.lt_div_mul_add (by omega : 0 < M)
    have h1 : (R' : ℝ) * M ≤ R' * sc.G := mul_le_mul_of_nonneg_left seqInProof (by positivity)
    have h2 : (σ' * sc.G ^ 4 - 1) * sc.G < (R' : ℝ) * sc.G := by nlinarith
    have h3 : (σ' : ℝ) * sc.G ^ 4 - 1 < R' := lt_of_mul_lt_mul_right h2 (by linarith)
    have hG2Impl : 100 * sc.G ≤ sc.G ^ 2 := by nlinarith
    have subgroupInProof_13 : 2 * sc.G + 1 ≤ sc.G ^ 4 := by
      have : sc.G ^ 2 ≤ sc.G ^ 4 := by
        rw [show sc.G ^ 4 = sc.G ^ 2 * sc.G ^ 2 by ring]
        nlinarith
      linarith
    have h4 : (σ' : ℝ) * (2 * sc.G + 1) ≤ σ' * sc.G ^ 4 := mul_le_mul_of_nonneg_left subgroupInProof_13 algebraMapInProof_146.le
    nlinarith
  set matrixMorGt : ∀ α, FamImpl w (ZMod (Q α)) := fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl with hJInvIdentity
  set X' : MixedSampleSpace → ∀ x, inlBox e Q x := fun o => zMod_8 e Q (X o) with matrixInProof_987
  have hX' : IsUniformLocal X' := zModGt_27 e hX
  have hUx : ∀ x, IsUniformLocal (fun o => X' o x) := fun x => (iffCardSubmoduleIndep.mp hX').1 x
  set z : Fin k → ∀ x, FamImpl w (inlBox e Q x) := fun v => famInlBox e matrixMorGt (ν v) with hz
  set o : ℝ := 2 * sc.e with ho
  have hCoeffConditionFam : ∀ v x, FamilyOperations.CoeffCondition_3 (z v x) ((R' : ℝ) / σ') o := by
    intro v x
    rcases x with π | j
    · exact coeffConditionGtMul_2 (fun i => J (inlInProof_15 e π i)) (ν v) hMulEqBy_152
    · exact coeffCondition_20 (J (e (.inr j))) (by linarith [hMulEqBy_152, hIndepGt, hT])
  have hA : (FamilyOperations.aevalEqAlgebraMap hν (s, 1) σ' R fun v => famBox e matrixMorGt (ν v)).Y X =
      (FamilyOperations.aevalEqAlgebraMap hν (s, 1) σ' R fun v => FamImpl.productSubmodules (z v)).Y X' := famIdentity_14 e matrixMorGt hν (s, 1) σ' R X hX
  have hB := FamilyOperations.famGt hν hs hk0Impl hSpaceMvPolynomial hCardLeR z hCoeffConditionFam X' hX'
  let F' : ∀ x, FamImpl w (inlBox e Q x) := fun x => match x with
    | .inl π => FamilyOperations.aevalEqAlgebraMap hν (s, 1) σ' R fun v => z v (.inl π)
    | .inr j => matrixMorGt (e (.inr j))
  have hDistGt_3 : ∀ x, dist ((FamilyOperations.aevalEqAlgebraMap hν (s, 1) σ' R' fun v => z v x).Y (fun o => X' o x))
      ((F' x).Y (fun o => X' o x)) ≤ 4 * o + 22 / σ' := by
    intro x
    have h4 : 4 / (σ' : ℝ) ≤ 22 / σ' := div_le_div_of_nonneg_right (by norm_num) algebraMapInProof_146.le
    have hONonneg_2 : 0 ≤ o := by positivity
    rcases x with π | j
    · have := FamilyOperations.pointsInProof_2 hν hs hk0Impl hSpaceMvPolynomial hDivLeSelfIdentity (fun v => z v (.inl π))
        (fun v => hCoeffConditionFam v (.inl π)) _ (hUx (.inl π))
      exact this.trans (by linarith)
    · have := FamilyOperations.addGt_10 hν hs hk0Impl hSpaceMvPolynomial (y := matrixMorGt (e (.inr j))) (hCoeffConditionFam ⟨0, hk0Impl⟩ (.inr j)) _
        (hUx (.inr j))
      exact this.trans (by linarith)
  have hBC : dist ((FamImpl.productSubmodules fun x => FamilyOperations.aevalEqAlgebraMap hν (s, 1) σ' R' fun v => z v x).Y X') ((FamImpl.productSubmodules F').Y X') ≤
      Fintype.card (Pl ⊕ rInProof_4) * (4 * o + 22 / σ') := by
    refine (distBound_7 _ _ _).trans ?_
    calc ∑ x ∈ Finset.univ, dist ((FamilyOperations.aevalEqAlgebraMap hν (s, 1) σ' R' fun v => z v x).Y (fun o => X' o x))
          ((F' x).Y (fun o => X' o x)) ≤ ∑ _x ∈ (Finset.univ : Finset (Pl ⊕ rInProof_4)), (4 * o + 22 / σ') :=
          Finset.sum_le_sum fun x _ => hDistGt_3 x
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hFamEqSum : radius ((FamImpl.productSubmodules F').Y X') ^ 2 = ∑ x, radius ((F' x).Y (fun o => X' o x)) ^ 2 := by
    rw [show (FamImpl.productSubmodules F').Y X' = sumIdentity_5 (Finset.univ : Finset (Pl ⊕ rInProof_4)).toList
      (fun x => (F' x).Y (fun o => X' o x)) from rfl,
      sumIdentityEqSum hX' _ (fun x => (F' x).mean _ (hUx x)) (fun x => (F' x).fix _ (hUx x)) _
        (Finset.nodup_toList _), Finset.sum_map_toList]
  have hsum : ∑ x, radius ((F' x).Y (fun o => X' o x)) ^ 2 =
      ∑ π, radius ((FamilyOperations.aevalEqAlgebraMap hν (s, 1) σ' R fun v =>
              famBox emptyInProof (fun i => (J (inlInProof_15 e π i)).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν v)).Y
              (fun o i => X o (inlInProof_15 e π i))) ^ 2 +
          ∑ i, radius ((J (e (Sum.inr i))).Y (fun o => X o (e (Sum.inr i)))) ^ 2 :=
    Fintype.sum_sum_type _
  have hCeq : radius ((FamImpl.productSubmodules F').Y X') = √(∑ π, radius ((FamilyOperations.aevalEqAlgebraMap hν (s, 1) σ' R fun v =>
                 famBox emptyInProof (fun i => (J (inlInProof_15 e π i)).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν v)).Y
                 (fun o i => X o (inlInProof_15 e π i))) ^ 2 +
          ∑ i, radius ((J (e (Sum.inr i))).Y (fun o => X o (e (Sum.inr i)))) ^ 2) := by
    rw [← hsum, ← hFamEqSum]
    exact (Real.sqrt_sq dist_nonneg).symm
  have hAB := hB
  have htriImpl : radius ((FamilyOperations.aevalEqAlgebraMap hν (s, 1) σ' R fun v => famBox e matrixMorGt (ν v)).Y X) ≤
      radius ((FamImpl.productSubmodules F').Y X') + dist ((FamilyOperations.aevalEqAlgebraMap hν (s, 1) σ' R fun v => FamImpl.productSubmodules (z v)).Y X')
        ((FamImpl.productSubmodules fun x => FamilyOperations.aevalEqAlgebraMap hν (s, 1) σ' R' fun v => z v x).Y X') +
      dist ((FamImpl.productSubmodules fun x => FamilyOperations.aevalEqAlgebraMap hν (s, 1) σ' R' fun v => z v x).Y X') ((FamImpl.productSubmodules F').Y X') := by
    rw [hA]
    show dist _ 0 ≤ dist _ 0 + _ + _
    linarith [dist_triangle ((FamilyOperations.aevalEqAlgebraMap hν (s, 1) σ' R fun v => FamImpl.productSubmodules (z v)).Y X')
      ((FamImpl.productSubmodules fun x => FamilyOperations.aevalEqAlgebraMap hν (s, 1) σ' R' fun v => z v x).Y X') 0,
      dist_triangle ((FamImpl.productSubmodules fun x => FamilyOperations.aevalEqAlgebraMap hν (s, 1) σ' R' fun v => z v x).Y X') ((FamImpl.productSubmodules F').Y X') 0]
  have hT0Impl : 0 < sc.T := by linarith
  have hfin : 12 * sc.T * (sc.T ^ c)⁻¹ ≤ (sc.T ^ c₁)⁻¹ := powBoundInProof_673 sc.T hT hc
  have hPowBound_83 : (Fintype.card (Pl ⊕ rInProof_4) : ℝ) ≤ Fintype.card σ := by exact_mod_cast hCardIdentity_8
  have hCardIdentity_96 : (0 : ℝ) ≤ Fintype.card (Pl ⊕ rInProof_4) := by positivity
  have hErrBound : ((2 * o + 22 / σ') * Fintype.card (Pl ⊕ rInProof_4)) + Fintype.card (Pl ⊕ rInProof_4) * (4 * o + 22 / σ') ≤
      (sc.T ^ c₁)⁻¹ + 60 * Fintype.card σ / σ' := by
    have e1 : (Fintype.card (Pl ⊕ rInProof_4) : ℝ) * sc.e ≤ sc.T * (sc.T ^ c)⁻¹ :=
      mul_le_mul (hPowBound_83.trans hCardEqCardLe_2) hEBound he0.le hT0Impl.le
    have e2 : 44 * (Fintype.card (Pl ⊕ rInProof_4) : ℝ) / σ' ≤ 60 * Fintype.card σ / σ' :=
      div_le_div_of_nonneg_right (by linarith) algebraMapInProof_146.le
    have e3Impl : ((2 * o + 22 / σ') * Fintype.card (Pl ⊕ rInProof_4)) + Fintype.card (Pl ⊕ rInProof_4) * (4 * o + 22 / σ') =
        12 * (Fintype.card (Pl ⊕ rInProof_4) * sc.e) + 44 * Fintype.card (Pl ⊕ rInProof_4) / σ' := by
      rw [ho]
      field_simp
      ring
    rw [e3Impl]
    linarith
  calc radius ((FamilyOperations.aevalEqAlgebraMap hν (s, 1) σ' R fun v => famBox e matrixMorGt (ν v)).Y X)
      ≤ radius ((FamImpl.productSubmodules F').Y X') + ((2 * o + 22 / σ') * Fintype.card (Pl ⊕ rInProof_4)) +
          Fintype.card (Pl ⊕ rInProof_4) * (4 * o + 22 / σ') := by linarith [htriImpl, hAB, hBC]
    _ ≤ _ := by rw [hCeq]; linarith [hErrBound]

end ArtinLSeries.BoxNeZeroTheory_2

