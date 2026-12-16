import P.SiegelThetaBounds.ThetaCharacteristics.LinearMapMulRight
import P.SiegelThetaBounds.ThetaCharacteristics.StatementEqProofType

set_option autoImplicit false
noncomputable section
namespace SiegelModularVarieties
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

namespace colIdentityMemValuationSubring

theorem toRIdentity_2 (A B : matrixSymplecticGroup g ℚ) : toR (A * B) = toR A * toR B := Matrix.map_mul (f := Rat.castHom ℝ)
theorem wEqZero (h5 : LieSubmoduleCondition) {𝔩 : Lie g} {x : Pt g} (n : SubSubmoduleCondition 𝔩 x) {C : matrixSymplecticGroup g ℚ} (hC : C ∈ 𝔩)
    (h : ∀ Y ∈ 𝔩, (C * Y).trace = 0) : C = 0 := by
  have := (h5 g 𝔩 x n).2.1 (toR C) (Submodule.subset_span ⟨C, hC, rfl⟩) fun Z hZImpl => by
    induction hZImpl using Submodule.span_induction with
    | mem Z hZImpl =>
      obtain ⟨Y, hY, rfl⟩ := hZImpl
      have e : (toR (C * Y)).trace = ((C * Y).trace : ℚ) := by simp [toR, Matrix.trace]
      have := h Y hY
      change (toR C * toR Y).trace = 0
      rw [← toRIdentity_2, e, this, Rat.cast_zero]
    | zero => simp
    | add _ _ _ _ a b => rw [mul_add, trace_add, a, b, add_zero]
    | smul _ _ _ a => rw [mul_smul_comm, trace_smul, a, smul_zero]
  ext i j
  exact Rat.cast_eq_zero.1 (congrFun (congrFun this i) j)

def matrixDim_2 (𝔩 : Lie g) : Set ((matrixSymplecticGroup g ℚ →ₗ[ℚ] matrixSymplecticGroup g ℚ) × Submodule ℚ (matrixSymplecticGroup g ℚ)) :=
  {p | p = (linearMapMulRight g, ⊥) ∨ ∃ Y : matrixSymplecticGroup g ℤ, SubringIsHomogeneousOneData Y ∧ (derivationInProof Y ∈ 𝔩 ∧ p = (colIdentity (derivationInProof Y), 𝔩.toSubmodule) ∨
    (∀ A ∈ 𝔩, derivationInProof Y * A = A * derivationInProof Y) ∧ p = (colIdentity (derivationInProof Y), ⊥))}
def nonnegativeInProof (𝔩 : Lie g) : Submodule ℚ (matrixSymplecticGroup g ℚ) := ⨅ p ∈ matrixDim_2 𝔩, p.2.comap p.1
theorem nonnegativeIffMatrixDim {𝔩 : Lie g} {A : matrixSymplecticGroup g ℚ} : A ∈ nonnegativeInProof 𝔩 ↔ ∀ p ∈ matrixDim_2 𝔩, p.1 A ∈ p.2 := by
  simp [nonnegativeInProof, Submodule.mem_iInf]
theorem aMemU_2 {U : Submodule ℚ (matrixSymplecticGroup g ℚ)} {D : ℕ} (hD : 0 < D) {A : matrixSymplecticGroup g ℚ} (h : (D : ℚ) • A ∈ U) : A ∈ U :=
  (U.smul_mem_iff (Nat.cast_ne_zero.2 hD.ne')).1 h

theorem mulMembership_62 (h5 : LieSubmoduleCondition) {𝔩 : Lie g} {x : Pt g} (n : SubSubmoduleCondition 𝔩 x) {A B : matrixSymplecticGroup g ℚ} (hA : A ∈ nonnegativeInProof 𝔩) (hB : B ∈ nonnegativeInProof 𝔩) :
    A * B - B * A ∈ 𝔩 := by
  have norm : ∀ C ∈ nonnegativeInProof 𝔩, ∀ Y ∈ 𝔩, C * Y - Y * C ∈ 𝔩 := fun C hC Y hY => by
    obtain ⟨D, hD, Y', e⟩ := integrableGtMeasure Y
    have m : derivationInProof Y' ∈ 𝔩 := e ▸ 𝔩.smul_mem _ hY
    have := nonnegativeIffMatrixDim.1 hC _ (Or.inr ⟨Y', derivationIff_3.1 (n.2.1 _ m), Or.inl ⟨m, rfl⟩⟩)
    refine aMemU_2 (U := 𝔩.toSubmodule) hD ?_
    rwa [colIdentityEqMul, e, mul_smul_comm, smul_mul_assoc, ← smul_sub] at this
  obtain ⟨N, hN, den⟩ := (h5 g 𝔩 x n).2.2.1
  obtain ⟨D, hD, B', e⟩ := integrableGtMeasure B
  obtain ⟨C, hC, dDvdT⟩ := den B'
  have mBImpl : (N : ℚ) • derivationInProof B' ∈ nonnegativeInProof 𝔩 := (nonnegativeInProof 𝔩).smul_mem _ (e ▸ (nonnegativeInProof 𝔩).smul_mem _ hB)
  have ePImpl : derivationInProof ((N : ℤ) • B' - C) = (N : ℚ) • derivationInProof B' - derivationInProof C := by rw [derivationIdentity_5, mapApplyMatrixEq, Int.cast_natCast]
  have placeValuationIdentity : SubringIsHomogeneousOneData ((N : ℤ) • B' - C) := by
    rw [← derivationIff_3, ePImpl]
    have a : linearMapMulRight g ((N : ℚ) • derivationInProof B') = 0 := nonnegativeIffMatrixDim.1 mBImpl _ (Or.inl rfl)
    have b : linearMapMulRight g (derivationInProof C) = 0 := n.2.1 _ hC
    have : linearMapMulRight g ((N : ℚ) • derivationInProof B' - derivationInProof C) = 0 := by rw [map_sub, a, b, sub_zero]
    exact this
  have countablePolynomial : ∀ Y ∈ 𝔩, derivationInProof ((N : ℤ) • B' - C) * Y = Y * derivationInProof ((N : ℤ) • B' - C) := fun Y hY => by
    rw [ePImpl, ← sub_eq_zero]
    refine wEqZero h5 n ?_ fun Y' hY' => ?_
    · have := 𝔩.sub_mem (norm _ mBImpl Y hY) (𝔩.lie_mem hC hY)
      convert this using 1
      rw [LieRing.of_associative_ring_bracket]; noncomm_ring
    · have := dDvdT _ (𝔩.lie_mem hY hY')
      rw [LieRing.of_associative_ring_bracket] at this
      generalize (N : ℚ) • derivationInProof B' - derivationInProof C = P at *
      rw [mul_sub, trace_sub] at this
      rw [sub_mul, trace_sub, mul_assoc P, mul_assoc Y, trace_mul_comm Y, mul_assoc P]
      exact this
  have z : colIdentity (derivationInProof ((N : ℤ) • B' - C)) A = 0 := nonnegativeIffMatrixDim.1 hA _ (Or.inr ⟨_, placeValuationIdentity, Or.inr ⟨countablePolynomial, rfl⟩⟩)
  rw [colIdentityEqMul, ePImpl, e] at z
  refine aMemU_2 (U := 𝔩.toSubmodule) hD (aMemU_2 hN ?_)
  have : (N : ℚ) • (D : ℚ) • (A * B - B * A) = A * derivationInProof C - derivationInProof C * A := by
    rw [← sub_eq_zero, ← z]
    simp only [mul_sub, sub_mul, smul_sub, mul_smul_comm, smul_mul_assoc]; abel
  rw [this]; exact norm A hA _ hC

theorem bindIdentity_2 {R ι : Type} [Ring R] [Fintype ι] (u v A Y : R) (δ δ' β β' : ι → R) (D : ℤ) (n : ι → ℤ)
    (matrixInProof_113 : u * v = 1) (hδ : ∀ i, δ' i * δ i = 1) (valuationIff_5 : v * u = 1) (hβ : ∀ i, β i * β' i = 1)
    (e : ∀ i, u * δ i = β i * u)
    (h : D • (A * (v * Y * u) - v * Y * u * A) = ∑ i, n i • (δ i * (v * Y * u) * δ' i - v * Y * u)) :
    D • (u * A * v * Y - Y * (u * A * v)) = ∑ i, n i • (β i * Y * β' i - Y) := by
  have hMulEqMulAssoc_5 : ∀ z, u * (v * z) = z := fun z => by rw [← mul_assoc, matrixInProof_113, one_mul]
  have e1 : ∀ i, β i = u * δ i * v := fun i => by rw [e, mul_assoc, matrixInProof_113, mul_one]
  have e2 : ∀ i, β' i = u * δ' i * v := fun i => by
    have : u * δ' i * v * β i = 1 := by
      rw [e1, mul_assoc (u * δ' i), ← mul_assoc v, ← mul_assoc v, valuationIff_5, one_mul, mul_assoc u, ← mul_assoc (δ' i),
        hδ, one_mul, matrixInProof_113]
    rw [← mul_one (u * δ' i * v), ← hβ i, ← mul_assoc, this, one_mul]
  have := congrArg (fun z => u * z * v) h
  simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_assoc, matrixInProof_113, hMulEqMulAssoc_5,
    mul_one] at this
  simp only [e2, mul_assoc]
  simp only [e1, mul_assoc]
  exact this

theorem ofNatCond_2 (h5 : LieSubmoduleCondition) (h10Impl : LieValuationPrimesCondition) (c0 : addSubgroupToAffine) (c2 : C2Impl) (castMulVecLin : MatrixCoreConditionCondition_2) (c3Impl : fEqFinrank) : matrixLeSubmodule := by
  intro g M 𝒯 ρ x' x u 𝔩 lieInProof_138 B l mk ht gen hx' finrankBound_4 ht' mono
  obtain ⟨⟨u', mk', hu'⟩, distIdentity_6⟩ := c0 g ρ x' x u mk
  have finsuppSingle_6 : ∀ δ ∈ adjoinLeSubmodule g M, arithmeticActionImpl δ.1 x' ∈ B → ∀ N, 0 < N → ∃ β : submoduleAddSubmonoid g, CoreCondition N (u N * δ.1) (β.1 * u N) ∧
      numberFieldHeight (derivationInProof β.1) 𝔩 𝔩 ∧ ∀ z : matrixSymplecticGroup g ℚ, (∀ A ∈ 𝔩, z * A = A * z) → derivationInProof β.1 * z = z * derivationInProof β.1 := by
    intro δ hδ hB N hN
    have primrecGtPair : 0 < 4 * N := by omega
    obtain ⟨q, hq, u₁, m₁, c₁⟩ := finrankBound_4 _ primrecGtPair _ hB
    obtain ⟨β, rfl, cβ⟩ := distIdentity_6 δ q u₁ m₁
    have k : ∀ K, 0 < K → K ∣ 4 * N → CoreCondition K (u K * δ.1) (β.1 * u K) := fun K a b =>
      coreCondition_3 (matrixIffMulAssoc (coreCondition_4 (coreCondition_44 mk m₁ primrecGtPair b c₁)) (coreCondition_2 _ _)) (cβ K a)
    obtain ⟨a, b⟩ := c2 g 𝔩 x β ht (gen.2 β hq)
    refine ⟨β, k N hN (Dvd.intro_left 4 rfl), a, b ?_⟩
    have e1 := matrixIff.1 (k 4 (by norm_num) (Dvd.intro N rfl))
    have e2 := matrixIff.1 (hu' 4 (by norm_num)).2.1
    rw [map_mul, map_mul] at e1
    rw [map_mul, map_one] at e2
    have e3Impl : fractionRingAlgebraMap 4 β.1 = fractionRingAlgebraMap 4 (u 4) * fractionRingAlgebraMap 4 δ.1 * fractionRingAlgebraMap 4 (u' 4) := by rw [e1, mul_assoc, e2, mul_one]
    refine (coreCondition_31 l hδ).imp (fun h => ?_) fun h => ?_ <;> rw [matrixIff] at h ⊢ <;> rw [e3Impl, h] <;> simp [e2]
  have k1Impl : SupportMonomialCondition u lieInProof_138.toSubmodule (nonnegativeInProof 𝔩) := by
    intro N hN A hA
    have sAImpl : SubringIsHomogeneousOneData A := derivationIff_3.1 (ht'.1.2.1 _ hA)
    obtain ⟨n, c, δ, hδ, ad⟩ := mono _ hA
    obtain ⟨F, hF, r, hr⟩ := cardIdentityEqSingle c
    have hOfAssociativeRingBracket : ∀ Y : matrixSymplecticGroup g ℤ, SubringIsHomogeneousOneData Y →
        (F : ℤ) • (A * Y - Y * A) = ∑ i, r i • ((δ i).1 * Y * (δ i)⁻¹.1 - Y) := fun Y hY => by
      apply injectiveInProof_6
      simp only [derivationIdentity_34, mapApplyMatrixEq, derivationIdentity_5, mulIdentity_12, ad _ (derivationIff_3.2 hY), Finset.smul_sum, smul_smul, ← hr,
        Int.cast_natCast]
    have main : ∀ Y : matrixSymplecticGroup g ℤ, SubringIsHomogeneousOneData Y → ∀ K, 0 < K → ∃ β : Fin n → submoduleAddSubmonoid g, (∀ i, numberFieldHeight (derivationInProof (β i).1) 𝔩 𝔩 ∧
        ∀ z : matrixSymplecticGroup g ℚ, (∀ A ∈ 𝔩, z * A = A * z) → derivationInProof (β i).1 * z = z * derivationInProof (β i).1) ∧ ∃ Z : matrixSymplecticGroup g ℤ,
        ((F * 2 : ℕ) : ℚ) • colIdentity (derivationInProof Y) (derivationInProof (u K * A * u' K)) - (K : ℚ) • derivationInProof Z =
          ∑ i, ((r i * 2 : ℤ) : ℚ) • (derivationInProof (β i).1 * derivationInProof Y * (derivationInProof (β i).1)⁻¹ - derivationInProof Y) := by
      intro Y hY K hK
      choose β hβ using fun i => finsuppSingle_6 (δ i) (hδ i).1 ((hδ i).2 x' hx') K hK
      have e := congrArg (fractionRingAlgebraMap K) (hOfAssociativeRingBracket _ (unfoldTransposeAdd (u' K * Y * u K)))
      have w : fractionRingAlgebraMap K (u' K * Y * u K + J (Fin g) ℤ * (u' K * Y * u K)ᵀ * J (Fin g) ℤ) =
          (2 : ℤ) • (fractionRingAlgebraMap K (u' K) * fractionRingAlgebraMap K Y * fractionRingAlgebraMap K (u K)) := by
        have j : fractionRingAlgebraMap K (J (Fin g) ℤ) = J (Fin g) (ZMod K) := mapMatrixIdentity_13 _
        have t : fractionRingAlgebraMap K (u' K * Y * u K)ᵀ = (fractionRingAlgebraMap K (u' K * Y * u K))ᵀ := rfl
        rw [map_add, map_mul (fractionRingAlgebraMap K) _ (J (Fin g) ℤ), map_mul (fractionRingAlgebraMap K) (J (Fin g) ℤ), j, t,
          mulEqW_2 (matrixIffZMod mk' hK (hu' K hK).1 hY), two_zsmul, map_mul, map_mul]
      generalize u' K * Y * u K + J (Fin g) ℤ * (u' K * Y * u K)ᵀ * J (Fin g) ℤ = W at e w
      simp only [map_zsmul, map_sum, map_sub, map_mul, w, mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_smul] at e
      have e' := bindIdentity_2 (fractionRingAlgebraMap K (u K)) (fractionRingAlgebraMap K (u' K)) (fractionRingAlgebraMap K A) (fractionRingAlgebraMap K Y) (fun i => fractionRingAlgebraMap K (δ i).1)
        (fun i => fractionRingAlgebraMap K (δ i)⁻¹.1) (fun i => fractionRingAlgebraMap K (β i).1) (fun i => fractionRingAlgebraMap K (β i)⁻¹.1) _ _
        (by simpa using matrixIff.1 (hu' K hK).2.1) (fun i => by rw [← map_mul, mulEqOne_26, map_one])
        (by simpa using matrixIff.1 (hu' K hK).1) (fun i => by rw [← map_mul, mulEqOne_16, map_one])
        (fun i => by simpa using matrixIff.1 (hβ i).1) e
      have cg : CoreCondition K (((F : ℤ) * 2) • (u K * A * u' K * Y - Y * (u K * A * u' K)))
          (∑ i, (r i * 2) • ((β i).1 * Y * (β i)⁻¹.1 - Y)) := by
        rw [matrixIff]
        simp only [map_zsmul, map_sum, map_sub, map_mul]
        exact e'
      obtain ⟨Z, hZImpl⟩ := derivationIdentity_32 cg
      refine ⟨β, fun i => (hβ i).2, Z, ?_⟩
      generalize u K * A * u' K = A' at hZImpl ⊢
      simp only [derivationIdentity_34, mapApplyMatrixEq, derivationIdentity_5, mulIdentity_12] at hZImpl
      simp only [mulEqOne_9, colIdentityEqMul]
      rw [← hZImpl]; push_cast; rfl
    obtain ⟨D, hD, h⟩ := isOpenMemTarget castMulVecLin (matrixDim_2 𝔩) (fun K => u K * A * u' K) (by
      rintro _ (rfl | ⟨Y, hY, ⟨m, rfl⟩ | ⟨m, rfl⟩⟩)
      · exact ⟨1, one_pos, fun K hK => derivationMemSubmodule (matrixIffZMod mk hK (hu' K hK).2.1 sAImpl)⟩
      · refine ⟨F * 2, by omega, fun K hK => ?_⟩
        obtain ⟨β, hβ, Z, e⟩ := main Y hY K hK
        exact ⟨Z, e ▸ Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
          (Submodule.sub_mem _ (((hβ i).1 _).1 m) m)⟩
      · refine ⟨F * 2, by omega, fun K hK => ?_⟩
        obtain ⟨β, hβ, Z, e⟩ := main Y hY K hK
        refine ⟨Z, e ▸ Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_⟩
        rw [(hβ i).2 _ m, mulEqOne_9, mul_assoc, ← mulIdentity_12, mulEqOne_16, oneIdentity_5, mul_one, sub_self]
        exact Submodule.zero_mem _)
    obtain ⟨C, hC, mvPolynomialBound⟩ := h N hN
    have p := Nat.mul_pos hD hN
    have d : N ∣ D * N := Dvd.intro_left D rfl
    refine ⟨C, nonnegativeIffMatrixDim.2 hC, ?_⟩
    have a := matrixIffMulAssoc (matrixIffMulAssoc (coreCondition_4 (mk.zModIdentity N _ p d)) (coreCondition_2 N A)) (coreCondition d (hu' _ p).1)
    rw [mul_one, ← mul_assoc] at a
    exact coreCondition_3 (coreCondition_4 a) (matrixIffMulAssoc mvPolynomialBound (coreCondition_4 (mk.zModIdentity N _ p d)))
  intro N hN A hA
  obtain ⟨C, hC, mvPolynomialBound⟩ := (c3Impl g u mk.zModIdentity (coreCondition_23 c0 mk) _ _ k1Impl).2.2 N hN A (((h10Impl g lieInProof_138 x').2 ht').2.1 _ hA)
  refine ⟨C, (Submodule.span_le (p := 𝔩.toSubmodule)).2 ?_ hC, mvPolynomialBound⟩
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact mulMembership_62 h5 ht.1 ha hb

end colIdentityMemValuationSubring
end SiegelModularVarieties
