import P.MumfordTateHeights.SymplecticBlockEmbeddings.BlockDiagonalCoordinateEmbedding
set_option autoImplicit false

noncomputable section
namespace SiegelModularVarieties.ThetaGaloisAction
open Matrix Complex
variable {ι ρ : Type} [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ] {Ω : Matrix ι ι ℤ} {σ : ℂ ≃+* ℂ}
  {χ χ' : (ι → ℤ) → ℂ} {J J' : Matrix ι ι ℝ} {Θ carrierInProof : (ι → ℂ) → ℂ} {u : ℕ → Matrix ι ι ℤ} {κ : ℂ}
  {v v' : Matrix ι ρ ℂ} {s s' : Matrix ρ ρ ℂ} {B : ℕ → Matrix ι ρ ℤ} {C : ℕ → Matrix ρ ρ ℤ}

theorem injectiveMatrix_5 {X Y : Matrix ι ι ℝ} (h : matrixInProof_12 X = matrixInProof_12 Y) : X = Y := by
  ext i j; exact ofReal_injective (congrFun (congrFun h i) j)
theorem subringGtMatrix {X : ℕ → Matrix ι ι ℤ} (h : ∀ K, 0 < K → matrixZMod K (X K) = 1) : subringInProof_5 fun K => matrixInProof_8 (X K) - 1 :=
  (subIffIdentity (B := fun _ => 1) fun K hK => subalgebraIffIdeal.2 ((h K hK).trans (map_one _).symm)).congr fun _ _ => by
    rw [← map_one matrixInProof_8]; rfl
theorem subringInProof_5.algebraicIndependentEqZero {X : ℕ → Matrix ρ ρ ℂ} (h : subringInProof_5 X) : subringInProof_5 fun K => trdegEqAdd (X K) := fun N hN =>
  let ⟨K₀, h0, h⟩ := h N hN
  ⟨K₀, h0, fun K p q => let ⟨Z, e⟩ := h K p q; ⟨trdegEqAdd Z, by ext; simp [e, trdegEqAdd, idealMvPolynomial, trace, Finset.mul_sum]⟩⟩
theorem xEqZero_62 (D : BaseRedAlgebraMapOnFunData Ω χ J Θ) (D' : BaseRedAlgebraMapOnFunData Ω χ' J' carrierInProof) (h : MatrixExpSymHNData Ω σ Θ carrierInProof u) {π : Matrix ι ι ℂ}
    (matrixInProof_966 : Bd fun _ => π) (h1 : π * π = π) (h2 : πᵀ * matrixInProof_8 Ω = matrixInProof_8 Ω * π) (h3 : π * matrixInProof_12 J = matrixInProof_12 J * π) :
    ∃ (π' : Matrix ι ι ℂ) (A A' : Matrix ι ι ℤ) (d : ℕ), 0 < d ∧ Aᵀ * Ω * A = ((d : ℤ) ^ 2) • Ω ∧ matrixInProof_6 A * J = J * matrixInProof_6 A ∧
      A'ᵀ * Ω * A' = ((d : ℤ) ^ 2) • Ω ∧ (∀ N, 0 < N → expSym N (u N * A) (A' * u N)) ∧
      π + π - 1 = (d : ℂ)⁻¹ • matrixInProof_8 A ∧ π' + π' - 1 = (d : ℂ)⁻¹ • matrixInProof_8 A' ∧ (Bd fun _ => π') ∧ π' * π' = π' ∧
      π'ᵀ * matrixInProof_8 Ω = matrixInProof_8 Ω * π' ∧ π' * matrixInProof_12 J' = matrixInProof_12 J' * π' ∧ (subringInProof_5 fun K => matrixInProof_8 (u K) * π - π' * matrixInProof_8 (u K)) ∧
      π'.trace = π.trace ∧ ∀ X : Matrix ι ι ℂ, (Bd fun _ => X) → (subringInProof_5 fun K => X * matrixInProof_8 (u K)) → X = 0 := by
  have b1Impl : Bd fun _ : ℕ => (1 : Matrix ι ι ℂ) := by simpa using matrixGt_17 fun _ => (1 : Matrix ι ι ℤ)
  obtain ⟨d, hd, hA⟩ := (matrixInProof_966.add matrixInProof_966).intermediateFieldGt b1Impl
  obtain ⟨A, hA⟩ := hA 0
  replace hA : matrixInProof_8 A = (d : ℂ) • (π + π - 1) := hA.symm
  have h0 : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have a1 : Aᵀ * Ω * A = ((d : ℤ) ^ 2) • Ω := injectiveMatrix_9 (by
    rw [map_mul, map_mul, matrixIdentity_75, hA, matrixIdentity_106]
    simp only [transpose_smul, transpose_sub, transpose_add, transpose_one, smul_mul_assoc, mul_smul_comm, sub_mul, add_mul,
      h2, one_mul]
    simp only [mul_sub, mul_add, mul_assoc, h1, mul_one]
    push_cast; module)
  have a2 : matrixInProof_6 A * J = J * matrixInProof_6 A := injectiveMatrix_5 (by
    simp only [map_mul, matrixIdentity_55, hA, smul_mul_assoc, mul_smul_comm, sub_mul, add_mul, mul_sub, mul_add, h3, one_mul, mul_one])
  obtain ⟨A', a3, link, a4Impl⟩ := centerInvariant D D D' D' h h hd a1 a2
  obtain ⟨w, -, hw⟩ := h.fderivIdentity D'
  have torZMod : subringInProof_5 fun K => matrixInProof_8 (u K) * matrixInProof_8 (w K) - 1 :=
    (subringGtMatrix fun K hK => (map_mul _ _ _).trans (hw K hK).2).congr fun _ _ => by rw [map_mul]
  have isUnitInProof : subringInProof_5 fun K => matrixInProof_8 (w K) * matrixInProof_8 (u K) - 1 :=
    (subringGtMatrix fun K hK => (map_mul _ _ _).trans (hw K hK).1).congr fun _ _ => by rw [map_mul]
  have can : ∀ X : Matrix ι ι ℂ, (Bd fun _ => X) → (subringInProof_5 fun K => X * matrixInProof_8 (u K)) → X = 0 := fun X a b =>
    (((b.mul (matrixGt_17 w)).intermediateFieldGt (a.mulMemToSubmodule_2 torZMod)).congr fun _ _ => by noncomm_ring).aevalIff
  have sβ := matrixIdentity_233 hd a3
  have cβ : (d : ℂ)⁻¹ • matrixInProof_8 A' * matrixInProof_12 J' = matrixInProof_12 J' * (d : ℂ)⁻¹ • matrixInProof_8 A' := by
    rw [smul_mul_assoc, mul_smul_comm, ← matrixIdentity_55, ← map_mul, ← map_mul, a4Impl]
  have hMatrixGtIdentity_2 := (matrixGt_17 fun _ => A').evalLePow hd
  have e₁ : subringInProof_5 fun K => matrixInProof_8 (u K) * (π + π - 1) - (d : ℂ)⁻¹ • matrixInProof_8 A' * matrixInProof_8 (u K) :=
    ((subIffIdentity link).evalLePow hd).congr fun K _ => by
      rw [← inv_smul_smul₀ h0 (π + π - 1), ← hA, mulMemEvalCondition, mulMemEvalCondition, smul_sub, mul_smul_comm, smul_mul_assoc]; rfl
  refine ⟨((2 : ℕ) : ℂ)⁻¹ • (1 + (d : ℂ)⁻¹ • matrixInProof_8 A'), A, A', d, hd, a1, a2, a3, link, by rw [hA, inv_smul_smul₀ h0], ?_⟩
  generalize (d : ℂ)⁻¹ • matrixInProof_8 A' = β at *
  have hMulEqSubEqZero_3 : β * β = 1 := sub_eq_zero.1 (can _ ((hMatrixGtIdentity_2.mul hMatrixGtIdentity_2).intermediateFieldGt b1Impl)
    (((hMatrixGtIdentity_2.mulMemToSubmodule_2 e₁).add (e₁.mul ((matrixInProof_966.add matrixInProof_966).intermediateFieldGt b1Impl))).existsCharZeroIsAlgClosed.congr fun K _ => by
      simp only [mul_sub, sub_mul, mul_add, add_mul, mul_assoc, h1, mul_one, one_mul]; abel))
  have hAnalyticAtIdentity_4 : βᵀ * matrixInProof_8 Ω = matrixInProof_8 Ω * β := by rw [← mul_one (βᵀ * _), ← hMulEqSubEqZero_3, ← mul_assoc, sβ]
  have hTwoPosIdentity := (b1Impl.add hMatrixGtIdentity_2).evalLePow two_pos
  have e : subringInProof_5 fun K => matrixInProof_8 (u K) * π - ((2 : ℕ) : ℂ)⁻¹ • (1 + β) * matrixInProof_8 (u K) := (e₁.evalLePow two_pos).congr fun K _ => by
    simp only [smul_mul_assoc, mul_sub, mul_add, add_mul, mul_one, one_mul, Nat.cast_ofNat]; module
  refine ⟨by simp only [Nat.cast_ofNat]; module, hTwoPosIdentity, ?_, ?_, ?_, e, ?_, can⟩
  · simp only [smul_mul_assoc, mul_smul_comm, mul_add, add_mul, mul_one, one_mul, hMulEqSubEqZero_3, Nat.cast_ofNat]; module
  · simp only [transpose_smul, transpose_add, transpose_one, smul_mul_assoc, mul_smul_comm, mul_add, add_mul, mul_one,
      one_mul, hAnalyticAtIdentity_4]
  · simp only [smul_mul_assoc, mul_smul_comm, mul_add, add_mul, mul_one, one_mul, cβ]
  · generalize ((2 : ℕ) : ℂ)⁻¹ • (1 + β) = π' at *
    have := ((((matrixInProof_966.mulMemToSubmodule_2 isUnitInProof).intermediateFieldGt (e.mul (matrixGt_17 w))).intermediateFieldGt (hTwoPosIdentity.mulMemToSubmodule_2 torZMod)).algebraicIndependentEqZero.congr (X' := fun _ => trdegEqAdd (π' - π))
      fun K _ => by
        ext
        simp only [trdegEqAdd, of_apply, mul_sub, sub_mul, trace_sub, mul_one, mul_assoc, trace_mul_comm (matrixInProof_8 (u K))]
        ring).aevalIff
    exact sub_eq_zero.1 ((trace_sub _ _).symm.trans (congrFun (congrFun this ()) ()))
theorem addIdentity_661 {R : Type} [Ring R] {p r : R} (h1 : p * p = p) (h2 : p * r * p = 0) :
    (1 - r - (1 + r) * (p + p - 1)) * ((p + p - 1) * (1 + r)) + (4 : ℕ) • ((1 - p) * r) =
      (1 - p) * ((2 : ℕ) • ((1 - r * p) * ((p + p - 1) * (1 + r))) + (4 : ℕ) • r) * (1 - p) := by
  have a1 : ∀ z, p * (p * z) = p * z := fun z => by rw [← mul_assoc, h1]
  have a2 : ∀ z, p * (r * (p * z)) = 0 := fun z => by rw [← mul_assoc, ← mul_assoc, h2, zero_mul]
  have a3 : p * (r * p) = 0 := by rw [← mul_assoc, h2]
  simp only [smul_mul_assoc, mul_smul_comm, zero_mul, mul_add, add_mul, mul_sub, sub_mul, mul_assoc, one_mul, mul_one, h1, a1, a2, a3, mul_zero]
  abel
def matrixInProof_72 {R : Type} [CommRing R] (ι : Type) [DecidableEq ι] (μ : Matrix ρ ρ R) : Matrix (ι × ρ) (ι × ρ) R :=
  Matrix.of fun p q => if p.1 = q.1 then μ q.2 p.2 else 0
omit [DecidableEq ρ] in
theorem mulEqMatrix_5 {R : Type} [CommRing R] (X : Matrix ι ρ R) (μ : Matrix ρ ρ R) : comapIffValuation_3 (X * μ) = matrixInProof_72 ι μ * comapIffValuation_3 X := by
  ext ⟨i, j⟩ k; simp [comapIffValuation_3, matrixInProof_72, mul_apply, Fintype.sum_prod_type, mul_comm]
theorem matrixIdentity_957 {R : Type} [CommRing R] (X : Matrix ι ι R) (μ : Matrix ρ ρ R) : matrixInProof_72 ι μ * valuationLePow ρ X = valuationLePow ρ X * matrixInProof_72 ι μ := by
  ext ⟨i, j⟩ ⟨k, l⟩; simp [valuationLePow, matrixInProof_72, mul_apply, Fintype.sum_prod_type, blockDiagonal_apply, mul_comm]
omit [DecidableEq ι] in
theorem mulIdentity_131 {R : Type} [CommRing R] (X : Matrix ι ι R) (Y : Matrix ι ρ R) : valuationLePow ρ X * comapIffValuation_3 Y = comapIffValuation_3 (X * Y) := by
  ext ⟨i, j⟩ k; simp [valuationLePow, comapIffValuation_3, mul_apply, Fintype.sum_prod_type, blockDiagonal_apply]
omit [DecidableEq ι] [DecidableEq ρ] in
theorem traceIdentity_9 {R : Type} [CommRing R] (X Y : Matrix ι ρ R) : (comapIffValuation_3 X)ᵀ * comapIffValuation_3 Y = trdegEqAdd (Xᵀ * Y) := by
  ext; simp [comapIffValuation_3, trdegEqAdd, mul_apply, trace, Fintype.sum_prod_type_right]
theorem existsMatrixMatrix_3 (D : BaseRedAlgebraMapOnFunData Ω χ J Θ) (D' : BaseRedAlgebraMapOnFunData Ω χ' J' carrierInProof) (S : MatrixValFromBlocksData Ω σ Θ carrierInProof u κ) (l : SubmoduleValuationConditionCondition Ω σ Θ carrierInProof u κ v v' s s' B C)
    (zMod_7 : subringInProof_28 v) (subringInProof_510 : subringInProof_28 v') {π : Matrix (ι × ρ) (ι × ρ) ℂ} (matrixInProof_966 : Bd fun _ => π) (h1 : π * π = π)
    (h2 : πᵀ * valuationLePow ρ (matrixInProof_8 Ω) = valuationLePow ρ (matrixInProof_8 Ω) * π) (h3 : π * valuationLePow ρ (matrixInProof_12 J) = valuationLePow ρ (matrixInProof_12 J) * π) (h4 : π * comapIffValuation_3 v = comapIffValuation_3 v) :
    ∃ (π' : Matrix (ι × ρ) (ι × ρ) ℂ) (b₀ : Matrix ι ρ ℂ), (Bd fun _ => π') ∧ (Bd fun _ => b₀) ∧ π' * π' = π' ∧
      π'ᵀ * valuationLePow ρ (matrixInProof_8 Ω) = valuationLePow ρ (matrixInProof_8 Ω) * π' ∧ π' * valuationLePow ρ (matrixInProof_12 J') = valuationLePow ρ (matrixInProof_12 J') * π' ∧
      (subringInProof_5 fun K => valuationLePow ρ (matrixInProof_8 (u K)) * π - π' * valuationLePow ρ (matrixInProof_8 (u K))) ∧ π'.trace = π.trace ∧ comapIffValuation_3 b₀ = (1 - π') * comapIffValuation_3 v' ∧
      (subringInProof_5 fun K => comapIffValuation_3 b₀ - (1 - π') * comapIffValuation_3 (idealMvPolynomial (B K))) ∧ ∀ μ : Matrix ρ ρ ℤ, μ.IsSymm → π * matrixInProof_72 ι (idealMvPolynomial μ) * π = 0 →
        (s * idealMvPolynomial μ).trace = 0 → π' * matrixInProof_72 ι (idealMvPolynomial μ) * π' = 0 ∧
          subringInProof_5 fun K => trdegEqAdd ((s' - idealMvPolynomial (C K) + b₀ᵀ * matrixInProof_8 Ω * (v' - idealMvPolynomial (B K))) * idealMvPolynomial μ) := by
  obtain ⟨π', A, A', d, hd, a1, a2, a3, link, hγ, hβ, hTwoPosIdentity, p1, p2, p3Impl, e, primrecGtPair, can⟩ :=
    xEqZero_62 D.pow D'.pow S.h.pow matrixInProof_966 h1 (by rwa [matrixIdentity_449]) (by rwa [matrixIdentity_463])
  simp only [matrixIdentity_449, matrixIdentity_463] at p2 p3Impl e can
  choose! k hk using fun K (hK : 0 < K) => existsNeZeroNe σ hK
  have b0Impl : ∀ {a b : Type}, Bd fun _ : ℕ => (0 : Matrix a b ℂ) := ⟨1, one_pos, fun _ => ⟨0, by ext; simp [idealMvPolynomial]⟩⟩
  have b1Impl : Bd fun _ : ℕ => (1 : Matrix (ι × ρ) (ι × ρ) ℂ) := by simpa using matrixGt_17 fun _ => (1 : Matrix (ι × ρ) _ ℤ)
  have m1 : idealMvPolynomial (1 : Matrix ρ ρ ℤ) = 1 := map_one matrixInProof_8
  have vp : ∀ (X : Matrix ι ρ ℂ) (μ : Matrix ρ ρ ℤ), comapIffValuation_3 (X * idealMvPolynomial (1 + μ)) = (1 + matrixInProof_72 ι (idealMvPolynomial μ)) * comapIffValuation_3 X := fun X μ => by
    rw [addIdentity_530, m1, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, ← mulEqMatrix_5]; rfl
  have zModMatrix : ∀ (X : Matrix ι ρ ℂ) (μ : Matrix ρ ρ ℤ), comapIffValuation_3 (X * idealMvPolynomial (1 - μ)) = (1 - matrixInProof_72 ι (idealMvPolynomial μ)) * comapIffValuation_3 X := fun X μ => by
    rw [subIdentity_119, m1, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, ← mulEqMatrix_5]; rfl
  have tr : ∀ (X : Matrix ρ ρ ℂ) (μ : Matrix ρ ρ ℤ), μ.IsSymm → trdegEqAdd ((idealMvPolynomial (1 + μ))ᵀ * X * idealMvPolynomial (1 + μ)) =
      trdegEqAdd ((idealMvPolynomial (1 - μ))ᵀ * X * idealMvPolynomial (1 - μ)) + (4 : ℂ) • trdegEqAdd (X * idealMvPolynomial μ) := fun X μ h => by
    ext
    simp only [← subringEq, transpose_add, transpose_sub, transpose_one, h.eq, addIdentity_530, subIdentity_119, m1, trdegEqAdd, of_apply, add_mul,
      mul_add, sub_mul, mul_sub, one_mul, mul_one, trace_add, trace_sub, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      trace_mul_comm (idealMvPolynomial μ) X]
    ring
  have zMod_10 : ∀ {X : Matrix ι ρ ℂ} (μ : Matrix ρ ρ ℤ), subringInProof_28 X → subringInProof_28 (comapIffValuation_3 (X * idealMvPolynomial μ)) := fun μ h p _ => by
    simp [comapIffValuation_3, mul_apply, idealMvPolynomial, h _]
  have main := fun (μ : Matrix ρ ρ ℤ) (hμ : μ.IsSymm) (h5 : π * matrixInProof_72 ι (idealMvPolynomial μ) * π = 0) (h6Impl : (s * idealMvPolynomial μ).trace = 0) =>
    traceLeR D.pow D.pow D'.pow D'.pow S.h.pow S.h.pow S.v.pow S.v.pow S.colSubmonoidGt hd a1 a2 a3 link hγ hβ (zMod_10 _ subringInProof_510) (zMod_10 _ zMod_7)
      (zMod_10 _ subringInProof_510) b0Impl b0Impl (by
        rw [vp, zModMatrix, add_zero, ← h4, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
        congr 1
        simp only [mul_add, add_mul, sub_mul, mul_one, one_mul, h1, h5]; abel)
      (fun m => by
        rw [tr s μ hμ, show trdegEqAdd (s * idealMvPolynomial μ) = 0 by ext; exact h6Impl]; simp) hk (l.pull (1 + μ)).pow (l.pull (1 - μ)).pow
      fun _ => rfl
  have tendstoGtAtTop : matrixInProof_72 ι (idealMvPolynomial (0 : Matrix ρ ρ ℤ)) = 0 := by ext; simp [matrixInProof_72, idealMvPolynomial]
  have toSubmoduleInProof : ∀ (X : Matrix ι ρ ℤ) (μ : Matrix ρ ρ ℤ), idealMvPolynomial (comapIffValuation_3 (X * μ)) = comapIffValuation_3 (idealMvPolynomial X * idealMvPolynomial μ) := fun X μ => by rw [← mulMemEvalCondition]; rfl
  have ε : subringInProof_5 fun K => (1 - π') * comapIffValuation_3 v' - (1 - π') * comapIffValuation_3 (idealMvPolynomial (B K)) :=
    ((main 0 isSymm_zero (by simp [tendstoGtAtTop]) (by simp [idealMvPolynomial])).1.evalLePow two_pos).congr fun K _ => by
      simp only [m1, Matrix.mul_one, show idealMvPolynomial (comapIffValuation_3 (B K)) = comapIffValuation_3 (idealMvPolynomial (B K)) from rfl, add_zero, sub_zero, Matrix.one_mul, Matrix.mul_zero, Matrix.sub_mul, Matrix.add_mul,
        Nat.cast_ofNat]
      module
  have bbImpl := aGt_2 ε ((b1Impl.intermediateFieldGt hTwoPosIdentity).mul (onePosAddIdentityGt fun K => comapIffValuation_3 (B K)))
  obtain ⟨b₀, hb⟩ : ∃ b₀, comapIffValuation_3 b₀ = (1 - π') * comapIffValuation_3 v' := ⟨Matrix.of fun i j => ((1 - π') * comapIffValuation_3 v' : Matrix _ Unit ℂ) (i, j) (), rfl⟩
  refine ⟨π', b₀, hTwoPosIdentity, (hb ▸ bbImpl).smImpl (fun i j => (i, j)) fun _ _ => (), p1, p2, p3Impl, e, primrecGtPair, hb, hb ▸ ε,
    fun μ hμ h5 h6Impl => ?_⟩
  have hAckBound : Bd fun _ : ℕ => matrixInProof_72 ι (idealMvPolynomial μ) := ⟨1, one_pos, fun _ => ⟨matrixInProof_72 ι μ, by ext; simp [matrixInProof_72, idealMvPolynomial]⟩⟩
  have q : π' * matrixInProof_72 ι (idealMvPolynomial μ) * π' = 0 := can _ ((hTwoPosIdentity.mul hAckBound).mul hTwoPosIdentity)
    ((((e.mul hAckBound).mul matrixInProof_966).add ((hTwoPosIdentity.mul hAckBound).mulMemToSubmodule_2 e)).existsCharZeroIsAlgClosed.congr fun K _ => by
      rw [sub_mul, sub_mul, mul_assoc _ π, mul_assoc _ _ π, h5, mul_assoc π' (valuationLePow _ _), ← matrixIdentity_957]
      noncomm_ring)
  have constantSizeCInProof : (matrixInProof_72 ι (idealMvPolynomial μ))ᵀ * valuationLePow ρ (matrixInProof_8 Ω) = valuationLePow ρ (matrixInProof_8 Ω) * matrixInProof_72 ι (idealMvPolynomial μ) := by
    rw [← matrixIdentity_957]; congr 1; ext p q; simp [matrixInProof_72, idealMvPolynomial, eq_comm, hμ.apply p.2 q.2]
  have subInProof_39 : Bd fun _ : ℕ => valuationLePow ρ (matrixInProof_8 Ω) := by simpa only [matrixIdentity_449] using matrixGt_17 fun _ => valuationLePow ρ Ω
  have bN := ((b1Impl.intermediateFieldGt (hAckBound.mul hTwoPosIdentity)).mul (((hTwoPosIdentity.add hTwoPosIdentity).intermediateFieldGt b1Impl).mul (b1Impl.add hAckBound))).natAbsInProof_5 fun _ => 2
  have hEvalEqAeval := ((main μ hμ h5 h6Impl).2.evalLePow two_pos).congr (X' := fun K => _) fun K _ =>
    (show ∀ X : Matrix Unit Unit ℂ, X = ((2 : ℕ) : ℂ)⁻¹ • (X + Xᵀ) from fun X => by ext; simp; ring) _
  refine ⟨q, (((((bbImpl.T.mul subInProof_39).mul (bN.add (hAckBound.natAbsInProof_5 fun _ => 4))).mulMemToSubmodule_2 ε).intermediateFieldGt hEvalEqAeval).evalLePow four_pos).congr fun K _ => ?_⟩
  have mvPolynomialInProof_7 : ∀ ν : Matrix ρ ρ ℤ, idealMvPolynomial (trdegEqAdd (νᵀ * C K * ν)) = trdegEqAdd ((idealMvPolynomial ν)ᵀ * idealMvPolynomial (C K) * idealMvPolynomial ν) := fun ν => by
    rw [← subringEq, ← mulMemEvalCondition, ← mulMemEvalCondition]; ext; simp [trdegEqAdd, idealMvPolynomial, trace]
  have t1 : trdegEqAdd ((s' - idealMvPolynomial (C K) + b₀ᵀ * matrixInProof_8 Ω * (v' - idealMvPolynomial (B K))) * idealMvPolynomial μ) = trdegEqAdd (s' * idealMvPolynomial μ) - trdegEqAdd (idealMvPolynomial (C K) * idealMvPolynomial μ) +
      (comapIffValuation_3 b₀)ᵀ * valuationLePow ρ (matrixInProof_8 Ω) * matrixInProof_72 ι (idealMvPolynomial μ) * (comapIffValuation_3 v' - comapIffValuation_3 (idealMvPolynomial (B K))) := by
    rw [Matrix.mul_assoc (_ * _) (matrixInProof_72 _ _), show comapIffValuation_3 v' - comapIffValuation_3 (idealMvPolynomial (B K)) = comapIffValuation_3 (v' - idealMvPolynomial (B K)) from rfl, ← mulEqMatrix_5,
      Matrix.mul_assoc (comapIffValuation_3 b₀)ᵀ, mulIdentity_131, traceIdentity_9]
    ext; simp [trdegEqAdd, add_mul, sub_mul, Matrix.mul_assoc]
  rw [t1, hb, toSubmoduleInProof, toSubmoduleInProof, vp, vp, zModMatrix, mvPolynomialInProof_7, mvPolynomialInProof_7, tr _ _ hμ, tr _ _ hμ, matrixIdentity_449, ← Matrix.mul_sub, ← Matrix.mul_sub]
  have t2 := addIdentity_661 p1 q
  generalize matrixInProof_72 ι (idealMvPolynomial μ) = r at *
  generalize valuationLePow ρ (matrixInProof_8 Ω) = O at *
  generalize comapIffValuation_3 v' - comapIffValuation_3 (idealMvPolynomial (B K)) = W
  have c1 : ((1 - π') * comapIffValuation_3 v')ᵀ * O = (comapIffValuation_3 v')ᵀ * O * (1 - π') := by
    simp only [transpose_mul, transpose_sub, transpose_one, Matrix.mul_assoc, sub_mul, mul_sub, p2, one_mul, mul_one]
  have c2 : ((1 - r) * comapIffValuation_3 v' - (π' + π' - 1) * ((1 + r) * comapIffValuation_3 v'))ᵀ * O =
      (comapIffValuation_3 v')ᵀ * O * (1 - r - (1 + r) * (π' + π' - 1)) := by
    have hMulEqMulAssoc_4 : ∀ z : Matrix _ (ι × ρ) ℂ, rᵀ * (O * z) = O * (r * z) := fun z => by rw [← mul_assoc, constantSizeCInProof, mul_assoc]
    rw [← Matrix.mul_assoc (_ - 1), ← Matrix.sub_mul, transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc]
    congr 1
    simp only [transpose_mul, transpose_sub, transpose_add, transpose_one, mul_assoc, sub_mul, mul_sub, add_mul, mul_add,
      p2, constantSizeCInProof, hMulEqMulAssoc_4, one_mul, mul_one]
    abel
  have t3Impl := congrArg (fun z => (comapIffValuation_3 v')ᵀ * O * z * W) t2
  rw [c1, c2]
  generalize π' + π' - 1 = β at *
  generalize 1 + r = r₁ at *
  generalize 1 - r - r₁ * β = a at *
  generalize 1 - π' = n at *
  generalize 1 - r * π' = z at *
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_zero,
    Nat.cast_ofNat, Int.cast_ofNat] at t3Impl ⊢
  linear_combination (norm := module) (1 / 4 : ℂ) • t3Impl

end SiegelModularVarieties.ThetaGaloisAction
