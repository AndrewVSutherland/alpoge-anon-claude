import P.InvariantKernelsAndNorms.FixedLocusForms.FromBlocksFromBlocksMultiply
import P.InvariantKernelsAndNorms.FixedLocusForms.EvalAlgHomNoZeroDivisors

set_option autoImplicit false
noncomputable section
namespace PureShimura.FixedLocusForms.hMap_24
open Matrix SiegelModularVarieties TraceFormEmbeddings
open W (aevalIff_2 matrixInProof_6 subgroupInProof_4 subgroupRingAut Pair DenMatrixCondition)
open InvariantKernel (traceLeMul TrdegOverCondition instValuationSubringMax submonoidInProof_4 submonoidEnd_2 rangeInclusion DetToRCondition SubmoduleLiftCondition isAlgebraicIff)
variable {m g g' X Y B : ℕ} {D : Dt} {ρ : Fin D.n → FlipCondition m ℚ} {ψ a e' e₂ : FlipCondition m ℚ} {z : FlipCondition m ℝ} {t : Fin 2 → FlipCondition D.n ℚ} {e : Fin 2 → FlipCondition m ℚ}
  {x x' y : MatrixMvPolynomialCondition D.n ℝ} {q : ℚ} {i : Fin 2} {l l' : FlipCondition D.n ℚ} {S T : Matrix (idealMvPowerSeries_2 g) (Fin m ⊕ idealMvPowerSeries_2 g') ℚ}
  {S' T' : Matrix (Fin m ⊕ idealMvPowerSeries_2 g') (idealMvPowerSeries_2 g) ℚ} {σ : Pt g'} {h k : FlipCondition D.n ℝ}
variable (R : subsemiringMvPolynomial ρ ψ a z y t e X q) (V : subringInProof ρ ψ a e' z e y q i l) (F : repEqZero ψ e' S S') (hσ : σ ∈ pNeEval g')
include R
theorem aevalIdentity_132 {A : FlipCondition m ℝ} (u : A * matrixInProof_6 a = matrixInProof_6 a * A) (v : ∀ x, A * elimCard_3 ρ x = elimCard_3 ρ (k *ᵥ x) * A) (w : subringInProof_7 ρ ψ a h (e i) e')
    (w' : subringInProof_7 ρ ψ a (k * h) (e i) e₂) : matrixInProof_6 e₂ * A = A * matrixInProof_6 e' := by
  have p := R.pair.1
  obtain ⟨A₁, a1, b1Impl⟩ := w
  obtain ⟨A₂, a2, b2Impl⟩ := w'
  have i2Impl := (mulEqDet p a2).2.1
  obtain ⟨c, hc⟩ : ∃ c, A₂ * c = A * A₁ := ⟨A₂⁻¹ * (A * A₁), by rw [← mul_assoc, i2Impl, one_mul]⟩
  have U := IsUnit.of_mul_eq_one _ i2Impl
  have := mulIdentity_34 ((matrixIdentity_125 _ _).symm.trans ((congrArg matrixInProof_6 (p.inv i).2.2.2.2.2.1.symm).trans (matrixIdentity_125 _ _))) (aMemAdjoin (A := c) R.hcAnd
    (U.mul_left_cancel (by rw [← mul_assoc, hc, mul_assoc, a1.2.1, ← mul_assoc, u, ← mul_assoc, a2.2.1, mul_assoc, mul_assoc, hc]))
    fun x => U.mul_left_cancel (by
      rw [← mul_assoc, hc, mul_assoc, a1.2.2, ← mul_assoc, v, ← mul_assoc, a2.2.2, mul_assoc, mul_assoc, hc, mulVec_mulVec]))
  exact (IsUnit.of_mul_eq_one _ (mulEqDet p a1).2.1).mul_right_cancel (by
    rw [mul_assoc, ← hc, ← mul_assoc, b2Impl, mul_assoc, this, ← mul_assoc, hc, mul_assoc, mul_assoc, b1Impl])
include V F hσ
theorem gam (V' : subringInProof ρ ψ a e₂ z e y q i l') (F' : repEqZero ψ e₂ T T') (hx : x ∈ subgroupRingAut D (matrixInProof_6 l)) (hx' : k *ᵥ x ∈ subgroupRingAut D (matrixInProof_6 l')) (d : TrdegOverCondition Y T)
    (d' : TrdegOverCondition Y S') (b : TrdegOverCondition Y e') {A : FlipCondition m ℤ} (o : A.det ≠ 0) (s : (ψ⁻¹ * (zeroLocusGt A)ᵀ * ψ * zeroLocusGt A).trace + (g' + g' : ℕ) ≤ Y)
    (u : zeroLocusGt A * a = a * zeroLocusGt A) (v : ∀ x, matrixInProof_6 (zeroLocusGt A) * elimCard_3 ρ x = elimCard_3 ρ (k *ᵥ x) * matrixInProof_6 (zeroLocusGt A)) (w : subringInProof_7 ρ ψ a h (e i) e')
    (w' : subringInProof_7 ρ ψ a (k * h) (e i) e₂) (hB : (Y + 2) ^ 3 ≤ B) : ∃ φ, DetToRCondition B (aevalIdentity_46 ρ z S S' σ x) (aevalIdentity_46 ρ z T T' σ (k *ᵥ x)) φ := by
  have p := R.pair.1
  have onePointSubfield : TrdegOverCondition 1 (zeroLocusGt A) := valuationIffMul.2 ⟨1, one_pos, le_rfl, by rw [Nat.cast_one, one_smul]; exact zzImpl A⟩
  replace o : IsUnit (zeroLocusGt A).det := ((Int.cast_det A).symm.trans_ne (Int.cast_ne_zero.2 o)).isUnit
  generalize zeroLocusGt A = A at *
  replace u := (matrixIdentity_125 _ _).symm.trans ((congrArg matrixInProof_6 u).trans (matrixIdentity_125 _ _))
  have c : e₂ * A = A * e' := injectiveMatrix_7 ((matrixIdentity_125 _ _).trans ((aevalIdentity_132 R u v w w').trans (matrixIdentity_125 _ _).symm))
  have j : matrixInProof_6 A * Jy ρ z x = Jy ρ z (k *ᵥ x) * matrixInProof_6 A := by
    simp only [Jy, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, v, mulIdentity_34 u p.cm.2.2.2.2.2.1]
  have evalFderiv : castAddInProof_2 ψ A (ψ⁻¹ * Aᵀ * ψ) := by rw [castAddInProof_2, mul_assoc, mul_nonsing_inv_cancel_left _ _ p.cm.2.1.isUnit]
  have polynomialEqMvPolynomial := (V.mv x hx).2.2.1
  have tr := zMemRange (psImpl R hx.1) (psImpl R hx'.1) (mulIdentity_630 j) evalFderiv.r ((matrixIdentity_125 _ _).symm.trans (congrArg matrixInProof_6 V.id.1)) V.id.2.1.r
    (polynomialEqMvPolynomial.smul_right _).exp_right
  rw [← matrixIdentity_125, ← matrixIdentity_125, matrixEqTrace_10, matrixEqTrace_10, Rat.cast_le] at tr
  refine ⟨_, matrixIdentity_177 R V F hσ V' F' hσ hx hx' d d' (φ := fromBlocks (A * e') 0 0 1) (φ' := fromBlocks A⁻¹ 0 0 1)
    (fromBlocksInProof_4 (one_mul Y ▸ mulEqAdd_9 onePointSubfield b) z1Impl) (by simp [fromBlocks_multiply, nonsing_inv_mul_cancel_left _ _ o])
    (by simp [fromBlocks_multiply, ← c, ← mul_assoc, V'.id.1]) (by simp [fromBlocks_multiply, mul_assoc, V.id.1]) ?_
    ((evalFderiv.mul V.id.2.1).fromBlocksIdentity castAddInProof_2.ackMembership) (le_trans ?_ ((add_le_add_left tr _).trans s)) hB⟩
  · rw [show fderivEqZero (fromBlocks (A * e') 0 0 (1 : matrixSymplecticGroup g' ℚ)) = fromBlocks (matrixInProof_6 (A * e')) 0 0 1 by simp [fromBlocks_map, matrixInProof_6], matrixIdentity_125]
    simp [fromBlocks_multiply, mul_assoc, polynomialEqMvPolynomial.eq, ← mul_assoc (matrixInProof_6 A), j]
  · rw [fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, mul_one, fromBlocksEqTrace, trace_one, Fintype.card_sum, Fintype.card_fin]
    rw [mul_assoc e', trace_mul_comm e', mul_assoc, mul_assoc A, V.id.1, ← mul_assoc]
theorem totalDegreeEqAeval_2 (d : TrdegOverCondition Y S) (d' : TrdegOverCondition Y S') {A : Set (MatrixMvPolynomialCondition D.n ℝ)} (hA : A ⊆ subgroupRingAut D (matrixInProof_6 l)) {d₀ : ℕ} (d0 : 0 < d₀)
    (mvPolynomialBound_2 : ∀ (N : ℕ) (G : FlipCondition m ℤ), 0 < N → ∀ x ∈ A, ∀ x' ∈ A, expSym (d₀ * N) G 1 → (zeroLocusGt G)ᵀ * ψ * zeroLocusGt G = ψ → zeroLocusGt G * (1 - e') = 1 - e' →
      matrixInProof_6 (zeroLocusGt G) * (Jy ρ z x * matrixInProof_6 e') = Jy ρ z x' * matrixInProof_6 e' * matrixInProof_6 (zeroLocusGt G) → ∃ γ ∈ D.subMembership N, isAlgebraicIff γ * l = l * isAlgebraicIff γ ∧ PureShimura.arithmeticAction γ '' A = A ∧
        PureShimura.arithmeticAction γ x = x' ∧ ∀ y, aevalIff_2 l y = y → matrixInProof_6 (zeroLocusGt G) * (Jy ρ z y * matrixInProof_6 e') = Jy ρ z (PureShimura.arithmeticAction γ y) * matrixInProof_6 e' * matrixInProof_6 (zeroLocusGt G)) :
    ∃ d ≤ d₀ * (Y * Y) * (8 * g' + 1), SubmoduleLiftCondition D l (aevalIdentity_46 ρ z S S' σ) D.subMembership A d := by
  obtain ⟨n, n0, n1, n2Impl, toNNRealSubmodule⟩ := existsMatrix_15 d d'
  refine ⟨d₀ * n * (8 * g' + 1), by gcongr, by positivity, fun N inlInr_2 _ x hx x' hx' δ cg w => ?_⟩
  have G : repEqZero (matrixInProof_6 ψ) (matrixInProof_6 e') (fderivEqZero S) (fderivEqZero S') := F.map (Rat.castHom ℝ)
  have ok := fun {y} => aevalIdentityIdentity_80 (x := y) R V F hσ
  have ac : ∀ τ ∈ pNeEval g, SiegelModularVarieties.arithmeticActionImpl δ.1 τ ∈ pNeEval g ∧ fderivEqZero (zeroLocusGt δ.1) * ofRealIdentity τ = ofRealIdentity (SiegelModularVarieties.arithmeticActionImpl δ.1 τ) * fderivEqZero (zeroLocusGt δ.1) := fun τ h =>
    (show ThetaGaloisAction.matrixInProof_6 δ.1 = fderivEqZero (zeroLocusGt δ.1) from Matrix.ext fun _ _ => (Rat.cast_intCast _).symm) ▸ ThetaGaloisAction.arithmeticActionIdentity_16 zmultiplesInProof δ h
  have c1 := (ac _ (ok (hA hx)).1).2
  rw [← w] at c1
  choose K hK using cg
  have eK : zeroLocusGt δ.1 - 1 = ((d₀ * N * (8 * g' + 1) : ℕ) : ℚ) • (n : ℚ) • zeroLocusGt (of K) := Matrix.ext fun a b => by
    have := congrArg (Int.cast : ℤ → ℚ) (hK a b)
    simp only [Matrix.sub_apply, Matrix.smul_apply, one_apply, map_apply, of_apply, smul_eq_mul, eq_intCast] at this ⊢
    push_cast at this ⊢
    rw [this]; ring
  have sp : (zeroLocusGt δ.1)ᵀ * J (Fin g) ℚ * zeroLocusGt δ.1 = J (Fin g) ℚ := by
    rw [← map_J _ (Int.castRingHom ℚ), ← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, SymplecticGroup.mem_iff'.1 δ.2]
  have lieLeNorm : zeroLocusGt δ.1 * zeroLocusGt δ⁻¹.1 = 1 := Matrix.map_mul.symm.trans (by
    rw [show δ.1 * δ⁻¹.1 = 1 from congrArg Subtype.val (mul_inv_cancel δ), Matrix.map_one _ (map_zero _) (map_one _)])
  generalize zeroLocusGt δ⁻¹.1 = Δ' at lieLeNorm
  generalize zeroLocusGt δ.1 = Δ at *
  have evalFderiv : castAddInProof_2 (J (Fin g) ℚ) Δ Δ' := by rw [castAddInProof_2, ← congrArg (· * Δ') sp, mul_assoc, lieLeNorm, mul_one]
  obtain ⟨ε, hε⟩ : ∃ ε, ε = polynomialMvPolynomial S S' (0, 1) := ⟨_, rfl⟩
  have ae : castAddInProof_2 (J (Fin g) ℚ) ε ε := hε ▸ F.countableLeIntermediateField F (castAddInProof_2.fromBlocksIdentity (M := 0) (M' := 0) (by simp [castAddInProof_2]) castAddInProof_2.ackMembership)
  have mapMulMulNeZeroEq : (ε * ε).trace = 2 * g' := by rw [hε, mulEqAdd_24 F, traceIdentity_38 F]; simp [two_mul]
  have subringInProof_18 : Z ((n : ℚ) • ε) := hε ▸ n2Impl _ (Z.fromBlocksIdentity (fun _ _ => zero_mem _) z1Impl)
  have ce : ∀ y ∈ A, ∀ y' ∈ A, fderivEqZero ε * ofRealIdentity (aevalIdentity_46 ρ z S S' σ y) = ofRealIdentity (aevalIdentity_46 ρ z S S' σ y') * fderivEqZero ε := fun y u y' v => by
    rw [(ok (hA u)).2, (ok (hA v)).2, hε, fderivEqZero, mapSubMapZeroEq, mulEqAdd_24 G, mulEqAdd_24 G, Matrix.map_zero _ (map_zero _),
      Matrix.map_one _ (map_zero _) (map_one _), zero_mul, zero_mul, mul_zero, one_mul, mul_one]
  have lt : 4 * (2 * g' : ℚ) < ((d₀ * N * (8 * g' + 1) : ℕ) : ℚ) ^ 2 := by
    have : 8 * g' + 1 ≤ d₀ * N * (8 * g' + 1) := Nat.le_mul_of_pos_left _ (by positivity)
    exact_mod_cast (by nlinarith : 4 * (2 * g') < (d₀ * N * (8 * g' + 1)) ^ 2)
  have e1 : Δ * ε = ε := small (ok (hA hx)).1 (ok (hA hx')).1 (by
      rw [fderivEqZero, Matrix.map_mul, mul_assoc, ce x hx x hx, ← mul_assoc, c1, mul_assoc]) (ce x hx x' hx')
    (by rw [← sub_one_mul, eK, smul_mul_assoc, smul_mul_assoc, ← mul_smul_comm]) ((zzImpl _).mul subringInProof_18) (by
      rw [traceIdentity_10 (evalFderiv.mul ae), mul_assoc, ← mul_assoc Δ', mul_eq_one_comm.1 lieLeNorm, one_mul, mapMulMulNeZeroEq]) (by rw [traceIdentity_10 ae, mapMulMulNeZeroEq]) lt
  have e2 : ε * Δ = ε := small (ok (hA hx)).1 (ok (hA hx')).1 (by
      rw [fderivEqZero, Matrix.map_mul, mul_assoc, c1, ← mul_assoc, ce x' hx' x' hx', mul_assoc]) (ce x hx x' hx')
    (by rw [← mul_sub_one, eK, mul_smul_comm, mul_smul_comm, ← smul_mul_assoc]) (subringInProof_18.mul (zzImpl _)) (by
      rw [traceIdentity_10 (ae.mul evalFderiv), ← mul_assoc, trace_mul_comm, ← mul_assoc, ← mul_assoc, lieLeNorm, one_mul, mapMulMulNeZeroEq]) (by rw [traceIdentity_10 ae, mapMulMulNeZeroEq]) lt
  obtain ⟨g₀, b, c, f, hg⟩ : ∃ g₀ b c f, S' * Δ * S = fromBlocks g₀ b c f := ⟨_, _, _, _, (fromBlocks_toBlocks _).symm⟩
  have s1 : ε * S = S * fromBlocks (0 : FlipCondition m ℚ) 0 0 (1 : matrixSymplecticGroup g' ℚ) := by
    rw [hε, inrIdentity_2, Matrix.mul_assoc, F.e, Matrix.mul_assoc]; simp [fromBlocks_multiply]
  have s2 : S' * ε = fromBlocks (0 : FlipCondition m ℚ) 0 0 (1 : matrixSymplecticGroup g' ℚ) * S' := by
    rw [hε, inrIdentity_2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, F.e]; simp [fromBlocks_multiply]
  have f1 : fromBlocks g₀ b c f * fromBlocks (0 : FlipCondition m ℚ) 0 0 (1 : matrixSymplecticGroup g' ℚ) = fromBlocks e' 0 0 1 * fromBlocks (0 : FlipCondition m ℚ) 0 0 (1 : matrixSymplecticGroup g' ℚ) := by
    rw [← hg, ← F.e, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, ← s1, ← Matrix.mul_assoc Δ, e1]
  have f2 : fromBlocks (0 : FlipCondition m ℚ) 0 0 (1 : matrixSymplecticGroup g' ℚ) * fromBlocks g₀ b c f = fromBlocks (0 : FlipCondition m ℚ) 0 0 (1 : matrixSymplecticGroup g' ℚ) * fromBlocks e' 0 0 1 := by
    rw [← hg, ← F.e, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← s2, Matrix.mul_assoc S' ε, e2]
  have f3Impl : fromBlocks g₀ b c f * fromBlocks e' 0 0 1 = fromBlocks g₀ b c f := by rw [← hg, Matrix.mul_assoc, F.submatrixIdentity]
  have f4 : fromBlocks e' 0 0 1 * fromBlocks g₀ b c f = fromBlocks g₀ b c f := by
    rw [← hg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, F.r]
  have f5 : (fromBlocks g₀ b c f)ᵀ * fromBlocks ψ 0 0 (-J (Fin g') ℚ) * fromBlocks g₀ b c f =
      fromBlocks ψ 0 0 (-J (Fin g') ℚ) * fromBlocks e' 0 0 1 := by
    rw [← hg, ← F.e, transpose_mul, transpose_mul, Matrix.mul_assoc Sᵀ, Matrix.mul_assoc Δᵀ, F.a, ← Matrix.mul_assoc _ S',
      ← neg_neg (_ * S'), ← F.b, ← congrArg (fun M => -(Sᵀ * M) * S) sp]
    simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, ← Matrix.mul_assoc S S', F.i, Matrix.one_mul]
  have pairIdentity_2 : Δ = S * fromBlocks g₀ b c f * S' := by
    rw [← hg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, F.i, Matrix.one_mul, Matrix.mul_assoc, F.i, Matrix.mul_one]
  obtain ⟨K₁, k1Impl⟩ := Z.ex (A := ((n : ℚ) • (S' * zeroLocusGt (of K) * S)).toBlocks₁₁) fun a b => toNNRealSubmodule _ (zzImpl _) _ _
  have valueEqZero_24 : zeroLocusGt (1 + (d₀ * N * (8 * g' + 1)) • K₁) = g₀ + (1 - e') := by
    have := congrArg (fun M => (S' * M * S).toBlocks₁₁) eK
    simp only [Matrix.mul_sub, Matrix.sub_mul, hg, Matrix.mul_one, F.e, Matrix.mul_smul, Matrix.smul_mul] at this
    rw [add_sub_left_comm, show g₀ - e' = ((d₀ * N * (8 * g' + 1) : ℕ) : ℚ) • zeroLocusGt K₁ from k1Impl ▸ this, Nat.cast_smul_eq_nsmul]
    exact (map_add (Int.castRingHom ℚ).mapMatrix _ _).trans (by rw [map_one, map_nsmul]; rfl)
  simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one, Matrix.one_mul,
    fromBlocks_inj] at f1 f2 f3Impl f4
  obtain ⟨-, rfl, -, rfl⟩ := f1
  obtain ⟨-, -, rfl, -⟩ := f2
  replace f5 : g₀ᵀ * ψ * g₀ = ψ * e' := by simpa [fromBlocks_multiply, fromBlocks_transpose] using f5
  have eeImpl := V.id.1
  have g1 : matrixInProof_6 g₀ * matrixInProof_6 e' = matrixInProof_6 g₀ := (matrixIdentity_125 _ _).symm.trans (congrArg matrixInProof_6 f3Impl.1)
  have g2 : matrixInProof_6 e' * matrixInProof_6 g₀ = matrixInProof_6 g₀ := (matrixIdentity_125 _ _).symm.trans (congrArg matrixInProof_6 f4.1)
  have eq : ∀ y ∈ subgroupRingAut D (matrixInProof_6 l), ∀ y' ∈ subgroupRingAut D (matrixInProof_6 l), fderivEqZero Δ * ofRealIdentity (aevalIdentity_46 ρ z S S' σ y) = ofRealIdentity (aevalIdentity_46 ρ z S S' σ y') * fderivEqZero Δ ↔
      matrixInProof_6 (g₀ + (1 - e')) * (Jy ρ z y * matrixInProof_6 e') = Jy ρ z y' * matrixInProof_6 e' * matrixInProof_6 (g₀ + (1 - e')) := fun y u y' v => by
    have c := (V.mv y u).2.2.1.eq
    rw [(ok u).2, (ok v).2, pairIdentity_2, ← inrIdentity_2, fderivEqZero, mapSubMapZeroEq, mulEqAdd_24 G, mulEqAdd_24 G, Matrix.map_one _ (map_zero _) (map_one _), one_mul, mul_one,
      mulIff_37 G, show g₀.map (Rat.castHom ℝ) = matrixInProof_6 g₀ from rfl, g1, mul_assoc (Jy ρ z y'), g2, ← mul_assoc, g2, mul_assoc (matrixInProof_6 g₀), ← c, ← mul_assoc,
      ← mul_assoc (matrixInProof_6 (_ + _)), mul_assoc (Jy ρ z y'), ← matrixIdentity_125 (_ + _), ← matrixIdentity_125 _ (_ + _), add_mul, mul_add, sub_mul, mul_sub, eeImpl, f3Impl.1,
      f4.1, one_mul, mul_one, sub_self, add_zero, g1, ← mul_assoc (matrixInProof_6 e'), (V.mv y' v).2.2.1.eq, mul_assoc, mul_assoc, ← mul_assoc (matrixInProof_6 e'),
      g2, g1]
  obtain ⟨γ, m1, prodEqMul, maxLeMaxRightMap, modelInProof, sizeInProof⟩ := mvPolynomialBound_2 N _ inlInr_2 x hx x' hx' (fun a b => ⟨(8 * g' + 1) * K₁ a b, by
      rw [add_sub_cancel_left, Matrix.smul_apply, nsmul_eq_mul]; push_cast; ring⟩) (by
      rw [valueEqZero_24, transpose_add, add_mul, (castAddInProof_2.ackMembership.intermediateFieldGt V.id.2.1 :), add_mul, mul_add, f5, ← f4.1, transpose_mul, mul_assoc g₀ᵀ, V.id.2.1]
      simp [mul_assoc, mul_add, mul_sub, sub_mul, eeImpl, ← mul_assoc e' e'])
    (by rw [valueEqZero_24, add_mul, mul_sub, f3Impl.1, mul_one, sub_self, zero_add, (IsIdempotentElem.one_sub eeImpl).eq])
    (valueEqZero_24 ▸ (eq x (hA hx) x' (hA hx')).1 c1)
  refine ⟨γ, m1, prodEqMul, maxLeMaxRightMap, modelInProof, fun y u => ?_⟩
  have v : PureShimura.arithmeticAction γ y ∈ subgroupRingAut D (matrixInProof_6 l) := ⟨(((L.canonicalHeights D N).1 γ).1 m1).1.2.le ⟨y, u.1, rfl⟩, show aevalIff_2 l _ = _ by
    rw [← ModCastBetaReduceTheory.aevalIffEqArithmeticAction, ← ModCastBetaReduceTheory.aevalIffIdentity, ← prodEqMul, ModCastBetaReduceTheory.aevalIffIdentity, show aevalIff_2 l y = y from u.2]⟩
  exact (coefficientNormInProof_2 g).2.1 (ok v).1 (ac _ (ok u).1).1 (((IsUnit.of_mul_eq_one _ lieLeNorm).map (Rat.castHom ℝ).mapMatrix).mul_right_cancel
    (((eq y u _ v).2 (valueEqZero_24 ▸ sizeInProof y u.2)).symm.trans (ac _ (ok u).1).2))

end PureShimura.FixedLocusForms.hMap_24
