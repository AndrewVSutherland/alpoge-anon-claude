import P.SpecialClosureComplexity.AuxiliaryModularForms.PosSubmoduleEquivTendstoLocallyData

set_option autoImplicit false
noncomputable section
namespace PureShimura.SpecialClosureComplexity.R
open Matrix Module PureShimura.L PureShimura.AdelicGaloisAction PureShimura.E PureShimura.LT SiegelModularVarieties.IntegralClosureBounds
open InvariantKernel (matrixInProof_8)
variable {D D' : Dt} {U : CoeffConstantZeroCondition D.n} {y : MatrixMvPolynomialCondition D.n ℝ}

theorem evalDistinct (dimInProof_2 : F.LieValuationPrimesCondition) {α : submoduleInProof_31 D D'} (h : D.Hom D' α) (t : D.valuationPrimes U y) : SubringCoeffCondition D'.L (integralBound (aevalIdentity_2 D' (U.map α.mulVecLin))) ∧
    (∀ a b, matrixInProof_8 α *ᵥ colIdentity D.L a b = colIdentity D'.L (matrixInProof_8 α *ᵥ a) (matrixInProof_8 α *ᵥ b)) ∧ (∀ a ∈ integralBound U, matrixInProof_8 α *ᵥ a ∈ integralBound (aevalIdentity_2 D' (U.map α.mulVecLin))) ∧
    ∀ e, subalgebraValuationSubring D'.L (integralBound (aevalIdentity_2 D' (U.map α.mulVecLin))) e → ∀ b, ∃ a ∈ integralBound U, (e * matrixInProof_8 α) *ᵥ a = e *ᵥ b := by
  have s := integralBoundAevalIdentity dimInProof_2 ((matrixInProof_281 h t.1.1).valuationPrimesMulVecLin t)
  refine ⟨s, fun a b => ?_, integralBoundBound fun a u => matrixIdentity_62 α a ▸ qParamIff (uLeAevalIdentity ⟨a, u, rfl⟩), fun e f b => (f.gEqInl s b).elim fun c u =>
    u.2 ▸ integralBoundBound (V := (integralBound U).map (e * matrixInProof_8 α).mulVecLin) (mulVecLinInProof_3 fun a v => ⟨_, qParamIff v, by
      rw [mulVecLin_apply, mulVecLin_apply, ← matrixIdentity_62, mulVec_mulVec]⟩) c u.1⟩
  rw [colIdentity, colIdentity, mulVecDotProductEq, mulVecDotProductEq (matrixInProof_8 α *ᵥ a), mulVec_neg, mulVec_mulVec, mulVec_mulVec]
  refine congrArg _ (integralBound_7 (U := ⊤) (fun c _ => ?_) a (Top.U.integralBoundEqTop a))
  rw [← mulVec_mulVec, ← mulVec_mulVec, mulVecDotProductEq b, mulVecDotProductEq (matrixInProof_8 α *ᵥ b), mulVec_neg, matrixIdentity_62, algebraMapIdentity_14, algebraMapIdentity_14, mulVec_mulVec, mulVec_mulVec]
  exact congrArg (fun A => -(A *ᵥ b)) ((ofRealIdentity_7 _ _).symm.trans ((congrArg matrixInProof_8 (h.1 c)).trans (ofRealIdentity_7 _ _)))
theorem cardInProof_95 (dimInProof_2 : F.LieValuationPrimesCondition) {ι : Type} [Fintype ι] {E : ι → Dt} {α : ∀ j, submoduleInProof_31 D (E j)} {β : ∀ j, submoduleInProof_31 (E j) D} {B : ℕ} (t : D.valuationPrimes U y)
    (h : ∀ j, D.Hom (E j) (α j) ∧ IsIntegralIsIntegralAlgebraMap B (matrixInProof_8 (β j)) ∧ IsIntegralIsIntegralAlgebraMap B (matrixInProof_8 (isKillingDistinct (E j).L ℚ)⁻¹)) {n : ℕ} (hn : ∀ j, (E j).n ≤ n) (b : 0 < B)
    (l : ∀ a ∈ U, ∑ j, β j *ᵥ α j *ᵥ a = a) (H : ∀ j j' e e' (ψ : PrimrecConstCondition (E j').n (E j).n ℂ),
      (¬ ∀ a ∈ U, α j *ᵥ a = 0) → (¬ ∀ a ∈ U, α j' *ᵥ a = 0) →
      subalgebraValuationSubring (E j).L (integralBound (aevalIdentity_2 _ (U.map (α j).mulVecLin))) e → subalgebraValuationSubring (E j').L (integralBound (aevalIdentity_2 _ (U.map (α j').mulVecLin))) e' → ψ * e = ψ →
      (∀ a ∈ integralBound U, ψ *ᵥ matrixInProof_8 (α j) *ᵥ a = (e' * matrixInProof_8 (α j')) *ᵥ a) → IsIntegralIsIntegralAlgebraMap B ψ) {P} (p : subalgebraValuationSubring D.L (integralBound U) P) :
    IsIntegralIsIntegralAlgebraMap ((B * B ^ n) ^ Fintype.card ι * B * ((B * B ^ n) ^ Fintype.card ι * 1) * (D.n * (2 * D.n) ^ 2)) P := by
  have s := endIsSemisimpleOfSquarefreeAevalEq t.1 ((dimInProof_2 D U y).2 t).2.1.ge
  have i := fun j => evalDistinct dimInProof_2 (h j).1 t
  choose T t0 t1 t2 using fun j => (i j).1.mulEqSubring
  have v := fun j e f d => fderivIdentity s (i j).1 p f (i j).2.1 (i j).2.2.1 ((i j).2.2.2 e f) d (matrixEqOne_44 D) (mul_eq_one_comm.1 (matrixEqOne_44 _))
  have n0 : ∀ j (e : FlipCondition (E j).n ℂ), e * matrixInProof_8 (α j) * P ≠ 0 → ¬ ∀ a ∈ U, α j *ᵥ a = 0 := fun j e d z => d (ext_iff_mulVec.2 fun a => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, integralBound_7 (B := 0) (fun c u => by rw [matrixIdentity_62, z c u, map_zero, zero_mulVec]) _ (p.le a),
      zero_mulVec, mulVec_zero, zero_mulVec])
  have e1 : ∑ j, matrixInProof_8 (β j) * ∑ e ∈ T j, e * matrixInProof_8 (α j) * P = P := ext_iff_mulVec.2 fun a => by
    have := integralBound_7 (A := ∑ j, matrixInProof_8 (β j) * matrixInProof_8 (α j)) (B := 1) (fun c u => by
      simp only [sum_mulVec, ← mulVec_mulVec, matrixIdentity_62, ← map_sum, l c u, one_mulVec]) _ (p.le a)
    simpa only [sum_mulVec, ← mulVec_mulVec, one_mulVec, fun j => t2 j _ ((i j).2.2.1 _ (p.le a))] using this
  obtain ⟨j, -, d⟩ := Finset.exists_ne_zero_of_sum_ne_zero (e1.trans_ne p.ne)
  obtain ⟨e, u, d⟩ := Finset.exists_ne_zero_of_sum_ne_zero fun z => d ((congrArg _ z).trans (Matrix.mul_zero _))
  obtain ⟨v1, g, g1, g2, continuousLinearMapInProof, m, m', m1, prodEqMul, maxLeMaxRightMap⟩ := v j e ((t1 j e).1 u) d
  have subgroupInProof_2 : IsIntegralIsIntegralAlgebraMap ((B * B ^ n) ^ Fintype.card ι) g := by
    rw [← g2, ← e1, Matrix.sum_mul]
    refine sumMembership_58 (fun j' _ => ?_) (by positivity) le_rfl
    rw [Matrix.mul_assoc, Matrix.sum_mul]
    refine (h j').2.1.mul (sumMembership_58 (fun e' u' => ?_) b ((t0 j').trans (hn j')))
    by_cases d' : e' * matrixInProof_8 (α j') * P = 0
    · rw [d', Matrix.zero_mul]
      exact onePosLeRfl_3.le b
    refine H j j' e e' _ (n0 j e d) (n0 j' e' d') ((t1 j e).1 u) ((t1 j' e').1 u') (by rw [Matrix.mul_assoc, g1]) fun a w => ?_
    rw [Matrix.mul_assoc _ P, g2, ← mulVec_mulVec _ _ g, ← g1, ← mulVec_mulVec _ g, mulVec_mulVec a e, v1 a w,
      mulVec_mulVec a _ P, mulVec_mulVec a g, continuousLinearMapInProof, ← (v j' e' ((t1 j' e').1 u') d').1 a w]
  exact (((subgroupInProof_2.mul (h j).2.2).mul (subgroupInProof_2.algebraicIndependentEqZero.mul (castInProof_24 (isKillingDistinct D.L ℤ)))).evalLePow m1 maxLeMaxRightMap).le (Nat.mul_le_mul_left _ prodEqMul)

theorem polynomialIdentityEqIdeal (fractionRingAlgebraMap : SubmoduleIsHomogeneousCondition) (leCiSupBddAboveRangeLe : LieDerivationCondition) (lv : F.CanonicalHeightsImpl) (addBound_3 : F.LieSubmoduleCondition) (dimInProof_3 : F.LieSubmoduleSubmoduleCondition) (dimInProof_2 : F.LieValuationPrimesCondition) (mulVecLinArithmeticAction : F.SymplecticGroupSubDepCondition) (fd : F.RelBoundSubmoduleSubmoduleCondition_2) (f3Impl : hscalarImpl)
    (m0 : modelInProof_2) (k : K) (addBound_2 : TorsionValuationSubringCondition) (canonicalHeights_4 : TypCondition) (pc : submoduleInProof_14) (sp : MvPolynomialSubgroupCondition) (smImpl : MatrixCondition_3) (p0 : SubmoduleSubmoduleCondition_2) (t1 : LieCastCondition) (univPiFinset : ArithmeticActionSpanBoundCondition) (on : SymplecticEmbeddingZilberPink.ForAllDataFrameCondition_2) (S : EvenAevalIdentityValuationData) :
    ExtSubalgebraCondition S := fun X ty polynomialMvPolynomial r1 pa D => by
  obtain ⟨ι, _, E, α, β, a1, a2⟩ := supIdentity X addBound_3 dimInProof_3 dimInProof_2 sp on D
  choose 𝒰 c₁ u1 primrecGtUnpair wittVector using fun j => (a1 j).2.2.elim fun U₀ u => existsNumberFieldFinrank X ty polynomialMvPolynomial r1 fractionRingAlgebraMap leCiSupBddAboveRangeLe lv addBound_3 dimInProof_2 mulVecLinArithmeticAction fd smImpl p0 t1 univPiFinset (a1 j).1 u.1
    (a1 j).2.1 u.2
  choose c₂ u4 using fun p : ι × ι => starIdentity (D := D) pa f3Impl addBound_3 m0 k addBound_2 canonicalHeights_4 pc (a1 p.1).2.1 (u1 p.1) (u1 p.2) (primrecGtUnpair p.1) (primrecGtUnpair p.2)
  choose c₃ hNLeT_2 using fun j => existsMatrix_22 (β j)
  choose c₄ hSupportEqSumLeCardNsmul using fun j => existsMatrix_22 (isKillingDistinct (E j).L ℚ)⁻¹
  obtain ⟨n, hn⟩ := Finite.exists_le fun p : ι × ι => c₁ p.1 + c₂ p + c₃ p.1 + c₄ p.1 + (E p.1).n
  replace hn : ∀ j j', c₁ j + c₂ (j, j') + c₃ j + c₄ j + (E j).n ≤ n := fun j j' => hn (j, j')
  obtain ⟨e, b1Impl⟩ : PbImpl fun Z => (Z ^ (n + 1)) ^ n + n := by pb
  obtain ⟨c, b2Impl⟩ : PbImpl fun Z => ((Z ^ e * (Z ^ e) ^ n) ^ Fintype.card ι * Z ^ e * ((Z ^ e * (Z ^ e) ^ n) ^ Fintype.card ι * 1) *
    (D.n * (2 * D.n) ^ 2) + 1) ^ D.n := by pb
  refine ⟨2 * (c * D.n), fun y k η U i h ex => ?_⟩
  have x2Impl : (2 : ℝ) ≤ finrank ℚ k + η + 2 := le_add_of_nonneg_left (by have := h.1; positivity)
  obtain ⟨Z, z1Impl, z2Impl, powMemAddSubmonoid⟩ : ∃ Z : ℕ, finrank ℚ k + η + 2 ≤ Z ∧ 2 ≤ Z ∧ Z ≤ (finrank ℚ k + η + 2) ^ 2 := by
    have := Nat.ceil_lt_add_one (zero_le_two.trans x2Impl)
    exact ⟨_, Nat.le_ceil _, Nat.cast_le.1 (x2Impl.trans (Nat.le_ceil _) :), by nlinarith⟩
  have z0 : 0 < Z := by omega
  have aevalEqZero : ∀ U, PushLamCondition D U y → IntermediateFieldBaseSubmoduleSum D y U → ∃ N ≤ Z ^ c, D.MatrixSubmoduleCondition U N := fun U ex m => by
    choose γ g1 g2 using fun j => wittVector j y k η U Z (Z ^ (n + 1)) i h ex z1Impl (Nat.pow_le_pow_right z0 (by have := hn j j; omega))
    have continuousLinearMapInProof : ∀ j, (¬ ∀ a ∈ U, (algebraMapIffMul (γ j) * α j) *ᵥ a = 0) → PosSubmoduleEquivTendstoLocallyData S U y (𝒰 j) (algebraMapIffMul (γ j) * α j) (Z ^ (n + 1)) := fun j d =>
      g2 j ((mvPolynomialNeZero_4 addBound_3 dimInProof_3 dimInProof_2 sp (a1 j).1 m).resolve_right fun z => d fun a u => by rw [← mulVec_mulVec, z a u, mulVec_zero])
    have subgroupInProof_2 : n ≤ Z ^ e := le_add_self.trans (b1Impl Z z2Impl)
    refine (denDvdQ ex.1.1 (endIsSemisimpleOfSquarefreeAevalEq ex.1.1 ((dimInProof_2 D U y).2 ex.1).2.1.ge) (Nat.succ_pos _) fun P p => (cardInProof_95 dimInProof_2 (n := n) (B := Z ^ e)
      (α := fun j => algebraMapIffMul (γ j) * α j) (β := fun j => β j * algebraMapIffMul (γ j)⁻¹) ex.1 (fun j => ⟨mulEqAntidiagonal (a1 j).1 ((lv _ 3).2 _
        (((lv _ 3).1 _).1 (g1 j)).1).2.2, ?_, (hSupportEqSumLeCardNsmul j).le (by have := hn j j; omega)⟩) (fun j => le_add_self.trans (hn j j))
      (by positivity) (fun a u => by simpa only [← mulVec_mulVec, invEqRightInvMemPtsEq] using a2 U y ex m a u) (fun j j' e e' ψ d d' f f' p1 p2 =>
        (u4 (j, j') U y _ _ _ e e' ψ (z2Impl.trans (Nat.le_self_pow n.succ_ne_zero Z)) ex.1.1 (continuousLinearMapInProof j d) (continuousLinearMapInProof j' d') f f' p1 p2).le
          ((Nat.pow_le_pow_right (by positivity) (by have := hn j j'; omega)).trans (le_self_add.trans (b1Impl Z z2Impl)))) p).le
        (Nat.le_succ _)).imp fun N u => ⟨u.1.trans (b2Impl Z z2Impl), u.2⟩
    rw [ofRealIdentity_7, show matrixInProof_8 (algebraMapIffMul (γ j)⁻¹) = (γ j)⁻¹.1.map Int.cast from Matrix.ext fun _ _ => Rat.cast_intCast _]
    exact ((hNLeT_2 j).mul (castInProof_24 _)).le (by have := hn j j; omega)
  obtain ⟨N, n1, n2Impl⟩ : ∃ N ≤ (Z ^ c) ^ finrank ℚ U, D.MatrixSubmoduleCondition U N := by
    induction U using WellFoundedLT.induction with | _ U ih =>
    by_cases d : U = ⊥
    · exact ⟨1, Nat.one_le_pow _ _ (by positivity), one_pos, fun a => ⟨0, aevalIff_16 ▸ zero_mem U, fun x u => by
        rw [show x = 0 from d.le u, mulVec_zero, dotProduct_zero]⟩⟩
    obtain ⟨V, V', v1, v2, v3, rfl, isDedekindDomainHeightOneSpectrum⟩ := split addBound_3 dimInProof_3 dimInProof_2 ex.1 ex.2.1 d
    obtain ⟨N, n1, n2Impl⟩ := aevalEqZero V (evalLeRange ex v1.1.1 le_sup_left) v1
    obtain ⟨N', toNNRealSubmodule, powBoundInProof_3⟩ := ih V' isDedekindDomainHeightOneSpectrum (evalLeRange ex v2 isDedekindDomainHeightOneSpectrum.le)
    exact ⟨N' * N, (Nat.mul_le_mul toNNRealSubmodule n1).trans (Nat.pow_le_pow_right (i := _ + 1) (by positivity) (Submodule.finrank_lt_finrank_of_lt isDedekindDomainHeightOneSpectrum)),
      supLeLeSupLeft (denIdentity n2Impl powBoundInProof_3.1) (mul_comm N N' ▸ denIdentity powBoundInProof_3 n2Impl.1) ((dimInProof_2 D V y).2 v1.1.1).2.1 v3⟩
  refine ⟨N, n2Impl, le_trans ?_ ((pow_le_pow_left₀ Z.cast_nonneg powMemAddSubmonoid _).trans_eq (pow_mul _ _ _).symm)⟩
  exact_mod_cast n1.trans ((Nat.pow_le_pow_right (by positivity) (U.finrank_le.trans_eq (finrank_fin_fun ℚ))).trans_eq
    (pow_mul _ _ _).symm)

end PureShimura.SpecialClosureComplexity.R
