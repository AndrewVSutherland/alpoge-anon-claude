import P.PureShimuraVarieties.AdelicGaloisAction.GeneralPosition

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.HeckeFrobenius.hRBoundIdentity
open Matrix PureShimura.L PureShimura.GradedRingModels PureShimura.GradedRingModels.subgroupInProof
open PureShimura.HeckeFrobenius.Q (denIffCastRingHom zModIdentity primeFactorsCardMem subringCard_2 mapDivExpSymEq existsExpSym_2 adjoinIff)
open PureShimura.LT.A (B fderivIdentityEvalEq adjoinEqA matrixInProof_49 mulIdentity_14)
open PureShimura.matrixInProof_3.TopAdjoinIUnionTheory (integralBoundLeLinearMap)
open PureShimura.AdelicGaloisAction (PrimrecConstCondition isAlgebraicIff castInProof injectiveMatrix existsElimInl_2 HdImpl linExpSym expSym_4 isSymmInProof expSym_2 subDivisibility)
open PureShimura.AdelicGaloisAction.ShimuraDatumOperations (mulIdentity_7)
open PureShimura.matrixInProof_3 (valuationSubringInProof DenEqvCondition Eqv subalgebraMvPolynomial DimFinrankCondition ValuationPrimesFinrankCondition ContainsSpecialLinearImpl idealEqFinrank ActValidCondition MvPolynomialIsHomogeneousCondition_4 ValuationSubringIdealCondition)
open PureShimura.Top.MulVecNegTopTheory (aEqB_15 linearMapEqBot injectiveMatrix_8 matrixEqCast_2 uEqSubmodule)

variable {N M d j p : ℕ} {D D₁ : Dt} {c z : MatrixMvPolynomialCondition D.n ℝ} {𝔱 U : CoeffConstantZeroCondition D.n} {differentiableAtInProof_34 : CoeffConstantZeroCondition D₁.n} {φ : PrimrecConstCondition D.n D₁.n ℤ} {v : valuationSubringInProof p}
theorem coeffGtLePow {m n : ℕ} (hp : p.Prime) (h : m ≤ n) (a : M ∈ ActValidCondition n p) : M ∈ ActValidCondition m p := ⟨a.1, fun l b e k => a.2 l b e (by
  have := Fact.mk b
  rw [card_GL_field, ZMod.card, hp.dvd_mul] at k ⊢
  refine k.imp_right fun k => ?_
  obtain ⟨i, -, k⟩ := (Prime.dvd_finset_prod_iff hp.prime _).1 k
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
  refine (k.mul_right (l ^ r)).trans ?_
  rw [Nat.sub_mul, ← pow_add, ← pow_add]
  exact Finset.dvd_prod_of_mem (fun i : Fin (m + r) => l ^ (m + r) - l ^ (i : ℕ)) (Finset.mem_univ (i.addNat r)))⟩
theorem mulIff_66 {O : Subring ℂ} {a : ℂ} : a ∈ (toAddSubgroupAddMonoidHom O N).I ↔ ∃ w ∈ O, a = N * w := exists_congr fun _ => and_congr_right fun _ => eq_comm
theorem mulIffNatCastMemMem {O : Subring ℂ} (h : M ∣ N) : (N : ℂ) ∈ (toAddSubgroupAddMonoidHom O M).I := let ⟨r, e⟩ := h; mulIff_66.2 ⟨r, natCast_mem _ r, by simp [e]⟩
theorem aMembership_54 (J : SubringAddSubgroupToAddSubgroupMem) (e : J.O = v.V.toSubring) (hp : p.Prime) (h : d.Coprime p) {a : ℂ} (k : d * a ∈ J.I) : a ∈ J.I := by
  have u := valuationEqOne_51 (v := v) hp h
  have := J.mul (d : ℂ)⁻¹ (e ▸ (v.V.valuation_le_one_iff _).1 (by rw [map_inv₀, u, inv_one])) _ k
  rwa [inv_mul_cancel_left₀ fun z => by simp [z] at u] at this
theorem valueEqZero_1352 {a} {y} (h : HdImpl D y (zeroLocusGt a)) : D.ofRealIdentity_2 y *ᵥ adjoinEqA a = 0 :=
  castIntCastCastEq a ▸ (LT.A.comapIdentityIdentity_3 y (isAdicCompleteIdeal (zeroLocusGt a))).symm.trans ((congrArg comapIdentity h).trans (funext fun _ => Complex.ofReal_zero))
theorem eRkIdentity (y : MatrixMvPolynomialCondition D.n ℝ) (ω ω' : ℂ) : 1 + (ω - 1) • D.pm y + (ω' - 1) • D.natDegreeNeEval_2 y =
    1 + (Complex.I * (ω - ω') / 2) • D.ofRealIdentity_2 y + (1 - (ω + ω') / 2) • D.ofRealIdentity_2 y ^ 2 := by
  rw [Dt.pm, Dt.natDegreeNeEval_2]; match_scalars <;> ring

section
variable (l : IntermediateFieldSubmoduleMatrixData c 𝔱 U D₁ differentiableAtInProof_34 φ z)
include l
theorem maxLeRange : ∃ ψ : PrimrecConstCondition D₁.n D.n ℤ, ψ * φ = 1 ∧ ∀ x ∈ U, isAlgebraicIff φ *ᵥ isAlgebraicIff ψ *ᵥ x = x := by
  obtain ⟨P, hP⟩ := existsMatrix U
  choose x hx using fun j => (l.natDegreeEqQ.2.2 (P *ᵥ Pi.single j 1)).1 (castInProof P _ ▸ (hP _).1)
  have e : φ * of (fun i j => x j i) = P := ext_of_mulVec_single fun j => by rw [hx, ← mulVec_mulVec, mulVec_single_one]; rfl
  refine ⟨of fun i j => x j i, aEqB_15 l.natDegreeEqQ.2.1 ?_, fun y u => by rw [mulVec_mulVec, ← mulIdentity_7, e, (hP y).2 u]⟩
  rw [← Matrix.mul_assoc, e, Matrix.mul_one]
  exact ext_iff_mulVec.2 fun a => injectiveMatrix (by rw [← mulVec_mulVec, castInProof P]; exact (hP _).2 ((l.natDegreeEqQ.2.2 _).2 ⟨a, rfl⟩))
theorem injectiveOfReal {x} (h : matrixInProof_49 φ *ᵥ x = 0) : x = 0 := by
  obtain ⟨ψ, e, -⟩ := maxLeRange l
  rw [← one_mulVec x, ← Matrix.map_one (Int.cast : ℤ → ℂ) Int.cast_zero Int.cast_one, ← e]
  exact (congrArg (· *ᵥ x) (matrixIdentity_805 ψ φ)).trans (by rw [← mulVec_mulVec, h, mulVec_zero])
theorem indicatorMin (x) : isAlgebraicIff φ *ᵥ x ∈ U := (uEqSubmodule l.natDegreeEqQ.2.2).ge ⟨x, trivial, rfl⟩
theorem existsValuationSubringAlgebraMap : c = matrixInProof_4 (isAlgebraicIff φ) *ᵥ D₁.y₀ + z := (matrixEqCast_2 φ).symm ▸ l.pt.1
theorem continuousInProof_2 (y) : D.ofRealIdentity_2 (matrixInProof_4 (isAlgebraicIff φ) *ᵥ y + z) * matrixInProof_49 φ = matrixInProof_49 φ * D₁.ofRealIdentity_2 y := by
  have := congrArg (·.map Complex.ofRealHom) (matrixIdentity_528 l.natDegreeEqQ.1 y)
  simp only [Matrix.map_mul] at this
  rw [Dt.ofRealIdentity_2, Dt.ofRealIdentity_2, comapIdentityEqOfRealHom, comapIdentityEqOfRealHom, show matrixInProof_49 φ = (matrixInProof_4 (isAlgebraicIff φ)).map Complex.ofRealHom from Matrix.ext fun _ _ => by simp [matrixInProof_49, matrixInProof_4]]
  exact this
theorem matrixInProof_158 : D.ofRealIdentity_2 c * matrixInProof_49 φ = matrixInProof_49 φ * D₁.ofRealIdentity_2 D₁.y₀ := (congrArg (D.ofRealIdentity_2 · * matrixInProof_49 φ) (existsValuationSubringAlgebraMap l)).trans (continuousInProof_2 l _)
theorem residueIffSub {ψ : PrimrecConstCondition D₁.n D.n ℤ} (h2 : ∀ x ∈ U, isAlgebraicIff φ *ᵥ isAlgebraicIff ψ *ᵥ x = x) {α} (h : D.Hom D α) (f : ∀ a ∈ 𝔱, α *ᵥ a = a) :
    α * isAlgebraicIff φ = isAlgebraicIff φ * (isAlgebraicIff ψ * α * isAlgebraicIff φ) ∧ D₁.Hom D₁ (isAlgebraicIff ψ * α * isAlgebraicIff φ) := by
  have e : α * isAlgebraicIff φ = isAlgebraicIff φ * (isAlgebraicIff ψ * α * isAlgebraicIff φ) := ext_iff_mulVec.2 fun x => by
    simp only [← mulVec_mulVec]; exact (h2 _ (mvPolynomialIff l.one.2.1 l.one.2.2.2.1 h.1 f (indicatorMin l x))).symm
  generalize isAlgebraicIff ψ * α * isAlgebraicIff φ = β at e ⊢
  have iq := linearMapEqBot l.natDegreeEqQ.2.1
  have lie : ∀ x, isAlgebraicIff φ * ad D₁.L ℚ x = ad D.L ℚ (isAlgebraicIff φ *ᵥ x) * isAlgebraicIff φ := l.natDegreeEqQ.1.lie
  refine ⟨e, fun x => aEqB_15 (φ := isAlgebraicIff φ) (LinearMap.ker_eq_bot.1 iq) ?_, fun y u => ?_⟩
  · rw [← Matrix.mul_assoc (isAlgebraicIff φ) β, ← e, Matrix.mul_assoc α, lie, ← Matrix.mul_assoc α, h.1, ← Matrix.mul_assoc (isAlgebraicIff φ), lie,
      Matrix.mul_assoc, Matrix.mul_assoc, e, mulVec_mulVec, mulVec_mulVec, e]
  have mvPolynomialInProof_7 : z ∈ submoduleInProof_2 𝔱 := (add_mem_cancel_left (submoduleIff_2.2 (l.tor.le.trans inf_le_right)
    ((submoduleIdentity_3 _).ge ⟨_, l.one.1.1.1.2.2, rfl⟩))).1 ((existsValuationSubringAlgebraMap l).subst (motive := (· ∈ submoduleInProof_2 𝔱)) l.one.2.1.1.2.2)
  have az : matrixInProof_4 α *ᵥ z = z :=
    submoduleIff (W := LinearMap.eqLocus (matrixInProof_4 α).mulVecLin .id).2 (fun a o => (matrixIdentity_8 α a).trans (congrArg _ (f a o))) mvPolynomialInProof_7
  have k : matrixInProof_4 α *ᵥ (matrixInProof_4 (isAlgebraicIff φ) *ᵥ y + z) = matrixInProof_4 (isAlgebraicIff φ) *ᵥ matrixInProof_4 β *ᵥ y + z := by
    rw [mulVec_add, az, mulVec_mulVec, ← mulIdentity_4, e, mulIdentity_4, ← mulVec_mulVec]
  obtain ⟨y', u', q⟩ := l.pt.2.le (show matrixInProof_4 (isAlgebraicIff φ) *ᵥ matrixInProof_4 β *ᵥ y + z ∈ D.submoduleSubmodule U c from ⟨k ▸ h.2 _ (l.natDegreeEqQ.1.mem y u), by
    rw [congrArg (_ - ·) (existsValuationSubringAlgebraMap l), add_sub_add_right_eq_sub, ← mulVec_sub]
    exact submoduleIffMatrix.1 (submoduleIff_2.2 (fun x _ => indicatorMin l x) yMemSubmodule)⟩)
  rw [← matrixEqCast_2] at q
  exact (injectiveMatrix_8 iq (add_right_cancel q)).subst (motive := (· ∈ D₁.X)) u'
theorem finrankBound {δ : FlipCondition D.n ℚ} (t : PrimrecPrimrecRelCondition v c 𝔱 δ) : ∃ δ₁ : FlipCondition D₁.n ℚ, PrimrecPrimrecRelCondition v D₁.y₀ differentiableAtInProof_34 δ₁ ∧ δ * isAlgebraicIff φ = isAlgebraicIff φ * δ₁ := by
  obtain ⟨ψ, h1, h2⟩ := maxLeRange l
  obtain ⟨⟨j, j0Impl, hm, β, hb, i1Impl, i2Impl, totalDegreeIffEval⟩, f, ⟨k, A, e⟩, ty⟩ := t
  obtain ⟨a1, a2⟩ := residueIffSub l h2 hm f
  obtain ⟨b1Impl, b2Impl⟩ := residueIffSub l h2 hb fun a u => (congrArg (β *ᵥ ·) (f a u)).symm.trans (by rw [mulVec_mulVec, i1Impl, one_mulVec])
  have q1Impl : isAlgebraicIff ψ * isAlgebraicIff φ = 1 := by rw [← mulIdentity_7, h1]; exact Matrix.map_one _ Int.cast_zero Int.cast_one
  have sc : ∀ X : FlipCondition D.n ℚ, (∀ i k, ((p ^ j : ℕ) * X i k).den = 1) → ∀ i k, ((p ^ j : ℕ) * (isAlgebraicIff ψ * X * isAlgebraicIff φ) i k).den = 1 :=
    fun X h => let ⟨A, e⟩ := denIffCastRingHom.1 h; denIffCastRingHom.2 ⟨ψ * A * φ, by rw [mulIdentity_7, mulIdentity_7, e, Matrix.mul_smul, Matrix.smul_mul]⟩
  refine ⟨_, ⟨⟨j, j0Impl, a2, _, b2Impl, by rw [Matrix.mul_assoc, ← a1, Matrix.mul_assoc, ← Matrix.mul_assoc β, i1Impl, Matrix.one_mul, q1Impl],
    by rw [Matrix.mul_assoc, ← b1Impl, Matrix.mul_assoc, ← Matrix.mul_assoc δ, i2Impl, Matrix.one_mul, q1Impl],
    fun i k => ⟨sc δ (fun i k => (totalDegreeIffEval i k).1) i k, sc β (fun i k => (totalDegreeIffEval k i).2) k i⟩⟩, fun a u => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, f (isAlgebraicIff φ *ᵥ a) (l.tor.le ⟨a, u, rfl⟩).2, mulVec_mulVec, q1Impl, one_mulVec],
    ⟨k, ψ * A * φ, ?_⟩, fun x r s x0 w w' => ty (matrixInProof_49 φ *ᵥ x) r s (mt (injectiveOfReal l) x0) ?_ ?_⟩, a1⟩
  · show _ = _ • isAlgebraicIff _
    rw [mulIdentity_7, mulIdentity_7, ← Matrix.smul_mul, ← Matrix.mul_smul, ← show _ = _ • isAlgebraicIff A from e, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, q1Impl]
  · rw [matrixMapSmulEq, smul_mulVec] at w ⊢
    rw [← mulVec_smul (matrixInProof_49 φ), ← w, mulVec_smul, mulVec_mulVec, mulVec_mulVec]
    exact congrArg (_ • · *ᵥ x) (matrixInProof_158 l)
  · rw [← mulVec_smul, ← w', mulVec_mulVec, mulVec_mulVec, polynomialEqMvPolynomial a1]
theorem transitionMapImpl (J : SubringAddSubgroupToAddSubgroupMem) (hN : (N : ℂ) ∈ J.I) {g : FlipCondition D.n ℂ} {g₁ : FlipCondition D₁.n ℂ} {u : FlipCondition D.n ℤ} {u₁ : FlipCondition D₁.n ℤ} (e : g * matrixInProof_49 φ = matrixInProof_49 φ * g₁)
    (cg : expSym N (u * φ) (φ * u₁)) {x : MatrixMvPolynomialCondition D.n ℂ} (a : x ∈ integralBound U) (o : ∀ i, x i ∈ J.O) 
    (k : ∀ x₁ : MatrixMvPolynomialCondition D₁.n ℂ, (∀ i, x₁ i ∈ J.O) → matrixInProof_49 φ *ᵥ x₁ = x → ∀ i, ((g₁ - matrixInProof_49 u₁) *ᵥ x₁) i ∈ J.I) (i) :
    ((g - matrixInProof_49 u) *ᵥ x) i ∈ J.I := by
  obtain ⟨ψ, -, h⟩ := maxLeRange l
  have q : matrixInProof_49 φ *ᵥ matrixInProof_49 ψ *ᵥ x = x := integralBoundLeLinearMap (V := LinearMap.eqLocus ((matrixInProof_49 φ).mulVecLin ∘ₗ (matrixInProof_49 ψ).mulVecLin) .id).2 (fun a u =>
    ((LT.A.castEqMatrix φ _).trans (congrArg _ (LT.A.castEqMatrix ψ a))).symm.trans (congrArg _ (h a u))) a
  have oneMemPow := J.subringIdentityColIdentity (J.matrixMembership_4 ψ) o
  generalize matrixInProof_49 ψ *ᵥ x = y at q oneMemPow
  subst q
  rw [show (g - matrixInProof_49 u) *ᵥ matrixInProof_49 φ *ᵥ y = matrixInProof_49 φ *ᵥ (g₁ - matrixInProof_49 u₁) *ᵥ y - (matrixInProof_49 (u * φ) - matrixInProof_49 (φ * u₁)) *ᵥ y by
    rw [mulVec_mulVec, mulVec_mulVec, ← sub_mulVec, matrixIdentity_805, matrixIdentity_805, Matrix.sub_mul, Matrix.mul_sub, e, sub_sub_sub_cancel_right]]
  exact sub_mem (J.sumMemMulCommMem (J.matrixMembership_4 φ) (k y oneMemPow rfl) i) (J.matrixInProof_73 (J.continuousAtGt hN cg) oneMemPow i)
theorem expSym_18 (addBound_3 : F.LieSubmoduleCondition) (addBound_2 : AdelicGaloisAction.TorsionValuationSubringCondition) (pc : AdelicGaloisAction.submoduleInProof_14) {C : D.BaseBaseIsAlgebraicYData} {C₁ : D₁.BaseBaseIsAlgebraicYData} {σ u u₁} (m₁ : C₁.SrcTgtCoreConditionToRData σ D₁.y₀ D₁.y₀ u₁)
    (m : C.SrcTgtCoreConditionToRData σ c c u) (hN : 0 < N) : expSym N (u N * φ) (φ * u₁ N) := fun i k => by
  obtain ⟨b, A, -, e, h, h'⟩ := specIdentity_2 addBound_3 addBound_2 (pc D₁ D C₁ C) ((existsValuationSubringAlgebraMap l).symm.subst (motive := AdelicGaloisAction.subalgebraInProof_9 D₁ D ⊤ (isAlgebraicIff φ) D₁.y₀)
    (subalgebraInProof_32 l.natDegreeEqQ.1 l.one.1.2.1)) m₁ m hN (a := Pi.single k 1) trivial (castInProof φ _)
  obtain rfl := injectiveMatrix (e.trans (castInProof φ b).symm)
  have := dvd_sub (h' i) (mulEqEval φ h i)
  rwa [← Pi.sub_apply, mulVec_sub, sub_sub_sub_cancel_right, mulVec_mulVec, mulVec_mulVec, ← sub_mulVec, mulVec_single_one] at this
end

theorem subalgebraMatrix_14 : subalgebraMatrix D 1 := ⟨one_mul _, fun x => by simp⟩
variable (hp : p.Prime) (b : ContainsSpecialLinearImpl D c 𝔱) (G : GeneralPositionImpl c 𝔱 d) (dp : d.Coprime p) {C : D.BaseBaseIsAlgebraicYData} {σ : ℂ ≃+* ℂ} {u : ℕ → FlipCondition D.n ℤ}
  (m : C.SrcTgtCoreConditionToRData σ c c u)
include hp b G dp m
theorem elimMono {E} (ce : subalgebraMatrix D E) (kl : ∀ x, intermediateFieldInProof_12 D x ↔ E *ᵥ x = x) (zMod_11 : ∀ i j, E i j ∈ v.V) {δ : FlipCondition D.n ℚ} (hm : MvPolynomialIsHomogeneousCondition D.L δ)
    (fx : ∀ a, HdImpl D c a → idealEqFinrank δ *ᵥ LT.A.idealEqFinrank a = LT.A.idealEqFinrank a) (M0 : 0 < M * d) (h : ∀ U, ValuationPrimesFinrankCondition c 𝔱 U → ∃ (D₁ : Dt) (differentiableAtInProof_34 : _)
      (φ : PrimrecConstCondition D.n D₁.n ℤ) (z : _) (δ₁ : FlipCondition D₁.n ℚ) (u₁ : FlipCondition D₁.n ℤ),
      IntermediateFieldSubmoduleMatrixData c 𝔱 U D₁ differentiableAtInProof_34 φ z ∧ δ * isAlgebraicIff φ = isAlgebraicIff φ * δ₁ ∧ expSym (M * d * p ^ j) (u (M * d * p ^ j) * φ) (φ * u₁) ∧ ValuationAlgebraMapCondition v (M * d) j δ₁ (isAlgebraicIff u₁)) :
    ValuationAlgebraMapCondition v M j δ (isAlgebraicIff (u (M * p ^ j))) := by
  have inlInr_2 := mul_pos M0 (pow_pos hp.pos j)
  have wf := (C.wf _ _ _ _ m).2.2.2.2 _ inlInr_2
  have hc : MvPolynomialIsHomogeneousCondition D.L (idealEqFinrank δ) := Top.U.SubalgebraMatrixCondition_2.ofRealIdentity_3 ℂ hm
  have co := isSymmInProof (zModIdentity m (M * p ^ j) _ inlInr_2 ⟨d, mul_right_comm _ _ _⟩)
  have fx' : ∀ a, (∀ y ∈ D.X, HdImpl D y (zeroLocusGt a)) → idealEqFinrank δ *ᵥ adjoinEqA a = adjoinEqA a := fun a r => castIntCastCastEq a ▸ fx _ (r c b.1.1)
  refine ⟨(eqvIffResidueIdentity hp.ne_zero).2 fun i k => ?_, fun x o r i => ?_⟩
  · have n := mulIffNatCastMemMem (O := residueIdentity p) (Dvd.intro (p ^ j) (rfl (a := M * d * p ^ j)))
    obtain ⟨w, w1Impl, w2Impl⟩ := mulIff_66.1 (sMemEval _ b G n wf hc subalgebraMatrix_14 (oMembership_9 _)
      (fun a r => ⟨one_mulVec _, fx' a r⟩) (fun U r x a o _ => by
        obtain ⟨_, _, _, _, _, _, l, e, cg, s⟩ := h U r
        exact transitionMapImpl l _ n (polynomialEqMvPolynomial e) cg a o fun x₁ o₁ _ => SubringAddSubgroupToAddSubgroupMem.matrixInProof_73 _ (matrixIdentity_471 _ ▸ (eqvIffResidueIdentity hp.ne_zero).1 s.1) o₁) i k)
    rw [mul_one, Nat.cast_mul, mul_comm _ (d : ℂ), mul_assoc (d : ℂ), mul_right_inj' (Nat.cast_ne_zero.2 (pos_of_mul_pos_right M0
      M.zero_le).ne')] at w2Impl
    have := add_mem (mulIff_66.2 ⟨w, w1Impl, w2Impl⟩) (SubringAddSubgroupToAddSubgroupMem.continuousAtGt _ (mulIffNatCastMemMem (Dvd.intro _ rfl)) co i k)
    rwa [← Matrix.add_apply, sub_add_sub_cancel, ← matrixIdentity_471] at this
  have n := mulIffNatCastMemMem (O := v.V.toSubring) (Dvd.intro_left (M * d) (rfl (a := M * d * p ^ j)))
  have := add_mem (SubringAddSubgroupToAddSubgroupMem.matrixInProof_73 _ (fun i k => aMembership_54 _ rfl hp dp (sMemEval _ b G n wf hc ce zMod_11
    (fun a r => ⟨(kl _).1 fun y t => valueEqZero_1352 (r y t), fx' a r⟩) (fun U r x a o q => by
      obtain ⟨_, _, _, _, _, _, l, e, cg, s⟩ := h U r
      refine transitionMapImpl l _ n (polynomialEqMvPolynomial e) cg a o fun x₁ o₁ t i => mulIff_66.2 ?_
      rw [← matrixIdentity_471, ← subIdentity_18, Nat.cast_pow]
      exact s.2 x₁ o₁ (fun y w => injectiveOfReal l (by
        rw [mulVec_mulVec, ← continuousInProof_2 l, ← mulVec_mulVec, t, (kl x).2 q _ (l.natDegreeEqQ.1.mem y w)])) i) i k)) o i)
    (SubringAddSubgroupToAddSubgroupMem.matrixInProof_73 _ (SubringAddSubgroupToAddSubgroupMem.continuousAtGt _ (mulIffNatCastMemMem (Dvd.intro_left _ rfl)) co) o i)
  rw [← mulVec_mulVec, (kl x).1 r, ← Pi.add_apply, ← add_mulVec, sub_add_sub_cancel, mulIff_66, Nat.cast_pow, ← matrixIdentity_471] at this
  exact (subIdentity_18 _ _).symm ▸ this
theorem finsuppAntidiagIffDegree {ω ω' : ℂ} (e : ω * ω' = 1) (h : ∀ U, ValuationPrimesFinrankCondition c 𝔱 U → ∃ (D₁ : Dt) (differentiableAtInProof_34 : _) (φ : PrimrecConstCondition D.n D₁.n ℤ) (z : _) (u₁ : FlipCondition D₁.n ℤ),
      IntermediateFieldSubmoduleMatrixData c 𝔱 U D₁ differentiableAtInProof_34 φ z ∧ expSym p (u p * φ) (φ * u₁) ∧
      ∀ i j, v.V.valuation ((idealEqFinrank (isAlgebraicIff u₁) - (1 + (ω - 1) • D₁.pm D₁.y₀ + (ω' - 1) • D₁.natDegreeNeEval_2 D₁.y₀) : FlipCondition D₁.n ℂ) i j) < 1) (i k) :
    v.V.valuation ((idealEqFinrank (isAlgebraicIff (u p)) - (1 + (ω - 1) • D.pm c + (ω' - 1) • D.natDegreeNeEval_2 c)) i k) < 1 := by
  have equivPerm : ∀ {n : ℕ} (A : FlipCondition n ℤ) (X : FlipCondition n ℂ) i j, v.V.valuation ((idealEqFinrank (isAlgebraicIff A) - X) i j) < 1 ↔ (X - matrixInProof_49 A) i j ∈ (valuationBound v.V).I :=
    fun A X i j => by rw [matrixIdentity_471, Matrix.sub_apply, v.V.valuation.map_sub_swap]; rfl
  simp only [eRkIdentity, equivPerm] at h ⊢
  have := aMembership_54 (valuationBound v.V) rfl hp dp (sMemEval (valuationBound v.V) b G v.lt ((C.wf _ _ _ _ m).2.2.2.2 _ hp.pos)
    (aevalIdentity_12 (comapIdentityIdentity (connectedComponentIn_subset _ _ b.1.1)) (a := Complex.I * (ω - ω') / 2) (b := 1 - (ω + ω') / 2)
      (by linear_combination e + (ω - ω') ^ 2 / 4 * Complex.I_sq)) subalgebraMatrix_14 (oMembership_9 _) (fun a r => ⟨one_mulVec _, by
        have : ad D.L ℂ (comapIdentity c) *ᵥ adjoinEqA a = 0 := valueEqZero_1352 (r c b.1.1)
        simp only [add_mulVec, smul_mulVec, one_mulVec, sq, ← mulVec_mulVec, this, mulVec_zero, smul_zero, add_zero]⟩)
    (fun U r x a o _ => by
      obtain ⟨D₁, _, φ, _, _, l, cg, s⟩ := h U r
      have q : ad D.L ℂ (comapIdentity c) * matrixInProof_49 φ = _ := matrixInProof_158 l
      refine transitionMapImpl l (valuationBound v.V) v.lt ?_ cg a o fun x₁ o₁ _ => SubringAddSubgroupToAddSubgroupMem.matrixInProof_73 (valuationBound v.V) s o₁
      simp only [sq, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
        Matrix.mul_assoc, q]
      rw [← Matrix.mul_assoc (ad D.L ℂ _), q, Matrix.mul_assoc]) i k)
  rwa [mul_one] at this

omit hp b G dp m
theorem matrixIdentityOneLeMulOfOneLeOfOne : MatrixSubgroupZModCondition := by
  rintro ⟨-, -, -, -, -, -, -, -, -, -, pc, -, -, sp, -⟩ addBound_3 addBound_2 fkImpl traceEqZero pderivGt - sub rc detMatrixMatrixMembership D C c 𝔱 ⟨S⟩ b
  obtain ⟨d, d0, G⟩ := gen sp b
  obtain ⟨E, ce, kl, zMod_11⟩ := continuousLinearMapProj D
  have : Finite {U // ValuationPrimesFinrankCondition c 𝔱 U} := (pderivGt D c 𝔱 b).2.1
  choose D₁ differentiableAtInProof_34 φ z l using fun U : {U // ValuationPrimesFinrankCondition c 𝔱 U} => sub D c 𝔱 U b U.2
  choose K f k using fun U => traceEqZero (D₁ U) (S.C _) _ 3 (pderivGt _ _ _ (l U).one.1.1).1 three_pos dvd_rfl
  have mk := ofFiniteProdPosGt fun U => impMulPos (fkImpl.1 (K U) (f U)) fun p v _ h σ t => (k U σ (h σ t)).2.1
  have r := fun U => rc _ (S.C _) _ (l U).one.1
  have o : MvPolynomialIsHomogeneousCondition D.L (1 : FlipCondition D.n ℚ) ∧ ∀ a, HdImpl D c a → idealEqFinrank 1 *ᵥ LT.A.idealEqFinrank a = LT.A.idealEqFinrank a := ⟨fun x => by simp, fun a _ => by rw [singleIdentity_4, one_mulVec]⟩
  have a := maxGt_2 (maxGt_2 mk zMod_11) (maxGt_2 (coprimeGt d0) (coprimeGt three_pos))
  refine ⟨⟨impMulPos (maxGt_2 (maxGt_2 a (impPrimeGt (primeFactorsCardMem D.n d0))) (ofFiniteProdPosGt fun U => (r U).1))
      fun p v hp ⟨⟨⟨⟨mk, zMod_11⟩, dp, _⟩, al⟩, h⟩ M elimInProof_8 σ u F m => elimMono hp b G dp m ce kl zMod_11 o.1 o.2 (mul_pos elimInProof_8.1 d0) fun U t => ?_,
    maxGtLeISup (ι := _ ⊕ _) (R := Sum.elim _ fun U p v => InjInjectivePadicValNatData (K U) v.V p) (Sum.forall.2 ⟨fun U => (r U).2, fun U =>
      ⟨K U, f U, 1, one_pos, fun _ _ _ _ _ _ s => s⟩⟩) a fun p v hp h ⟨⟨mk, zMod_11⟩, dp, p3Impl⟩ M j countableMvPolynomial => ?_⟩,
    maxGtLeISup (fun U => detMatrixMatrixMembership _ (S.C _) _ (l U).one.1) a fun p v hp h ⟨⟨mk, _⟩, dp, _⟩ σ u π F m e => finsuppAntidiagIffDegree hp b G dp m ?_ fun U t => ?_⟩
  · obtain ⟨u₁, m₁⟩ := mk ⟨U, t⟩ σ (.inl F)
    exact ⟨_, _, _, _, 1, _, l ⟨U, t⟩, by simp, expSym_18 (l _) addBound_3 addBound_2 pc m₁ m (by simpa using ⟨elimInProof_8.1, d0⟩), h _ _ (coeffGtLePow hp (by
      simpa using LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.1 (linearMapEqBot (l ⟨U, t⟩).natDegreeEqQ.2.1))) (subringCard_2 elimInProof_8 al)) σ u₁ F m₁⟩
  · have M0 := mul_pos (Nat.pos_of_ne_zero (n := M) (by rintro rfl; exact hp.one_lt.ne' (by simpa using countableMvPolynomial))) d0
    have inlInr_2 := mul_pos M0 (pow_pos hp.pos j)
    refine ⟨fun σ u F m => elimMono hp b G dp m ce kl zMod_11 o.1 o.2 M0 fun U t => ?_, fun δ ty σ u F m =>
      elimMono hp b G dp m ce kl zMod_11 ty.1.choose_spec.2.1.1 (fun _ => sumCongrDotProductSmulEq hp p3Impl b ty) M0 fun U t => ?_⟩
    · obtain ⟨u₁, m₁⟩ := mk ⟨U, t⟩ σ (.inl F)
      exact ⟨_, _, _, _, 1, _, l ⟨U, t⟩, by simp, expSym_18 (l _) addBound_3 addBound_2 pc m₁ m inlInr_2, (h (.inl ⟨U, t⟩) _ j (countableMvPolynomial.mul_left dp)).1 σ u₁ F m₁⟩
    · obtain ⟨u₁, m₁⟩ := mk ⟨U, t⟩ σ (.inr ⟨h (.inr ⟨U, t⟩), F⟩)
      obtain ⟨δ₁, t₁, e⟩ := finrankBound (l ⟨U, t⟩) ty
      exact ⟨_, _, _, _, δ₁, _, l ⟨U, t⟩, e, expSym_18 (l _) addBound_3 addBound_2 pc m₁ m inlInr_2, (h (.inl ⟨U, t⟩) _ j (countableMvPolynomial.mul_left dp)).2 δ₁ t₁ σ u₁ F m₁⟩
  · have : π ≠ 0 := by
      rintro rfl
      exact hp.ne_zero (by simpa [Nat.sub_ne_zero_of_lt hp.one_lt] using e)
    rw [div_mul_div_cancel₀ this, div_self ((map_ne_zero σ).2 this)]
  · obtain ⟨u₁, m₁⟩ := mk ⟨U, t⟩ σ (.inl F)
    exact ⟨_, _, _, _, _, l ⟨U, t⟩, expSym_18 (l _) addBound_3 addBound_2 pc m₁ m hp.pos, h _ σ u₁ π F m₁ e⟩

end PureShimura.HeckeFrobenius.hRBoundIdentity
