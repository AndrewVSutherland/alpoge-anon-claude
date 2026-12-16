import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.TransitionMap
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.CoeNoIndex
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.ForallImpCoe5
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.SizeBounds.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.FixedLocusForms.Ab.H
open Matrix Complex PureShimura.L PureShimura.InvariantKernel PureShimura.AutomorphicForms.P PureShimura.FixedLocusForms.Bc
open W (TrdegOverCondition_2 matrixInProof_6 aevalIff_2 IsStarProjectionCondition PrimeMatrixCondition DenMatrixCondition matrixInProof_7 SecNilIsNilpotentSecData submoduleAddSubmonoid subgroupRingAut subgroupInProof_4 CardCondition PowLePowRightOneLeTwoCondition)
open AutomorphicForms (adjoinEqA)
open SiegelModularVarieties (Pt matrixSymplecticGroup)
section
variable {g : ℕ} (M N b c p : ℕ) (q : ℚ) (D : Dt) (l : FlipCondition D.n ℚ) (r : Fin D.n → matrixSymplecticGroup g ℚ) (τ : MatrixMvPolynomialCondition D.n ℝ → Pt g) (𝒥 : MatrixMvPolynomialCondition D.n ℝ → ℂ)
  (Γ : Subgroup (memPts D.n)) (X : ℕ)
variable {M N b c p q D l r τ 𝒥 Γ X}
end
theorem matrixGt_57 (mulNonsingInvCancelLeftDetSmul : SubsemiringDepMatrixCondition_6) (expMemC_2 : MatrixSubringCondition_12) (addBoundMvPolynomial : MvPolynomialSubringCondition_10) {D₀ H₀ : Dt} {t₀ φ₀ c₀} (s₀ : IsStarProjectionCondition D₀) (i₀ : D₀.subsemiringDep D₀ t₀) (q₀ : t₀ * t₀ = 1)
    (u₀ : MatrixRankEvalDistinctSpanData D₀ t₀ H₀ φ₀ c₀) (n : ℕ) : PureShimuraBounds.SizeBounds.matrixInProof_7 ((PureShimuraBounds.SizeBounds.subringInProof_5 D₀).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 t₀).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 H₀).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 φ₀).depGt (PureShimuraBounds.SizeBounds.subringInProof_5 n))))) (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 65) PureShimuraBounds.SizeBounds.subringInProof_5 fun (q' : ℚ) => PureShimuraBounds.SizeBounds.matrixInProof_7 ((PureShimuraBounds.SizeBounds.subringInProof_5 D₀).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 t₀).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 H₀).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 φ₀).depGt (PureShimuraBounds.SizeBounds.subringInProof_5 n))))) (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 65) PureShimuraBounds.SizeBounds.subringInProof_5 fun (p : ℕ) => PureShimuraBounds.SizeBounds.matrixInProof_7 ((PureShimuraBounds.SizeBounds.subringInProof_5 D₀).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 t₀).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 H₀).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 φ₀).depGt (PureShimuraBounds.SizeBounds.subringInProof_5 n))))) (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 65) PureShimuraBounds.SizeBounds.subringInProof_5 fun (p' : ℕ) => 0 < p ∧ 0 < p' ∧ ∀ g q c, PureShimuraBounds.SizeBounds.matrixInProof_7 ((PureShimuraBounds.SizeBounds.subringInProof_5 D₀).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 t₀).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 H₀).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 φ₀).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 n).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 g).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 q).depGt (PureShimuraBounds.SizeBounds.subringInProof_5 c)))))))) (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 66) PureShimuraBounds.SizeBounds.subringInProof_5 fun e => ∀ M N b a D ι X t α l l₀ r τ 𝒥 Γ,
      IsStarProjectionCondition D → D.n ≤ n → PrimeMatrixCondition D₀ D ι X X → matrixInProof_7 D ι (fun _ => t₀) (fun _ => t) → submonoidInProof_4 D X α → l * α = α * t → l₀ = l ∨ l₀ = 1 →
      SubringLamCondition (g := g) M N b c (p * a) q D l₀ r τ 𝒥 Γ X → ∃ H φ ι' r' zetaInProof_4 Γ', MatrixRankEvalDistinctSpanData D l H φ (aevalIff_2 (α * ι) c₀) ∧ DenMatrixCondition 1 φ ∧
        φ * ι' = α * ι * φ₀ ∧ H.n ≤ n ∧ X ≤ (X + 2) ^ e ∧ PrimeMatrixCondition H₀ H ι' ((X + 2) ^ e) ((X + 2) ^ e) ∧ (D.subsemiringDep D l ∧ l * l = 1) ∧
        SubringLamCondition M N b e (p' * a) (q * q') H 1 r' (fun x => τ (aevalIff_2 φ x + aevalIff_2 (α * ι) c₀)) zetaInProof_4 Γ' ((X + 2) ^ e) ∧
        (∀ γ ∈ Γ, isAlgebraicIff γ * l = l * isAlgebraicIff γ → ∃ γ' ∈ Γ', ∀ y, aevalIff_2 φ (arithmeticAction γ' y) + aevalIff_2 (α * ι) c₀ = arithmeticAction γ (aevalIff_2 φ y + aevalIff_2 (α * ι) c₀)) ∧
        ∀ k c₂, MvPolynomialMemEvalIsPrimeData H (fun x => τ (aevalIff_2 φ x + aevalIff_2 (α * ι) c₀)) M (N * (p' * a)) (N * b) (zetaInProof_4 ^ N) Γ' ((X + 2) ^ e) c₂ 1 k →
          MvPolynomialMemEvalIsPrimeData D τ M (N * (p * a)) (N * b) (𝒥 ^ N) Γ X ((e + 2) * c₂) l k := by
  obtain ⟨c₁, q', mulNonsingInvCancelLeftDetSmul⟩ := mulNonsingInvCancelLeftDetSmul D₀ t₀ H₀ φ₀ c₀ s₀ i₀ q₀ u₀ n
  obtain ⟨p, p', p0, p1, expMemC_2⟩ := expMemC_2 n q'
  refine ⟨q', p, p', p0, p1, fun g q c => ?_⟩
  obtain ⟨c₃, addBoundMvPolynomial⟩ := addBoundMvPolynomial q' n g q
  have : PureShimuraBounds.SizeBounds.Bd ((PureShimuraBounds.SizeBounds.subringInProof_5 D₀).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 t₀).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 H₀).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 φ₀).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 n).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 g).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 q).depGt (PureShimuraBounds.SizeBounds.subringInProof_5 c)))))))) (PureShimuraBounds.SizeBounds.subringInProof_5 c₁) (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 65) := ⟨PureShimuraBounds.SizeBounds.RelativeInequalityAt.le⟩
  have : PureShimuraBounds.SizeBounds.Bd ((PureShimuraBounds.SizeBounds.subringInProof_5 D₀).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 t₀).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 H₀).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 φ₀).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 n).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 g).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 q).depGt (PureShimuraBounds.SizeBounds.subringInProof_5 c)))))))) (PureShimuraBounds.SizeBounds.subringInProof_5 c₃) (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 65) := ⟨PureShimuraBounds.SizeBounds.RelativeInequalityAt.le⟩
  obtain ⟨e, he⟩ := PureShimuraBounds.SizeBounds.matrixSubring_4 (P := fun e => ∀ X : ℕ, X + (X * 3 + 2) ^ c₁ + (X + (X * 3 + 2) ^ c₁ + 2) ^ c₃ + (X + (X * 3 + 2) ^ c₁ + 2) ^ c ≤ (X + 2) ^ e) (by
    simpa only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one] using traceLePow (.X + (.X * 3 + 2) ^ c₁ + (.X + (.X * 3 + 2) ^ c₁ + 2) ^ c₃ + (.X + (.X * 3 + 2) ^ c₁ + 2) ^ c))
  simp only [mul_comm _ 3] at he
  refine ⟨e, fun M N b a D ι X t α l l₀ r τ 𝒥 Γ s totalDegreeIffEval toAffinePoint ex ia la instNoIndexOfNat o => ?_⟩
  obtain ⟨H, φ, ι', u, d1, e1, hToBlocks, kl, ilImpl, l2Impl, dl, lv, sp⟩ := mulNonsingInvCancelLeftDetSmul D ι X t X α l s totalDegreeIffEval toAffinePoint ex ia la
  obtain ⟨Γ', natAbsInProof_2, g1, g2⟩ := lv Γ X o.lv
  obtain ⟨hl, j, matrixMvPolynomial, hForallMemImage, hj⟩ := expMemC_2 D H l φ _ totalDegreeIffEval s ilImpl l2Impl u kl
  generalize aevalIff_2 (α * ι) c₀ = z at *
  obtain ⟨ψ, lieLeNorm⟩ := mulEqOne_8 u
  have fx : ∀ y ∈ H.X, aevalIff_2 φ y + z ∈ subgroupRingAut D (matrixInProof_6 l) := fun y m => u.evalDistinct.le ⟨y, m, rfl⟩
  obtain ⟨pairIdentity, cm⟩ : subgroupRingAut D (matrixInProof_6 l) ⊆ subgroupRingAut D (matrixInProof_6 l₀) ∧ ∀ γ, isAlgebraicIff γ * l = l * isAlgebraicIff γ → isAlgebraicIff γ * l₀ = l₀ * isAlgebraicIff γ := by
    rcases instNoIndexOfNat with rfl | rfl
    exacts [⟨subset_rfl, fun _ => id⟩, ⟨fun _ m => aIdentity_5.ge m.1, fun _ _ => by rw [mul_one, one_mul]⟩]
  have j0Impl : ∀ y ∈ H.X, j y ≠ 0 := fun y m k => (pow_pos (valuePos_30 continuousContinuous comapIdentityConnectedComponentIn (fx y m).1) p).ne (by rw [← (hj y m).1, k]; simp)
  have ac : ∀ γ ∈ Γ, ∀ γ', isAlgebraicIff γ * φ = φ * isAlgebraicIff γ' → isAlgebraicIff γ * l = l * isAlgebraicIff γ → ∀ y, aevalIff_2 φ (arithmeticAction γ' y) + z = arithmeticAction γ (aevalIff_2 φ y + z) :=
    fun γ m γ' a b y => by
      obtain ⟨_, -, k⟩ := g1 γ m b
      rw [← aevalIffEqArithmeticAction, ← aevalIffIdentity, ← a, aevalIffIdentity, aevalIffEqArithmeticAction, arithmeticAction, arithmeticAction, mulVec_add]
      exact congrArg _ k.symm
  have hX := he X
  have m1 : (X + X + 2) ^ c₁ ≤ (3 * X + 2) ^ c₁ := Nat.pow_le_pow_left (by omega) _
  have tj : ∀ y i, fderivEqAdd H (fun x => τ (aevalIff_2 φ x + z)) M (N * b) ((fun y => 𝒥 (aevalIff_2 φ y + z) * j y ^ a) ^ N) y i =
      j y ^ (a * N) * fderivEqAdd D τ M (N * b) (𝒥 ^ N) (aevalIff_2 φ y + z) i := fun y i => by simp only [fderivEqAdd, Pi.pow_apply]; ring
  have co : ∀ γ ∈ Γ, ∀ γ', isAlgebraicIff γ * φ = φ * isAlgebraicIff γ' → isAlgebraicIff γ * l = l * isAlgebraicIff γ → ∀ y ∈ H.X, ∀ k,
      j (arithmeticAction γ' y) ^ (a * N * k) * D.castGt (adjoinEqA D γ) (aevalIff_2 φ y + z) ^ (N * (p * a) * k) =
        H.castGt (adjoinEqA H γ') y ^ (N * (p' * a) * k) * j y ^ (a * N * k) := fun γ m γ' a b y v k => by
    rw [mul_comm N, mul_comm N, mul_assoc p, mul_assoc p, mul_assoc p', mul_assoc p', pow_mul _ p, pow_mul _ p', ← mul_pow, ← mul_pow,
      (hj y v).2 γ (o.lv.1 m) γ' a b]
  refine ⟨H, φ, ι', _, fun y => 𝒥 (aevalIff_2 φ y + z) * j y ^ a, Γ', u, d1, e1, u.hom.2.1.ge.trans ((rank_le_height φ).trans totalDegreeIffEval), by omega,
    impOfNatLe_3 hToBlocks (by omega), ⟨ilImpl, l2Impl⟩, ⟨submonoidEnd_6 (addBoundMvPolynomial D l₀ r τ (X + (3 * X + 2) ^ c₁) totalDegreeIffEval s (impOfNatLe_3 toAffinePoint (by omega)).2.2.2.2.1
      (submonoidEnd_6 o.comapIffValuation (by omega)) l H φ z pairIdentity ilImpl l2Impl (impDenIdentity dl (by omega)) u d1 kl) (by omega),
      ⟨hfMulApply ((hl _).2 ⟨𝒥, o.finrankEqProd.1, fun _ _ => rfl⟩) matrixMvPolynomial.1 a, o.finrankEqProd.2.imp fun C k => ⟨k.1, fun y m => ?_⟩⟩,
      ⟨natAbsInProof_2.1, natAbsInProof_2.2.1, natAbsInProof_2.2.2.trans ((Nat.pow_le_pow_left (by omega) _).trans (show (3 * X + 2) ^ c₁ ≤ _ by omega))⟩,
      fun γ' m _ T y _ v => ?_⟩, fun γ m b => ?_, fun k c₂ ⟨m, oneMemPow, F, ⟨f1, f2⟩, f3Impl⟩ => ?_⟩
  · rw [← k.2 _ (pairIdentity (fx y m.1)), pow_mul, pow_mul, ← (hj y m.1).1, norm_mul, norm_pow]; ring
  · obtain ⟨γ, m', a1, a2⟩ := (g2 γ').1 m
    have := co γ m' γ' a1 a2 y v.1.1 1
    simp only [mul_one] at this
    refine cardCondition_5 (o.fr γ m' (cm γ a2) _ _ (pairIdentity (fx y v.1.1)).2 ((sp y v.1.1 T).1 v)) ?_
      (pow_ne_zero (a * N) (j0Impl _ (arithmeticActionMembership (subgroupEquiv_2 (natAbsInProof_2.1 m)) v.1.1))) one_ne_zero ?_
    · have h1 := he (X + T)
      have h2 : (X + (X + X + T + 2) ^ c₁ + 2) ^ c ≤ (X + T + (3 * (X + T) + 2) ^ c₁ + 2) ^ c := by gcongr <;> omega
      have h3 : (X + T + 2) ^ e ≤ ((X + 2) ^ e + T + 2) ^ e := Nat.pow_le_pow_left (by omega) _
      exact_mod_cast (by omega : (X + (X + X + T + 2) ^ c₁ + 2) ^ c ≤ ((X + 2) ^ e + T + 2) ^ e)
    rintro (i | i)
    · rw [Sum.elim_inl, Sum.elim_inl, tj, ac γ m' γ' a1 a2, one_mul]
    · simp only [Sum.elim_inr, Pi.smul_apply, smul_eq_mul, tj, one_mul, ← mul_assoc (j _ ^ _), this, mul_assoc (H.castGt _ _ ^ _)]
  · obtain ⟨γ', a, -⟩ := g1 γ m b
    exact ⟨γ', (g2 γ').2 ⟨γ, m, a, b⟩, ac γ m γ' a b⟩
  have w := fun y m => pow_ne_zero (a * N * k) (j0Impl y m)
  have minpolyIdentity := fun i => (subalgebraInProof_6 H).mul_mem (arithmeticActionIff.1 (f1 i)).1 ((subalgebraInProof_6 H).pow_mem hForallMemImage (a * N * k))
  choose G submonoidInProof G2 using fun i => (hl _).1 (minpolyIdentity i).1
  have MvPolynomialIdealCondition : ∀ i, ∀ y ∈ H.X, F y i = j y ^ (a * N * k) * G i (aevalIff_2 φ y + z) := fun i y m => by
    rw [← G2 i y m, Pi.mul_apply, Pi.pow_apply, inv_pow, mul_comm (F y i), mul_inv_cancel_left₀ (w y m)]
  refine ⟨m, oneMemPow.trans (by exact_mod_cast logHeightLeFinrank_2 (t := X + k) (Nat.pow_le_pow_left (by omega) e) (Nat.zero_le _) (by omega) le_rfl),
    fun x i => G i x, ⟨fun i => ⟨⟨submonoidInProof i, ?_⟩, fun γ m b => ?_⟩, fun f h => ?_⟩, fun T x v v' => ?_⟩
  · obtain ⟨-, C, J, h⟩ := minpolyIdentity i
    obtain ⟨C', h'⟩ := existsDifferentiableOnMetric ψ (-aevalIff_2 ψ z) C J
    refine ⟨C', J, u.evalDistinct ▸ Set.forall_mem_image.2 fun y m => ?_⟩
    exact ((congrArg norm (G2 i y m)).ge.trans (h y m)).trans ((congrArg (fun x => C * (1 + ‖x‖) ^ J) (lieLeNorm y)).ge.trans (h' _))
  · obtain ⟨γ', a1, -⟩ := g1 γ m b
    have m' := (g2 γ').2 ⟨γ, m, a1, b⟩
    refine u.evalDistinct ▸ Set.forall_mem_image.2 fun y v => mul_left_cancel₀ (w _ (arithmeticActionMembership (subgroupEquiv_2 (natAbsInProof_2.1 m')) v)) ?_
    rw [← ac γ m γ' a1 b, ← MvPolynomialIdealCondition i _ (arithmeticActionMembership (subgroupEquiv_2 (natAbsInProof_2.1 m')) v), ← mul_assoc, co γ m γ' a1 b y v, mul_assoc, ← MvPolynomialIdealCondition i y v]
    exact (arithmeticActionIff.1 (f1 i)).2 γ' m' y v
  · obtain ⟨⟨h1, C, J, h2⟩, h3⟩ := h
    obtain ⟨C', h'⟩ := existsDifferentiableOnMetric φ z C J
    obtain ⟨β, hβ⟩ := f2 (fun y => j y ^ (a * N * k) * f (aevalIff_2 φ y + z)) (arithmeticActionIff.2 ⟨(subalgebraInProof_6 H).mul_mem ((subalgebraInProof_6 H).pow_mem matrixMvPolynomial _)
      ⟨(hl _).2 ⟨f, h1, fun _ _ => rfl⟩, C', J, fun y m => (h2 _ (fx y m)).trans (h' y)⟩, fun γ' m y v => by
        obtain ⟨γ, m', a1, a2⟩ := (g2 γ').1 m
        rw [ac γ m' γ' a1 a2, h3 γ m' a2 _ (fx y v), ← mul_assoc, co γ m' γ' a1 a2 y v, mul_assoc]⟩)
    refine ⟨β, u.evalDistinct ▸ Set.forall_mem_image.2 fun y m => mul_left_cancel₀ (w y m) ((hβ y (aIdentity_5.ge m)).trans ?_)⟩
    rw [← smul_eq_mul, ← dotProduct_smul]
    exact congrArg _ (funext fun i => MvPolynomialIdealCondition i y m)
  obtain ⟨y, m, rfl⟩ := u.evalDistinct.ge ⟨v'.1.1, v⟩
  refine cardCondition_5 (f3Impl _ y (powIdentityIdentity y) ((sp y m T).2 v')) ?_ one_ne_zero (w y m) ?_
  · have h1 := he (X + T + k)
    have h2 : (X + X + T + 2) ^ c₁ ≤ (3 * (X + T + k) + 2) ^ c₁ := Nat.pow_le_pow_left (by omega) _
    exact_mod_cast logHeightLeFinrank_2 (t := X + T + k) (Nat.pow_le_pow_left (by omega) e) (show (X + X + T + 2) ^ c₁ ≤ _ by omega) (by omega) le_rfl
  rintro (i | i)
  · rw [Sum.elim_inl, Sum.elim_inl, tj, mul_pow, ← pow_mul, one_mul]
  · exact (one_mul _).trans (MvPolynomialIdealCondition i y m)
end PureShimura.FixedLocusForms.Ab.H
