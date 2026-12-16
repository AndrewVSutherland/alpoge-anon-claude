import P.SpecialClosureComplexity.AdicGaloisRepresentations.LeftCommSpectrum

set_option autoImplicit false
noncomputable section
namespace PureShimura.GaloisRepresentations.B
open Matrix NumberField Module L AdicIndexBounds.NormNatCastEqOneIffPadicTheory
open SubgroupZModCondition (MatrixSubmoduleArithmeticAction isAlgebraicIff MvPolynomialIsHomogeneousCondition_2 subringInProof)
open E (snocLast PushLamCondition canonicalHeights_3 EqvSymCondition)
open SpecialClosureComplexity hiding valuationSubringInProof GeneralPositionImpl InjInjectivePadicValNatData
open AdicIndexBounds (Val matrixInProof_25 valuationSubringInProof subIffIdeal)
open InvariantKernel (matrixInProof_8)
variable {S : EvenAevalIdentityValuationData}
theorem topInProof_11 {D : Dt} {U₀} (h : Top.SubmoduleForAllDataCondition D U₀) : Top.CastAddCondition D := let ⟨E, p, a, _⟩ := h.2; ⟨E, p, a⟩
theorem cLtP {p c r : ℕ} (v : MatrixSubmoduleArithmeticAction p) (h : ¬ p ∣ r) (d : c.factorial ∣ r) : c < p :=
  not_le.1 fun a => h ((v.hp.1.dvd_factorial.2 a).trans d)
theorem topFactorialBound (chartAtEqFderiv : EqvSymCondition → SubmoduleFiniteDimensionalCondition) (fullCondition_65 : NumberFieldMatrixCondition) (natDegreeBound : PrimeMatrixCondition_6) (ne : MvPolynomialCharZeroCondition) (oneLtValuation : NumberFieldMvPolynomialCondition_2) (log : EncArrCondition) (fullCondition_66 : CenLieCondition) (submoduleBound_3 : MatrixPrimeCondition) (x : Ext S) : SubmoduleSubalgebraCondition_5 S := by
  intro D U₀ s y hy k η R i σ hi hh top l _ v ε τ e hτ
  obtain ⟨r₀, _, r2, factorialBound⟩ := x.prodEqZero.1 D U₀ s
  obtain ⟨c, c', ζ, c0, az, prodEqZero⟩ := x.prodEqZero.2.1 D (topInProof_11 s) r₀ r2
  obtain ⟨_, valuationLtOne⟩ := x.ar.2.2.2.1 D
  obtain ⟨r, tendstoGtAtTop, -, valuationLtOne⟩ := valuationLtOne y k η hi hh
  obtain ⟨_, st⟩ := polynomialIdentity_2 natDegreeBound ne oneLtValuation log fullCondition_66 D l
  obtain ⟨_, pl⟩ := surjectiveIffValuation (chartAtEqFderiv x.ar.2.1) fullCondition_65
  have := hi.2.1
  have analyticAtInProof := (Fact.out : l.Prime).pos
  have o : submoduleInProof_28 (K R (l ^ 2 * (9 * r₀)) ⊓ (matrixInProof_61 (IntermediateField.adjoin ℚ {ζ})).subgroupOf (matrixInProof_61 k)) := (submoduleInProof_221 R (by positivity)).degreeOfLeN
    ⟨_, IntermediateField.adjoin.finiteDimensional az.isIntegral, fun _ a => a⟩
  obtain ⟨g₁, a1, N, a2, j, a3, -, a4Impl, ackBound_2⟩ := st R v.κ _ _ 1 (one_mem _) (inf_le_left.trans (monotoneLe_2 (dvd_mul_right _ _))) le_rfl
    (fun g a b c => mul_mem (mul_mem a c) (inv_mem a)) (o.comapDistinct fullCondition_65)
  obtain ⟨k', _, o'⟩ := (o.degreeOfLeN (submoduleInProof_221 R (pow_pos analyticAtInProof j))).mono a4Impl
  obtain ⟨r', r1, u⟩ := matrixPos_5 fullCondition_65 (k ⊔ k')
  replace u := finiteDimensionalMatrix u (dvd_mul_right r' (r * (c' + l + 3).factorial))
  obtain ⟨p, w, g, b1Impl, b2Impl, b3Impl, b4Impl, -⟩ := pl k N g₁ _ (a3 g₁ a1) (by positivity) ⟨k', inferInstance, o'⟩
    (fun q O σ a b c d => matrixBound_23 le_sup_left (u q O σ a b c d)) fun q O σ a b c d => o' σ (matrixBound_23 le_sup_right (u q O σ a b c d))
  have p3Impl := cLtP w b3Impl ((dvd_mul_left _ _).mul_left _)
  obtain ⟨m1, prodEqMul⟩ := mul_mem a1 (a2 b1Impl)
  obtain ⟨γ, mk⟩ := R.ex (g₁ * g)
  obtain ⟨E, f, z, ω, 𝔱, δ₀, δ, prodEqZero, -⟩ := prodEqZero p w y γ b2Impl (factorialBound y hi.1 hy) ((expSymIff (by omega) mk).1 (monotoneLe_2 ((dvd_mul_left _ _).mul_left _) m1))
    (by omega) (b4Impl ▸ matrixIff_2.1 prodEqMul _ (IntermediateField.mem_adjoin_simple_self ℚ ζ))
    (valuationLtOne p w (mt (fun d => (d.mul_right _).mul_left _) b3Impl) (b4Impl ▸ matrixIff_2.1 (g₁ * g).2)) (b4Impl ▸ mk)
  have t := submoduleBound_3 D _ k y R _ p w r₀ γ c E f z ω 𝔱 δ₀ δ (by omega) mk prodEqZero
  obtain ⟨W, -, w1Impl, w2Impl, submoduleExpSym, -⟩ := t l (by omega)
  obtain ⟨W', -, submoduleInProof_20, hValuationEqMax, mvPolynomialEval, -⟩ := t 3 (by omega)
  refine (ackBound_2 g b1Impl ε e τ hτ).trans ?_
  rw [one_mul, ← powIdentity_72 v.κ oneLtValuation log (monotoneLe_2 (dvd_mul_right _ _) m1) e (mul_pos (mul_pos c0 prodEqZero.frob.1) one_pos), powEqMatrix_2 _ fullCondition_66 w1Impl w2Impl submoduleExpSym e,
    ← powEqMatrix_2 i fullCondition_66 submoduleInProof_20 hValuationEqMax mvPolynomialEval e]
  exact top.2 ε e _ (pow_mem (monotoneLe_2 (R := R) ((dvd_mul_right _ _).mul_left _) m1) _)
theorem hasDerivAtEqEta (x : NumberFieldPrimeCondition S) {D : Dt} (s : Top.CastAddCondition D) : ∃ c : ℕ, ∀ {y k η} (R : PrimeMatrixLimTopData (S.C D) k y) (N : ℕ) (X : ℝ), (S.C D).subalgebraInProof k y →
    (S.C D).DerivationMvPolynomialCondition k y η → 0 < N → finrank ℚ k + η + 2 ≤ X → N ≤ X ^ 4 → ∃ r : ℕ, 0 < r ∧ Real.log r ≤ X ^ c ∧
      ∀ j, PrimeAlgebraicNumbersCondition r (K R (N ^ j)) := by
  obtain ⟨c, n, h⟩ := x D s
  refine ⟨c + 4 * (n ^ 2 + 1) + 1, fun {y k η} R N X a b inlInr_2 p q => ?_⟩
  obtain ⟨r, tendstoGtAtTop, r1, h⟩ := h y k η a b
  have := b.1
  have t : ∀ l ∈ N.primeFactors, 0 < l * Nat.card (GL (Fin n) (ZMod l)) ∧ l * Nat.card (GL (Fin n) (ZMod l)) ≤ l ^ (n ^ 2 + 1) :=
    fun l m => by
    have := Fact.mk (Nat.prime_of_mem_primeFactors m)
    exact ⟨mul_pos this.out.pos Nat.card_pos, pow_succ' l _ ▸ Nat.mul_le_mul_left _
      (cardEqPow_6 n l ▸ Nat.card_le_card_of_injective _ Units.val_injective)⟩
  have o := Finset.prod_pos fun l m => (t l m).1
  refine ⟨_, mul_pos tendstoGtAtTop o, ?_, fun j q O σ u v w i => (R.ex σ).elim fun γ m => (expSymIff (pow_pos inlInr_2 j) m).2 (h _ q O σ γ (pow_pos inlInr_2 j) u
    (mt (·.mul_right _) v) (fun l f g => mt (fun d => (d.trans (Finset.dvd_prod_of_mem (a := l) (fun l => l * Nat.card (GL (Fin n) (ZMod l))) (Nat.mem_primeFactors.2
      ⟨f, f.dvd_of_dvd_pow g, inlInr_2.ne'⟩))).mul_left _) v) w (fun a b c => i a c b) (matrixIff_2.1 σ.2) m)⟩
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
  refine addLePow_6 (le_trans (by simp; positivity) p) (r1.trans (pow_le_pow_left₀ (by positivity) p c))
    ((Real.log_le_self (by positivity)).trans (le_trans ?_ (powMulPowLePowLeft q _)))
  exact_mod_cast (Finset.prod_le_prod fun l m => (t l m).2).trans (by
    rw [Finset.prod_pow]; exact Nat.pow_le_pow_left (Nat.le_of_dvd inlInr_2 N.prod_primeFactors_dvd) _)
theorem ackBound (a a' n n' b b' c : ℕ) : ∃ e : ℕ, ∀ X I d N s t t' : ℝ, 2 ≤ X → 0 ≤ I → 0 ≤ d → 0 ≤ N → 0 ≤ s + (t + t') → d ≤ X ^ 1 → N ≤ X ^ 4 →
    s ≤ X ^ 1 → t ≤ X ^ b → t' ≤ X ^ b' → I ≤ a' * (a * (N ^ n * N ^ n')) → (I * d + (s + (t + t')) + 2) ^ c ≤ X ^ e :=
  ⟨_, fun _ _ _ _ _ _ _ x _ _ _ _ d N s t t' I => powMulPowLePowLeft (addLePow_6 x (addLePow_6 x (powAddMulLeMul x (I.trans (powAddMulLeMul x (powBoundInProof_41 x a') (powAddMulLeMul x (powBoundInProof_41 x a)
    (powAddMulLeMul x (powMulPowLePowLeft N n) (powMulPowLePowLeft N n'))))) d) (addLePow_6 x s (addLePow_6 x t t'))) (x.trans_eq (pow_one _).symm)) c⟩
theorem polynomialIdentityLog (chartAtEqFderiv : EqvSymCondition → SubmoduleFiniteDimensionalCondition) (fullCondition_65 : NumberFieldMatrixCondition) (natDegreeBound : PrimeMatrixCondition_6) (ne : MvPolynomialCharZeroCondition) (oneLtValuation : NumberFieldMvPolynomialCondition_2) (log : EncArrCondition) (fullCondition_66 : CenLieCondition) : ExtArtinLSeriesCondition S := fun x D D' s s' => by
  obtain ⟨a, st⟩ := polynomialIdentity_2 natDegreeBound ne oneLtValuation log fullCondition_66 D 3
  obtain ⟨a', st'⟩ := polynomialIdentity_2 natDegreeBound ne oneLtValuation log fullCondition_66 D' 3
  obtain ⟨b, zMod_10⟩ := hasDerivAtEqEta x.prodEqZero.2.2.2.2.2 s
  obtain ⟨b', hPrimRed⟩ := hasDerivAtEqEta x.prodEqZero.2.2.2.2.2 s'
  obtain ⟨c, pl⟩ := surjectiveIffValuation (chartAtEqFderiv x.ar.2.1) fullCondition_65
  refine (ackBound a a' (D.n ^ 2) (D'.n ^ 2) b b' c).imp fun e h y y' k η R R' i N r g₀ h1 h2 h3 h4 inlInr_2 tendstoGtAtTop u m m' => ?_
  have := h1.2.1
  have hValuePos_3 := h2.1
  have analyticAtInProof := Real.log_natCast_nonneg r
  have n1 : (1 : ℝ) ≤ N := by exact_mod_cast inlInr_2
  have d0 : (0 : ℝ) ≤ finrank ℚ k := by positivity
  have M0 : 0 < 3 ^ 2 * N := by positivity
  generalize hX : finrank ℚ k + η + N + Real.log r + 2 = X
  have powBoundInProof_2 : 3 ≤ X := by linarith
  have powBoundInProof_3 : ((3 ^ 2 * N : ℕ) : ℝ) ≤ X ^ 4 := by
    push_cast; exact powAddMulLeMul (e := 2) (f := 2) (by linarith) (by nlinarith) (by nlinarith)
  obtain ⟨t, t0, t1, t2⟩ := zMod_10 R _ X h1 h2 M0 (by linarith) powBoundInProof_3
  obtain ⟨t', t3Impl, univPiFinset, ltOfLeOfNeSubAddCancel⟩ := hPrimRed R' _ X h3 h4 M0 (by linarith) powBoundInProof_3
  have le : K R (3 ^ 2 * N) ⊓ K R' (3 ^ 2 * N) ≤ K R (3 ^ 2) ⊓ K R' (3 ^ 2) := inf_le_inf (monotoneLe_2 (dvd_mul_right _ _)) (monotoneLe_2 (dvd_mul_right _ _))
  have op := fun j => (submoduleInProof_221 R (pow_pos M0 j)).degreeOfLeN (submoduleInProof_221 R' (pow_pos M0 j))
  have ddImpl : ∀ j j', j ≤ j' → 3 ^ j ∣ (3 ^ 2 * N) ^ j' := fun j j' f => pow_dvd_pow_of_dvd_of_le ((dvd_pow_self 3 two_ne_zero).mul_right N) f
  obtain ⟨g₁, a1, A, a2, j, a3, a4Impl, ackBound_2, ackBound_3⟩ := st R i _ _ g₀ (show g₀ ∈ K R (3 ^ 2) ⊓ K R' (3 ^ 2) from ⟨m, m'⟩) inf_le_left le
    (fun g _ x b => Subgroup.Normal.conj_mem inferInstance x b g) (Subgroup.index_inf_ne_zero (indexDistinct R M0).1 (indexDistinct R' M0).1)
  have s1 : ∀ j', K R ((3 ^ 2 * N) ^ (j + j' + 1)) ⊓ K R' ((3 ^ 2 * N) ^ (j + j' + 1)) ≤ A := fun j' => le_trans (le_inf (inf_le_inf
    (monotoneLe_2 (dvd_pow_self _ (by omega))) (monotoneLe_2 (dvd_pow_self _ (by omega)))) (inf_le_left.trans (monotoneLe_2 (ddImpl _ _ (by omega))))) ackBound_2
  have m1 := mul_mem (show g₀ ∈ K R (3 ^ 2) ⊓ K R' (3 ^ 2) from ⟨m, m'⟩) (le a1)
  obtain ⟨g₂, b1Impl, B, b2Impl, j', b3Impl, b4Impl, pointSubmoduleLePow, phiInProof⟩ := st' R' i _ A _ m1 inf_le_right (a2.trans le) a3 (((op _).mono (s1 0)).comapDistinct fullCondition_65)
  have s2 := (le_inf (s1 j') (inf_le_right.trans (monotoneLe_2 (ddImpl j' _ (by omega))))).trans pointSubmoduleLePow
  obtain ⟨p, v, g, c1, c2, c3Impl, ofNatCond, ofNatCond_2⟩ := pl k B (g₀ * g₁ * g₂) (r * (t * t')) (b3Impl _ (mul_mem m1 (le (a2 b1Impl)))) (by positivity)
    ((op _).mono s2) (finiteDimensionalMatrix u (dvd_mul_right _ _)) fun q O σ a b c d => s2 ⟨t2 _ q O σ a (mt (fun f => (f.mul_right _).mul_left _) b) c d,
      ltOfLeOfNeSubAddCancel _ q O σ a (mt (fun f => (f.mul_left _).mul_left _) b) c d⟩
  have prodEqMul := mul_mem b1Impl (b2Impl c1)
  have maxLeMaxRightMap := mul_mem m1 (le (a2 prodEqMul))
  have modelInProof : g₀⁻¹ * (g₀ * g₁ * g₂ * g) ∈ K R (3 ^ 2 * N) ⊓ K R' (3 ^ 2 * N) := by simpa only [mul_assoc, inv_mul_cancel_left] using mul_mem a1 (a2 prodEqMul)
  rw [← mul_assoc] at maxLeMaxRightMap
  refine ⟨p, v, _, c2, ofNatCond, mt (·.mul_right _) c3Impl, ⟨maxLeMaxRightMap.1, mul_assoc _ g₂ g ▸ ackBound_3 _ prodEqMul⟩, ⟨maxLeMaxRightMap.2, phiInProof g c1⟩,
    mulIff_12.2 (monotoneLe_2 (dvd_mul_left _ _) modelInProof.1), mulIff_12.2 (monotoneLe_2 (dvd_mul_left _ _) modelInProof.2), ofNatCond_2.trans ?_⟩
  rw [Nat.cast_mul, Nat.cast_mul, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
  refine h X _ _ _ _ _ _ (by linarith) (by positivity) d0 (by positivity) (by positivity) (by linarith) powBoundInProof_3 (by linarith) t1 univPiFinset ?_
  exact_mod_cast b4Impl.trans (Nat.mul_le_mul_left _ (a4Impl.trans (Nat.mul_le_mul_left _
    (Subgroup.index_inf_le.trans (Nat.mul_le_mul (indexDistinct R M0).2 (indexDistinct R' M0).2)))))
end PureShimura.GaloisRepresentations.B
