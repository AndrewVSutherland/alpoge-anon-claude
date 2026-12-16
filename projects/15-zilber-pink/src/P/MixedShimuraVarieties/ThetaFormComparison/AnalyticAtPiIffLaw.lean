import P.MixedShimuraVarieties.ThetaFormComparison.DynamicalSetting
import P.MixedShimuraVarieties.ThetaFormComparison.NormBound
import P.MixedShimuraVarieties.MixedShimuraData.MonoDepGt
import P.MixedShimuraVarieties.ThetaFormComparison.ZeroMulVecToC
import P.MixedShimuraVarieties.MixedShimuraData.SolveMulVecAdd
import P.MixedShimuraVarieties.ThetaFormComparison.NumDivDenNatAbsMul

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.commuteInProof
open Matrix Complex MvPolynomial PureShimura MixedShimura MixedShimura.ModelSequenceOfBlowupsCondition MixedShimura.S SubmoduleFinAttributeCandData
open OptimalSubvarieties (co ssImpl matrixInProof_12)
open PureShimura.AutomorphicForms (cardEqT)
variable {n g r : ℕ} {D : Datum n} {μ₀ : MatrixMvPolynomialCondition n ℂ} {B : SubmoduleFinAttributeCandData g} {𝔲 : OptimalSubvarieties.Sub r} {e : RankMatrixCondition D μ₀ r B 𝔲} {W : Set (B.P r)}

theorem analyticAtGtMatrix (a : SubmoduleFrameSubalgebraEmbGraphData) (w : W ⊆ B.X r) (M : ℕ) (k) : subringInProof_2 W fun z => co M z.1 k := fun _ _ Φ v h m =>
  (((a.b.hB1 g r).1 _ (w m.self_of_nhds).1).2.2.1 _).comp (f := fun v i j => (Φ v).1 i j)
    (analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.2 fun j => analyticAt_pi_iff.1 h (.inl (i, j)))
theorem subringGt_26 (y : LieCanonicalHeightsAddBoundGraphData) (w : W ⊆ B.X r) {f} (hf : B.D.OpensDifferentiableAtToMulData f) : subringInProof_2 W fun z => f z.2 := fun _ _ Φ v h m =>
  let ⟨_, p, q⟩ := ((y.differentiableMulVecLin B.D).2.1 f hf).2.1
  ((p _ ⟨_, (w m.self_of_nhds).2, rfl⟩).comp (f := fun v => B.D.co B.D.y₀ (Φ v).2)
    (analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.1 h (.inr i))).congr (m.mono fun _ m => (q _ (w m).2).symm)
def smImpl (T : SiegelModularVarieties.Pt (g + r)) : ℝ := ∑ p : Fin r × Fin r, |(ssImpl T p.1 p.2).im|
theorem expEqC (a : SubmoduleFrameSubalgebraEmbGraphData) (auImpl : SubfieldCountableCondition) (fx : CharZeroIntermediateFieldCondition_7) (im : ComapIdentityOfRealCondition) (h₀ : μ₀ ∈ pts D) {q σ} (N : LamMatrixCondition e q σ) {b δ k : ℕ} (sr : SubmoduleSystemMatrixCondition e b) {Γ}
    {s : Finset (MatrixMvPolynomialCondition n ℚ)} {f : MatrixMvPolynomialCondition n ℚ → FrameMatrix D μ₀ → ℂ} (hf : ∀ χ ∈ s, matrixInProof_38 δ χ ∧ IsForm D μ₀ Γ k χ (f χ)) : ∃ C c : ℝ, ∀ μ ∈ hermitianDomain D μ₀, ∃ F,
      IsFrame D μ₀ μ F ∧ ‖∑ χ ∈ s, f χ F‖ ≤ C * Real.exp (smImpl (e.σ μ).1) ^ (8 * b * δ * b) ∧
        ‖mvPolynomialInProof_9 σ (of F)‖ ^ 2 * (detLaw (e.σ μ).1 * cardEqT B.D (e.σ μ).2 ^ q) = c := by
  have m₀ : μ₀ ∈ hermitianDomain D μ₀ := mem_connectedComponentIn h₀
  obtain ⟨_, _, hi⟩ := im n D μ₀ h₀ g r B 𝔲 e
  obtain ⟨F, f1⟩ : ∃ F, IsFrame D μ₀ μ₀ F := let ⟨_, l, _⟩ := (fx n D μ₀ h₀ g r B 𝔲 e _ m₀).2; ⟨_, l⟩
  choose! C hC using fun χ m => (hf χ m).2.bdd _ _ f1
  refine ⟨(∑ χ ∈ s, C χ) * Real.exp (smImpl (e.σ μ₀).1) ^ (8 * b * δ * b), ‖mvPolynomialInProof_9 σ (of F)‖ ^ 2 * (detLaw (e.σ μ₀).1 * cardEqT B.D (e.σ μ₀).2 ^ q),
    fun μ m => ?_⟩
  obtain ⟨A, t, a1, a2, a3, -, ackBound_2⟩ := (hi μ m).2
  obtain ⟨a4Impl, ackBound_2⟩ := ackBound_2 F f1
  have c := (G D ℂ 2).smul_mem I (mvPolynomialDistBound a2)
  have sh := ComapIdentityIsGaloisCondition.shift e a.G.f.coefficientNormInProof_4 a.l.extInProof_7 a.l.extInProof_9 auImpl h₀ a4Impl.1 c
  rw [add_mulVec, one_mulVec, PureShimura.L.mulVecDotProductEq, RankTransposeToCTheory.valuationBound_18 e a.l.extInProof_9 a4Impl.1 a.l.extInProof_7 a.G.f.coefficientNormInProof_4 c, neg_neg, ← a3] at sh
  obtain ⟨s1, s2, -, s3Impl⟩ := sh
  refine ⟨_, ackBound_2, ?_, ?_⟩
  swap
  · erw [N.idx _ _ a4Impl _ (neg_mem c), detLaw, s1, s2]
    exact N.nm _ _ f1 _ (mulEqLie a1) _ a4Impl.1 (by erw [mulVec_mulVec, mul_eq_one_comm.1 (ComapIdentityIsGaloisCondition.hmcImpl a1).2, one_mulVec])
  have p : ∀ T : SiegelModularVarieties.Pt (g + r), 0 ≤ smImpl T := fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have p' : ∀ (T : SiegelModularVarieties.Pt (g + r)) i j, |(ssImpl T i j).im| ≤ smImpl T := fun T i j =>
    Finset.single_le_sum (f := fun p : Fin r × Fin r => |(ssImpl T p.1 p.2).im|) (fun _ _ => abs_nonneg _) (Finset.mem_univ (i, j))
  have tb := sr.2.2.2 t a2 _ (add_nonneg (p (e.σ μ₀).1) (p (e.σ μ).1)) fun i j => by
    have k : ∀ i j, |ComapIdentityIsGaloisCondition.constantCoeffEqAdd (ComapIdentityIsGaloisCondition.toPArithmeticAction e ℝ t) i j| ≤ smImpl (e.σ μ₀).1 + smImpl (e.σ μ).1 := fun i j => by
      have u := congrArg Complex.im (congrFun₂ s3Impl i j)
      have v := congrFun₂ (ComapIdentityIsGaloisCondition.matrixIdentity_139 e a.G.f.coefficientNormInProof_4 a.l.extInProof_7 a.l.extInProof_9 a1 m₀) i j
      rw [map_smul, show ComapIdentityIsGaloisCondition.toPArithmeticAction e ℂ (comapIdentity t) = _ from (ComapIdentityIsGaloisCondition.linearCombinationApplyMatrixEq e ofRealHom.toAddMonoidHom t).symm] at u
      rw [show ComapIdentityIsGaloisCondition.constantCoeffEqAdd (ComapIdentityIsGaloisCondition.toPArithmeticAction e ℝ t) i j = (ssImpl (e.σ μ).1 i j).im - (ssImpl (e.σ μ₀).1 i j).im by
        rw [u, ← show _ = (ssImpl (e.σ μ₀).1 i j).im from v]; simp [ComapIdentityIsGaloisCondition.constantCoeffEqAdd, matrixInProof_12]]
      exact (abs_sub _ _).trans ((add_le_add (p' _ i j) (p' _ i j)).trans_eq (add_comm _ _))
    rw [show ∑ l, _ = ComapIdentityIsGaloisCondition.toPArithmeticAction e ℝ t i j by simp [ComapIdentityIsGaloisCondition.toPArithmeticAction, Fintype.linearCombination_apply, Matrix.sum_apply, mvPolynomialInProof_5],
      ComapIdentityIsGaloisCondition.ringHomEqSupport.1 ((ComapIdentityIsGaloisCondition.mulIdentity_807 e t).symm.trans ((congrArg _ a2).trans (map_smul _ _ _)))]
    have := add_nonneg (p (e.σ μ₀).1) (p (e.σ μ).1)
    obtain ⟨i | i | i, rfl⟩ := (OptimalSubvarieties.e3Impl g r).surjective i <;> obtain ⟨j | j | j, rfl⟩ := (OptimalSubvarieties.e3Impl g r).surjective j <;>
      simp [OptimalSubvarieties.analyticAtIdentity, OptimalSubvarieties.detEqFromCols, k, this]
  rw [mul_assoc, ← mul_pow, ← Real.exp_add, ← Real.exp_nat_mul, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun χ u => ?_)
  erw [(hf χ u).2.index _ (neg_mem c) _ _ a4Impl, norm_mul, mul_comm]
  refine mul_le_mul (hC χ u _ (mulEqLie a1)) ((norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_)) (norm_nonneg _)
    ((norm_nonneg _).trans (hC χ u _ a1))
  have S0 := add_nonneg (p (e.σ μ₀).1) (p (e.σ μ).1)
  generalize smImpl (e.σ μ₀).1 + smImpl (e.σ μ).1 = S at tb S0
  rw [norm_mul, show ((8 * b * δ * b : ℕ) : ℝ) * S = 8 * (b * (δ * (b * S))) by push_cast; ring]
  have z : ∀ i, ‖MixedShimura.ofRealIdentity_3 ℂ χ i * (-(I • comapIdentity t)) i‖ ≤ δ * (b * S) := fun i => by
    rw [norm_mul]
    refine mul_le_mul ?_ (by simpa [comapIdentity] using tb i) (norm_nonneg _) δ.cast_nonneg
    rw [MixedShimura.ofRealIdentity_3, norm_ratCast]
    exact_mod_cast PureShimuraBounds.B.arithmeticActionLeC ((hf χ u).1 i)
  refine mul_le_mul (by simp [abs_of_pos Real.pi_pos]; linarith [Real.pi_le_four]) ((norm_sum_le _ _).trans
    ((Finset.sum_le_card_nsmul _ _ _ fun i _ => z i).trans ?_)) (norm_nonneg _) (by norm_num)
  rw [nsmul_eq_mul, Finset.card_fin]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 sr.1) (by positivity)

theorem inlLeExp (a : SubmoduleFrameSubalgebraEmbGraphData) (y : LieCanonicalHeightsAddBoundGraphData) (auImpl : SubfieldCountableCondition) (fx : CharZeroIntermediateFieldCondition_7) (im : ComapIdentityOfRealCondition) (finrankEqProd : PtsTailGtCondition) : DynamicalSettingImpl := by
  intro n D μ₀ h₀ g r B 𝔲 e M κ _ t Λ Γ a₁ a₂ j b 𝒥 factorialBoundIdentity l1 l2Impl expLeNorm sr fs sc lw sp δ F ⟨k, kl, s, f, pairIdentity, f2⟩ μ₁ m₁ subfieldInProof_4
  obtain ⟨q, σ, N⟩ := finrankEqProd n D μ₀ h₀ g r B 𝔲 e
  obtain ⟨f, hf, f2⟩ : ∃ f : MatrixMvPolynomialCondition n ℚ → FrameMatrix D μ₀ → ℂ, (∀ χ ∈ s, matrixInProof_38 δ χ ∧ IsForm D μ₀ Γ k χ (f χ)) ∧
      ∀ μ F', IsFrame D μ₀ μ F' → (F μ = 0 ↔ ∑ χ ∈ s, f χ F' = 0) :=
    ⟨f, fun χ m => let ⟨u, v, _⟩ := pairIdentity χ m; ⟨u, v.1, v.2, v.3, v.4, v.5⟩, f2⟩
  obtain ⟨l, _, hi⟩ := im n D μ₀ h₀ g r B 𝔲 e
  obtain ⟨C₀, c₀, fb⟩ := expEqC a auImpl fx im h₀ N sr hf
  choose! F₁ f1 f3Impl f4 using fb
  have X : ∀ μ ∈ hermitianDomain D μ₀, e.σ μ ∈ B.X r := fun μ m => ((e.pt μ _).1 ⟨m, rfl⟩).1
  obtain ⟨ψ, p⟩ : ∃ ψ : B.P r → ℂ, ∀ μ F, IsFrame D μ₀ μ F → ψ (e.σ μ) = (∑ χ ∈ s, f χ F) ^ q * mvPolynomialInProof_9 σ (of F) ^ k := by
    refine ⟨fun z => (∑ χ ∈ s, f χ (F₁ (l (OptimalSubvarieties.grImpl z.1, comapIdentity z.2)))) ^ q * mvPolynomialInProof_9 σ (of (F₁ (l (OptimalSubvarieties.grImpl z.1, comapIdentity z.2)))) ^ k, fun μ F h => ?_⟩
    obtain ⟨u, u0, u1⟩ := (fx n D μ₀ h₀ g r B 𝔲 e μ h.1).1 _ _ h (f1 μ h.1)
    simp only [← (hi μ h.1).1]
    rw [← Finset.sum_congr rfl fun χ m => (hf χ m).2.wt μ F h u u0, ← Finset.sum_mul, u1, N.wt, show F₁ μ = (of F * u :) from u1]
    ring
  obtain ⟨k₁, k1Impl, h, h1, h2, C₁, h3⟩ := fs.matrixEqFinitePlace _ (X _ m₁).1
  obtain ⟨⟨C₂, w1Impl⟩, C₃, w2Impl⟩ := And.intro fs.low sc.low
  obtain ⟨a2, j0Impl, hJImpl, ht⟩ := sc.differentiableAtGtTop
  have a1 := fs.law.1
  have n0 : ∀ z ∈ B.X r, co M z.1 ≠ 0 ∧ t z.2 ≠ 0 ∧ 𝒥 z.2 ≠ 0 := fun z m => ⟨fun o => (w1Impl _ m.1).not_gt (by simp [o]),
    fun o => (w2Impl _ m.2).not_gt (by simp [o, a2.ne']), fun o => (w2Impl _ m.2).not_gt (by simp [o])⟩
  have n1 : ∀ z ∈ B.X r, intermediateFieldIdentity (co M) t z ≠ 0 := fun z m => norm_pos_iff.1
    ((mul_pos (norm_pos_iff.2 (n0 z m).1) (norm_pos_iff.2 (n0 z m).2.1)).trans_le (normBoundInProof_82 _ _))
  obtain ⟨c, c0⟩ := Function.ne_iff.1 (n1 _ (X _ m₁))
  replace c0 := mul_ne_zero_iff.1 c0
  have w : e.σ '' hermitianDomain D μ₀ ⊆ B.X r := Set.image_subset_iff.2 X
  obtain ⟨N₀, inlInr_2⟩ : ∃ N, N = 8 * b * δ * b * (q * (a₁ * j)) := ⟨_, rfl⟩
  obtain ⟨d₁, d1⟩ : ∃ N, N = 2 * (k * a₁ * j) + k₁ * (r * r * N₀) := ⟨_, rfl⟩
  obtain ⟨d₂, d2⟩ : ∃ N, N = a₂ * (q * (k * a₁)) := ⟨_, rfl⟩
  refine ⟨d₁ + d₂ + 1, fun z => ψ z ^ (a₁ * j) / 𝒥 z.2 ^ (q * (k * a₁)) *
    (eval (co M z.1) h ^ (r * r * N₀) * (co M z.1 c.1 ^ (d₂ + 1) * t z.2 c.2 ^ (d₁ + 1))), Nat.succ_pos _, ?_, fun ι _ Φ v u m => ?_,
    ⟨?_, C₀ ^ (q * (a₁ * j)) * C₁ ^ (r * r * N₀) * √((c₀ * C₂) ^ (k * a₁ * j) * C₃ ^ (q * (k * a₁))), ?_⟩, ?_, fun μ m o => ?_⟩
  · have b1Impl : ∀ {x i}, x ≤ b → SiegelOptimalBounds.Le i (δ + b) x := fun h => .subInProof_2 (h.trans le_add_self)
    have b2Impl : ∀ {x i}, x ≤ δ → SiegelOptimalBounds.Le i (δ + b) x := fun h => .subInProof_2 (h.trans le_self_add)
    have b3Impl : ∀ {i}, SiegelOptimalBounds.Le (i + 1) (δ + b) q := ((b1Impl sr.2.1).add .ackBound).lamInProof_2 N.le.2
    rw [d1, d2, inlInr_2]
    exact SiegelOptimalBounds.integralBoundEqMin (factorialBoundIdentity.mono le_add_self) (.add (.add (.add (.mul .ackBound (.mul (.mul (b2Impl kl) (b1Impl l1)) (b1Impl expLeNorm))) (.mul (b1Impl k1Impl) (.mul
      (.mul (b1Impl sr.2.1) (b1Impl sr.2.1)) (.mul (.mul (.mul (.mul .ackBound (b1Impl le_rfl)) (b2Impl le_rfl)) (b1Impl le_rfl)) (.mul b3Impl (.mul (b1Impl l1) (b1Impl expLeNorm)))))))
        (.mul (b1Impl l2Impl) (.mul b3Impl (.mul (b2Impl kl) (b1Impl l1))))) .ackBound)
  · exact (((analyticAtGt_18 fx h₀ (fun χ m => (hf χ m).2) p u m).pow _).div ((subringGt_26 y w hJImpl ι Φ v u m).pow _)
      (pow_ne_zero _ (n0 _ (w m.self_of_nhds)).2.2)).mul (((OptimalSubvarieties.UniformizingMaps.P.analyticAtGtMvPolynomial_2 (analyticAt_pi_iff.2 fun k => analyticAtGtMatrix a w M k ι Φ v u m) h).pow _).mul
        (((analyticAtGtMatrix a w M _ ι Φ v u m).pow _).mul ((subringGt_26 y w (ht _) ι Φ v u m).pow _)))
  · rintro _ ⟨μ, m, rfl⟩ _ ⟨μ', m', rfl⟩ s₀ o
    obtain ⟨γ, u, rfl⟩ := sp μ m μ' m' ⟨s₀, fun z => n1 _ (X _ m') (by rw [o, z, zero_smul]), o⟩
    obtain ⟨u0, β, u1, δ, primrecGtUnpair, wittVector, u4⟩ := lw γ u
    obtain ⟨v1, v2⟩ := N.law _ _ (f1 _ m') γ β δ (fs.law.2 β u1).1 (sc.law δ primrecGtUnpair).1 wittVector u4 μ m rfl
    obtain ⟨s₁, e1, e2⟩ := (fs.law.2 β u1).2 _ (X μ m).1
    obtain ⟨s₂, e3Impl, e4⟩ := (sc.law δ primrecGtUnpair).2 _ (X μ m).2
    have J0Impl := (n0 _ (X _ m')).2.2
    simp only [p _ _ (f1 _ m'), p _ _ ((castInProof_14 u0 m).2 (f1 _ m'))]
    rw [Finset.sum_congr rfl fun χ m => (hf χ m).2.inv γ u _ _ (f1 _ m'), ← v2]
    rw [v1] at o J0Impl ⊢
    obtain rfl : s₀ = s₁ * s₂ := smul_left_injective ℂ (n1 _ (X μ m)) (o.symm.trans (funext fun i => by
      simp only [intermediateFieldIdentity, valuationStrictBound, e1, e3Impl, Pi.smul_apply, smul_eq_mul]; ring))
    simp only [valuationStrictBound, e1, e3Impl, linearIndependentGtSubmodule h1, Pi.smul_apply, smul_eq_mul] at J0Impl ⊢
    rw [← mul_assoc (_ ^ (d₁ + d₂ + 1)), ← mul_div_assoc, div_mul_eq_mul_div, div_mul_eq_mul_div,
      div_eq_div_iff (pow_ne_zero _ J0Impl) (pow_ne_zero _ (n0 _ (X μ m)).2.2)]
    have : ∀ A S d J x x' H U V : ℂ, s₁ ^ (2 * a₁) = d ^ a₁ → s₂ ^ a₂ * x' = J ^ j * x →
        (A ^ q * (S * d * J ^ q) ^ k) ^ (a₁ * j) * ((s₁ ^ k₁ * H) ^ (r * r * N₀) * ((s₁ * U) ^ (d₂ + 1) * (s₂ * V) ^ (d₁ + 1))) * x ^ (q * (k * a₁)) =
        (s₁ * s₂) ^ (d₁ + d₂ + 1) * (A ^ q * S ^ k) ^ (a₁ * j) * (H ^ (r * r * N₀) * (U ^ (d₂ + 1) * V ^ (d₁ + 1))) * x' ^ (q * (k * a₁)) :=
      fun A S d J x x' H U V e2 e4 => calc
        _ = (A ^ q * S ^ k) ^ (a₁ * j) * ((s₁ ^ k₁ * H) ^ (r * r * N₀) * ((s₁ * U) ^ (d₂ + 1) * (s₂ * V) ^ (d₁ + 1))) *
          ((d ^ a₁) ^ (k * j) * (J ^ j * x) ^ (q * (k * a₁))) := by ring
        _ = _ := by rw [← e2, ← e4, d1, d2]; ring
    exact this _ _ _ _ _ _ _ _ _ e2 e4
  · rintro _ ⟨μ, m, rfl⟩
    have x := X μ m
    have b1Impl := ackBound (x := k * a₁) (norm_nonneg _) (norm_nonneg _) (norm_ne_zero_iff.2 (n0 _ x).2.2) (f4 μ m) (w1Impl _ x.1) (w2Impl _ x.2)
    have b2Impl := pow_le_pow_left₀ (norm_nonneg _) (f3Impl μ m) (q * (a₁ * j))
    have b3Impl := Finset.prod_le_prod₀ (s := .univ) (fun (p : Fin r × Fin r) _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) fun p _ => h3 _ x.1 p.1 p.2
    rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← smImpl, Finset.prod_const, Finset.prod_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin] at b3Impl
    have b4Impl := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (co M (e.σ μ).1) c.1) (d₂ + 1))
      (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (t (e.σ μ).2) c.2) (d₁ + 1)) (by positivity) (by positivity)
    have pointSubmoduleLePow := pow_le_pow_left₀ (by positivity) (normBoundInProof_82 (co M (e.σ μ).1) (t (e.σ μ).2)) (d₁ + d₂ + 1)
    have p0 : 0 ≤ C₀ := le_of_mul_le_mul_right ((zero_mul _).trans_le ((norm_nonneg _).trans (f3Impl μ m))) (pow_pos (Real.exp_pos _) _)
    have A0Impl := norm_pos_iff.2 (n0 _ x).1
    rw [mul_pow, ← pow_mul (Real.exp _), ← inlInr_2] at b2Impl
    simp only [p _ _ (f1 μ m), norm_mul, norm_div, norm_pow]
    generalize smImpl (e.σ μ).1 = S, eval (co M (e.σ μ).1) h = H, mvPolynomialInProof_9 σ (of (F₁ μ)) = V, ∑ χ ∈ s, f χ (F₁ μ) = φ at b1Impl b2Impl b3Impl ⊢
    replace b3Impl := pow_le_pow_left₀ (by positivity) b3Impl N₀
    have p1 : 0 ≤ C₁ ^ (r * r * N₀) := le_of_mul_le_mul_right ((zero_mul _).trans_le (le_of_le_of_eq (le_trans (by positivity) b3Impl)
      (by rw [← pow_mul, mul_pow]))) (pow_pos (pow_pos A0Impl k₁) (r * r * N₀))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left pointSubmoduleLePow (by positivity))
    refine le_of_eq_of_le ?_ ((mul_le_mul (mul_le_mul ((mul_le_mul_of_nonneg_right b2Impl (pow_nonneg (norm_nonneg H) (r * r * N₀))).trans
      (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left b3Impl (pow_nonneg p0 (q * (a₁ * j)))))) b1Impl (by positivity) ?_) b4Impl (by positivity) ?_).trans_eq ?_)
    · ring
    · ring
    · rw [← pow_mul, mul_pow]; positivity
    · rw [← pow_mul, mul_pow C₁]; positivity
    · rw [d1, d2]; ring
  · simp [p _ _ (f1 _ m₁), ← f2 _ _ (f1 _ m₁), subfieldInProof_4, N.ne _ _ (f1 _ m₁), (n0 _ (X _ m₁)).2.2, h2, c0.1, c0.2]
  · simp [p _ _ (f1 _ m), (f2 _ _ (f1 _ m)).1 o, N.le.1.ne', a1.ne', j0Impl.ne']
end MixedShimuraBounds.commuteInProof
