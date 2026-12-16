import P.InvariantKernelsAndNorms.FixedLocusForms.GBij
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.CoeNoIndex
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.ForallImpCoe5
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.ForallImpSynthInstance4
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.SizeBounds.Sc]
local instance (priority := 500) PureShimuraBounds.SizeBounds.localPriority_7 {Sₜ localPriority} {carrierInProof_24 : Type} {realInProof_111 : carrierInProof_24 → ℝ} {w : carrierInProof_24 → ℕ} {h : carrierInProof_24 → ℕ} {a : carrierInProof_24 → ℕ} {κ : carrierInProof_24 → ℕ} [hEqInProof_47 : PureShimuraBounds.SizeBounds.Bd Sₜ (PureShimuraBounds.SizeBounds.PullBindCondition realInProof_111 fun deltaInProof_3 => delta% PureShimura.FixedLocusForms.ModCastBetaReduceTheory.rNeEval (w deltaInProof_3) (h deltaInProof_3) (a deltaInProof_3) (κ deltaInProof_3)) localPriority] : PureShimuraBounds.SizeBounds.Bd Sₜ (PureShimuraBounds.SizeBounds.PullBindCondition realInProof_111 fun deltaInProof_3 => PureShimura.FixedLocusForms.ModCastBetaReduceTheory.rNeEval (w deltaInProof_3) (h deltaInProof_3) (a deltaInProof_3) (κ deltaInProof_3)) localPriority := hEqInProof_47
local instance PureShimuraBounds.SizeBounds.instSubring_14 {Sₜ localPriority} {w : ℕ} {h : ℕ} {a : ℕ} {κ : ℕ} [hEqInProof_47 : PureShimuraBounds.SizeBounds.Bd Sₜ (PureShimuraBounds.SizeBounds.subringInProof_5 (delta% PureShimura.FixedLocusForms.ModCastBetaReduceTheory.rNeEval w h a κ)) localPriority] : PureShimuraBounds.SizeBounds.Bd Sₜ (PureShimuraBounds.SizeBounds.subringInProof_5 (PureShimura.FixedLocusForms.ModCastBetaReduceTheory.rNeEval w h a κ)) localPriority := hEqInProof_47
set_option autoImplicit false
noncomputable section
namespace PureShimura.FixedLocusForms.ModCastBetaReduceTheory
open Matrix PureShimura.L PureShimura.InvariantKernel PureShimura.AutomorphicForms.P PureShimura.FixedLocusForms.Bc SiegelModularVarieties.IntegralClosureBounds MvPolynomial
open W (TrdegOverCondition_2 matrixInProof_6 aevalIff_2 IsStarProjectionCondition PrimeMatrixCondition DenMatrixCondition matrixInProof_7 SecNilIsNilpotentSecData submoduleAddSubmonoid subgroupRingAut idealEqLog subgroupInProof_4 existsFderivContDiff Int AlgebraicIndependentIntermediate CardCondition PowLePowRightOneLeTwoCondition)
open AutomorphicForms (adjoinEqA cardEqT BasisAevalIdentityCondition)
variable {D : Dt} {Γ : Subgroup (memPts D.n)} {k : ℕ}
section
variable (D Γ) (y₀ : MatrixMvPolynomialCondition D.n ℝ) (t : Fin 2 → FlipCondition D.n ℚ) (η : ℝ) (B T : ℕ)
variable {D Γ y₀ t η B T}
end
theorem detMatrixLow (cn : BasisAevalIdentityCondition) (addBound_2 : MonodromyFramework.BasisDifferentiableCondition) (addBound_3 : F.LieSubmoduleCondition) (rangeLeStar : MvPolynomialTopCondition_63) (mvPolynomialCondInr : MvPolynomialTopCondition_35) (fs : SubringMatrixCondition_4) (detMatrix : MatrixSubringCondition_2) (subringEqOne : MvPolynomialTopCondition_29) (low : MvPolynomialTopCondition_69) (finrankInProof_6 : MvPolynomialTopCondition_97)
    (prodLeSum : DifferentiableContinuousCondition) : MvPolynomialTopCondition_74 := fun η hValuePos_3 D₀ y₀ t₀ C n => by
  obtain ⟨c₀, _, -, h0⟩ := rangeLeStar D₀ y₀ t₀ C n
  obtain ⟨⟨c₁, h1⟩, c₂, h2⟩ := mvPolynomialCondInr n, detMatrix D₀ C.existsMvPolynomialIdeal.1 n
  obtain ⟨⟨c₃, _, -, h3⟩, ⟨c₄, _, -, h4⟩, diagonalInProof_6, _, -, h5⟩ := subringEqOne D₀ y₀ t₀ C n, low D₀ y₀ t₀ C n, finrankInProof_6 η hValuePos_3 D₀ y₀ t₀ C n
  obtain ⟨a₁, p1⟩ : PureShimuraBounds.SizeBounds.PbImpl fun W => n.factorial * (W ^ c₂ * W) * (5 * (W + 3) ^ c₁ * W ^ (c₄ + diagonalInProof_6)) ^ n + 1 := .subringLinearMap <| show PbImpl _ from by pb
  obtain ⟨a₂, p2⟩ : PureShimuraBounds.SizeBounds.PbImpl fun W => (W + 3) ^ c₁ * (n.factorial * (W ^ c₂ * W) * (2 * (W + 3) ^ c₁) ^ n * W ^ a₁) := .subringLinearMap <| show PbImpl _ from by pb
  obtain ⟨a₃, p3Impl⟩ : PureShimuraBounds.SizeBounds.PbImpl fun W => rNeEval ((W + 3) ^ c₁) (W ^ (c₄ + diagonalInProof_6)) (W ^ a₁) (W * W ^ a₂) +
    (W ^ a₂ + 1) * rNeEval ((W + 3) ^ c₁) (W ^ (c₄ + diagonalInProof_6)) (W ^ a₁) W := .subringLinearMap <| show PbImpl _ from by unfold rNeEval; pb
  obtain ⟨a₄, primrecGtPair⟩ : PureShimuraBounds.SizeBounds.PbImpl fun W => (W + 2 * W ^ a₃) ^ (c₃ + diagonalInProof_6 + 1) := .subringLinearMap <| show PbImpl _ from by pb
  beta_reduce at p1 p2 p3Impl primrecGtPair
  refine ⟨a₄ + diagonalInProof_6, (), trivial, fun D ι X t s hn b E Γ Y B L k f hB hf => ?_⟩
  obtain ⟨S, hS⟩ : ∃ S, S = X + Y + k + 2 := ⟨_, rfl⟩
  rw [← hS] at hB ⊢
  have S2Impl : 2 ≤ S := by omega
  have q1Impl := (primrecGtPair S S2Impl).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right a₄ diagonalInProof_6))
  have q2Impl : ∀ x c, x ≤ S + 2 * S ^ a₃ → c ≤ c₃ + diagonalInProof_6 + 1 → x ^ c ≤ B := fun x c u v =>
    (Nat.pow_le_pow_left u c).trans ((Nat.pow_le_pow_right (by omega) v).trans (q1Impl.trans hB))
  obtain ⟨c, -⟩ := addBound_2 D
  have ir := vanishingIdealEqIdeal addBound_3 D
  haveI := mvPolynomialEqAdjoin ir
  obtain ⟨w, r, finsuppStrictBound, w1Impl, z, z1Impl, z2Impl⟩ := h1 D X hn s b.2.2.2.2.1 3 three_pos dvd_rfl
  replace w1Impl : w ≤ (S + 3) ^ c₁ := w1Impl.trans (Nat.pow_le_pow_left (by omega) _)
  have G : ∃ (σ : MatrixMvPolynomialCondition D.n ℝ → Fin (existsFderivContDiff D + 1) → ℂ) (h : ∀ i, mvPowerSeries_2 D Γ 1 w (σ · i)), TwoFamGenSymData (EEImpl D Γ) (fun i => mk (h i)) w (S ^ c₂ * S) := by
    obtain ⟨A, a1, a2⟩ := fs D 3 w r z three_pos dvd_rfl finsuppStrictBound z1Impl z2Impl
    refine ⟨fun x => A *ᵥ z x, fun i => arithmeticActionIff.2 ⟨sumIdentity_5 Finset.univ fun j => (subalgebraInProof_6 D).smul_mem (z1Impl j).1 (A i j), fun γ q y m => ?_⟩,
      valuationLtOne L.1 finsuppStrictBound _ a1 (fun k f => a2 Γ Y k f L) fun k j f u v => (h2 D ι X Γ Y k j f s hn b L u v).trans (by gcongr <;> omega)⟩
    beta_reduce
    rw [show z (arithmeticAction γ y) = D.castGt (adjoinEqA D γ) y ^ w • z y from funext fun j => (z1Impl j).2 γ (L.1 q) y m, mulVec_smul]; rfl
  obtain ⟨e, he⟩ := addIdentity_236 s
  have en := he ▸ finrankDivLeSelfLe.trans hn
  rw [he] at G
  obtain ⟨σ, hσ, G⟩ := G
  have mvPolynomialInProof : ∀ x c, x ≤ S → c ≤ c₄ + diagonalInProof_6 → x ^ c ≤ w * S ^ (c₄ + diagonalInProof_6) := fun x c u v =>
    (Nat.pow_le_pow_left u c).trans ((Nat.pow_le_pow_right (by omega) v).trans (Nat.le_mul_of_pos_left _ finsuppStrictBound))
  obtain ⟨u₀, ⟨u1, y₁, y1Impl, y2⟩, -, wittVector⟩ := h4 D ι X t s hn b E B _ (mvPolynomialInProof _ _ (by omega) (by omega))
  replace u1 : mvPowerSeries_2 D Γ 1 _ u₀ := ⟨u1.1, fun γ g => u1.2 γ (L.1 g)⟩
  obtain ⟨𝓛, -, o⟩ := h0 D ι X t s hn b E Γ Y B L
  have H : subringInProof_4 (EEImpl D Γ) (submoduleInProof_26 D Γ (aevalIff_2 ι y₀) t η B (B ^ (a₄ + diagonalInProof_6))) (toPArithmeticAction D t B) (mk u1) (w * S ^ (c₄ + diagonalInProof_6)) (S ^ a₃) := {
    mul := mulMemSubmodule_13
    res := submoduleMembership_99 L.1
    mem := ⟨adjoinRootMembership u1, fun z => y2 (congrArg (evalIdentity_24 ⟨y₁, y1Impl⟩) z)⟩
    subringEqOne := fun j l g m z => by
      obtain ⟨g, a, rfl⟩ := gIdentity_5 L.1 m
      exact Subtype.ext (funext fun y => h3 D ι X t s hn b E Γ Y j B g L (q2Impl _ _ (by omega) (by omega)) a
        (fun l y u v x => congrFun z ⟨(0, l, y), u, x.1.1, v⟩) y y.2)
    finrankInProof_6 := fun j l g m i => by
      haveI := (G.dim (w * S ^ (c₄ + diagonalInProof_6) + (w * S ^ (c₄ + diagonalInProof_6) + j))).1
      obtain ⟨z, z1Impl, -⟩ := spanIdentity_55 L.1 (Module.finBasis ℂ (EEImpl D Γ (w * S ^ (c₄ + diagonalInProof_6) + (w * S ^ (c₄ + diagonalInProof_6) + j))))
      choose g' g1 g2 using m
      have valuationLePow : ∀ x, ∃ (C : ℝ) (g'' : AddSubgroupDiffDifferentiableData D), C ≠ 0 ∧ (NormedAddCommGroupNormedSpaceAddData D (aevalIff_2 ι y₀) t η Γ B (B ^ diagonalInProof_6) _ g'' ∧ ForAllDataFamCondition D t B _ g'' 1) ∧
          pderivGt D t B g'' = (C : ℂ) • (toPArithmeticAction D t B (mk u1) * g x) := fun x => by
        choose! C hC using fun (p : Fin 2 × 𝓛) (m : KInProof D B (t p.1) p.2) =>
          (wittVector Γ Y j _ 0 _ _ L m (mulAssocMulOne (g1 x) m (o _ _ m).1)).1
        obtain ⟨C', hC'⟩ := (Set.finite_range C).bddAbove
        have idealInProof_2 := addGtMul_6 (g1 x) u1
        have C0 : 0 < |C'| + 1 := by positivity
        refine ⟨(|C'| + 1)⁻¹, _, (inv_pos.2 C0).ne', ⟨unfoldInProof_4 (subGt_6 idealInProof_2 unfoldUnfoldMapMap ((|C'| + 1)⁻¹ : ℝ))
          (Nat.pow_le_pow_right (q2Impl 1 0 (by omega) (by omega)) (by omega)), fun i l m y a => ?_⟩, by
            rw [← g2]; simp only [sub_zero]; rfl⟩
        obtain ⟨-, ⟨γ, v1, v2⟩, v3⟩ := o i l m
        rw [normIdentity_18, sub_zero, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 C0).le, inv_mul_le_iff₀ C0,
          ← arithmeticActionIdentity_17 cn (L.1 v1) a.1 ((idealInProof_2.1 i l m y a).2 γ v1)]
        linarith [hC (i, ⟨_, v2⟩) (v3 γ v1) _ (arithmeticActionMemMatrix (L.1 v1) a), hC' ⟨(i, ⟨_, v2⟩), rfl⟩, le_abs_self C']
      choose C g'' b1Impl b2Impl b3Impl using valuationLePow
      obtain ⟨a, a0, a1⟩ := h5 D ι X t s hn b E Γ Y B L _ _ _ z g'' (by have := mvPolynomialInProof 1 0 (by omega) (by omega); omega)
        (mvPolynomialInProof _ _ (by omega) (by omega)) (q2Impl _ _ (by omega) (by omega)) z1Impl b2Impl
      refine a0 (funext fun x => (mul_eq_zero.1 (Fintype.linearIndependent_iff.1 i (fun x => a x * C x) (funext fun p => ?_)
        x)).resolve_right (Complex.ofReal_ne_zero.2 (b1Impl x)))
      simp only [mul_smul, ← b3Impl, Finset.sum_apply]
      exact a1 _ _ p.2.1 _ p.2.2 }
  have f1 : ∀ x y, 1 ≤ y → x ≤ y → x ^ (e + 1) ≤ y ^ n := fun x y u v => (Nat.pow_le_pow_left v _).trans (Nat.pow_le_pow_right u en)
  obtain ⟨K, P, φ, R, r1, r2, addBound, zMod_4, hboundaryEq, hideal, baseInProof_2⟩ := polynomialNeAeval G H (by positivity) (a := S ^ a₁) (lt_of_le_of_lt (Nat.mul_le_mul
    (Nat.mul_le_mul_right _ (Nat.factorial_le (by omega))) (f1 _ _ (Nat.succ_le_of_lt (by positivity)) (by gcongr))) (p1 S S2Impl))
    ⟨f, hf, rfl⟩ rfl (le_trans (by
      have := (Nat.mul_le_mul w1Impl (Nat.mul_le_mul_right (S ^ a₁) (Nat.mul_le_mul (Nat.mul_le_mul_right (S ^ c₂ * S)
        (Nat.factorial_le en)) (f1 (2 * w) _ (Nat.succ_le_of_lt (by positivity)) (Nat.mul_le_mul_left 2 w1Impl))))).trans (p2 S S2Impl)
      have : k ≤ S := by omega
      unfold rNeEval
      generalize w * (_ * S ^ a₁) = N at *
      gcongr) (p3Impl S S2Impl))
  obtain ⟨φ, f2, rfl⟩ := gIdentity_5 L.1 zMod_4
  obtain ⟨p, f3Impl, e3Impl⟩ := gIdentity_5 L.1 (G.ev r2)
  have p0 : mk f3Impl ≠ 0 := fun z => addBound (G.ind _ _ r2 (e3Impl.trans z))
  obtain ⟨u, f4, e4⟩ := isHomogeneousEqEval prodLeSum cn c ir L.1 (fun i => (arithmeticActionIff.1 (hσ i)).1) hideal finsuppStrictBound f2 f3Impl
    (fun y m => (congrArg (evalIdentity_24 ⟨y, m⟩) e3Impl).symm.trans (RingHom.congr_fun (evalIdentityEqEval hσ ⟨y, m⟩) P))
    (fun z => p0 (Subtype.ext (funext fun y => z y y.2))) fun y m => by
      have := congrArg (evalIdentity_24 ⟨y, m⟩).toRingHom baseInProof_2
      rwa [Polynomial.hom_eval₂, evalIdentityEqEval, map_zero, map_pow] at this
  obtain ⟨v, f5, e5⟩ := gIdentity_5 L.1 (G.mul H.mem.1 (adjoinRootMembership f3Impl))
  refine ⟨u, _, v, f4, r1.trans ((show _ ≤ S + 2 * S ^ a₃ by omega).trans ((Nat.le_self_pow (by omega) _).trans q1Impl)),
    ⟨f5, by_contra fun z => mul_ne_zero H.mem.2 p0 (e5.trans (Subtype.ext (funext fun y => by_contra fun n => z ⟨y, y.2, n⟩)))⟩,
    fun i l m y a v0 => mul_left_cancel₀ v0 ?_⟩
  have e6 : u₀ y * p y = v y := congrArg (evalIdentity_24 ⟨y, a.1⟩) e5
  have e7Impl : u₀ y * (p y * f i l y - φ y) = 0 := congrFun (e3Impl ▸ hboundaryEq) ⟨(i, l, y), m, a⟩
  rw [← e6]
  linear_combination -e7Impl - u₀ y * e4 y a.1
end PureShimura.FixedLocusForms.ModCastBetaReduceTheory
