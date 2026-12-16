import P.PureShimuraVarieties.DerivativeEstimates.Shift
import P.PureShimuraVarieties.DerivativeEstimates.BijDifferentiableOn
import P.PureShimuraVarieties.DerivativeEstimates.EvalBallCondition
import P.PureShimuraVarieties.DerivativeEstimates.PosDefEqMul

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.InvariantKernel.onePoint_31
open Matrix Complex Filter Topology Metric PureShimura.L PureShimura.AutomorphicForms.Y PureShimura.Z.submonoidCondition
open PureShimura.N (IsUnitCondition ComapIdentitySubmoduleCondition)
open PureShimura.N.AddEqOfEqSubTransposePowTheory (submonoidInProof_3 ElimSubmonoidCondition subalgebraInProof_14 mulAssocMulNonsingInvCancelLeft mulEqLie subalgebraIffAnalyticAt)
open PureShimura.AutomorphicForms (adjoinEqA BasisAevalIdentityCondition idealInProof cardEqT)
open PureShimura.AutomorphicForms.P (mvPolynomialEqSum mulEqArithmeticAction)
open PureShimura.MonodromyFramework (MatrixIsOpenConvexIsConnectedData)
variable {D : Dt} {ψ : MatrixMvPolynomialCondition D.n ℝ → ℂ} {k : ℕ} {x : MatrixMvPolynomialCondition D.n ℝ} {Z Z' n : MatrixMvPolynomialCondition D.n ℂ} {P : ℕ} {𝒲 : Submodule ℂ (MatrixMvPolynomialCondition D.n ℂ)}
open PureShimura.E.TraceCompCommExtIffMulVecTheory
open W (IsStarProjectionCondition TrdegOverCondition_2)

def notBallCountable (a : D.IsCompactIndLinearIndependentYData) (j : Fin a.m) : MatrixMvPolynomialCondition D.n ℂ := fun i => (a.N j i : ℂ)
def aevalIdentity_2 (a : D.IsCompactIndLinearIndependentYData) : Submodule ℂ (MatrixMvPolynomialCondition D.n ℂ) := Submodule.span ℂ {Z | ∃ ω ∈ prodGt D.L ℂ, ∃ j, Z = ω *ᵥ notBallCountable a j}
variable (a : D.IsCompactIndLinearIndependentYData)
theorem aevalIdentityMembership_15 (j : Fin a.m) : notBallCountable a j ∈ aevalIdentity_2 a := Submodule.subset_span ⟨1, one_mem _, j, (one_mulVec _).symm⟩
theorem differentiableOnIdentity : Ab (aevalIdentity_2 a) := by
  have ind : ∀ A B A' B' : FlipCondition D.n ℂ, (∀ ω ∈ prodGt D.L ℂ, ω * A = A * ω ∧ ω * A' = A' * ω) →
      (∀ j, A * ad D.L ℂ (notBallCountable a j) * B = A' * ad D.L ℂ (notBallCountable a j) * B') → ∀ Z ∈ aevalIdentity_2 a, A * ad D.L ℂ Z * B = A' * ad D.L ℂ Z * B' :=
    fun A B A' B' c h Z m => by
      induction m using Submodule.span_induction with
      | mem Z m =>
        obtain ⟨ω, o, j, rfl⟩ := m
        rw [polynomialEqCastHom o, ← mul_assoc A, ← mul_assoc A', ← (c ω o).1, ← (c ω o).2, mul_assoc ω, mul_assoc ω, mul_assoc ω, mul_assoc ω, h]
      | zero => rw [valueEqZero, mul_zero, zero_mul, mul_zero, zero_mul]
      | add _ _ _ _ i i' => rw [addIdentity_2, mul_add, add_mul, mul_add, add_mul, i, i']
      | smul _ _ _ i => rw [matrixMapSmulEq, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, i]
  have c : ∀ {ω}, ω ∈ prodGt D.L ℂ → ∀ x, Commute ω (ad D.L ℂ x) := mvPolynomialIff_2.1
  have e : ∀ j, ad D.L ℂ (notBallCountable a j) = (Int.castRingHom ℂ).mapMatrix (ad D.L ℤ (a.N j)) := fun j => castRingHomIdentity_2 ℂ _
  have i1Impl : ∀ x, (∀ j, ad D.L ℂ x * ad D.L ℂ (notBallCountable a j) = ad D.L ℂ (notBallCountable a j) * ad D.L ℂ x) → ∀ Z ∈ aevalIdentity_2 a,
      ad D.L ℂ Z * ad D.L ℂ x = ad D.L ℂ x * ad D.L ℂ Z := fun x h Z m => by
    simpa only [mul_one, one_mul] using ind 1 (ad D.L ℂ x) (ad D.L ℂ x) 1 (fun ω o => ⟨Commute.one_right ω, c o x⟩)
      (fun j => by rw [mul_one, one_mul, h]) Z m
  have i0 : ∀ A B : FlipCondition D.n ℂ, (∀ ω ∈ prodGt D.L ℂ, ω * A = A * ω) → (∀ j, A * ad D.L ℂ (notBallCountable a j) * B = 0) → ∀ Z ∈ aevalIdentity_2 a,
      A * ad D.L ℂ Z * B = 0 := fun A B o h Z m =>
    (ind A B 0 0 (fun ω m => ⟨o ω m, Commute.zero_right ω⟩) (fun j => (h j).trans (mul_zero _).symm) Z m).trans (mul_zero _)
  refine fun Z m Z' m' => ⟨i1Impl Z' (fun j => i1Impl _ (fun i => ?_) Z' m') Z m, fun Z'' m'' => (mul_one _).symm.trans (i0 _ 1
    (fun ω o => (c o Z).mul_right (c o Z')) (fun l => (mul_one _).trans (i0 _ _ (fun ω o => c o Z) (fun j => ?_) Z' m')) Z'' m'')⟩
  · have := mulIdentity_3 (L := D.L) (a.N j) (a.N i)
    rw [(a.mvPolynomialNeAeval j i i).1, valueEqZero, eq_comm, sub_eq_zero] at this
    rw [e, e, ← map_mul, ← map_mul, this]
  · rw [mul_assoc, ← one_mul (ad D.L ℂ Z)]
    exact i0 1 _ (fun ω _ => Commute.one_right ω) (fun i => by
      rw [one_mul, ← mul_assoc, e, e, e, ← map_mul, ← map_mul, (a.mvPolynomialNeAeval i j l).2, map_zero]) Z m
theorem z1Impl (j : Fin a.m) (ζ : ℂ) : a.subringExt (Pi.single j ζ) = ζ • notBallCountable a j := by
  rw [Dt.IsCompactIndLinearIndependentYData.subringExt, Finset.sum_eq_single j (fun b _ hb => by rw [Pi.single_eq_of_ne hb, zero_smul])
    (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same]
  rfl
theorem z2Impl (j : Fin a.m) {ζ : ℂ} (h : 0 ≤ ζ.im) (i : Fin a.m) : 0 ≤ ((Pi.single j ζ : Fin a.m → ℂ) i).im := by
  rw [Pi.single_apply]; split_ifs; exacts [h, le_rfl]
theorem posSubmodule (j : Fin a.m) (hx : x ∈ D.X) {ζ : ℂ} (h : 0 ≤ ζ.im) : SubringLamCondition x (ζ • notBallCountable a j) := by
  rw [← z1Impl]; exact a.pos _ (z2Impl a j h) x hx
variable (ψ k P) in
def submoduleInProof_12 : Prop := ∀ γ ∈ D.subMembership 3, ∀ y ∈ D.X, ψ (arithmeticAction (γ ^ P) y) = D.castGt (adjoinEqA D (γ ^ P)) y ^ k * ψ y
variable (cn : BasisAevalIdentityCondition)
include cn
theorem mulIdentity_519 (l : submoduleInProof_12 ψ k P) (j : Fin a.m) (hx : x ∈ D.X) (m : ℤ) : val ψ k x ((2 * (3 * P : ℕ) * m : ℂ) • notBallCountable a j) = ψ x := by
  obtain ⟨γ, g1, -, continuousLinearMapInProof⟩ := gam comapIdentityConnectedComponentIn a 3 (Pi.single j m)
  rw [show (fun i => (2 * (3 : ℕ) * (Pi.single j m : Fin a.m → ℤ) i : ℂ)) = Pi.single j (2 * (3 : ℕ) * m : ℂ) from funext fun i => by
    rw [Pi.single_apply, Pi.single_apply]; split_ifs <;> simp, z1Impl] at continuousLinearMapInProof
  have e : ∀ P : ℕ, D.e2 ((2 * (3 * P : ℕ) * m : ℂ) • notBallCountable a j) = adjoinEqA D (γ ^ P) := fun P => by
    induction P with
    | zero => rw [Nat.mul_zero, Nat.cast_zero, mul_zero, zero_mul, zero_smul, oneIdentity_12, pow_zero]; exact (idealIdentityEqOne (R := ℂ)).symm
    | succ P ih => rw [Nat.mul_succ, Nat.cast_add, mul_add, add_mul, add_smul, (differentiableOnIdentity a).add (Submodule.smul_mem _ _ (aevalIdentityMembership_15 a j))
        (Submodule.smul_mem _ _ (aevalIdentityMembership_15 a j)), ih, ← continuousLinearMapInProof, pow_succ, AutomorphicForms.P.mulIdentity_14]
  have b := mulEqArithmeticAction (MonodromyFramework.AlgImpl.canonicalHeightsMulNonneg (pow_mem g1 P))
  rw [val, e, trdegIdentity comapIdentityConnectedComponentIn hx b.1 (b.2.2 x hx), l γ g1 x hx, mul_div_cancel_left₀ _ (pow_ne_zero _ ((cn D).1 _ b.1 x hx _ (b.2.2 x hx)).1)]
variable (c : MatrixIsOpenConvexIsConnectedData D) (P0 : 0 < P) {k' : ℕ} {f g : MatrixMvPolynomialCondition D.n ℝ → ℂ} (hψ : D.OpensDifferentiableAtToMulData ψ) (hf : f ∈ D.castGtDet) (hg : g ∈ D.castGtDet) (submoduleInProof_684 : submoduleInProof_12 ψ k P)
  (natDegreeEqQ : submoduleInProof_12 f (k + k') P) (logLeNatAbs : submoduleInProof_12 g k' P) (e : ∀ y ∈ D.X, f y = ψ y * g y) (n0 : ∃ y ∈ D.X, g y ≠ 0)
include c P0 hψ hf hg submoduleInProof_684 natDegreeEqQ logLeNatAbs e n0
theorem differentiableOnGtFderiv (j : Fin a.m) : ∃ C : ℝ, 0 ≤ C ∧ OnePointSignIdentityDistAbsData ψ k (notBallCountable a j) (2 * (3 * P : ℕ)) C := by
  have ms := fun ζ : ℂ => (aevalIdentity_2 a).smul_mem ζ (aevalIdentityMembership_15 a j)
  have up : ∀ u w, D.OpensDifferentiableAtToMulData u → submoduleInProof_12 u w P → mvPolynomialInProof_6 c.Ω (3 * P) fun q => val u w (c.pt q.2) (q.1 • notBallCountable a j) := fun u w h l ζ z v hvImpl => by
    have hx := (c.bij.1 v hvImpl).1
    have o := posSubmodule a j hx z
    refine ⟨analyticAtInProof_22 cn h c (F := fun ζ : ℂ => ζ • notBallCountable a j) (analyticAt_id.smul analyticAt_const) (fun q => (differentiableOnIdentity a).subgroupEquiv_2 (ms q)) hvImpl o, fun m => ?_⟩
    show val u w (c.pt v) ((2 * (3 * P : ℕ) * m + ζ) • notBallCountable a j) = val u w (c.pt v) (ζ • notBallCountable a j)
    rw [add_smul, (castGtDistinct cn (differentiableOnIdentity a) hx (ms _) (ms _) o (posSubmodule a j (epsilonSpecOfReal o).1 (by simp))).2, mulIdentity_519 a cn l j (epsilonSpecOfReal o).1]
    rfl
  have subInProof_6 : ∀ u w, u ∈ D.castGtDet → EvalBallCondition c.Ω fun q => val u w (c.pt q.2) (q.1 • notBallCountable a j) := fun u w h v hvImpl => by
    obtain ⟨C, b, C0, hC⟩ := matrixEqFinitePlace comapIdentityConnectedComponentIn a cn h w (‖c.pt v‖ + 1)
    refine ⟨C, b, C0, ?_⟩
    filter_upwards [c.op.1.mem_nhds hvImpl, (c.analyticAtGtPolynomial.1 v hvImpl).continuousAt.tendsto.norm.eventually_le_const (lt_add_one _)] with v' m1 prodEqMul ζ z
    have := hC _ (c.bij.1 v' m1).1 prodEqMul _ _ (z2Impl a j z) (by rw [z1Impl]; exact epsilonSpecOfReal (posSubmodule a j (c.bij.1 v' m1).1 z) :
      D.subringInProof_7 _ _ (epsilonEpsilonSpec (c.pt v') (D.e2 (ζ • notBallCountable a j))))
    rwa [z1Impl, Pi.norm_single] at this
  obtain ⟨y, hy, n1⟩ := n0
  obtain ⟨C, C0, hC⟩ := valuationEqOne_2 (mul_pos three_pos P0) c.op.1 c.op.2.1.isPreconnected (up ψ k hψ submoduleInProof_684) (up f _ hf.1 natDegreeEqQ) (up g _ hg.1 logLeNatAbs)
    (subInProof_6 f _ hf) (subInProof_6 g _ hg) (fun ζ z v hvImpl => by
      simp only [val]
      rw [e _ (epsilonSpecOfReal (posSubmodule a j (c.bij.1 v hvImpl).1 z)).1, pow_add, mul_div_mul_comm]) (c.bij.2 y hy).1 (by
      have := mulIdentity_519 a cn logLeNatAbs j hy 0
      rw [Int.cast_zero, mul_zero] at this
      show val g k' (c.pt (c.cd y)) ((0 : ℂ) • notBallCountable a j) ≠ 0
      rwa [(c.bij.2 y hy).2.1, this])
  refine ⟨C, C0, fun x hx ζ z => posSubmodule a j hx z, fun x hx m => ?_, fun x hx => ?_⟩
  · rw [← mulIdentity_519 a cn submoduleInProof_684 j hx m, ofReal_mul, ofReal_mul, ofReal_natCast, ofReal_intCast, ofReal_ofNat]
  · have := hC _ (c.bij.2 x hx).1
    simp only [(c.bij.2 x hx).2.1] at this
    exact this

theorem spanBoundLeK (s : IsStarProjectionCondition D) (b : ContainsSpecialLinearImpl D) (grImpl : H.IsLocalRingIdealCondition a) : ∃ S : ℝ, ∀ x ∈ a.K, ∀ t : Fin a.m → ℝ, (∀ j, 0 ≤ t j) →
    ‖val ψ k x (a.subringExt fun j => I * t j)‖ ≤ S := by
  choose C C0 d using differentiableOnGtFderiv a cn c P0 hψ hf hg submoduleInProof_684 natDegreeEqQ logLeNatAbs e n0
  replace d := fun j => (d j).mono (Finset.single_le_sum (fun j _ => C0 j) (Finset.mem_univ j))
  have C1 : 0 ≤ ∑ j, C j := Finset.sum_nonneg fun j _ => C0 j
  generalize ∑ j, C j = A at d C1
  obtain ⟨V, hV⟩ : ∃ V, V = AddSubmonoid.closure {Z | ∃ r : ℝ, ∃ ω ∈ TrdegOverCondition_2 D, ∃ j, Z = (r : ℂ) • (matrixInProof_8 ω *ᵥ notBallCountable a j)} := ⟨_, rfl⟩
  have w : ∀ s ∈ V, s ∈ aevalIdentity_2 a := hV ▸ (AddSubmonoid.closure_le (S := (aevalIdentity_2 a).toAddSubmonoid)).2 (by
    rintro _ ⟨r, ω, o, j, rfl⟩
    exact (aevalIdentity_2 a).smul_mem _ (Submodule.subset_span ⟨_, mvPolynomialMemProdGt (mvPolynomialIff_2.2 o), j, rfl⟩))
  have evalEqZero_3 : ∀ δ : ℝ, 0 < δ → ∃ (ι : Type) (_ : Fintype ι) (v : ι → MatrixMvPolynomialCondition D.n ℂ),
      (∀ i, OnePointSignIdentityDistAbsData ψ k (v i) (2 * (3 * P : ℕ)) A ∧ ∀ r : ℝ, (r : ℂ) • v i ∈ V) ∧ (∀ s ∈ V, ∃ r : ι → ℝ, s = ∑ i, (r i : ℂ) • v i) ∧
      ∀ t : Fin a.m → ℝ, (∀ j, 0 ≤ t j) → ∃ τ : ι → ℝ, (∀ i, 0 ≤ τ i) ∧ ∑ i, τ i ≤ δ * ∑ j, t j ∧
        ∑ i, (I * τ i) • v i = a.subringExt fun j => I * t j := fun δ δ0 => by
    obtain ⟨ι, _, γ, η, q, u1, primrecGtUnpair, wittVector, u4⟩ := posDefEqMul s b grImpl P0 δ0
    have cast : ∀ (B : FlipCondition D.n ℚ) j, matrixInProof_8 B *ᵥ notBallCountable a j = fun i => ((B *ᵥ zeroLocusGt (a.N j)) i : ℂ) := fun B j => funext fun i => by
      simp [matrixInProof_8, notBallCountable, zeroLocusGt, mulVec, dotProduct]
    have lin : ∀ (r : ι → ℚ) (t : Fin a.m → ℝ), ∑ p : ι × Fin a.m, ((r p.1 * t p.2 : ℝ) : ℂ) • (matrixInProof_8 (η p.1) *ᵥ notBallCountable a p.2) =
        ∑ j, (t j : ℂ) • (matrixInProof_8 (∑ i, r i • η i) *ᵥ notBallCountable a j) := fun r t => by
      have : matrixInProof_8 (∑ i, r i • η i) = ∑ i, (r i : ℂ) • matrixInProof_8 (η i) := Matrix.ext fun _ _ => by simp [matrixInProof_8, Matrix.sum_apply]
      simp only [this, Fintype.sum_prod_type_right, sum_mulVec, smul_mulVec, Finset.smul_sum, smul_smul, ofReal_mul, ofReal_ratCast,
        mul_comm]
    refine ⟨ι × Fin a.m, inferInstance, fun p => matrixInProof_8 (η p.1) *ᵥ notBallCountable a p.2, fun p => ⟨?_, fun r => hV ▸ AddSubmonoid.subset_closure
      ⟨r, _, (u1 p.1).2.2.1, _, rfl⟩⟩, fun s hs => ?_, fun t t0 => ⟨fun p => q p.1 * t p.2, fun p => mul_nonneg
        (Rat.cast_nonneg.2 (u1 p.1).2.1) (t0 p.2), ?_, ?_⟩⟩
    · have := (d p.2).conj cn (differentiableOnIdentity a) (aevalIdentityMembership_15 a _) (MonodromyFramework.AlgImpl.canonicalHeightsMulNonneg (pow_mem (u1 p.1).1 P)) (submoduleInProof_684 _ (u1 p.1).1)
      rwa [show adjoinEqA D (γ p.1 ^ P) = matrixInProof_8 (algebraMapIffMul (γ p.1 ^ P)) from Matrix.ext fun _ _ => (Rat.cast_intCast _).symm, cast, (u1 p.1).2.2.2,
        ← cast] at this
    · rw [hV] at hs
      induction hs using AddSubmonoid.closure_induction with
      | mem _ m =>
        obtain ⟨r, ω, o, j, rfl⟩ := m
        obtain ⟨r', rfl⟩ := u4 ω o
        refine ⟨_, Eq.trans ?_ (lin r' (Pi.single j r)).symm⟩
        rw [Finset.sum_eq_single j (fun b _ hb => by rw [Pi.single_eq_of_ne hb, ofReal_zero, zero_smul])
          (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same]
      | zero => exact ⟨0, by simp⟩
      | add _ _ _ _ i i' =>
        obtain ⟨r, rfl⟩ := i
        obtain ⟨r', rfl⟩ := i'
        exact ⟨r + r', by simp only [Pi.add_apply, ofReal_add, add_smul, Finset.sum_add_distrib]⟩
    · rw [Fintype.sum_prod_type' fun i j => (q i : ℝ) * t j, ← Finset.sum_mul_sum]
      exact mul_le_mul_of_nonneg_right primrecGtUnpair (Finset.sum_nonneg fun j _ => t0 j)
    · simp only [Dt.IsCompactIndLinearIndependentYData.subringExt, mul_smul I, ← Finset.smul_sum]
      rw [lin, wittVector, show matrixInProof_8 (1 : FlipCondition D.n ℚ) = 1 from Matrix.map_one _ Rat.cast_zero Rat.cast_one]
      simp only [one_mulVec]
      rfl
  obtain ⟨ι, _, v, v1, v2, -⟩ := evalEqZero_3 1 one_pos
  obtain ⟨S, hS⟩ := algebraMapIdentity cn (differentiableOnIdentity a) w v1 hψ c (by positivity) v2 a.existsValuationSubringAlgebraMap
  refine ⟨S, fun x hx t t0 => ge_of_tendsto (f := fun δ : ℝ => Real.exp (A * (δ * ∑ j, t j)) * S) (x := 𝓝[>] 0)
    ((Continuous.tendsto' (by fun_prop) 0 S (by simp)).mono_left nhdsWithin_le_nhds) (eventually_mem_nhdsWithin.mono fun δ δ0 => ?_)⟩
  obtain ⟨ι, _, v, v1, -, v3⟩ := evalEqZero_3 δ δ0
  obtain ⟨τ, mvPowerSeriesConstantCoeff_5, hOneBound_28, bsInProof⟩ := v3 t t0
  have := ((hS x hx).mprInProof cn (differentiableOnIdentity a) w v1 (a.existsValuationSubringAlgebraMap.2 hx) mvPowerSeriesConstantCoeff_5 Finset.univ 0 (zero_mem _)).2
  rw [zero_add, bsInProof] at this
  exact this.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hOneBound_28 C1))
    ((norm_nonneg _).trans (hS x hx 0 (zero_mem _)).2))

end PureShimura.InvariantKernel.onePoint_31
