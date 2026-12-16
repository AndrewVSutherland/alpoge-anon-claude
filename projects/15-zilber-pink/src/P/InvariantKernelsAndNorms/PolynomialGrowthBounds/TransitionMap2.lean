import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.SmulEvalHomogeneousSubmodule2
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.SubmonoidEndIntermediateField
import P.InvariantKernelsAndNorms.TraceFormEmbeddings.SupIdentity
import P.InvariantKernelsAndNorms.TraceFormEmbeddings.ToLinAlgEquivMulVecInjective
import P.PureShimuraVarieties.HermitianSymmetricDomains.CanonicalHeights

set_option autoImplicit false
noncomputable section
namespace PureShimura.InvariantKernel.FiniteDimensionalCardInjAckData
open MvPolynomial Matrix W W.LtPowSelfAddOneLeExpTheory AlgebraicCoordinates.A InvariantKernel.SubringMvPolynomialCarrier
open PureShimura.AutomorphicForms.P PureShimura.L SiegelModularVarieties.IntegralClosureBounds Filter Topology
open AutomorphicForms (adjoinEqA cardEqT BasisAevalIdentityCondition idealInProof SubalgebraCastGtCondition)
variable {D : Dt} {Γ Γ' : Subgroup (memPts D.n)} {γ : memPts D.n} {y : MatrixMvPolynomialCondition D.n ℝ} {k p n : ℕ} {f 𝒥 : MatrixMvPolynomialCondition D.n ℝ → ℂ} {κ : Type}
  {z : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ}
theorem arithmeticActionIff : mvPowerSeries_2 D Γ 1 k f ↔ f ∈ D.castGtDet ∧ ∀ γ ∈ Γ, ∀ y ∈ D.X, f (arithmeticAction γ y) = D.castGt (adjoinEqA D γ) y ^ k * f y := by
  exact J.arithmeticActionIff
theorem subgroupEquiv_2 (h : γ ∈ D.subMembership 3) : ArithmeticActionCondition_2 D.L D.y₀ γ := by
  exact (((canonicalHeights D 3).1 γ).1 h).1
theorem arithmeticActionInProof (h : γ ∈ D.subMembership 3) (m : submoduleAddSubmonoid D k y) : submoduleAddSubmonoid D k (arithmeticAction γ y) := by
  have e : aevalIff_2 (isAlgebraicIff γ) y = arithmeticAction γ y := congrArg (· *ᵥ y) (Matrix.ext fun _ _ => Rat.cast_intCast _)
  have i : isAlgebraicIff γ * isAlgebraicIff γ⁻¹ = 1 := (idealIdentityIdentity γ).1
  simpa only [one_pow, mul_one, e] using FixedLocusForms.Bc.aevalIff_21 (α := isAlgebraicIff γ) ((canonicalHeights D 3).2 γ (subgroupEquiv_2 h)) (FixedLocusForms.Bc.mvPolynomialMemCastRingHom _)
    ((congrArg (DenMatrixCondition 1) (inv_eq_right_inv i)).mpr (FixedLocusForms.Bc.mvPolynomialMemCastRingHom γ⁻¹.1)) m

theorem isHomogeneousEqEval {ι : Type} {g h : ι → MatrixMvPolynomialCondition D.n ℝ → ℂ} (hg : ∀ j, D.OpensDifferentiableAtToMulData (g j)) (hh : ∀ j, D.OpensDifferentiableAtToMulData (h j)) (n0 : ∀ y ∈ D.X, ∃ j, g j y ≠ 0)
    (e : ∀ i j, ∀ y ∈ D.X, h i y * g j y = h j y * g i y) : ∃ φ, D.OpensDifferentiableAtToMulData φ ∧ ∀ j, ∀ y ∈ D.X, h j y = φ y * g j y := by
  choose G g1 g2 using hg
  choose H h1 h2 using hh
  have : Nonempty ι := (n0 _ mvPolynomialEqSum).nonempty
  choose! j hj using show ∀ v ∈ D.co D.y₀ '' D.X, ∃ j, G j v ≠ 0 by
    rintro _ ⟨y, m, rfl⟩
    exact (n0 y m).imp fun j a => g2 j y m ▸ a
  have e2 : ∀ i, ∀ v ∈ D.co D.y₀ '' D.X, H i v = H (j v) v * (G (j v) v)⁻¹ * G i v := by
    rintro i _ ⟨y, m, rfl⟩
    rw [mul_right_comm, eq_mul_inv_iff_mul_eq₀ (hj _ ⟨y, m, rfl⟩), ← g2 _ y m, ← g2 _ y m, ← h2 _ y m, ← h2 _ y m, e _ _ y m]
  refine ⟨_, ⟨fun v => H (j v) v * (G (j v) v)⁻¹, fun v m => ?_, fun _ _ => rfl⟩, fun i y m => by
    rw [h2 i y m, g2 i y m]; exact e2 i _ ⟨y, m, rfl⟩⟩
  refine ((h1 (j v) v m).mul ((g1 (j v) v m).inv (hj v m))).congr_of_eventuallyEq ?_ rfl
  filter_upwards [(g1 (j v) v m).continuousWithinAt.tendsto.eventually_ne (hj v m), self_mem_nhdsWithin] with w a b
  exact (eq_mul_inv_iff_mul_eq₀ a).2 (e2 _ w b).symm

variable (D Γ p n 𝒥 z) in
structure IsSymmSubCondition : Prop where
  n0 : 0 < n
  j0Impl : ∀ y ∈ D.X, 𝒥 y ≠ 0
  z0 : ∀ y ∈ D.X, z y ≠ 0
  ir : D.MvPolynomialEvalCondition_6 D.X
  minpolyIdentity : ∀ P : MvPolynomial κ ℂ, P.IsHomogeneous n → (fun y => 𝒥 y * eval (z y) P) ∈ D.castGtDet
  law : ∀ γ ∈ Γ, ∀ y ∈ D.X, ∃ σ : ℂ, z (arithmeticAction γ y) = σ • z y ∧ 𝒥 (arithmeticAction γ y) * σ ^ n = D.castGt (adjoinEqA D γ) y ^ p * 𝒥 y
section
variable (h : IsSymmSubCondition D Γ p n 𝒥 z) {j : ℕ} {P : MvPolynomial κ ℂ}
include h
theorem IsSymmSubCondition.freeAlgebraLePow (hP : P.IsHomogeneous (n * j)) : mvPowerSeries_2 D Γ 1 (p * j) fun y => 𝒥 y ^ j * eval (z y) P := by
  refine arithmeticActionIff.2 ⟨?_, fun γ a y m => ?_⟩
  · replace hP : P ∈ homogeneousSubmodule κ ℂ n ^ j := by
      rwa [← homogeneousSubmodule_one_pow, ← pow_mul, homogeneousSubmodule_one_pow]
    induction j generalizing P with
    | zero =>
      obtain ⟨c, rfl⟩ := Submodule.mem_one.1 (pow_zero (homogeneousSubmodule κ ℂ n) ▸ hP)
      exact powGtMem ((subalgebraInProof_6 D).algebraMap_mem c) fun y _ => by simp
    | succ j ih =>
      refine Submodule.mul_induction_on (C := fun P => (fun y => 𝒥 y ^ (j + 1) * eval (z y) P) ∈ D.castGtDet)
        (pow_succ (homogeneousSubmodule κ ℂ n) j ▸ hP) (fun a ha b hb => ?_) fun a b ha hb => ?_
      · exact powGtMem ((subalgebraInProof_6 D).mul_mem (ih ha) (h.minpolyIdentity b hb)) fun y _ => by simp only [map_mul, Pi.mul_apply]; ring
      · exact powGtMem ((subalgebraInProof_6 D).add_mem ha hb) fun y _ => by simp only [map_add, Pi.add_apply]; ring
  · obtain ⟨σ, e1, e2⟩ := h.law γ a y m
    rw [e1, mvPolynomialIdentity_11 hP, pow_mul, pow_mul, ← mul_assoc, ← mul_pow, e2, mul_pow, mul_assoc]
theorem IsSymmSubCondition.finrankEqSubmodule (hP : P.IsHomogeneous j) : mvPowerSeries_2 D Γ 1 (p * j) fun y => 𝒥 y ^ j * eval (z y) P ^ n := by
  have := h.freeAlgebraLePow (P := P ^ n) (mul_comm j n ▸ hP.pow n)
  simpa only [_root_.map_pow] using this
theorem IsSymmSubCondition.nz (m : y ∈ D.X) {c : ℂ} (e : 𝒥 y ^ j * c ^ n = 0) : c = 0 := by
  exact pow_eq_zero_iff h.n0.ne' |>.1 ((mul_eq_zero.1 e).resolve_left (pow_ne_zero _ (h.j0Impl y m)))
theorem IsSymmSubCondition.equivEqZero (hf : D.OpensDifferentiableAtToMulData f) (hP : P.IsHomogeneous j) (e : ∀ y ∈ D.X, eval (z y) P ≠ 0 → f y = 0) :
    (∀ y ∈ D.X, f y = 0) ∨ ∀ y ∈ D.X, eval (z y) P = 0 := by
  refine (h.ir _ _ hf (arithmeticActionIff.1 (h.finrankEqSubmodule hP)).1.1 fun y m => ?_).imp_right fun a y m => h.nz m (a y m)
  by_cases c : eval (z y) P = 0
  · rw [c, zero_pow h.n0.ne', mul_zero, mul_zero]
  · rw [e y m c, zero_mul]
theorem IsSymmSubCondition.vanishingIdealEqIdeal : MvPolynomialEvalCondition_6 D.X 1 z := by
  intro j j' P P' a b e
  refine (h.equivEqZero (arithmeticActionIff.1 (h.finrankEqSubmodule a)).1.1 b fun y m c => ?_).imp_left fun a y m => h.nz m (a y m)
  rw [(mul_eq_zero.1 ((map_mul _ _ _).symm.trans (e y m))).resolve_right c, zero_pow h.n0.ne', mul_zero]
theorem IsSymmSubCondition.smImpl {e Δ Q : ℕ} {B : ℝ} (detMatrix : ∀ j N (f : Fin N → MatrixMvPolynomialCondition D.n ℝ → ℂ), (∀ i, mvPowerSeries_2 D Γ 1 (p * j) (f i)) →
      LinearIndependent ℂ (fun i (y : D.X) => f i y) → N ≤ Δ * (j + 1) ^ e) {S : Set _} (s1 : ∀ y ∈ S, y ∈ D.X ∧ CardCondition B (z y))
    (s2 : ∀ j ≤ Q, ∀ f, mvPowerSeries_2 D Γ 1 (p * j) f → (∀ y ∈ S, f y = 0) → ∀ y ∈ D.X, f y = 0) : subringInProof_5 D.X 1 z e Δ Q B := by
  refine ⟨h.vanishingIdealEqIdeal, fun j N P a b => ?_, S, fun y m => (s1 y m).1, fun y m => by simpa using (s1 y m).2.2, fun j l P a b y m =>
    h.nz m (s2 j l _ (h.finrankEqSubmodule a) (fun y m => by rw [b y m, zero_pow h.n0.ne', mul_zero]) y m)⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (h.z0 _ mvPolynomialEqSum)
  have x := isHomogeneous_X_pow (R := ℂ) i (n * j - j)
  refine detMatrix j N _ (fun t => h.freeAlgebraLePow (P := P t * X i ^ (n * j - j)) ?_) (Fintype.linearIndependent_iff.2 fun c hc => ?_)
  · simpa only [Nat.add_sub_cancel' (Nat.le_mul_of_pos_left j h.n0)] using IsHomogeneous.mul (a t) x
  refine Fintype.linearIndependent_iff.1 b c (funext fun y => ?_)
  rcases h.vanishingIdealEqIdeal _ _ (∑ t, c t • P t) _ ((homogeneousSubmodule κ ℂ j).sum_mem fun t _ => Submodule.smul_mem _ _ (a t)) x
    fun y m => mul_left_cancel₀ (pow_ne_zero j (h.j0Impl y m)) (by
      simpa [Finset.sum_mul, Finset.mul_sum, smul_eval, mul_assoc, mul_left_comm] using congrFun hc ⟨y, m⟩) with q | q
  · simpa [smul_eval] using q y y.2
  · exact absurd (by simpa using q _ mvPolynomialEqSum) (not_and_of_not_left _ hi)

theorem IsSymmSubCondition.gen [Fintype κ] {e Δ Q m ρ δ : ℕ} {B β β' : ℝ} (smImpl : subringInProof_5 D.X 1 z e Δ Q B) (constantZeroImpl : 0 ≤ B) (b0Impl : 0 ≤ β)
    (hQ : n * (k + δ) + n * δ ≤ Q) {𝒟 : Fin m → MvPolynomial κ ℂ} (d1 : ∀ j, submoduleInProof_32 β δ (𝒟 j)) (d0 : ∀ y ∈ D.X, ∃ j, eval (z y) (𝒟 j) ≠ 0)
    (hρ : (m + 1) * (Δ * (n * (k + δ) + 1) ^ e) ≤ ρ) (b1Impl : n * β ≤ β') (b2Impl : ρ + ρ * (2 + (n * β + Q * B) + ρ) ≤ β')
    (valueEqZero_48 : ∀ f g φ, mvPowerSeries_2 D Γ 1 (p * k + p * δ) f → mvPowerSeries_2 D Γ 1 (p * δ) g → (∃ y ∈ D.X, g y ≠ 0) → D.OpensDifferentiableAtToMulData φ →
      (∀ y ∈ D.X, f y = φ y * g y) → mvPowerSeries_2 D Γ 1 (p * k) φ) :
    ∃ N ≤ ρ, ∃ ψ : MatrixMvPolynomialCondition D.n ℝ → Fin N → ℂ, (∀ t, mvPowerSeries_2 D Γ 1 (p * k) (ψ · t)) ∧ (∀ f ∈ D.castGtDet, ∀ i (Q : MvPolynomial κ ℂ),
      Q.IsHomogeneous i → (∃ y ∈ D.X, eval (z y) Q ≠ 0) → (∀ j, ∃ R : MvPolynomial κ ℂ, R.IsHomogeneous (δ + n * k) ∧ ∀ y ∈ D.X,
        eval (z y) Q ≠ 0 → f y / 𝒥 y ^ k * eval (z y) (𝒟 j) = eval (z y) R) → ∃ c, ∀ y ∈ D.X, f y = c ⬝ᵥ ψ y) ∧
      ∀ y ∈ D.X, ∀ b, CardCondition b (z y) → CardCondition (β' + n * (k + δ) * b) (Sum.elim (fun i => (𝒥 y * z y i ^ n) ^ k) (ψ y)) := by
  have e1 := fun j => (d1 j).pow n
  obtain ⟨N, n1, R, r1, r2, addBound⟩ := valueEqZero_11 smImpl constantZeroImpl (by positivity) hQ e1 hρ
  have g0Impl : ∀ y ∈ D.X, ∃ j, 𝒥 y ^ δ * eval (z y) (𝒟 j ^ n) ≠ 0 := fun y m => (d0 y m).imp fun j a c =>
    a (h.nz m (by rwa [_root_.map_pow] at c))
  choose ψ p1 p2 using fun t => isHomogeneousEqEval (fun j => (arithmeticActionIff.1 (h.freeAlgebraLePow (e1 j).1)).1.1) (fun j => (arithmeticActionIff.1 (h.freeAlgebraLePow (r1 t j).1)).1.1) g0Impl
    fun i j y m => by
      have := r2 t i j y m
      rw [map_sub, map_mul, map_mul] at this
      linear_combination 𝒥 y ^ (k + δ) * 𝒥 y ^ δ * this
  refine ⟨N, n1, fun y t => ψ t y, fun t => (g0Impl _ mvPolynomialEqSum).elim fun j a => valueEqZero_48 _ _ _ (mul_add p k δ ▸ h.freeAlgebraLePow (r1 t j).1) (h.freeAlgebraLePow (e1 j).1)
    ⟨_, mvPolynomialEqSum, a⟩ (p1 t) (p2 t j), fun f isHomogeneousIdentity i Q q1Impl ⟨y₀, q2Impl, q3Impl⟩ q4Impl => ?_, fun y m b ⟨z0, l, analyticAtInProof, l1⟩ => ?_⟩
  · choose R' t1 t2 using q4Impl
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.n0.ne'
    have t3Impl : ∀ j, (R' j * 𝒟 j ^ n).IsHomogeneous ((n + 1) * (k + δ)) := fun j => by
      convert (t1 j).mul ((d1 j).1.pow n) using 1
      rw [Nat.succ_eq_add_one]; ring
    have univPiFinset : ∀ j, ∀ y ∈ D.X, f y * (𝒥 y ^ δ * eval (z y) (𝒟 j ^ (n + 1))) - 𝒥 y ^ (k + δ) * eval (z y) (R' j * 𝒟 j ^ n) = 0 := fun j =>
      (h.equivEqZero ((subalgebraInProof_6 D).sub_mem ((subalgebraInProof_6 D).mul_mem isHomogeneousIdentity (arithmeticActionIff.1 (h.freeAlgebraLePow (e1 j).1)).1) (arithmeticActionIff.1 (h.freeAlgebraLePow (t3Impl j))).1).1 q1Impl fun y m c => by
        have := pow_ne_zero k (h.j0Impl y m)
        simp only [Pi.sub_apply, Pi.mul_apply, map_mul, _root_.map_pow, ← t2 j y m c, Nat.succ_eq_add_one]
        field_simp
        ring).resolve_right fun a => q3Impl (a _ q2Impl)
    obtain ⟨c, hc⟩ := addBound _ t3Impl fun i j y m => mul_left_cancel₀ (pow_ne_zero (k + δ) (h.j0Impl y m)) (by
      rw [map_sub, map_mul _ _ (_ ^ n.succ), map_mul _ _ (_ ^ n.succ)]
      linear_combination eval (z y) (𝒟 i ^ (n + 1)) * univPiFinset j y m - eval (z y) (𝒟 j ^ (n + 1)) * univPiFinset i y m)
    refine ⟨c, fun y m => (g0Impl y m).elim fun j a => mul_right_cancel₀ a ((sub_eq_zero.1 (univPiFinset j y m)).trans ?_)⟩
    rw [hc j y m, dotProduct, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun t _ => by rw [mul_left_comm, p2 t j y m, mul_assoc]
  · obtain ⟨j, a⟩ := g0Impl y m
    obtain ⟨i, hi⟩ := Function.ne_iff.1 z0
    have j0Impl := h.j0Impl y m
    refine ⟨fun c => pow_ne_zero k (mul_ne_zero j0Impl (pow_ne_zero n hi)) (congrFun c (.inl i)),
      l ^ (n * (k + δ)) * (𝒥 y ^ δ * eval (z y) (𝒟 j ^ n)) / 𝒥 y ^ (k + δ), div_ne_zero (mul_ne_zero (pow_ne_zero _ analyticAtInProof) a)
      (pow_ne_zero _ j0Impl), ?_⟩
    rintro (i | t)
    · refine ConsInjectiveIffLinearIndependentTheory.mono (B := n * β + (n * δ : ℕ) * b + (n * k : ℕ) * b) ?_ (by push_cast; linarith)
      convert ConsInjectiveIffLinearIndependentTheory.mul ((e1 j).2 b (l • z y) l1) (ConsInjectiveIffLinearIndependentTheory.pow (l1 i) (n * k)) using 1
      rw [mvPolynomialIdentity_11 (e1 j).1, Sum.elim_inl]
      field_simp
      ring
    · refine ConsInjectiveIffLinearIndependentTheory.mono ?_ (show β' + (n * (k + δ) : ℕ) * b ≤ _ by push_cast; rfl)
      convert ((r1 t j).mono b2Impl).2 b (l • z y) l1 using 1
      rw [mvPolynomialIdentity_11 (r1 t j).1, Sum.elim_inr, div_mul_eq_mul_div, mul_assoc, mul_comm _ (ψ t y), ← p2 t j y m]
      field_simp
end

theorem mulEqAdd_3 (cn : BasisAevalIdentityCondition) (δ : memPts D.n) (h : γ ∈ D.subMembership 3) (m : y ∈ D.X) :
    idealInProof D δ k f (arithmeticAction γ y) = D.castGt (adjoinEqA D γ) y ^ k * idealInProof D (δ * γ) k f y := by
  rw [idealInProof, idealInProof, mulIdentity_14, (valuationSubringValuation cn (subgroupEquiv_2 h) m).2.1, AutomorphicForms.P.arithmeticActionIdentity, mul_pow, mul_div_assoc', mul_comm (_ ^ k) (_ ^ k),
    mul_div_mul_left _ _ (pow_ne_zero k (valuationSubringValuation cn (subgroupEquiv_2 h) m).1)]
theorem idealIdentity_29 (cn : BasisAevalIdentityCondition) (L : Γ ≤ D.subMembership 3) (hf : mvPowerSeries_2 D Γ 1 k f) (h : γ ∈ Γ) (m : y ∈ D.X) : idealInProof D γ k f y = f y := by
  rw [idealInProof, (arithmeticActionIff.1 hf).2 γ h y m, mul_div_cancel_left₀ _ (pow_ne_zero k (valuationSubringValuation cn (subgroupEquiv_2 (L h)) m).1)]
theorem trace (cn : BasisAevalIdentityCondition) (subringInProof_501 : SubalgebraCastGtCondition) (L : Γ ≤ D.subMembership 3) (L' : Γ' ≤ D.subMembership 3) [Fintype (Γ ⧸ Γ'.subgroupOf Γ)] (hf : mvPowerSeries_2 D Γ' 1 k f) :
    mvPowerSeries_2 D Γ 1 k fun y => ∑ q : Γ ⧸ Γ'.subgroupOf Γ, idealInProof D (q.out⁻¹ : Γ) k f y := by
  refine arithmeticActionIff.2 ⟨sumIdentity_5 _ fun q => ((subringInProof_501 D).2.2 _ k f (subgroupEquiv_2 (L (q.out⁻¹).2))).1 (arithmeticActionIff.1 hf).1, fun γ a y m => ?_⟩
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (MulAction.toPerm (⟨γ, a⟩⁻¹ : Γ)) _ _ fun q => ?_
  obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul (Γ'.subgroupOf Γ) ((⟨γ, a⟩⁻¹ : Γ) • q.out)
  rw [MulAction.Quotient.mk_smul_out] at e
  rw [mulEqAdd_3 cn _ (L a) m, MulAction.toPerm_apply, e, smul_eq_mul, _root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv]
  congr 1
  have l := L (q.out⁻¹ * ⟨γ, a⟩).2
  have := (idealIdentity_29 cn L' hf (h⁻¹).2 (arithmeticActionMembership (subgroupEquiv_2 l) m)).symm.trans (mulEqAdd_3 cn _ l m)
  exact (div_eq_iff (pow_ne_zero k (valuationSubringValuation cn (subgroupEquiv_2 l) m).1)).2 (this.trans (mul_comm _ _))

theorem dvdMulRightDvdMulLeftGt {P Q : ℕ → Prop} (a : SiegelModularVarieties.PrimesPminLogPminData P) (b : SiegelModularVarieties.PrimesPminLogPminData Q) : SiegelModularVarieties.PrimesPminLogPminData fun M => P M ∧ Q M := by
  obtain ⟨⟨m, m0, a⟩, m', m1, b⟩ := And.intro a b
  exact ⟨_, Nat.mul_pos m0 m1, fun M M0 d => ⟨a M M0 (dvd_of_mul_right_dvd d), b M M0 (dvd_of_mul_left_dvd d)⟩⟩
theorem spanBoundIdentity_6 {g M N : ℕ} (n0 : 0 < N) : ∃ ι : SiegelModularVarieties.toLexInProof g M → SiegelModularVarieties.toLexInProof g (M * N), ∀ τ i, SiegelModularVarieties.spanBound (M * N) τ (ι i) = SiegelModularVarieties.spanBound M τ i := by
  refine ⟨fun i a => ⟨i a * N, Nat.mul_lt_mul_of_pos_right (i a).2 n0⟩, fun τ i => congrArg (SiegelModularVarieties.polynomialMvPolynomial τ) (funext fun a => ?_)⟩
  push_cast
  exact mul_div_mul_right _ _ (Nat.cast_ne_zero.2 n0.ne')
theorem cardCondition_3 {x : κ → ℂ} {β β' : ℝ} (h : CardCondition β x) (l : β ≤ β') : CardCondition β' x := by
  exact ⟨h.1, h.2.imp fun _ a => ⟨a.1, fun i => ConsInjectiveIffLinearIndependentTheory.mono (a.2 i) l⟩⟩
theorem uniformPoints_28 (M p b n G c₁ isUnitComap cd cr cs addBound_2 : ℕ) : ∃ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₀ a : ℕ, ∀ W, 2 ≤ W →
    W * (W + 6 * (M * (3 * W)) ^ 2) ^ isUnitComap ≤ W ^ a₁ ∧ W ^ cd * W ^ a₁ * p ^ n ≤ W ^ a₂ ∧ (W ^ a₂ + 2) ^ cr ≤ W ^ a₃ ∧
    W ^ a₃ + (b * (W + W ^ a₃) + b * W ^ a₃) ≤ W ^ a₄ ∧ (W + W ^ a₁ + p * W ^ a₄) ^ cs ≤ W ^ a₅ ∧
    ((W + W ^ a₅) ^ c₁ + 3 * W + 2) ^ addBound_2 ≤ W ^ a₆ ∧ (M * (3 * W)) ^ G ≤ W ^ a₇ ∧
    W ^ a₇ * W ^ a₃ + (W ^ a₂ + W ^ a₇ + W ^ a₆ + 2) ^ cr ≤ W ^ a₈ ∧ (W ^ a₃ + 1) * (W ^ a₂ * (b * (W + W ^ a₃) + 1) ^ n) ≤ W ^ a₉ ∧
    b * W ^ a₈ + (W ^ a₉ + W ^ a₉ * (2 + (b * W ^ a₈ + W ^ a₄ * W ^ a₆) + W ^ a₉)) ≤ W ^ a₀ ∧
    W ^ a₉ + (W ^ a₁ + W ^ a₁ * (W ^ a₀ + b * (W + W ^ a₃) * (W ^ c₁ + 3 * W + 2) ^ addBound_2 + W * W ^ c₁)) ≤ W ^ a := by
  obtain ⟨a₁, p1⟩ : PbImpl fun W => W * (W + 6 * (M * (3 * W)) ^ 2) ^ isUnitComap := by
    repeat' with_reducible first | exact PbImpl.const _ | exact PbImpl.idImpl | apply PbImpl.add | apply PbImpl.mul | apply PbImpl.pow
  obtain ⟨a₂, p2⟩ : PbImpl fun W => W ^ cd * W ^ a₁ * p ^ n := by
    repeat' with_reducible first | exact PbImpl.const _ | exact PbImpl.idImpl | apply PbImpl.add | apply PbImpl.mul | apply PbImpl.pow
  obtain ⟨a₃, p3Impl⟩ : PbImpl fun W => (W ^ a₂ + 2) ^ cr := by
    repeat' with_reducible first | exact PbImpl.const _ | exact PbImpl.idImpl | apply PbImpl.add | apply PbImpl.mul | apply PbImpl.pow
  obtain ⟨a₄, primrecGtPair⟩ : PbImpl fun W => W ^ a₃ + (b * (W + W ^ a₃) + b * W ^ a₃) := by
    repeat' with_reducible first | exact PbImpl.const _ | exact PbImpl.idImpl | apply PbImpl.add | apply PbImpl.mul | apply PbImpl.pow
  obtain ⟨a₅, primrecGt⟩ : PbImpl fun W => (W + W ^ a₁ + p * W ^ a₄) ^ cs := by
    repeat' with_reducible first | exact PbImpl.const _ | exact PbImpl.idImpl | apply PbImpl.add | apply PbImpl.mul | apply PbImpl.pow
  obtain ⟨a₆, mulVecAddMulVecSmul⟩ : PbImpl fun W => ((W + W ^ a₅) ^ c₁ + 3 * W + 2) ^ addBound_2 := by
    repeat' with_reducible first | exact PbImpl.const _ | exact PbImpl.idImpl | apply PbImpl.add | apply PbImpl.mul | apply PbImpl.pow
  obtain ⟨a₇, baseInProof⟩ : PbImpl fun W => (M * (3 * W)) ^ G := by
    repeat' with_reducible first | exact PbImpl.const _ | exact PbImpl.idImpl | apply PbImpl.add | apply PbImpl.mul | apply PbImpl.pow
  obtain ⟨a₈, powBoundInProof_23⟩ : PbImpl fun W => W ^ a₇ * W ^ a₃ + (W ^ a₂ + W ^ a₇ + W ^ a₆ + 2) ^ cr := by
    repeat' with_reducible first | exact PbImpl.const _ | exact PbImpl.idImpl | apply PbImpl.add | apply PbImpl.mul | apply PbImpl.pow
  obtain ⟨a₉, hSqrtEqMulNonneg_2⟩ : PbImpl fun W => (W ^ a₃ + 1) * (W ^ a₂ * (b * (W + W ^ a₃) + 1) ^ n) := by
    repeat' with_reducible first | exact PbImpl.const _ | exact PbImpl.idImpl | apply PbImpl.add | apply PbImpl.mul | apply PbImpl.pow
  obtain ⟨a₀, p0⟩ : PbImpl fun W => b * W ^ a₈ + (W ^ a₉ + W ^ a₉ * (2 + (b * W ^ a₈ + W ^ a₄ * W ^ a₆) + W ^ a₉)) := by
    repeat' with_reducible first | exact PbImpl.const _ | exact PbImpl.idImpl | apply PbImpl.add | apply PbImpl.mul | apply PbImpl.pow
  obtain ⟨a, p⟩ : PbImpl fun W => W ^ a₉ + (W ^ a₁ + W ^ a₁ * (W ^ a₀ + b * (W + W ^ a₃) * (W ^ c₁ + 3 * W + 2) ^ addBound_2 + W * W ^ c₁)) := by
    repeat' with_reducible first | exact PbImpl.const _ | exact PbImpl.idImpl | apply PbImpl.add | apply PbImpl.mul | apply PbImpl.pow
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, fun W h => ⟨p1 W h, p2 W h, p3Impl W h, primrecGtPair W h, primrecGt W h, mulVecAddMulVecSmul W h, baseInProof W h, powBoundInProof_23 W h, hSqrtEqMulNonneg_2 W h, p0 W h, p W h⟩⟩

theorem transitionMapImpl (cn : BasisAevalIdentityCondition) (subringInProof_501 : SubalgebraCastGtCondition) {Y N : ℕ} (L : Γ ≤ D.subMembership 3) (L' : MatrixZModCondition D Γ' Y) {ψ : MatrixMvPolynomialCondition D.n ℝ → Fin N → ℂ}
    (h1 : ∀ t, mvPowerSeries_2 D Γ' 1 (p * k) (ψ · t)) (h2 : ∀ f, mvPowerSeries_2 D Γ 1 (p * k) f → ∃ c, ∀ y ∈ D.X, f y = c ⬝ᵥ ψ y) :
    ∃ φ : MatrixMvPolynomialCondition D.n ℝ → Fin N → ℂ, Span D D.X (mvPowerSeries_2 D Γ 1 (p * k)) φ ∧ ∀ y ∈ D.X, ∀ β β' : ℝ, 0 ≤ β + k * β' → z y ≠ 0 →
      (∀ γ ∈ Γ, z (arithmeticAction γ y) ≠ 0 ∧ CardCondition β (Sum.elim (fun i => z (arithmeticAction γ y) i ^ k) (ψ (arithmeticAction γ y))) ∧
        CardCondition β' (Sum.elim (z (arithmeticAction γ y)) (D.castGt (adjoinEqA D γ) y ^ p • z y))) → CardCondition (Y + Y * (β + k * β')) (Sum.elim (fun i => z y i ^ k) (φ y)) := by
  have _ : Fintype (Γ ⧸ Γ'.subgroupOf Γ) := Subgroup.fintypeOfIndexNeZero (mt (Subgroup.relIndex_eq_zero_of_le_right L) L'.2.1.ne')
  have c1 : (Fintype.card (Γ ⧸ Γ'.subgroupOf Γ) : ℝ) ≤ Y := Nat.cast_le.2 (Nat.card_eq_fintype_card.ge.trans
    ((Subgroup.relIndex_le_of_le_right L L'.2.1.ne').trans L'.2.2))
  refine ⟨fun y t => ∑ q : Γ ⧸ Γ'.subgroupOf Γ, idealInProof D (q.out⁻¹ : Γ) (p * k) (ψ · t) y, ⟨fun t => trace cn subringInProof_501 L L'.1 (h1 t),
    fun f hf => ?_⟩, fun y m β β' b0Impl z0 h => ?_⟩
  · obtain ⟨c, hc⟩ := h2 f hf
    refine ⟨(Fintype.card (Γ ⧸ Γ'.subgroupOf Γ) : ℂ)⁻¹ • c, fun y m => ?_⟩
    rw [smul_dotProduct, smul_eq_mul, eq_inv_mul_iff_mul_eq₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), ← nsmul_eq_mul,
      ← Finset.card_univ, ← Finset.sum_const]
    simp only [dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← idealIdentity_29 cn L hf (q.out⁻¹).2 m, idealInProof, hc _ (arithmeticActionMembership (subgroupEquiv_2 (L (q.out⁻¹).2)) m), dotProduct, Finset.sum_div]
    exact Finset.sum_congr rfl fun t _ => mul_div_assoc _ _ _
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 z0
    have := cardConditionCard_2 (fun e => pow_ne_zero k hi (congrFun e i)) fun q : Γ ⧸ Γ'.subgroupOf Γ => cardConditionGtPow z0 (h _ (q.out⁻¹).2).1
      (pow_ne_zero p (valuationSubringValuation cn (subgroupEquiv_2 (L (q.out⁻¹).2)) m).1) k (h _ (q.out⁻¹).2).2.1 (h _ (q.out⁻¹).2).2.2
    refine cardCondition_3 ?_ (add_le_add c1 (mul_le_mul_of_nonneg_right c1 b0Impl))
    simpa only [Finset.sum_fn, idealInProof, pow_mul] using this

theorem cardIdentity (lv : SiegelModularVarieties.EtaleCoordinatesIsOpenCondition) (a2 : SiegelModularVarieties.submoduleMatrix_4) (addBound_3 : F.LieSubmoduleCondition) (cn : BasisAevalIdentityCondition) (subringInProof_501 : SubalgebraCastGtCondition) (mu : InvariantKernel.SubringSubalgebraCondition_2) (polynomialMvPolynomial : InvariantKernel.CardConditionSpanBoundCondition) (up : InvariantKernel.CoreConditionArithmeticAction) (normIff : InvariantKernel.IsAlgClosedMvPolynomialCondition)
    (topIdentity_2 : U.SubmonoidEndIntermediateField_2) (detMatrix : InvariantKernel.LieCardCondition) (valueEqZero_48 : InvariantKernel.ContainsSpecialLinearCondition_2) (subringEqOne : InvariantKernel.FlipConditionCondition_2) : U.ContainsSpecialLinearSubmonoidEnd := by
  intro g
  obtain ⟨M₀, m0, H⟩ := dvdMulRightDvdMulLeftGt (dvdMulRightDvdMulLeftGt (lv g) (mu g)) (dvdMulRightDvdMulLeftGt (polynomialMvPolynomial g) (dvdMulRightDvdMulLeftGt (normIff g) (topIdentity_2 g)))
  refine ⟨M₀, m0, fun M M0 natDegreeBound D₀ n q p b c₁ s₀ g₀ b0Impl p0 submoduleInProof_8 => ?_⟩
  obtain ⟨⟨-, -, mu⟩, ⟨addBound_2, polynomialMvPolynomial⟩, normIff, topIdentity_2⟩ := H M M0 natDegreeBound
  choose mvPolynomialBound hContinuousIdIdentity using idealPos
  obtain ⟨cr, hr⟩ := (Set.finite_range fun e : Fin (n + 1) => mvPolynomialBound e).bddAbove
  obtain ⟨⟨isUnitComap, up⟩, ⟨cd, detMatrix⟩, cs, subringEqOne⟩ := And.intro (up n g q) (And.intro (detMatrix D₀ s₀ n) (subringEqOne n))
  obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉, a₀, a, pb⟩ := uniformPoints_28 M p (2 * b) n (Fintype.card (SiegelModularVarieties.idealMvPowerSeries_2 g)) c₁ isUnitComap cd cr cs addBound_2
  refine ⟨a, fun D ι r τ B 𝒥 Γ d k s hn toAffinePoint comapIffValuation t L dBImpl sp fr => ?_⟩
  have d0 : 0 < 3 * d := by have := sp.1; omega
  obtain ⟨⟨⟨𝒯, lv⟩, -, mu'⟩, -⟩ := H (M * (3 * d)) (Nat.mul_pos M0 d0) (natDegreeBound.mul_right _)
  obtain ⟨topIdentity_2, so'⟩ := topIdentity_2 D r τ B q p b 𝒥 Γ B d b0Impl p0 s comapIffValuation t submoduleInProof_8 L sp
  obtain ⟨Γ₁, L₁, u⟩ := up D 1 r τ B hn s toAffinePoint.2.2.2.2.1 comapIffValuation rfl (6 * (M * (3 * d)) ^ 2) (by positivity)
  obtain ⟨j, hj⟩ := spanBoundIdentity_6 (g := g) (M := M) d0
  obtain ⟨_, _, -, -, sg⟩ := comapIffValuation.cenImpl
  obtain ⟨C, C0, finrankEqProd⟩ := t.idealEqLog
  have eq := t.eqv
  rw [J.aIdentity_5] at sg finrankEqProd eq
  have h : IsSymmSubCondition D (Γ ⊓ Γ₁) p (2 * b) 𝒥 fun y => SiegelModularVarieties.spanBound (M * (3 * d)) (τ y) := ⟨by omega, fun y m e =>
      (mul_pos C0 (pow_pos (sg y m).1.2.det_pos b)).ne (by rw [← finrankEqProd y m, e]; simp), fun y m => (topIdentity_2 y m).elim fun _ a => a.2.2.1,
    (Set.sep_eq_self_iff_mem_true.2 fun _ _ => yMemSubmodule : D.submoduleSubmodule ⊤ D.y₀ = D.X) ▸
      (addBound_3 D ⊤ _ ⟨mvPolynomialEqSum, fun _ _ _ _ => trivial, fun _ _ => yMemSubmodule⟩).2.2.2.2.2.2.2.1,
    (normIff D r τ B q p b 𝒥 s comapIffValuation t).1 _ d0, fun γ a y m => by
      obtain ⟨δ, d1, d2⟩ := u γ a.2
      have cg : ∀ N c : ℕ, 6 * (M * (3 * d)) ^ 2 = N * c → SiegelModularVarieties.CoreCondition N δ.1 1 := fun N c e i j =>
        (Int.natCast_dvd_natCast.2 ⟨c, e⟩).trans (d1 i j)
      obtain ⟨σ, -, e⟩ := ((a2 _ _ _ lv).1 δ).1 (mu' δ (cg _ 3 (by ring))) _ (sg y m).1
      refine ⟨σ, by rw [d2 y m, e], ?_⟩
      rw [submoduleInProof_8 δ σ _ (sg y m).1 (mu δ (cg _ (27 * d ^ 2) (by ring))) (funext fun i => by
        rw [← hj, e, Pi.smul_apply, hj, Pi.smul_apply])]
      exact eq γ (L.1 a.1) δ (cg _ (2 * (M * (3 * d)) ^ 2) (by ring)) (by simp) d2 y m⟩
  have hz : ∀ T y, submoduleAddSubmonoid D T y → fderivEqAdd D τ M b 𝒥 y ≠ 0 ∧ CardCondition ((((B + T + 2) ^ c₁ + 3 * d + 2) ^ addBound_2 : ℕ)) (SiegelModularVarieties.spanBound (M * (3 * d)) (τ y)) :=
    fun T y x => by
    obtain ⟨n0, w, finsuppStrictBound, w1Impl⟩ := fr 1 (one_mem _) T y x
    rw [AutomorphicForms.P.arithmeticActionEqEval] at n0 w1Impl
    have n1 : fderivEqAdd D τ M b 𝒥 y ≠ 0 := fun z => n0 (by rw [z, smul_zero]; exact Sum.elim_zero_zero)
    obtain ⟨v, hvImpl⟩ := IsAlgClosed.exists_pow_nat_eq (w * 𝒥 y) h.n0
    refine ⟨n1, ?_⟩
    have := (polynomialMvPolynomial _ (sg y x.1.1).1 _ (3 * d) (by positivity) d0 ⟨fun z => n1 (funext fun i => by simp [fderivEqAdd, z, b0Impl.ne']), v,
      fun z => mul_ne_zero finsuppStrictBound (h.j0Impl y x.1.1) (by rw [← hvImpl, z, zero_pow h.n0.ne']), fun i => natAbsInProof_3 (β := (B + T + 2) ^ c₁)
        (by rw [mul_pow, hvImpl, mul_assoc]; exact w1Impl (.inl i)) h.n0 (by positivity)⟩).1
    exact_mod_cast this
  have tendstoGtAtTop_2 : ∀ y i, fderivEqAdd D τ M b 𝒥 y i = 𝒥 y * SiegelModularVarieties.spanBound (M * (3 * d)) (τ y) (j i) ^ (2 * b) := fun y i => by rw [hj, fderivEqAdd]
  have hCardLeR_2 : Fintype.card (SiegelModularVarieties.toLexInProof g (M * (3 * d))) = (M * (3 * d)) ^ Fintype.card (SiegelModularVarieties.idealMvPowerSeries_2 g) := by rw [Fintype.card_fun, Fintype.card_fin]
  unfold ModelEmbZetaZetaData at fr
  unfold MvPolynomialMemEvalIsPrimeData
  rw [J.aIdentity_5]
  generalize fderivEqAdd D τ M b 𝒥 = θ at hz tendstoGtAtTop_2 fr ⊢
  obtain ⟨z, e⟩ : ∃ z : MatrixMvPolynomialCondition D.n ℝ → _, ∀ y, SiegelModularVarieties.spanBound (M * (3 * d)) (τ y) = z y := ⟨_, fun _ => rfl⟩
  simp only [e] at h hz tendstoGtAtTop_2 topIdentity_2 so'
  obtain ⟨W, hW⟩ : ∃ W, W = B + k + 2 := ⟨_, rfl⟩
  obtain ⟨p1, p2, p3Impl, primrecGtPair, primrecGt, mulVecAddMulVecSmul, baseInProof, powBoundInProof_23, hSqrtEqMulNonneg_2, hLowerIdentity, p11⟩ := pb W (by omega)
  have en : existsFderivContDiff D ≤ n := ((Nat.div_le_self _ _).trans (rank_le_width _)).trans hn
  have hc : mvPolynomialBound (existsFderivContDiff D) ≤ cr := hr ⟨⟨_, Nat.lt_succ_of_le en⟩, rfl⟩
  have weierstrassCurve_3 : d ≤ W := by omega
  have L₂ : MatrixZModCondition D (Γ ⊓ Γ₁) (W ^ a₁) := ⟨inf_le_left.trans L.1, Nat.pos_of_ne_zero (Subgroup.relIndex_inf_ne_zero L.2.1.ne' L₁.2.1.ne'),
    Subgroup.relIndex_inf_le.trans (le_trans (Nat.mul_le_mul (L.2.2.trans (by omega)) (L₁.2.2.trans (Nat.pow_le_pow_left (by
      have : 6 * (M * (3 * d)) ^ 2 ≤ 6 * (M * (3 * W)) ^ 2 := by gcongr
      omega) _))) p1)⟩
  have smImpl : ∀ Q ≤ W ^ a₄, subringInProof_5 D.X 1 z (existsFderivContDiff D) (W ^ a₂) Q (W ^ a₆ : ℕ) := fun Q hQ => h.smImpl (S := {y | submoduleAddSubmonoid D (W ^ a₅) y})
    (fun j N f f1 f2 => (detMatrix D ι B _ _ _ N f s hn toAffinePoint L₂ f1 f2).trans (le_trans (by
      rw [mul_assoc _ (p ^ n)]
      refine Nat.mul_le_mul (by gcongr; omega) ((Nat.pow_le_pow_left (show _ ≤ p * (j + 1) by rw [mul_add]; omega) _).trans ?_)
      rw [mul_pow]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right p0 en)) (Nat.mul_le_mul_right _ p2)))
    (fun y x => ⟨x.1.1, cardCondition_3 (hz _ y x).2 (Nat.cast_le.2 (le_trans (by
      have : B + W ^ a₅ + 2 ≤ W + W ^ a₅ := by omega
      gcongr) mulVecAddMulVecSmul))⟩)
    fun j l f f1 f2 => subringEqOne D B hn s toAffinePoint.2.2.2.2.1 _ _ _ f L₂ f1 fun y x => f2 y (FixedLocusForms.Bc.impGcongrSubset x (le_trans
      (Nat.pow_le_pow_left (by have := Nat.mul_le_mul_left p (l.trans hQ); omega) _) primrecGt))
  have q3Impl := (Nat.pow_le_pow_right (by omega) hc).trans p3Impl
  obtain ⟨δ, m, 𝒟, e1, e2, e3Impl⟩ := hContinuousIdIdentity (existsFderivContDiff D) _ _ D.X z _ _ (Nat.cast_nonneg _) (smImpl _ (by omega)) topIdentity_2
  have naturalInProof_38 : δ ≤ W ^ a₃ := by omega
  have valueEqZero_52 : k ≤ W := by omega
  have realInProof_50 : Fintype.card (SiegelModularVarieties.toLexInProof g (M * (3 * d))) ≤ W ^ a₇ := hCardLeR_2 ▸ le_trans (by gcongr) baseInProof
  obtain ⟨N, n1, ψ, r1, r2, addBound⟩ := h.gen (k := k) (ρ := W ^ a₉) (β := (W ^ a₈ : ℕ)) (β' := (W ^ a₀ : ℕ)) (smImpl _ le_rfl) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (le_trans (by gcongr) ((Nat.le_add_left _ _).trans primrecGtPair)) (fun j => (submoduleCard_7 (e3Impl j).1 (e3Impl j).2.1).mono (by
      have := le_trans (Nat.add_le_add (Nat.mul_le_mul realInProof_50 naturalInProof_38) ((Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add_right
        (Nat.add_le_add_left realInProof_50 _) _) _) _).trans (Nat.pow_le_pow_right (by omega) hc))) powBoundInProof_23
      exact_mod_cast this)) e2
    (le_trans (by gcongr <;> omega) hSqrtEqMulNonneg_2) (by exact_mod_cast (Nat.le_add_right _ _).trans hLowerIdentity)
    (by exact_mod_cast (Nat.le_add_left _ _).trans hLowerIdentity) fun f g φ => valueEqZero_48 D _ _ _ _ f g φ s (J.factorialBound g₀ toAffinePoint) L₂
  obtain ⟨φ, f1, f2⟩ := transitionMapImpl (z := θ) cn subringInProof_501 L.1 L₂ r1 fun f hf => by
    obtain ⟨i1Impl, i, P, Q, i2Impl, i3Impl, i4Impl, powBoundInProof_12⟩ := so' k f hf
    exact r2 f (arithmeticActionIff.1 hf).1 i Q i3Impl i4Impl fun j => (e3Impl j).2.2 _ _ i P Q i1Impl i2Impl i3Impl i4Impl powBoundInProof_12
  refine ⟨N, hW ▸ n1.trans ((Nat.le_add_right _ _).trans p11), φ, f1, fun T y _ x => cardCondition_3 (f2 y x.1.1 _ _ (by positivity)
    (hz T y x).1 fun γ a => ⟨(hz T _ (arithmeticActionInProof (L.1 a) x)).1, ?_, fr γ a T y x⟩) (show ((W ^ a₁ : ℕ) + (W ^ a₁ : ℕ) * ((W ^ a₀ : ℕ) +
      (2 * b : ℕ) * (k + δ) * (((B + T + 2) ^ c₁ + 3 * d + 2) ^ addBound_2 : ℕ) + k * (B + T + 2) ^ c₁) : ℝ) ≤ _ from ?_)⟩
  · have x' := arithmeticActionInProof (L.1 a) x
    obtain ⟨-, w, finsuppStrictBound, w1Impl⟩ := addBound _ x'.1.1 _ (hz T _ x').2
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (hz T _ x').1
    refine ⟨fun e => pow_ne_zero k hi (congrFun e (.inl i)), w, finsuppStrictBound, ?_⟩
    rintro (i | i)
    exacts [by rw [Sum.elim_inl, tendstoGtAtTop_2]; exact w1Impl (.inl (j i)), w1Impl (.inr i)]
  · have Vleft : W ≤ B + T + k + 2 := by omega
    have Vright : B + T + 2 ≤ B + T + k + 2 := by omega
    have MvPolynomialHasSumCondition := weierstrassCurve_3.trans Vleft
    have ContainsSpecialLinearCardCondition_9 := valueEqZero_52.trans Vleft
    have ContainsSpecialLinearCardCondition_6 := naturalInProof_38.trans (Nat.pow_le_pow_left Vleft a₃)
    exact_mod_cast le_trans (by gcongr)     ((Nat.le_add_left _ _).trans (pb (B + T + k + 2) (by omega)).2.2.2.2.2.2.2.2.2.2)

end PureShimura.InvariantKernel.FiniteDimensionalCardInjAckData
