import P.MixedShimuraVarieties.MixedShimuraData.MonoDepGt

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace MixedShimuraBounds.SubalgebraEndFilterRelData
open OptimalSubvarieties.UniformizingMaps (elimCard_4 elimCard_2)
open MvPolynomial in
theorem isHomogeneousMemEval {A κ : Type} (Y : Set A) (θ : A → κ → ℂ) {𝒰 : Finset κ} {c₀} (c0 : c₀ ∈ 𝒰) {f : MvPolynomial (Option κ) ℂ} {c}
    (d : f.totalDegree ≤ c) : ∃ Q : MvPolynomial κ ℂ, Q.IsHomogeneous ((1 + 𝒰.card) * (c + 1)) ∧ ∀ T ∈ Y,
      (eval (θ T) Q ≠ 0 ↔ T ∈ elimCard_4 Y θ 𝒰 ∧ eval (elimCard_2 θ c₀ 𝒰 T) f ≠ 0) := by
  have p : ∀ j, (X j * ∏ k ∈ 𝒰, (X k : MvPolynomial κ ℂ)).IsHomogeneous (1 + 𝒰.card) := fun j => (isHomogeneous_X ℂ j).mul (by
    simpa using IsHomogeneous.prod 𝒰 (fun i => (X i : MvPolynomial κ ℂ)) (fun _ => 1) fun i _ => isHomogeneous_X ℂ i)
  let q := fun o : Option κ => o.elim (X c₀ ^ (1 + 𝒰.card)) fun j => X j * ∏ k ∈ 𝒰, (X k : MvPolynomial κ ℂ)
  refine ⟨∑ i ∈ .range (f.totalDegree + 1), q (some c₀) ^ (c - i + 1) * aeval q (homogeneousComponent i f), .sum _ _ _ fun i u => ?_,
    fun T m => ?_⟩
  · rw [show c + 1 = c - i + 1 + i by have := Finset.mem_range.1 u; omega, mul_add]
    exact ((p c₀).pow _).mul ((homogeneousComponent_isHomogeneous i f).aeval q (Option.rec (isHomogeneous_X_pow _ _) p))
  by_cases z : ∏ k ∈ 𝒰, θ T k = 0
  · exact iff_of_false (by simp [q, z]) fun u => u.1.2 z
  have n := Finset.prod_ne_zero_iff.1 z _ c0
  have e : (fun o => eval (θ T) (q o)) = eval (θ T) (q (some c₀)) • elimCard_2 θ c₀ 𝒰 T := funext fun o => by
    cases o <;> simp [q, elimCard_2, SiegelModularVarieties.F.totalDegreeEqAeval] <;> field_simp
    ring
  rw [and_iff_right ⟨m, z⟩, map_sum, Finset.sum_congr rfl fun i u => show _ = eval (θ T) (q (some c₀)) ^ (c + 1) *
    eval (elimCard_2 θ c₀ 𝒰 T) (homogeneousComponent i f) by
      rw [map_mul, map_pow, aeval_eq_bind₁, OptimalSubvarieties.evalIdentity_8, e, OptimalSubvarieties.mvPolynomialIdentity_2 (homogeneousComponent_isHomogeneous i f), ← mul_assoc, ← pow_add]
      rw [Finset.mem_range] at u
      congr 2; omega, ← Finset.mul_sum, ← map_sum, sum_homogeneousComponent]
  simp [q, n, z]

open Matrix Complex PureShimura MixedShimura Filter Topology MixedShimura.SubmoduleFinAttributeCandData MixedShimura.L MixedShimura.ModelSequenceOfBlowupsCondition
open SiegelModularVarieties.F (isHomogeneousIdentity)
open SiegelModularVarieties.SequenceOfBlowupsCondition (HsInProof)
open OptimalSubvarieties (co ssImpl)
variable {n g r M : ℕ} {B : SubmoduleFinAttributeCandData g} {κ : Type} [Fintype κ] {θ : MatrixMvPolynomialCondition B.D.n ℝ → κ → ℂ} {D : Datum n} {μ₀ : MatrixMvPolynomialCondition n ℂ} {𝔲 : OptimalSubvarieties.Sub r}
  (auImpl : SubfieldCountableCondition) (fx : CharZeroIntermediateFieldCondition_7) (im : ComapIdentityOfRealCondition) (h₀ : μ₀ ∈ pts D) (e : RankMatrixCondition D μ₀ r B 𝔲)
include auImpl fx im h₀
theorem summableGtExp : ∃ (F' : MatrixMvPolynomialCondition n ℂ → FrameMatrix D μ₀) (η : MatrixMvPolynomialCondition n ℚ → MatrixMvPolynomialCondition n ℂ → ℝ), (∀ μ ∈ hermitianDomain D μ₀, IsFrame D μ₀ μ (F' μ)) ∧ 0 ≤ η ∧
    (∀ Λ k χ f, IsForm D μ₀ Λ k χ f → ∃ C : ℝ, ∀ μ ∈ hermitianDomain D μ₀, ‖f (F' μ)‖ ≤ η χ μ * C) ∧ ∀ ν : ℂ → MatrixMvPolynomialCondition n ℂ, (∀ u ∈ HsInProof, ν u ∈ hermitianDomain D μ₀) →
      (ConstAlgebraMapMemCondition (ex mulEqDiagonal) fun u => (OptimalSubvarieties.grImpl (e.σ (ν u)).1, comapIdentity (e.σ (ν u)).2)) → (∀ i j, (fun u => (Real.exp |(ssImpl (e.σ (ν u)).1 i j).im| : ℂ)) ∈ ex mulEqDiagonal) →
        (∀ i j, (fun u => F' (ν u) i j) ∈ ex mulEqDiagonal) ∧ ∀ χ, (fun u => (η χ (ν u) : ℂ)) ∈ ex mulEqDiagonal := by
  have m₀ : μ₀ ∈ hermitianDomain D μ₀ := mem_connectedComponentIn h₀
  obtain ⟨l, C, hi⟩ := im n D μ₀ h₀ g r B 𝔲 e
  obtain ⟨F, f1⟩ : ∃ F, IsFrame D μ₀ μ₀ F := let ⟨_, l, _⟩ := (fx n D μ₀ h₀ g r B 𝔲 e _ m₀).2; ⟨_, l⟩
  choose! A t a1 a2 a3 a4Impl ackBound_2 using fun μ m => (hi μ m).2
  obtain ⟨g1, g2, -⟩ := auImpl n D μ₀ h₀
  obtain ⟨-, -, C', N, g2⟩ := g2 μ₀ m₀
  refine ⟨_, fun χ μ => ‖OptimalSubvarieties.eeImpl (ofRealIdentity_3 ℂ χ ⬝ᵥ -(I • comapIdentity (t μ)))‖, fun μ m => (ackBound_2 μ m _ f1).2, fun _ _ => norm_nonneg _, fun Λ k χ f h =>
    (h.bdd _ _ f1).imp fun c' b' μ m => ((congrArg norm (h.index _ ((S.G D ℂ 2).neg_mem ((S.G D ℂ 2).smul_mem I (S.mvPolynomialDistBound (a2 μ m)))) _ _
      (ackBound_2 μ m _ f1).1)).trans (norm_mul _ _)).trans_le (mul_le_mul_of_nonneg_left (b' _ (g1 _ _ (a1 μ m) (a1 μ m)).2) (norm_nonneg _)),
    fun ν n1 t1 t2 => ?_⟩
  have x1 : ∀ (c : ℝ) (φ : ℂ → ℂ), (∀ u ∈ HsInProof, ‖φ u‖ ≤ Real.exp (c * ‖t (ν u)‖)) → φ ∈ ex mulEqDiagonal := fun c φ h => by
    refine sumLeCard (pow_mem ((ex mulEqDiagonal).smul_mem (prod_mem fun i (_ : i ∈ Finset.univ) => prod_mem fun j (_ : j ∈ Finset.univ) => t2 i j)
      (Real.exp 1 : ℝ)) ⌈|c| * C⌉₊) fun u _ m => (h u m).trans ?_
    simp only [Pi.pow_apply, Pi.smul_apply, Finset.prod_apply, smul_eq_mul, ← ofReal_prod, ← ofReal_mul, ← Real.exp_sum, ← Real.exp_add,
      ← ofReal_pow, ← Real.exp_nat_mul, norm_real, Real.norm_eq_abs, Real.abs_exp, Real.exp_le_exp]
    exact ((mul_le_mul (le_abs_self c) (a4Impl _ (n1 u m)) (norm_nonneg _) (abs_nonneg c)).trans_eq (mul_assoc _ _ _).symm).trans
      (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity))
  have x2Impl : ConstAlgebraMapMemCondition (ex mulEqDiagonal) fun u => I • comapIdentity (t (ν u)) := .smul (.productSubmodules fun i => .subringLinearMap (x1 1 _ fun u _ => ((norm_real _).trans_le
    (norm_le_pi_norm _ i)).trans (by linarith [Real.add_one_le_exp (1 * ‖t (ν u)‖)]))) I
  have powBoundInProof_2 : ConstAlgebraMapMemCondition (ex mulEqDiagonal) fun u => (A (ν u)).map ofReal *ᵥ μ₀ := ((t1.natDegreeNeEval l).intermediateFieldGt x2Impl).evalInProof_2 fun u m => by
    rw [← (hi _ (n1 u m)).1]; exact eq_sub_of_add_eq (a3 _ (n1 u m)).symm
  replace powBoundInProof_2 : (fun u => (‖(A (ν u)).map ofReal *ᵥ μ₀‖ : ℂ)) ∈ ex mulEqDiagonal := normIff_6.2 fun i => powBoundInProof_2 (LinearMap.proj i)
  replace powBoundInProof_2 : (fun u => ((C' * (1 + ‖(A (ν u)).map ofReal *ᵥ μ₀‖) ^ N : ℝ) : ℂ)) ∈ ex mulEqDiagonal := by
    simp only [ofReal_mul, ofReal_pow, ofReal_add, ofReal_one]
    exact (ex mulEqDiagonal).smul_mem (pow_mem (add_mem (one_mem _) powBoundInProof_2) N) (C' : ℂ)
  have powBoundInProof_8 : ConstAlgebraMapMemCondition (ex mulEqDiagonal) fun u => (A (ν u))⁻¹.map ofReal := .algebraMapLeMul fun i j => fMembership_9 powBoundInProof_2 fun u _ m =>
    (norm_real ((A (ν u))⁻¹ i j)).trans_le ((le_add_of_nonneg_left (abs_nonneg _)).trans (g2 _ (a1 _ (n1 u m)) i j))
  have valuePos_6 : ConstAlgebraMapMemCondition (ex mulEqDiagonal) fun u => ad D.L ℂ (-(I • comapIdentity (t (ν u)))) := x2Impl.natDegreeNeEval (PureShimura.L.matrixInProof_14 D.L ℂ ∘ₗ (-LinearMap.id))
  refine ⟨(((ConstAlgebraMapMemCondition.const 1).add valuePos_6).algebraicIndependentEqZero.mul (powBoundInProof_8.algebraicIndependentEqZero.mul (.const (of F)))).existsNeZeroInjective, fun χ => x1 (‖2 * Real.pi * I‖ * ∑ i, ‖ofRealIdentity_3 ℂ χ i‖) _ fun u _ =>
    ((norm_real _).trans (norm_norm _)).trans_le ((norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_))⟩
  rw [norm_mul, mul_assoc ‖_‖, Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)) (norm_nonneg _)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (by simpa [comapIdentity] using norm_le_pi_norm (t (ν u)) i) (norm_nonneg _)
variable (a : SubmoduleFrameSubalgebraEmbGraphData) (y : LieCanonicalHeightsAddBoundGraphData) (totalDegreeIffEval : IsAlgClosedMvPolynomialCondition_2) {Γ} (gp : e.SubgroupSubMembershipCondition M Γ) {c hMinpolyIdentityPar hBaseInProof_4} (valuationLtOne : OptimalSubvarieties.ValuationCondition g M c hMinpolyIdentityPar) (b : B.D.Base M θ hBaseInProof_4) (k : ℕ)
  (s : Finset (MatrixMvPolynomialCondition n ℚ)) {G : MonodromyFramework.MatrixMvPolynomialMatrixZeroLocus} {Φ π} (h : subalgebraInProof_8 M (e.σ '' hermitianDomain D μ₀) G Φ π)
include a y totalDegreeIffEval gp valuationLtOne b h
theorem sumIdentity_306 {c₀ : OptimalSubvarieties.elimAddCases g r M × κ} {𝒰 : Finset _} {U} (c : c₀ ∈ 𝒰) (o : Loc θ Φ c₀ 𝒰 U) : ∃ Ψ : _ → ℂ, MonodromyFramework.lamInProof U Ψ ∧ ∀ f : MatrixMvPolynomialCondition n ℚ → FrameMatrix D μ₀ → ℂ,
    (∀ χ ∈ s, IsForm D μ₀ Γ k χ (f χ)) → ∃ φ : _ → ℂ, (AnalyticOnNhd ℂ φ U.Ω ∧ (∀ v ∈ U.Ω, ∀ v' ∈ U.Ω, U.x v = U.x v' → φ v' = φ v) ∧
      ∃ C : ℝ, ∀ v ∈ U.Ω, ‖φ v‖ ≤ C * ‖Ψ v‖) ∧ ∀ v ∈ U.Ω, ∀ μ F, IsFrame D μ₀ μ F → Φ v = e.σ μ →
      (φ v = 0 ↔ ∑ χ ∈ s, f χ F = 0) := by
  obtain ⟨q, σ, q0, d1, d2⟩ := totalDegreeIffEval n D μ₀ h₀ g r B 𝔲 e
  obtain ⟨l, C, hi⟩ := im n D μ₀ h₀ g r B 𝔲 e
  obtain ⟨E, subalgebraInProof_4, hE⟩ := mvPolynomialMemEval a (a.b.extInProof_2 g r M _ hMinpolyIdentityPar valuationLtOne)
  obtain ⟨j, j0Impl, hj⟩ := b.full
  obtain ⟨F₁, η, f1, hValuePos_3, f2, f3Impl⟩ := summableGtExp auImpl fx im h₀ e
  have X : ∀ μ ∈ hermitianDomain D μ₀, e.σ μ ∈ B.X r := fun μ m => h.im.2 ⟨μ, m, rfl⟩
  have w' : ∀ v ∈ U.Ω, Φ v ∈ e.σ '' hermitianDomain D μ₀ := fun v m => h.im.1.le ⟨v, (o.om.le m).1, rfl⟩
  choose! ν n1 n2Impl using id w'
  have c' := fun v (m : v ∈ U.Ω) => mul_ne_zero_iff.1 (Finset.prod_ne_zero_iff.1 (o.om.le m).2.2 _ c)
  refine ⟨fun v => ((∑ χ ∈ s, (η χ (ν v) : ℂ)) ^ q * mvPolynomialInProof_9 σ (of (F₁ (ν v))) ^ k) ^ (E * j) *
    ((co M (Φ v).1 c₀.1)⁻¹ ^ (2 * E * (k * j)) * (θ (Φ v).2 c₀.2)⁻¹ ^ (q * k * E)), fun β xl => ?_, fun f hf => ?_⟩
  · obtain ⟨t1, t2, t3Impl, univPiFinset⟩ := o.canonicalHeights_11 β xl
    obtain ⟨powBoundAddBoundLe, powBoundInProof_43⟩ := f3Impl _ (fun u m => n1 _ (xl.2.1 m)) (t1.evalInProof_2 fun u m => by rw [n2Impl _ (xl.2.1 m)])
      fun i j => sumLeCard (t2 i j) fun u _ m => by rw [n2Impl _ (xl.2.1 m)]
    have powBoundInProof_63 := sum_mem fun χ (_ : χ ∈ s) => powBoundInProof_43 χ
    rw [Finset.sum_fn] at powBoundInProof_63
    exact expConditionIff.1 (mul_mem (pow_mem (mul_mem (pow_mem powBoundInProof_63 q) (pow_mem (evalIffArithmeticAction (a := fun u (x : _ × _) => F₁ (ν (β u)) x.1 x.2)
      (fun x => powBoundAddBoundLe x.1 x.2) σ) k)) _) (mul_mem (pow_mem t3Impl _) (pow_mem univPiFinset _)))
  obtain ⟨ψ, p⟩ : ∃ ψ : B.P r → ℂ, ∀ μ F, IsFrame D μ₀ μ F → ψ (e.σ μ) = (∑ χ ∈ s, f χ F) ^ q * mvPolynomialInProof_9 σ (of F) ^ k := by
    refine ⟨fun z => (∑ χ ∈ s, f χ (F₁ (l (OptimalSubvarieties.grImpl z.1, comapIdentity z.2)))) ^ q * mvPolynomialInProof_9 σ (of (F₁ (l (OptimalSubvarieties.grImpl z.1, comapIdentity z.2)))) ^ k, fun μ F h => ?_⟩
    obtain ⟨u, u0, u1⟩ := (fx n D μ₀ h₀ g r B 𝔲 e μ h.1).1 _ _ h (f1 μ h.1)
    simp only [← (hi μ h.1).1]
    rw [← Finset.sum_congr rfl fun χ m => (hf χ m).wt μ F h u u0, ← Finset.sum_mul, u1, d1, show F₁ μ = (of F * u :) from u1]
    ring
  choose! t ht using fun χ m => f2 _ _ _ _ (hf χ m)
  refine ⟨fun v => ψ (Φ v) ^ (E * j) * ((co M (Φ v).1 c₀.1)⁻¹ ^ (2 * E * (k * j)) * (θ (Φ v).2 c₀.2)⁻¹ ^ (q * k * E)),
    ⟨fun v m => ((analyticAtGt_18 fx h₀ hf p (h.analyticAtGtPolynomial v (o.om.le m).1).1 ((U.isOpen.eventually_mem m).mono w')).pow _).mul
      (((((o.analyticAtGtPolynomial v (o.om.le m).1).1 _).inv (c' v m).1).pow _).mul ((((o.analyticAtGtPolynomial v (o.om.le m).1).2 _).inv (c' v m).2).pow _)),
    fun v m v' m' i => ?_, ((∑ χ ∈ s, |t χ|) ^ q) ^ (E * j), fun v m => ?_⟩, fun v m μ F u w => ?_⟩
  · obtain ⟨μ, m₁, e1⟩ := w' v m
    obtain ⟨μ', m₂, e2⟩ := w' v' m'
    obtain ⟨γ, u, z, z0, rfl⟩ := (gp.2.2 μ m₁ μ' m₂).1.1 (by rw [e1, e2]; exact o.sep v m v' m' i)
    obtain rfl : z = 0 := S.xEqZero_5 fun φ => (Submodule.mem_bot ℚ).1 (PureShimura.L.submoduleIff_3.1 z0 φ)
    rw [PureShimura.L.valueEqZero, add_zero, mul_one] at m₂ e2
    obtain ⟨β, u1, δ, primrecGtUnpair, wittVector, u4⟩ := gp.2.1 γ u
    obtain ⟨v0, v⟩ := d2 _ _ (f1 _ m₂)
    obtain ⟨v1, v2⟩ := v γ β δ (OptimalSubvarieties.baseVarInProof_2 a.l u1) (((y.lv _ M).1 δ).1 primrecGtUnpair).1 wittVector u4 μ m₁ rfl
    have t := ((hj 1 fun y => θ y c₀.2).2 ⟨_, MvPolynomial.isHomogeneous_X ℂ c₀.2, fun _ _ => (MvPolynomial.eval_X _).symm⟩).2 δ primrecGtUnpair _ (X μ m₁).2
    rw [← v2, mul_ne_zero_iff, mul_ne_zero_iff, pow_ne_zero_iff q0.ne'] at v0
    simp only [← e1, ← e2, p _ _ (f1 _ m₂), p _ _ ((castInProof_14 (gp.1.1 γ u) m₁).2 (f1 _ m₂))]
    rw [Finset.sum_congr rfl fun χ m => (hf χ m).inv γ u _ _ (f1 _ m₂), ← v2, v1, show θ (valuationStrictBound β δ (e.σ μ)).2 c₀.2 = _ from t]
    exact castGtNeSec v0.1.2 v0.2 (hE β u1 _ (X μ m₁).1 _)
  · simp only [show ψ (Φ v) = _ from n2Impl v m ▸ p _ _ (f1 _ (n1 v m)), ← ofReal_sum, norm_mul, norm_pow]
    rw [← mul_assoc (_ ^ (E * j)) (_ ^ (E * j)), ← mul_pow, ← mul_assoc (_ ^ q), ← mul_pow]
    gcongr
    rw [Complex.norm_of_nonneg (Finset.sum_nonneg fun χ _ => hValuePos_3 χ _), Finset.mul_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun χ u => (ht χ u _ (n1 v m)).trans ((mul_comm _ _).trans_le
      (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (Finset.single_le_sum (fun ψ _ => abs_nonneg (t ψ)) u)) (hValuePos_3 χ _))))
  · simp [show ψ (Φ v) = _ from w ▸ p μ F u, (d2 μ F u).1, (c' v m).1, (c' v m).2, q0.ne', subalgebraInProof_4.ne', j0Impl.ne']
end MixedShimuraBounds.SubalgebraEndFilterRelData
