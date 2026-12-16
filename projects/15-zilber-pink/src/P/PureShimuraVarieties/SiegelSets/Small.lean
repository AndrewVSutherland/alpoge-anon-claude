import P.PureShimuraVarieties.SiegelSets.AbsLeAbsOfNonnegCountableOfIsOpen

set_option autoImplicit false
set_option linter.all false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds.SiegelSetBounds.LinearIndependentEvalCondition
open PureShimura PureShimura.L PureShimura.N.endInProof Matrix K
open SiegelModularVarieties (matrixInProof_33)
variable {D : Dt} {R : ℕ} (s : mvPowerSeries_3 D R) {w : MatrixMvPolynomialCondition D.n ℝ} {G : FlipCondition D.n ℤ}
include s
theorem small {P : memPts D.n} (p : subringMvPolynomial R P) {J : Set (Fin D.n)} {𝔮 : Submodule ℝ (MatrixMvPolynomialCondition D.n ℝ)} (q : ∀ x, x ∈ 𝔮 ↔ ∀ i ∈ J, (idealIdentity ℝ P⁻¹ *ᵥ x) i = 0)
    (o : N.A.SubringLamCondition 𝔮 w) {V : CoeffConstantZeroCondition D.n} (e : submoduleInProof_2 V = N.A.ev w 2) : ∃ G, submoduleAddSubmonoid (A 47 R) G (N.A.ev w 2) := by
  have := ForAllDataInProof.intermediateFieldSubalgebraGt.sAImpl s.1
  have : Dd (sAImpl s.1) D 0 := ⟨s⟩
  have : ∀ i j, mulIdentity (sAImpl s.1) (P⁻¹.1 i j).natAbs 0 := fun i j => .mulIdentityNatAbs (p i j).2
  obtain ⟨π, a, b, c⟩ := continuousLinearMapProj V
  have b' : ∀ x, matrixInProof_4 π *ᵥ x ∈ N.A.ev w 2 := fun x => e ▸ toRMemSubmodule.2 fun φ => matrixIdentity_24 φ π x ▸ b _
  have c' : ∀ x ∈ N.A.ev w 2, matrixInProof_4 π *ᵥ x = x := fun x m => (submoduleIff (W := LinearMap.eqLocus (matrixInProof_4 π).mulVecLin .id)).2
    (fun x m => (matrixIdentity_8 π x).trans (congrArg isAdicCompleteIdeal (c x m))) (e.ge m)
  have d : elimCard (A 40 R) (diagonalFMembership (idealIdentity ℝ P⁻¹) J) := by
    unfold diagonalFMembership AbsLeAbsOfNonnegCondition
    exact mvPolynomialValuationSubring (sAImpl s.1) 40
  have h := ((ncardBound (ValInvImpTheory.factorialBound s.1) (subgroupEquivEval (sAImpl s.1) _ 40) d (x := matrixInProof_4 π) ⟨w, ⟨(q w).1 o.1, fun z m v u => N.A.jMemSubmoduleMatrix.1
    (o.2.1 z ((q z).2 m) v (N.A.jMemSubmoduleMatrix.2 u)), by rintro v _ _ _ _ rfl rfl rfl rfl; exact o.2.2 v⟩, (transpose_map ..).symm.trans (congrArg matrixInProof_4 a),
    fun x => N.A.jMemSubmoduleMatrix.1 (b' x), fun x m => c' x (N.A.jMemSubmoduleMatrix.2 m)⟩).2 (diagonalFMembershipCountable _ _)).1
  replace h := fun i j => (ForAllDataInProof.denIsIntegral _ _ (K.P.algebraMapIff_2 (Rat.castHom ℂ) (totalDegreeEqAeval (h (i, j, ()))))).2.2.2.2.2.2 _ rfl
  have k : (A 45 R).factorial * A 45 R ≤ A 47 R := subgroupEquivEval (sAImpl s.1) (((sAImpl s.1).mvPolynomialInProof_3 45).factorial * (sAImpl s.1).mvPolynomialInProof_3 45) 47
  rw [ValInvImpTheory.addIdentity_4] at h
  generalize A 45 R = r at h k
  choose f hf using fun i j => Nat.dvd_factorial (π i j).den_pos (h i j).1
  have z : matrixInProof_33 (of fun i j => f i j * (π i j).num) = (r.factorial : ℝ) • matrixInProof_4 π := Matrix.ext fun i j => by
    simp only [matrixInProof_33, matrixInProof_4, map_apply, of_apply, Matrix.smul_apply, smul_eq_mul, hf i j, Rat.cast_def]
    push_cast
    field_simp
  have tendstoGtAtTop : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r.factorial_ne_zero
  refine ⟨of fun i j => f i j * (π i j).num, fun i j => ?_, fun x => ⟨fun m => ⟨(r.factorial : ℝ)⁻¹ • x, by
    rw [z, smul_mulVec, mulVec_smul, c' x m, smul_inv_smul₀ tendstoGtAtTop]⟩, ?_⟩⟩
  · rw [of_apply, abs_mul, Nat.abs_cast]
    exact (mul_le_mul (Nat.cast_le.2 (Nat.le_of_dvd r.factorial_pos (Dvd.intro_left _ (hf i j).symm))) (h i j).2 (abs_nonneg _)
      (Nat.cast_nonneg _)).trans (by exact_mod_cast k)
  · rintro ⟨v, rfl⟩
    rw [z, smul_mulVec]
    exact Submodule.smul_mem _ _ (b' v)

open Complex Filter Topology
theorem elimCardGt : elimCard (A 99 R) fun p : ℝ × MatrixMvPolynomialCondition D.n ℝ => TwoFamGenSymData D p.1 p.2 := by
  have := ForAllDataInProof.intermediateFieldSubalgebraGt.sAImpl s.1
  have : Dd (sAImpl s.1) D 0 := ⟨s⟩
  unfold TwoFamGenSymData
  exact aMembership_2 (sAImpl s.1) 99
theorem elimCardMatrix : elimCard (A 120 R) (matrixInProof_9 D R) := fun w a w' a' e ⟨m, G, i, h⟩ => ⟨m, G, i, by
  have := ForAllDataInProof.intermediateFieldSubalgebraGt.sAImpl s.1
  have : Dd (sAImpl s.1) D 0 := ⟨s⟩
  have : mulIdentity (sAImpl s.1) m 0 := ⟨i.1.trans s.2.1.1⟩
  have : ∀ j, K.CsImpl ℝ (sAImpl s.1) (matrixInProof_33 (G j)) 1 := fun j =>
    have : ∀ x y, mulIdentity (sAImpl s.1) (G j x y).natAbs 0 := fun x y => .mulIdentityNatAbs ((i.2.choose_spec.2.2 j).choose_spec.2.1 x y)
    .aevalIdentity_86
  have : mulIdentity (sAImpl s.1) (A 99 R) 99 := ⟨le_rfl⟩
  have := (logDet.subringLinearMap (s := sAImpl s.1) (elimCardGt s)).comp₂ (S := fun _ => TwoFamGenSymData D)
  have : elimCard (A 120 R) (polynomialMvPolynomial_6 G) := by
    unfold polynomialMvPolynomial_6
    exact aMembership_2 (sAImpl s.1) 120
  exact this w a w' a' e h⟩
theorem valuationIdentity_6 {P : memPts D.n} (p : subringMvPolynomial R P) {c : ℝ} (c0 : 0 < c) : ∀ᶠ ρ in atTop, ∀ y, D.KillingFormToSubmoduleCondition P c y → matrixInProof_9 D (A 47 R) (ρ, y) := by
  obtain ⟨𝒞, -, fin, h⟩ := AutomorphicForms.B.filterEqOne {y | D.KillingFormToSubmoduleCondition P c y} Set.univ (fun ρ : ℝ => {y | matrixInProof_9 D (A 47 R) (ρ, y)}) fun 𝒰 hS => by
    obtain ⟨J, 𝔮, m, w, S, C, B, a1, a2, a3, a4Impl, ackBound_2, ackBound_3, a7⟩ := existsSubmoduleIdealIdentity P c0 𝒰 hS
    choose G hG using fun o => small s p a1 (a4Impl o).1 (a4Impl o).2.2.choose_spec
    choose σ hσ using fun j => ((hG (some j)).2 _).1 (ackBound_2 j).1
    choose ε ε0 hε using fun j => Metric.eventually_nhds_iff.1 ((Continuous.tendsto' (f := (matrixInProof_33 (G (some j))).mulVec)
      (matrixInProof_33 _).mulVecLin.continuous_of_finiteDimensional _ _ (hσ j)).eventually (ackBound_2 j).2)
    obtain ⟨ρ, r1, r2⟩ := ((eventually_ge_atTop B).and (eventually_all.2 fun j => (eventually_ge_atTop ‖σ j‖).and
      (eventually_gt_atTop (ε j)⁻¹))).exists
    refine ⟨ρ, trivial, a7.mono fun y ⟨x, m, l, t, t0, tr⟩ => ⟨_, fun j => G (some j), ⟨a2, _, a3, ⟨_, hG _⟩, fun j => ⟨_, (a4Impl _).2.1, hG _⟩⟩,
      x, σ, t, ⟨m, l.trans r1⟩, fun j => ⟨t0 j, fun i => (norm_le_pi_norm (σ j) i).trans (r2 j).1⟩, by simpa only [hσ] using tr,
      fun τ v k x m => (ackBound_3 _ (fun j => matrixInProof_33 (G (some j.1)) *ᵥ v j) τ (fun j => hε _ ((dist_pi_lt_iff (ε0 _)).2 fun i => ?_) (((hG _).2 _).2 ⟨_, rfl⟩)) (fun j => (k j).1) x m).imp
        fun _ q => ⟨q.1, q.2.trans r1⟩⟩⟩
    have a := (k j).2 i
    have b := (inv_pos.2 (ε0 j.1)).trans (r2 _).2
    rw [abs_mul, abs_of_pos b, ← le_div_iff₀' b, one_div] at a
    exact a.trans_lt ((inv_lt_comm₀ (ε0 _) b).1 (r2 _).2)
  obtain ⟨B, hB⟩ := fin.bddAbove
  exact (eventually_ge_atTop B).mono fun ρ l y r =>
    let ⟨_, a, m, G, i, k⟩ := h y r; ⟨m, G, i, k.up ((hB a).trans l)⟩
end PureShimuraBounds.SiegelSetBounds.LinearIndependentEvalCondition
