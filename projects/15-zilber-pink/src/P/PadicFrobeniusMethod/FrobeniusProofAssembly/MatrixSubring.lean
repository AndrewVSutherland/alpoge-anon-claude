import P.PadicFrobeniusMethod.FrobeniusProofAssembly.ConstantCoeffEqAlgebraMap
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.FrobeniusProofAssembly.GenSubmoduleSubalgebra
import P.PadicFrobeniusMethod.EffectiveSizeLevels.ConstantCoeffPowerSeries
import P.PadicFrobeniusMethod.FrobeniusProofAssembly.SubalgebraMvPolynomialCondition
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius.hInlGt
open Matrix FrobeniusMatrices Polynomial
theorem matrixSubring_23 (hW : SubringCountableCondition) (hI : ChevalleyGroups.MvPolynomialTopCondition_68) (hC : ChevalleyGroups.MvPolynomialTopCondition_130) (hF : ToMonoidHomUnderTheory.SubalgebraMvPolynomialCondition_5) (hT : ToMonoidHomUnderTheory.SubalgebraMvPolynomialCondition_6) : MvPolynomialTopCondition_61 := fun s => by
  obtain ⟨c0, c, -, h0⟩ := s.hH.1.matrixSubring_28
  obtain ⟨c1, -, h1⟩ := hI _ _ s.H s.hH.1
  obtain ⟨c2, -, h2⟩ := hC _ _ s.H s.hH.1
  obtain ⟨c3Impl, -, h3⟩ := hF _ _ s.H s.hH.1
  obtain ⟨ofNatCond, -, h4⟩ := hT _ _ s.H s.hH.1
  refine ⟨c0 + c1 + c2 + c3Impl + (s.s.N * ofNatCond + ofNatCond), by omega, ?_⟩
  rintro p e rfl hc r Λ b
  have pp := e.v.hp.1
  have hp : ¬ IsUnit (p : e.W) := (IsLocalRing.mem_maximalIdeal _).1
    ((IsLocalRing.jacobson_eq_maximalIdeal (⊥ : Ideal e.W) bot_ne_top).le (arithmeticEqMvPolynomial r.finrankEqSubmodule.1.1))
  have ok : ∀ c, c < p → ChevalleyGroups.SubringLamCondition c e.W.toSubring := fun c h => by
    obtain ⟨a, t⟩ := (isUnitFactorial_2 pp hp h).exists_left_inv
    exact ⟨a.1, a.2, by simpa using congrArg e.W.subtype t⟩
  have natDegreeBound := (hW.2 p e).1
  have hι : Function.Injective e.W.subtype := Subtype.val_injective
  have hσ : e.σ.toRingHom.comp e.W.subtype = e.W.subtype.comp e.toRingHomSubtype := RingHom.ext fun _ => rfl
  have p0 : (p : e.K) ≠ 0 := e.hϖ ▸ e.ϖ.ne_zero
  have hLeRflIdentity_6 := h0 c0 le_rfl e.W (isUnitFactorial_2 pp hp (by omega))
  have γ := (hLeRflIdentity_6.map e.W.subtype).toTwoFamGenSymData
  have hSubtypeIdentity_10 := ((hLeRflIdentity_6.map e.W.subtype).map (C : e.K →+* e.K[X])).toTwoFamGenSymData
  let 𝒦 := subgroupInProof_50 Λ e.W.toSubring γ
  let 𝒢 := subgroupInProof_50 Λ ⊤ γ
  let ℒ := subgroupInProof_50 Λ (mapRingHom e.W.subtype).range hSubtypeIdentity_10
  let σ := mulNotMemNonunits (n := e.s.N) e.σ.toRingHom
  let ι := mulNotMemNonunits (n := e.s.N) e.W.subtype
  let π := fun ν => subalgebraUnits e.H ν e.ϖ
  have hMulBound_43 : ∀ ν, σ (π ν) = π ν := toRingHomEqSubalgebraUnits e
  have sj : ∀ x, ∃ y, σ y = x := fun x => ⟨_, toRingHomEqX e.σ x⟩
  have submoduleMatrix_6 : ∀ x, σ x ∈ 𝒦 ↔ x ∈ 𝒦 := fun x => ⟨fun h => Eq.mp (congrArg (· ∈ 𝒦) (toRingHomEqX e.σ.symm x))
    (generalLinearGroupMembership (A := e.W.toSubring) (A' := e.W.toSubring) e.σ.symm.toRingHom γ.two (fun a h => (toSubringMembership e _).1 (Eq.mpr (congrArg (· ∈ e.W) (e.σ.apply_symm_apply a)) h)) h),
    generalLinearGroupMembership (A := e.W.toSubring) (A' := e.W.toSubring) e.σ.toRingHom γ.two fun a => (toSubringMembership e a).2⟩
  have monoMvPolynomial : ∀ x ∈ 𝒢, σ x ∈ 𝒢 := fun x => generalLinearGroupMembership (A := ⊤) (A' := ⊤) e.σ.toRingHom γ.two fun _ _ => trivial
  have IdealValuationSubringCondition_2 : ∀ x ∈ 𝒦, x ∈ 𝒢 := fun x => generalLinearGroupMembership (A := e.W.toSubring) (A' := ⊤) (RingHom.id _) γ.two fun _ _ => trivial
  have hOMembership_8 : ∀ ν, π ν ∈ 𝒢 := fun ν => ChevalleyGroups.gMembership (A := ⊤) (ChevalleyGroups.submonoidSubsetClosureMem ν (u := e.ϖ) trivial trivial)
  have hXIdentity_3 : ∀ x ∈ 𝒦, ∃ y, DerivationSubmoduleDiagonalCondition e.H Λ y.1 ∧ ι y = x := fun x => subringIdentity_2 (A' := e.W.toSubring) hι hLeRflIdentity_6.toTwoFamGenSymData fun a h => ⟨⟨a, h⟩, rfl⟩
  have submoduleInProof_41 : ∀ h, e.Xb Λ e.μ b h → ∃ h' ∈ 𝒢, ∃ k ∈ 𝒦, ∃ j ∈ 𝒦, h'.1 = h ∧ (h' * (k * π e.μ * σ j) * (σ h')⁻¹).1 = b := by
    rintro h ⟨a, k, k1Impl, j, j1Impl, E⟩
    obtain ⟨h, rfl⟩ := (γ.lieInProof_4 a).1
    obtain ⟨k, rfl⟩ := (γ.lieInProof_4 k1Impl).1
    obtain ⟨j, rfl⟩ := (γ.lieInProof_4 j1Impl).1
    obtain ⟨j, rfl⟩ := sj j
    exact ⟨h, a, k, k1Impl, j, (submoduleMatrix_6 j).1 j1Impl, rfl, mulEqB E⟩
  have wf : ∀ b ∈ 𝒢, ∀ h G, e.Wf Λ b.1 h G → ∃ h' ∈ 𝒢, ∃ g, h'.1 = h ∧ G = derivationSubmodule p e.H e.μ e.W * g.1 ∧ ι g ∈ 𝒦 ∧
      h'⁻¹ * b * σ h' = (ι g)⁻¹ * π e.μ := by
    rintro b b1Impl h _ ⟨a, ⟨g, g1, rfl⟩, E⟩
    obtain ⟨h, rfl⟩ := (γ.lieInProof_4 a).1
    obtain ⟨g, rfl⟩ := g1.1.1
    replace E : h⁻¹ * b * σ h = (ι g)⁻¹ * π e.μ := (mulIff_23 (derivationSubmoduleEqSubalgebra e) p0 b h g).1 E
    have : ι g ∈ 𝒢 := by
      convert mul_mem (hOMembership_8 e.μ) (inv_mem (mul_mem (mul_mem (𝒢.inv_mem a) b1Impl) (monoMvPolynomial _ a))) using 1
      rw [E]; group
    exact ⟨h, a, g, rfl, rfl, (h1 Λ _ e.W (ok _ (by omega)) _ this).1 fun i j => (g.1 i j).2, E⟩
  refine ⟨fun h a => ?_, fun h G a b1Impl => ?_, fun N h h' G₀ G₀' a w w' sz => ?_⟩
  · obtain ⟨h, a', k, k1Impl, j, j1Impl, rfl, rfl⟩ := submoduleInProof_41 h a
    obtain ⟨g, g1, E⟩ := hXIdentity_3 _ (inv_mem (mul_mem j1Impl k1Impl))
    refine ⟨j⁻¹.1, 𝒦.inv_mem j1Impl, _, 𝒢.mul_mem a' (IdealValuationSubringCondition_2 _ (inv_mem j1Impl)), ⟨_, g1, rfl⟩, (mulIff_23 (σ := e.σ.toRingHom) (derivationSubmoduleEqSubalgebra e) p0 _ (h * j⁻¹) g).2 ?_⟩
    show _ * σ _ = (ι g)⁻¹ * π e.μ
    rw [E, map_mul, map_inv]; group
  · obtain ⟨b, rfl⟩ := (γ.lieInProof_4 b1Impl).1
    obtain ⟨h, a', g, rfl, -, g1, E⟩ := wf b b1Impl h G a
    exact ⟨a', _, 𝒦.inv_mem g1, 1, one_mem _, by rw [mul_one, ← coe_units_inv]; exact congrArg Units.val E⟩
  obtain ⟨b, b1Impl, rfl⟩ : ∃ b' ∈ 𝒢, b'.1 = b := let ⟨_, a, _, k, _, j, _, E⟩ := submoduleInProof_41 h a
    ⟨_, mul_mem (mul_mem a (mul_mem (mul_mem (IdealValuationSubringCondition_2 _ k) (hOMembership_8 _)) (monoMvPolynomial _ (IdealValuationSubringCondition_2 _ j)))) (inv_mem (monoMvPolynomial _ a)), E⟩
  obtain ⟨h, a1, g, rfl, rfl, g1, E⟩ := wf b b1Impl _ _ w
  obtain ⟨h', a2, g', rfl, rfl, g2, E'⟩ := wf b b1Impl _ _ w'
  have a3 := mul_mem (inv_mem a1) a2
  rw [← coe_units_inv] at sz
  obtain ⟨γ₀, hγ, up⟩ := polynomialConditionArithmetic (p := p) (N := N) hι hLeRflIdentity_6.isKillingDistinct (lieInProof_4 γ a3) (γ' := of fun i j => ⟨_, sz i j⟩) rfl
  have E1Impl : (h⁻¹ * h')⁻¹ * ((ι g)⁻¹ * π e.μ) * σ (h⁻¹ * h') = (ι g')⁻¹ * π e.μ := by rw [← E, ← E', map_mul, map_inv]; group
  obtain ⟨ν, ⟨-, k₁, k1Impl, k₂, k2Impl, subalgebraInProof_4⟩, -⟩ := h2 Λ _ e.W e.ϖ natDegreeBound (ok _ (by omega)) _ a3
  obtain ⟨k₁, rfl⟩ := (γ.lieInProof_4 k1Impl).1
  obtain ⟨k₂, rfl⟩ := (γ.lieInProof_4 k2Impl).1
  replace subalgebraInProof_4 : h⁻¹ * h' = k₁ * π ν * k₂ := Units.ext subalgebraInProof_4
  obtain ⟨μ', k₀, k, j, -, m₀, mk, measurableGtMvPolynomial, E2⟩ := h3 Λ _ e.W e.ϖ natDegreeBound (ok _ (by omega)) e.μ ν (k₁⁻¹ * ((ι g)⁻¹ * π e.μ) * σ k₁).1 (finsuppLeN e.tosubmoduleInProof_7)
    ⟨_, 𝒦.mul_mem (𝒦.inv_mem k1Impl) (inv_mem g1), _, (submoduleMatrix_6 _).2 k1Impl, congrArg Units.val (show _ = k₁⁻¹ * (ι g)⁻¹ * π e.μ * σ k₁ by group)⟩
    ⟨_, 𝒦.mul_mem k2Impl (inv_mem g2), _, 𝒦.inv_mem ((submoduleMatrix_6 _).2 k2Impl), congrArg Units.val
      (show (π ν)⁻¹ * (k₁⁻¹ * ((ι g)⁻¹ * π e.μ) * σ k₁) * π ν = k₂ * (ι g')⁻¹ * π e.μ * (σ k₂)⁻¹ by
        rw [mul_assoc k₂, ← E1Impl, subalgebraInProof_4, map_mul, map_mul, hMulBound_43]; group)⟩
  obtain ⟨k₀, rfl⟩ := (γ.lieInProof_4 m₀.1).1
  obtain ⟨k, rfl⟩ := (γ.lieInProof_4 mk.1).1
  obtain ⟨j, rfl⟩ := (γ.lieInProof_4 measurableGtMvPolynomial.1).1
  obtain ⟨k, rfl⟩ := sj k
  obtain ⟨j, rfl⟩ := sj j
  have flipCondition : ∀ ν x, ToMonoidHomUnderTheory.intermediateFieldInProof_12 e.H Λ e.W.toSubring e.ϖ ν (σ x).1 → x ∈ 𝒦 ∧ (π ν)⁻¹ * x * π ν ∈ 𝒦 := fun ν x a =>
    ⟨(submoduleMatrix_6 _).1 a.1, (submoduleMatrix_6 _).1 (by rw [map_mul, map_mul, map_inv, hMulBound_43]; exact a.2)⟩
  have addBound_2 : ∀ ν x, x ∈ 𝒦 ∧ (π ν)⁻¹ * x * π ν ∈ 𝒦 → ∃ U : (FlipCondition e.s.N e.K[X])ˣ, matrixInProof_3 ofNatCond U.1 ∧ mulNotMemNonunits (evalRingHom 0) U = x ∧
      mulNotMemNonunits (evalRingHom 1) U ∈ subgroupInProof_32 e.K e.s.N ∧ U ∈ ℒ ∧ (mulNotMemNonunits C (π ν))⁻¹ * U * mulNotMemNonunits C (π ν) ∈ ℒ := fun ν x a => by
    obtain ⟨U, u1, primrecGtUnpair, wittVector, u4, hNLeT_2⟩ := h4 Λ _ e.W e.ϖ natDegreeBound.2.1 (ok _ (by omega)) ν x.1 a
    obtain ⟨U, rfl⟩ := (hSubtypeIdentity_10.lieInProof_4 u4).1
    exact ⟨U, u1, Units.ext primrecGtUnpair, ChevalleyGroups.tEqDiagonal wittVector, u4, by rw [subalgebraUnitsIdentity]; exact hNLeT_2⟩
  replace m₀ : k₀ ∈ 𝒦 ∧ (π ν)⁻¹ * k₀ * π ν ∈ 𝒦 := m₀
  replace mk := flipCondition _ _ mk
  replace measurableGtMvPolynomial := flipCondition _ _ measurableGtMvPolynomial
  obtain ⟨U, u1, primrecGtUnpair, wittVector, u4⟩ := addBound_2 ν (j * k₀)⁻¹ ⟨inv_mem (mul_mem measurableGtMvPolynomial.1 m₀.1), by convert inv_mem (mul_mem measurableGtMvPolynomial.2 m₀.2) using 1; group⟩
  obtain ⟨V, v1, v2, v3, gLePow⟩ := addBound_2 _ _ mk
  have hAddEqMul_4 : ∀ ν μ, π (ν + μ) = π ν * π μ := fun ν μ => subalgebraUnitsIdentity_2 ν μ _
  rw [hAddEqMul_4] at mk gLePow
  obtain ⟨α, α', β, β', G, G', q1Impl, q2Impl, q3Impl, q4Impl, q5, q6, hSubmoduleIdentity_4, matrixGt_5, hSubmonoidIdentity⟩ := sMemEval hι hσ hp (fun i => e.H.wt i ⬝ᵥ e.μ = 1)
    (u := fun i => (p : e.W) ^ (1 - e.H.wt i ⬝ᵥ e.μ).toNat) (fun i (t : _ = _) => by simp [t])
    (fun i (t : ¬ _ = _) => mt (isUnit_pow_iff (by have := abs_le.1 (finsuppLeN e.tosubmoduleInProof_7 i); omega)).1 hp) (derivationSubmoduleEqSubalgebra e) (polynomialRingHomExtEq r.finrankEqSubmodule.1.2.2.1 r.finrankEqSubmodule.1.2.2.2)
    (DerivationSubmoduleDiagonalCondition e.H Λ) 𝒦 (subgroupInProof_32 e.K e.s.N) ℒ (fun x a => (hXIdentity_3 x a).imp fun _ a => a.2)
    (fun x a => (subringIdentity_2 (φ := mapRingHom e.W.subtype) (A' := (mapRingHom e.W.subtype).range) (Polynomial.map_injective _ hι)
      (hLeRflIdentity_6.map C).toTwoFamGenSymData (fun _ a => a) a).imp fun _ a => ⟨aevalIdentity_7 a.1 _, a.2⟩) (fun _ a => a)
    (fun x => generalLinearGroupMembership (A := e.W.toSubring) (A' := (mapRingHom e.W.subtype).range) C γ.two fun a h => ⟨C ⟨a, h⟩, map_C _⟩)
    (fun x => generalLinearGroupMembership (A := (mapRingHom e.W.subtype).range) (A' := e.W.toSubring) (evalRingHom 1) hSubtypeIdentity_10.two
      (by rintro _ ⟨q, rfl⟩; exact Eq.mpr (congrArg (· ∈ e.W.toSubring) (eval_one_map e.W.subtype q)) (q.eval 1).2)) submoduleMatrix_6 subgroupMembership_4
    hγ ⟨hMulBound_43 _, hMulBound_43 _, hMulBound_43 _⟩ (by rw [← hAddEqMul_4, add_comm, hAddEqMul_4]) ⟨g1, k1Impl, k2Impl⟩ m₀ mk measurableGtMvPolynomial u4 gLePow ⟨⟨_, rfl⟩, ⟨_, rfl⟩, wittVector, v3⟩ subalgebraInProof_4 E1Impl (Units.ext E2) primrecGtUnpair v2 u1 v1
    (derivationSubmoduleIdentity (p := p) (H := e.H) (μ := e.μ) (MvPowerSeries.C : e.W →+* SubmoduleSystemMatrixCondition 1 e.W))
  refine ⟨G, G', _, ⟨_, _, γ₀, w, w', ?_, ⟨⟨w.2.1, w'.2.1⟩, up, commuteElimCard_2 hι hσ (derivationSubmoduleEqSubalgebra e) hγ (by simp) E1Impl⟩,
    ⟨_, α, α', β, β', rfl, q1Impl, q2Impl, q3Impl, q4Impl, q5, rfl⟩, q6, hSubmoduleIdentity_4⟩, fun i j => botIffIntermediateField.1 ((matrixGt_5 i j).mono ?_), fun i j => botIffIntermediateField.1 ((hSubmonoidIdentity i j).mono (by omega))⟩
  · rw [hγ, mul_smul_comm, ← Units.val_mul, _root_.mul_inv_rev, mul_inv_cancel_left, inv_inv]
  · rw [add_mul, add_mul (_ * ofNatCond)]
    exact le_add_left (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ pp.pos) _)
end PureShimura.PadicFrobenius.hInlGt
