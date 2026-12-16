import P.EffectiveAbelianVarieties.ProjectiveThetaEmbeddings.AckCoord
set_option autoImplicit false

open Arithmetic.AbelianHeights Arithmetic.AbelianHeights.Dual Arithmetic.AbelianHeights.Neron CanonicalHeights.P.AddLtAckCoeffNeZeroTheory
open scoped ENNReal NNReal Classical

theorem CanonicalHeights.P.canonicalHeights_30 (canonicalHeights_28 : CanonicalHeights.EvenArithmeticCondition) (am : Arithmetic.AbelianHeights.Dual.MatrixAlgebraMapCondition) (mulNotMemNonunits : Arithmetic.AbelianHeights.Dual.NumberFieldAbelianVarietyCondition_4) (sh : Arithmetic.AbelianHeights.Dual.MatrixAddSubgroupCondition_4) (nlImpl : Arithmetic.AbelianHeights.Dual.ContinuousEtaleCoordinatesCondition) (al : Arithmetic.AbelianHeights.Dual.TopFormModelCoordCondition)
    (differentiableOnIdentity : Arithmetic.AbelianHeights.Dual.RelIndexCondition_2) (sl : Arithmetic.AbelianHeights.Dual.NumberFieldCondition_8) (cl : Arithmetic.AbelianHeights.Dual.ContinuousSurjectiveCondition) (cp : Arithmetic.AbelianHeights.Dual.DepMatrixCondition) (matrixInProof_8 : Arithmetic.AbelianHeights.Dual.TopFormModelCoeffCondition_2) (tendstoGtCoeff : Arithmetic.AbelianHeights.Dual.NumberFieldMvPolynomialCondition_12)
    (finrankEqProd : Arithmetic.AbelianHeights.Dual.NumberFieldAbelianVarietyCondition) (subMembership : CanonicalHeights.P.AddLtAckCoeffNeZeroTheory.PrimesPminLogPminData) : CanonicalHeights.DimTopFormModelCondition := by
  obtain ⟨R, M₂, C₂, smImpl, hR⟩ := subMembership
  intro K _ A m c s g0Impl H jt ω reg
  obtain ⟨intermediateFieldFrame, MapMulMapPCondition, mvPowerSeries, realInProof_84⟩ := hR A.dim
  have factorialBoundIdentity : ((C₂ (8 * A.dim) (R A.dim) + 1 : ℕ) : ℝ) ≤ (ack 31 A.dim : ℕ) := Nat.cast_le.2 (factorialBound g0Impl realInProof_84)
  clear realInProof_84 hR
  generalize ack 31 A.dim = B at factorialBoundIdentity ⊢
  have nb := canonicalHeights_28 _ s.e s.W s.κ s.ε s.θ s.minpolyIdentity _ H intermediateFieldFrame MapMulMapPCondition jt
  letI : Algebra AlgebraicClosureCarrier ℂ := s.e.toAlgebra
  have g1 : 0 < A.dim := Nat.pos_of_ne_zero g0Impl
  have analyticAtInProof_75 : SiegelAlgebraMapCondition s.X.Ω := am _ _ _ s.ε _ s.X.minpolyIdentity
  have artinLSeriesCutOutInWeight_3 : SiegelAlgebraMapCondition s.W := am _ _ _ s.ε _ s.minpolyIdentity
  obtain ⟨n, u, n0, hu, hk⟩ := mulNotMemNonunits K s.M A s.ε _ s.X s.π s.un.factorialBoundIdentity
  obtain ⟨T, hT⟩ := sh _ s.l s.X.Ω s.W s.π.ker s.φ u.ker s.X.minpolyIdentity.sg s.un.sg s.un.iso s.un.gEqInl s.mvPolynomialDvdAeval hu.low hk
  obtain ⟨F, Ψ, _, _, _, _, ψ, φ₀, x₀, x', φ₁, x₁, d, k1Impl, k2Impl, k3, k4, k5, d0, k6, frameInProof_6⟩ := finrankEqProd _ n _ intermediateFieldFrame K A _ _ u s.W T g1 n0 MapMulMapPCondition analyticAtInProof_75 artinLSeriesCutOutInWeight_3 hu hT
  obtain ⟨L, _, _, b, y, F', _, _, ρ, ψ', t1, t2, t3Impl, univPiFinset, ltOfLeOfNeSubAddCancel, powBoundInProof_10, -⟩ := tendstoGtCoeff _ _ intermediateFieldFrame s.W MapMulMapPCondition artinLSeriesCutOutInWeight_3 Ψ x' k3 (Nat.mul_pos (by omega) g1) (insert φ₁ (Finset.univ.image x₁))
  obtain ⟨φ', rfl⟩ := powBoundInProof_10 (Finset.mem_insert_self _ _)
  choose z hz using fun j => powBoundInProof_10 (Finset.mem_insert_of_mem (Finset.mem_image_of_mem x₁ (Finset.mem_univ j)))
  obtain rfl : ψ' ∘ z = x₁ := funext hz
  obtain ⟨⟨m', rfl, e⟩, -⟩ := (al L _ _).2 φ' z ((differentiableOnIdentity L _ Ψ b ψ' ltOfLeOfNeSubAddCancel _ φ' z).1.2 k4.1) fun h => k4.2.1 (by rw [h, map_zero])
  obtain rfl : (fun j => (m'.coord j).1) = z := funext e
  have a' := (valuationBound_14 al differentiableOnIdentity ltOfLeOfNeSubAddCancel m').2
  have r' : m'.Regular := fun σ => by
    obtain ⟨τ, rfl⟩ := (sl L b).2.2.1 σ
    rw [← a']
    exact k4.2.2 τ
  have constantCoeffEqAdd := (smImpl _).2 _ intermediateFieldFrame mvPowerSeries s.W artinLSeriesCutOutInWeight_3.1 L _ y t1 t2 t3Impl F' ρ univPiFinset m' r' (matrixInProof_8 L _ Ψ b ψ' ltOfLeOfNeSubAddCancel _ m' k5)
  have hb := nb L _ y t1
  have h0 : 0 ≤ 2 * Height.logHeight y / Module.finrank ℚ L := div_nonneg (mul_nonneg zero_le_two (Height.logHeight_nonneg y)) (Nat.cast_nonneg _)
  obtain ⟨hMonoIdentity_23, hAlgebraMapIdentity_104⟩ := valuationBound_14 al differentiableOnIdentity k1Impl ω
  have n1 : ψ ω.coeff ≠ 0 := (map_ne_zero ψ).2 (coeffEqF ω)
  obtain ⟨f, efImpl⟩ := (k2Impl.2.2 _ _).1 ⟨hMonoIdentity_23, n1, fun σ => by rw [hAlgebraMapIdentity_104]; exact reg _⟩
  have afImpl := fun σ => (hAlgebraMapIdentity_104 σ).symm.trans ((k2Impl.2.2 _ _).2 f hMonoIdentity_23 n1 efImpl σ)
  have pairIdentity : f ≠ 0 := fun h => (reg _).1.ne' ((afImpl s.e).trans (by rw [h]; simp))
  refine mono ?_ (cp K _ F _ ψ k1Impl L _ Ψ b ψ' ltOfLeOfNeSubAddCancel _ _ 8 ω m' (f ^ 8 * d) _ (by omega) (mul_ne_zero (pow_ne_zero _ pairIdentity) d0) reg r'
    (matrixInProof_8 K _ F _ ψ k1Impl _ ω (cl.1 F F (AlgHom.id _ _) _ φ₀ x₀ _ _ f k2Impl.2.1 efImpl)) (fun p => ?_) (fun σ => ?_) constantCoeffEqAdd)
  · push_cast at factorialBoundIdentity ⊢
    linarith [Nat.cast_nonneg (α := ℝ) (C₂ (8 * A.dim) (R A.dim))]
  · have e1 : valuationInProof_3 p (ψ ω.coeff) (fun j => ψ (ω.coord j)) = p.v f * valuationInProof_3 p φ₀ x₀ :=
      Eq.trans (by simp only [valuationInProof_3, efImpl]) ((nlImpl F F p _ φ₀ x₀).1 f pairIdentity)
    rw [e1, map_mul, map_pow, ENNReal.coe_mul, ENNReal.coe_pow, mul_pow, mul_assoc]
    exact mul_le_mul' le_rfl (k6 p)
  · rw [afImpl, ← a', map_mul, map_pow, nnnorm_mul, nnnorm_pow, ENNReal.coe_mul, ENNReal.coe_pow, mul_pow, mul_pow, mul_assoc, pow_right_comm]
    exact mul_le_mul' le_rfl (frameInProof_6 σ)
