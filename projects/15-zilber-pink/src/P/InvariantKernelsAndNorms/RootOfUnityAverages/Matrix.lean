import P.InvariantKernelsAndNorms.FixedLocusForms.SubringMatrixCondition
import P.InvariantKernelsAndNorms.RootOfUnityAverages.MatrixMulContinuousConst
import P.PureShimuraVarieties.SiegelSets.BijLie

set_option autoImplicit false
noncomputable section
namespace PureShimura.FixedLocusForms.Std
open Matrix Complex Filter Topology PureShimura.InvariantKernel
open W (idealEqLog matrixInProof_6 aevalIff_2 DenMatrixCondition SecNilIsNilpotentSecData subgroupRingAut submoduleResidueField subgroupInProof_4 idealMvPolynomial_8 SubmoduleIsSaturatedCondition IsStarProjectionCondition PrimeMatrixCondition matrixInProof_7 submoduleAddSubmonoid)
open AutomorphicForms (adjoinEqA BasisAevalIdentityCondition StarCastGtCondition)
open L (idealIdentity)

theorem subringMatrixIdentityEq {D : Dt} {h : FlipCondition D.n ℝ} (a : N.IsUnitCondition D h) (y v : MatrixMvPolynomialCondition D.n ℝ) : instValuationSubringMax D (h *ᵥ y) (h *ᵥ v) = instValuationSubringMax D y v := by
  rw [instValuationSubringMax, AutomorphicForms.P.matrixIdentity_77 a, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, mulVec_mulVec,
    nonsing_inv_mul _ a.1, one_mulVec, instValuationSubringMax]
theorem starIdentity {D : Dt} {y : MatrixMvPolynomialCondition D.n ℝ} (h : y ∈ D.X) : ∃ μ S : ℝ, 0 < μ ∧ 0 < S ∧ ∀ v, μ * ‖v‖ ^ 2 ≤ instValuationSubringMax D y v ∧ instValuationSubringMax D y v ≤ S * ‖v‖ ^ 2 := by
  obtain ⟨μ, valueNeZero_2, a⟩ := MonodromyFramework.AnalyticOnNhdCongrExistsGtTheory.normBoundInProof_7 (Q := D.summableGtExp y) (AutomorphicForms.P.mvPolynomialEqAeval h).2
  obtain ⟨S, S0, b⟩ := MonodromyFramework.AnalyticOnNhdCongrExistsGtTheory.singleIdentity_8 (toBilin' (D.summableGtExp y))
  exact ⟨μ, S, valueNeZero_2, S0, fun v => ⟨a v, (toBilin'_apply' _ v v).ge.trans ((le_abs_self _).trans ((b v v).trans_eq (by ring)))⟩⟩
theorem existsNeZeroInjective {D : Dt} {y : MatrixMvPolynomialCondition D.n ℝ} (h : y ∈ D.X) : ∃ c : ℕ, ∀ (A : FlipCondition D.n ℝ) (k : ℝ), 0 < k →
    (∀ v, c * k ^ 2 * instValuationSubringMax D y (A *ᵥ v) ≤ instValuationSubringMax D y v) → ∀ i j, |A i j| ≤ 1 / k := by
  obtain ⟨μ, S, valueNeZero_2, S0, a⟩ := starIdentity h
  refine ⟨⌈S / μ⌉₊, fun A k mvPolynomialInProof b i j => (le_div_iff₀ mvPolynomialInProof).2 (abs_le_of_sq_le_sq' (le_of_mul_le_mul_left ?_ S0) zero_le_one).2⟩
  have k1Impl := (mul_le_mul (mul_le_mul_of_nonneg_right (Nat.le_ceil (S / μ)) (sq_nonneg k)) ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm _ i) 2) valueNeZero_2.le).trans (a _).1) (by positivity) (by positivity)).trans
      ((b (Pi.single j 1)).trans (a _).2)
  rw [Pi.norm_single, norm_one, mulVec_single_one] at k1Impl
  refine le_of_eq_of_le ?_ k1Impl
  rw [col_apply, Real.norm_eq_abs]
  field_simp
theorem bBound_20 {D : Dt} {y : MatrixMvPolynomialCondition D.n ℝ} (h : y ∈ D.X) (t : Fin 2 → FlipCondition D.n ℝ) {η : ℝ} (hValuePos_3 : 0 < η) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
    ∀ u : FlipCondition D.n ℝ, (∀ i j, |(u - 1) i j| ≤ δ) → ∀ i v, instValuationSubringMax D y ((u * t i * u⁻¹ - t i) *ᵥ v) ≤ η * instValuationSubringMax D y v := by
  obtain ⟨μ, S, valueNeZero_2, S0, a⟩ := starIdentity h
  have c : ContinuousAt (fun u : submoduleInProof_4 D.n => (of u)⁻¹) (1 : FlipCondition D.n ℝ) := continuousAt_matrix_inv (1 : FlipCondition D.n ℝ) (by
    rw [det_one]; exact NormedRing.inverse_continuousAt (1 : ℝˣ))
  have : ∀ᶠ u : submoduleInProof_4 D.n in 𝓝 (1 : FlipCondition D.n ℝ), ∀ i p, S * (∑ q, |(of u * t i * (of u)⁻¹ - t i) p q|) ^ 2 < η * μ :=
    eventually_all.2 fun i => eventually_all.2 fun p => ContinuousAt.eventually_lt (continuousAt_const.mul ((tendsto_finset_sum _
      fun q _ => ((continuous_id.matrix_elem p q).continuousAt.comp ((((continuous_id.matrix_mul continuous_const).continuousAt).mul
        c).sub continuousAt_const)).abs).pow 2)) continuousAt_const (by
          rw [show of (1 : FlipCondition D.n ℝ) = 1 from rfl, inv_one, one_mul, mul_one, sub_self]; simpa using mul_pos hValuePos_3 valueNeZero_2)
  obtain ⟨δ, δ0, b⟩ := Metric.eventually_nhds_iff.1 this
  refine ⟨min (δ / 2) 1, by positivity, min_le_right _ _, fun u m i v => ?_⟩
  replace b : ∀ p, S * (∑ q, |(u * t i * u⁻¹ - t i) p q|) ^ 2 < η * μ := b (y := u) ((dist_pi_lt_iff δ0).2 fun p =>
    (dist_pi_lt_iff δ0).2 fun q => ((m p q).trans (min_le_left _ _)).trans_lt (half_lt_self δ0)) i
  generalize u * t i * u⁻¹ - t i = A at b
  have k : ‖A *ᵥ v‖ ≤ √(η * μ / S) * ‖v‖ := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun p => (norm_sum_le_of_le _ fun q _ =>
    (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_left (norm_le_pi_norm v q) (norm_nonneg _))).trans ((Finset.sum_mul _ _ _).ge.trans
      (mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le ((le_div_iff₀' S0).2 (b p).le)) (norm_nonneg v)))
  refine (a _).2.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) k 2) S0.le).trans (le_of_eq_of_le ?_
    (mul_le_mul_of_nonneg_left (a v).1 hValuePos_3.le)))
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  field_simp

section
variable (c : ℕ) (η : ℝ) (D : Dt) (y₀ : MatrixMvPolynomialCondition D.n ℝ) (t : Fin 2 → FlipCondition D.n ℝ)
structure SubgroupMemPtsMulActionEquivMapOf (k : ℕ) (Γ : Subgroup (memPts D.n)) (Ω : Set (MatrixMvPolynomialCondition D.n ℝ)) {ι : Type} [MulAction Γ ι] (s : ι → Fin 2) (l : ι → FlipCondition D.n ℝ)
    (f : ι → MatrixMvPolynomialCondition D.n ℝ → ℂ) : Prop where
  cls : ∀ a, ∀ y ∈ subgroupRingAut D (l a), ∃ h ∈ subgroupInProof_4 D, h *ᵥ y₀ = y ∧ l a * h = h * t (s a)
  den : ∀ h ∈ subgroupInProof_4 D, h *ᵥ y₀ ∈ Ω → ∀ i, ∃ a, s a = i ∧ ∃ α ∈ subgroupInProof_4 D, l a * α = α * t i ∧
    ∀ v, c * k ^ 2 * instValuationSubringMax D (h *ᵥ y₀) ((α - h) *ᵥ v) ≤ instValuationSubringMax D y₀ v
  evalGtAddBound : ∀ h ∈ subgroupInProof_4 D, h *ᵥ y₀ ∈ Ω → ∀ a : Fin 2 → ι, (∀ i, s (a i) = i ∧
    ∀ v, instValuationSubringMax D (h *ᵥ y₀) ((l (a i) * h - h * t i) *ᵥ v) ≤ η * instValuationSubringMax D y₀ v) → ∀ x, (∀ i, x ∈ subgroupRingAut D (l (a i))) → submoduleResidueField D 1 x (h *ᵥ y₀) →
      ∃ x', (∀ i, x' ∈ subgroupRingAut D (l (a i))) ∧ f (a 0) x' = f (a 1) x' ∧ submoduleResidueField D (1 / k) x' x
  grp : ∀ γ ∈ Γ, idealIdentity ℝ γ ∈ subgroupInProof_4 D ∧ (∀ y ∈ Ω, arithmeticAction γ y ∈ Ω) ∧ ∀ y ∈ D.X, arithmeticAction γ y = y → γ = 1
  fin : ∀ r, {γ ∈ Γ | submoduleResidueField D r (arithmeticAction γ y₀) y₀}.Finite
  eqv : ∀ (γ : Γ) a, s (γ • a) = s a ∧ l (γ • a) * idealIdentity ℝ γ.1 = idealIdentity ℝ γ.1 * l a ∧
    ∀ y ∈ subgroupRingAut D (l a), f (γ • a) (arithmeticAction γ.1 y) = D.castGt (adjoinEqA D γ.1) y ^ k * f a y
  valuationLePow : ∀ a, D.OpensDifferentiableAtToMulData (f a) ∧ ∀ y ∈ subgroupRingAut D (l a), idealEqLog D k (f a) y ≤ 1
def matrixInProof_34 : Prop := ∀ k, c ≤ k → ∀ (Γ : Subgroup (memPts D.n)) Ω (ι : Type) [MulAction Γ ι] s l (f : ι → _), SubgroupMemPtsMulActionEquivMapOf c η D y₀ t k Γ Ω s l f →
  ∃ u, D.OpensDifferentiableAtToMulData u ∧ (∀ y ∈ D.X, idealEqLog D k u y ≤ c ∧ ∀ γ ∈ Γ, u (arithmeticAction γ y) = D.castGt (adjoinEqA D γ) y ^ k * u y) ∧
    ∀ a, ∀ y ∈ subgroupRingAut D (l a), (∀ x, submoduleResidueField D 1 x y → x ∈ Ω) → idealEqLog D k (u - f a) y ≤ 1 / 2
end

theorem mulEqV_2 {m n : ℕ} {g : Matrix (Fin m) (Fin n) ℝ} (r : g.rank = n) (e : n = m) : ∃ (Φ : FlipCondition n ℝ ≃+* FlipCondition m ℝ)
    (g' : Matrix (Fin n) (Fin m) ℝ), (∀ h, Φ h * g = g * h) ∧ (∀ v, g' *ᵥ g *ᵥ v = v) ∧ ∀ v, g *ᵥ g' *ᵥ v = v := by
  subst e
  have u : IsUnit g.det := (isUnit_iff_isUnit_det g).1 (mulVec_surjective_iff_isUnit.1 (LinearMap.range_eq_top.1
    (Submodule.eq_top_of_finrank_eq (r.trans (Module.finrank_fin_fun ℝ).symm))))
  have z := u.ne_zero
  exact ⟨⟨⟨fun h => g * h * g⁻¹, fun h => g⁻¹ * h * g, fun h => by simp [mul_assoc, z], fun h => by simp [mul_assoc, z]⟩,
    fun a b => by simp [mul_assoc, z], fun a b => by simp [mul_add, add_mul]⟩, g⁻¹, fun h => nonsing_inv_mul_cancel_right _ _ u,
    fun v => by simp [z], fun v => by simp [z]⟩
theorem powGt_32 {D : Dt} {f j : MatrixMvPolynomialCondition D.n ℝ → ℂ} (a : D.OpensDifferentiableAtToMulData f) (b : D.OpensDifferentiableAtToMulData j) (k : ℕ) : D.OpensDifferentiableAtToMulData fun x => f x * j x ^ k :=
  let ⟨φ, a1, a2⟩ := a; let ⟨ψ, b1Impl, b2Impl⟩ := b; ⟨fun v => φ v * ψ v ^ k, a1.mul (b1Impl.pow k), fun y m => by simp only [a2 y m, b2Impl y m]⟩

theorem existsMatrix_17 (cn : BasisAevalIdentityCondition) (tr : FlipClosedCondition) (gp : IsHomogeneousAevalCondition) (st : SubmoduleIsSaturatedCondition) (D₁ : Dt) (t₁ : Fin 2 → FlipCondition D₁.n ℝ) {η : ℝ} (hValuePos_3 : 0 < η)
    (a1 : ∀ i, StarCastGtCondition D₁ (t₁ i) ∧ t₁ i * t₁ i = 1 ∧ t₁ i *ᵥ D₁.y₀ = D₁.y₀) (a2 : ∀ v ∈ D₁.pp D₁.y₀, (∀ i, t₁ i *ᵥ v = -v) → v = 0) :
    ∃ c, ∀ D g t, idealMvPolynomial_8 D₁ D g → (∀ i, t i * g = g * t₁ i) → matrixInProof_34 c η D (g *ᵥ D₁.y₀) t := by
  obtain ⟨c₂, e2⟩ := existsNeZeroInjective (D := D₁) AutomorphicForms.P.mvPolynomialEqSum
  obtain ⟨δ, δ0, naturalInProof_38, e3Impl⟩ := bBound_20 AutomorphicForms.P.mvPolynomialEqSum t₁ hValuePos_3
  obtain ⟨c₁, st⟩ := st D₁ t₁ δ a1 a2 δ0
  refine ⟨c₁ + c₂ + 1, fun D g t r ht k toSubringInProof Γ Ω ι _ s l f w => ?_⟩
  obtain ⟨Φ, g', p1, p2, p3Impl⟩ := mulEqV_2 r.1 r.2.1
  obtain ⟨T1, T2Impl, -, SpanBoundArithmeticActionCondition, j, j1Impl, j2Impl, hValuationSubringGtPowerSeries, ArithmeticActionSpanBoundCondition⟩ := tr D₁ D g r
  obtain ⟨-, -, g1, -⟩ := gp D₁
  clear tr gp a1 a2
  have mv : ∀ h v, Φ h *ᵥ g *ᵥ v = g *ᵥ h *ᵥ v := fun h v => by rw [mulVec_mulVec, p1, mulVec_mulVec]
  have inj : ∀ x y, g *ᵥ x = g *ᵥ y ↔ x = y := fun x y => ⟨fun e => by rw [← p2 x, e, p2], congrArg _⟩
  have al : ∀ P : MatrixMvPolynomialCondition D.n ℝ → Prop, (∀ x, P (g *ᵥ x)) → ∀ y, P y := fun P h y => p3Impl y ▸ h _
  obtain rfl : t = fun i => Φ (t₁ i) := funext fun i => ext_iff_mulVec.2 (al _ fun v => by rw [mv, mulVec_mulVec, ht, mulVec_mulVec])
  obtain ⟨l, rfl⟩ : ∃ l₁ : ι → FlipCondition D₁.n ℝ, l = fun a => Φ (l₁ a) := ⟨fun a => Φ.symm (l a), by simp⟩
  have valuationBound : ∀ x, g *ᵥ x ∈ D.X ↔ x ∈ D₁.X := fun x => ⟨fun m => let ⟨_, a, b⟩ := T1.surjOn m; (inj _ _).1 b ▸ a, fun m => T1.mapsTo m⟩
  have fx : ∀ h x, g *ᵥ x ∈ subgroupRingAut D (Φ h) ↔ x ∈ subgroupRingAut D₁ h := fun h x => and_congr (valuationBound x) (by rw [mv, inj])
  have cl : ∀ ρ x y, submoduleResidueField D ρ (g *ᵥ x) (g *ᵥ y) ↔ submoduleResidueField D₁ ρ x y := fun ρ x y => and_congr (valuationBound x) (by
    rw [← mulVec_sub, ← instValuationSubringMax, T2Impl, instValuationSubringMax])
  have algebraMapIffMul : ∀ h, Φ h ∈ subgroupInProof_4 D ↔ h ∈ subgroupInProof_4 D₁ := fun h => (ArithmeticActionSpanBoundCondition h _ (p1 h)).2.1
  have j0Impl : ∀ x ∈ D₁.X, j x ≠ 0 := fun x m z => by
    obtain ⟨_, _, b, -⟩ := (cn D₁).2.2.2.2
    exact (b x m).1.ne (by rw [← (hValuationSubringGtPowerSeries x m).1, z]; simp)
  have finrankEqProd : ∀ (F : MatrixMvPolynomialCondition D.n ℝ → ℂ) F₁, ∀ x ∈ D₁.X, F (g *ᵥ x) = F₁ x * j x ^ k → idealEqLog D k F (g *ᵥ x) = idealEqLog D₁ k F₁ x := fun F F₁ x m e => by
    rw [idealEqLog, idealEqLog, e, ← (hValuationSubringGtPowerSeries x m).1, mul_pow, pow_right_comm, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), norm_mul,
      norm_pow, mul_assoc]
  have rangeIdentity_3 : ∀ a, ∀ x ∈ D₁.X, f a (g *ᵥ x) = f a (g *ᵥ x) * (j x)⁻¹ ^ k * j x ^ k := fun a x m => by
    rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ (j0Impl x m), one_pow, mul_one]
  obtain ⟨φ, q1Impl, q2Impl⟩ : ∃ φ : memPts D.n →* GL (Fin D₁.n) ℝ, Function.Injective φ ∧ ∀ γ, Φ (φ γ).1 = idealIdentity ℝ γ :=
    ⟨Units.map (Φ.symm.toRingHom.comp (Int.castRingHom ℝ).mapMatrix).toMonoidHom, Units.map_injective
      (Φ.symm.injective.comp (Matrix.map_injective Int.cast_injective)), fun γ => Φ.apply_symm_apply _⟩
  have ac : ∀ γ x, g *ᵥ (φ γ).1 *ᵥ x = arithmeticAction γ (g *ᵥ x) := fun γ x => by rw [← mv, q2Impl]; rfl
  have hSubgroupEqGrp : ∀ γ ∈ Γ, (φ γ).1 ∈ subgroupInProof_4 D₁ := fun γ m => (algebraMapIffMul _).1 (q2Impl γ ▸ (w.grp γ m).1)
  have jjImpl : ∀ γ ∈ Γ, ∀ x ∈ D₁.X, D.castGt (adjoinEqA D γ) (g *ᵥ x) * j x = j ((φ γ).1 *ᵥ x) * D₁.castGt ((φ γ).1.map ofReal) x := fun γ m x n => by
    have := ArithmeticActionSpanBoundCondition _ _ (p1 (φ γ).1)
    have := this.2.2 (this.1.2 (g1 _ (hSubgroupEqGrp γ m)).1) x n
    rwa [q2Impl] at this
  have mvPolynomialInProof : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  letI : MulAction (Γ.map φ) ι := MulAction.compHom ι (Γ.equivMapOfInjective φ q1Impl).symm.toMonoidHom
  obtain ⟨u, u1, primrecGtUnpair, wittVector⟩ := st k (by omega) (Γ.map φ) {x | g *ᵥ x ∈ Ω} ι s l
    (fun a b => {x ∈ subgroupRingAut D₁ (l a) ∩ subgroupRingAut D₁ (l b) | f a (g *ᵥ x) = f b (g *ᵥ x)}) (fun a x => f a (g *ᵥ x) * (j x)⁻¹ ^ k)
    ⟨fun a y m => by
      obtain ⟨h, b1Impl, b2Impl, b3Impl⟩ := w.cls a _ ((fx _ y).2 m)
      obtain ⟨h, rfl⟩ := Φ.surjective h
      exact ⟨h, (algebraMapIffMul h).1 b1Impl, (inj _ _).1 ((mv _ _).symm.trans b2Impl), Φ.injective (by rwa [map_mul, map_mul])⟩,
    fun h b1Impl b2Impl i => by
      obtain ⟨a, c1, α, c2, c3Impl, ofNatCond⟩ := w.den _ ((algebraMapIffMul h).2 b1Impl) (by rwa [mv]) i
      obtain ⟨α, rfl⟩ := Φ.surjective α
      have b := g1 h b1Impl
      have e : h * (h⁻¹ * α) = α := mul_nonsing_inv_cancel_left _ _ b.1.1.1
      refine ⟨a, c1, h⁻¹ * α, (g1 _ b.2.1).2.2 α ((algebraMapIffMul α).1 c2), e2 _ k mvPolynomialInProof fun v => ?_, by
        rw [e]; exact Φ.injective (by rwa [map_mul, map_mul])⟩
      have := ofNatCond (g *ᵥ v)
      rw [← map_sub, mv, mv, T2Impl, T2Impl] at this
      rw [← subringMatrixIdentityEq b.1.1, mulVec_mulVec, mul_sub, e, mul_one]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) (sq_nonneg _))
        ((AutomorphicForms.P.mvPolynomialEqAeval (b.1.2 _ AutomorphicForms.P.mvPolynomialEqSum)).2.posSemidef.dotProduct_mulVec_nonneg _)).trans this,
    fun h b1Impl b2Impl a b s0 s1 n0 n1 x m c => by
      have b3Impl := (g1 h b1Impl).1.1
      have n : ∀ i a, W.subringInProof_13 D₁ δ h (t₁ i) (l a) → ∀ v, instValuationSubringMax D (Φ h *ᵥ g *ᵥ D₁.y₀) ((Φ (l a) * Φ h - Φ h * Φ (t₁ i)) *ᵥ v) ≤
          η * instValuationSubringMax D (g *ᵥ D₁.y₀) v := fun i a ⟨u, d1, d2, d3⟩ => al _ fun v => by
        rw [← map_mul, ← map_mul, ← map_sub, mv, mv, T2Impl, T2Impl, show l a * h - h * t₁ i = h * (u * t₁ i * u⁻¹ - t₁ i) by
          rw [mul_sub, ← mul_assoc, ← mul_assoc, ← d3, ← mul_assoc, mul_nonsing_inv_cancel_right _ _ (g1 u d1).1.1.1],
          ← mulVec_mulVec, subringMatrixIdentityEq b3Impl]
        exact e3Impl u d2 i v
      obtain ⟨x', d1, d2, d3⟩ := w.evalGtAddBound _ ((algebraMapIffMul h).2 b1Impl) (by rwa [mv]) ![a, b] (Fin.forall_fin_two.2 ⟨⟨s0, n 0 a n0⟩, s1, n 1 b n1⟩)
        (g *ᵥ x) (Fin.forall_fin_two.2 ⟨(fx _ _).2 m.1, (fx _ _).2 m.2⟩) (by
          rw [mv, cl]; exact ⟨c.1, c.2.trans (pow_le_pow_left₀ δ0.le naturalInProof_38 2)⟩)
      rw [← p3Impl x'] at d1 d2 d3
      exact ⟨_, ⟨⟨(fx _ _).1 (d1 0), (fx _ _).1 (d1 1)⟩, d2⟩, (cl _ _ _).1 d3⟩,
    fun _ _ _ m => m.1⟩
    (by
      rintro _ ⟨γ, m, rfl⟩
      exact ⟨hSubgroupEqGrp γ m, fun y n => by rw [Set.mem_setOf_eq, ac]; exact (w.grp γ m).2.1 _ n, fun y n e => by
        rw [(w.grp γ m).2.2 _ ((valuationBound y).2 n) (by rw [← ac, e]), map_one]⟩)
    (fun ρ => ((w.fin ρ).image φ).subset (by
      rintro _ ⟨⟨γ, m, rfl⟩, n⟩
      exact ⟨γ, ⟨m, by rwa [← ac, cl]⟩, rfl⟩))
    (fun γ a => by
      obtain ⟨γ, rfl⟩ := (Γ.equivMapOfInjective φ q1Impl).surjective γ
      rw [show Γ.equivMapOfInjective φ q1Impl γ • a = γ • a from congrArg (· • a) (MulEquiv.symm_apply_apply _ γ),
        show (Γ.equivMapOfInjective φ q1Impl γ).1 = φ γ.1 from rfl]
      obtain ⟨b1Impl, b2Impl, b3Impl⟩ := w.eqv γ a
      refine ⟨b1Impl, Φ.injective (by rwa [map_mul, map_mul, q2Impl]), fun y m => ?_⟩
      have z := j0Impl y m.1
      have z' := j0Impl _ ((g1 _ (hSubgroupEqGrp _ γ.2)).1.2 y m.1)
      rw [ac, b3Impl _ ((fx _ _).2 m), eq_div_of_mul_eq z (jjImpl _ γ.2 y m.1), div_pow, mul_pow, inv_pow, inv_pow]
      field_simp)
    (fun a => ⟨powGt_32 ((SpanBoundArithmeticActionCondition _).1 (w.valuationLePow a).1) j2Impl.1 k, fun y m => (finrankEqProd _ _ y m.1 (rangeIdentity_3 a y m.1)).ge.trans ((w.valuationLePow a).2 _ ((fx _ _).2 m))⟩)
    fun a b y m => congrArg (· * _) m.2
  refine ⟨fun y => u (g' *ᵥ y) * j (g' *ᵥ y) ^ k, (SpanBoundArithmeticActionCondition _).2 (by simpa only [p2] using powGt_32 u1 j1Impl.1 k), al _ fun x m => ?_,
    fun a => al _ fun x m o => ?_⟩
  · rw [valuationBound] at m
    refine ⟨(finrankEqProd _ u x m (by simp only [p2])).trans_le ((primrecGtUnpair x m).1.trans (Nat.cast_le.2 (by omega))), fun γ n => ?_⟩
    beta_reduce
    rw [← ac, p2, p2, (primrecGtUnpair x m).2 _ ⟨γ, n, rfl⟩, mul_right_comm, ← mul_pow, mul_comm _ (j _), ← jjImpl γ n x m]
    ring
  · rw [fx] at m
    exact (finrankEqProd _ _ x m.1 (by rw [Pi.sub_apply, Pi.sub_apply, p2, sub_mul, ← rangeIdentity_3 a x m.1])).trans_le
      (wittVector a x m fun z n => o _ ((cl _ _ _).2 n))

end PureShimura.FixedLocusForms.Std
