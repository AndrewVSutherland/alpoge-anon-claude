import P.ExplicitAbelianVarieties.TorsionGaloisAction.AddSubgroup2
import P.ExplicitAbelianVarieties.Polarizations.LinearEquivSumArrowLequivProdArrow
import P.ExplicitAbelianVarieties.AbelianVarietyFoundations.NumberFieldDimCondition
import P.ExplicitAbelianVarieties.Polarizations.AltPos
import P.ExplicitAbelianVarieties.GoodReduction.NumberFieldDimCondition
import P.ExplicitAbelianVarieties.Polarizations.DegLin

section

open ExplicitBounds.AbelianVarietyImpl ExplicitBounds.DimCondition ExplicitBounds.NatRecIntEquivNatTheory ExplicitBounds.BotLtDvdMulTheory
namespace ExplicitAbelianVarieties

open Matrix NumberField Module

theorem leRfl_8 {g : ℕ} (Ω : Matrix (Fin g) (Fin g) ℂ) : MatrixCondition_14 Ω Ω 1 :=
  ⟨1, le_rfl, fun _ => 1, fun _ => 1, fun _ => by simp, by simp⟩

end ExplicitAbelianVarieties

end

section

open ExplicitBounds ExplicitBounds.AbelianVarietyImpl ExplicitBounds.DimCondition ExplicitBounds.NatRecIntEquivNatTheory ExplicitBounds.GroundNumberFieldCondition ExplicitBounds.ThetaFunctions
    ExplicitBounds.BotLtDvdMulTheory
namespace ExplicitAbelianVarieties

theorem NumberFieldExpCondition_3.mono {g H H' : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} (h : NumberFieldExpCondition_3 H Ω) (le : H ≤ H') :
    NumberFieldExpCondition_3 H' Ω :=
  have ⟨L, _, i, y, κ, e, d, k⟩ := h
  ⟨L, ‹_›, i, y, κ, e, d.trans le, k.trans (Nat.cast_le.2 le)⟩

section
open Matrix Module NumberField

theorem existsInjLab {K L : intermediateFieldAlgebraicClosure_2} [NumberField K] [NumberField L] {e ε g D n}
    (Y : AddMonoidEndSubmoduleAltData K e ε (Fin g)) (le : K ≤ L)
    (fix : ∀ γ : algebraicClosureInProof_2 L, ExplicitBoundsCondition_5 Y.Φ (restrictImpl le γ) 32) (hL : finrank ℚ L ≤ n ∧
      (discr L).natAbs ≤ n) (hg : g ≤ D)
    (hD : finrank ℚ L ≤ D)
    (existsMvPolynomialTotalDegree : ∀ (w : PlaceImpl L) (E : SubalgebraValuationCondition w) (γ : algebraicClosureInProof_2 L), n < E.p →
      ExplicitBoundsCondition_4 E.e 1 γ.1 → ∀ m, ¬ E.p ∣ m →
      ExplicitBoundsCondition_5 Y.Φ (restrictImpl le γ) m) {P : ∀ {g}, AddSubgroup (Fin g → ℂ) →
        Prop} (hP : NumberFieldDimCondition_5 D n P) :
    ∃ Λ, P Λ ∧ AddSubgroupCondition_2 Λ (addSubgroupInProof_3 Y.Ω) := by
  obtain ⟨B, c, v, ρ, b₁, -, inj, b₂, b₃⟩ :=
    IsAlgClosedValuationPrimesCondition.rangeIdentity_98 (Φ := Y.Φ.comp (restrictImpl le)) Y.minpolyIdentity fun γ a _ o => by
    obtain ⟨c, q⟩ := CompletionCondition.mulIdentity_388 Y (fix γ) o
    obtain ⟨s, -, hs⟩ := IsAlgClosedValuationPrimesCondition.tDistinct_2 Y.minpolyIdentity a
    refine ⟨c, fun c0 =>
      (IsAlgClosedValuationPrimesCondition.addSubgroupInProof_47 Y.minpolyIdentity).ne _ (hs.trans (smul_eq_zero_of_right _ (funext fun b =>
        ?_))), funext q⟩
    have := q b
    rw [c0, zero_mul, map_eq_zero] at this
    exact (congrArg e this).trans e.map_zero
  obtain rfl : topologicalKrullDimUnbotD_3 B = g :=
    (b₁.finrankIdentity_6 (IsAlgClosedValuationPrimesCondition.addSubgroupInProof_47 Y.minpolyIdentity)).trans (by simp)
  obtain ⟨a⟩ := etaleChartSec L B
  obtain ⟨r, hr⟩ := a.exp (e.comp (algebraMap L algebraicClosureInProof))
  obtain ⟨T, hT⟩ := b₁.existsExpAlgebraMap (IsAlgClosedValuationPrimesCondition.addSubgroupInProof_47 Y.minpolyIdentity) hr
  refine ⟨r.ker, hP L ⟨B.X, B.grp, B.proper, B.integral⟩ _ a.U a.t r hD hg hL (fun w E lt γ ⟨F,
    h⟩ m R o y => ?_)
    ⟨hr.1, hr.2, hr.3, hr.4⟩, T.toLinearEquiv, fun y => ?_⟩
  · let F' : SubalgebraValuationCondition w := ⟨F.p, F.e, F.above⟩
    have nd : ¬ F.p ∣ m := fun c => o ((F'.iffAboveAlgebraicClosure _).2 (Int.natCast_dvd_natCast.2 c))
    have eq : F.p = E.p :=
      (Nat.prime_dvd_prime_iff_eq F.prime.out E.prime.out).1 (Int.natCast_dvd_natCast.1
      ((F'.iffAboveAlgebraicClosure _).1 ((SubalgebraValuationCondition.iffAboveAlgebraicClosure ⟨E.p, E.e, E.above⟩ _).2 dvd_rfl)))
    obtain ⟨s, hs⟩ :=
      b₂ R (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨m, Nat.pos_of_ne_zero fun c => nd (c ▸ dvd_zero _),
      y⟩)
    subst hs
    refine (b₃ γ s).symm.trans (congrArg ρ (existsMvPolynomialTotalDegree w F' γ (lt.trans_eq eq.symm) h _ nd s (inj ?_)))
    rw [map_nsmul, map_zero]
    exact y
  rw [AddMonoidHom.mem_ker, hT, ← AddMonoidHom.mem_ker, b₁.ker]
  exact ⟨fun ⟨m, o⟩ => ⟨(m ∘ .inl, m ∘ .inr), .trans (by
    simp [fromCols_mulVec, explicitBounds_3]; rfl) o⟩,
    fun ⟨m, o⟩ => ⟨Sum.elim m.1 m.2, .trans (by simp [fromCols_mulVec, explicitBounds_3]; rfl) o⟩⟩

theorem matrixNumberField (b n : ℕ) : NumberFieldDimCondition_5 b n fun {g} Λ => ∃ Ω : Matrix (Fin (8 * g)) _ ℂ,
    MatrixAddSubgroupCondition Λ Ω ∧
    (∀ M c, M ≠ 0 → 8 ∣ M → b ≤ c → M ≤ c →
      ∃ (L : intermediateFieldAlgebraicClosure_2) (_ : NumberField L) (z : MatrixRootIntermediateFieldData (8 * g) M L), z.Ω = Ω ∧
      finrank ℚ L ≤ BotLtDvdMulTheory.factorialInProof_4 c ∧
        Real.log |(discr L : ℝ)| ≤ (BotLtDvdMulTheory.towerConstImpl (BotLtDvdMulTheory.factorialInProof_4 c) *
          (n * n.factorial + n + 1) : ℕ)) ∧
    ∀ P : ∀ {g}, AddSubgroup (Fin g → ℂ) → Prop, NumberFieldDimCondition_5 (factorialInProof_21 b) (towerConstFactorial_2 b n) P →
      ∃ Λ', P Λ' ∧ AddSubgroupCondition_2 Λ' (addSubgroupInProof_3 (matrixInProof_220 Ω)) := by
  intro K _ A σ U t u hb hA hK good x
  obtain ⟨e, rfl⟩ : ∃ e : algebraicClosureInProof →+* ℂ, e.comp (algebraMap K algebraicClosureInProof) = σ := by
    let _ := σ.toAlgebra
    have : Algebra.IsAlgebraic ℚ algebraicClosureInProof := AlgebraicClosure.isAlgebraic ℚ
    have : Algebra.IsAlgebraic K algebraicClosureInProof := .tower_top (K := ℚ) K
    exact ⟨_, (IsAlgClosed.lift : algebraicClosureInProof →ₐ[K] ℂ).comp_algebraMap⟩
  obtain ⟨ε, hε⟩ := CompletionCondition.existsXIdentity e
  obtain ⟨_, _, X, π, k⟩ :=
    IsAlgClosedValuationPrimesCondition.existsNumberField_4 (g := topologicalKrullDimUnbotD A) (IsAlgClosedValuationPrimesCondition.grpProper A) hε rfl
  obtain ⟨W, φ, l, ψ, χ, z, z₁, z₂, z₃, hLtTwoPowSelf, hPowIdentity_23, hPowIdentity_26⟩ :=
    IsAlgClosedValuationPrimesCondition.submoduleConditionIffSubmodule (n := Fin (8 * topologicalKrullDimUnbotD A)) k
    (Fintype.equivOfCardEq (by simp))
  obtain ⟨N, Q, p₁, p₂, p₃⟩ :=
    IsAlgClosedValuationPrimesCondition.matrixFromCols_6 k z.sg z₂ z₃ hPowIdentity_23 hLtTwoPowSelf hPowIdentity_26 (U := U) (t := t) (u := u)
    ⟨x.1, x.2, x.3, x.4⟩
  have : DiscreteTopology u.ker :=
    (explicitBoundsAbelianVariety_3 K (IsAlgClosedValuationPrimesCondition.grpProper A) U t _ u ⟨x.1, x.2, x.3, x.4⟩).1
  have logLeFinrank : Countable u.ker := TopologicalSpace.separableSpace_iff_countable.1 inferInstance
  have algebraMapEqA : Q * N = 1 := mulEqOne_41 (Λ := u.ker) logLeFinrank fun v =>
    (u.map_sub _ _).trans (sub_eq_zero.2 (p₁ v))
  refine ⟨W, ⟨z.sg, N, Q, algebraMapEqA, fun _ ⟨m, o⟩ => o ▸ p₂ m,
    fun v => (p₃ v).trans (exists_congr fun _ => eq_comm)⟩, fun M c M₀ h8Impl hc hM => ?_, fun P hP =>
      ?_⟩
  · obtain ⟨S, out, size⟩ := unionEqNumberField K n
    obtain ⟨L, _, y, e, deg, metricStrictBound⟩ :=
      grpProperLift (hb.trans hc) (hA.trans hc) M₀ hM h8Impl
      (fun w hw γ i => i.elim fun E _ => good w E (out w hw E) γ i) z (by omega) one_ne_zero (by
        omega)
      fun γ a b => z₁ γ ⟨b, a⟩
    exact ⟨L, inferInstance, y, e, deg, metricStrictBound.trans (dLeFactorial hK size).2⟩
  obtain ⟨φ', z', natDegreeEqQ⟩ := existsSubfieldMatrix z
  have honeImpl : ε (1 / 8) ^ 16 = 1 := e.injective (by
    rw [map_pow, hε, map_one, expInProof_3, ← Complex.exp_nat_mul, ← Complex.exp_two_pi_mul_I]
    congr 1
    push_cast
    ring)
  obtain ⟨K₁, _, le₁, hζ, logInProof_16, hSpecMapEqCover_2⟩ := BotLtDvdMulTheory.zIdentity_5 (K := K) (by norm_num) honeImpl
  have h8Impl : (8 : ℕ) ≠ 0 := by norm_num
  have h32 : (32 : ℕ) ≠ 0 := by norm_num
  have fin := nsmulAddMonoidHomInProof_2 explicitBoundsAbelianVariety
    (IsAlgClosedValuationPrimesCondition.grpProper A) h8Impl
  obtain ⟨K₂, _, le₂, logSubmatrixDet, hSpecMapEqCover⟩ := BotLtDvdMulTheory.yIdentity_2
    ((DistribMulAction.toAddMonoidEnd (algebraicClosureInProof_2 K) (AlgebraMapCarrier (IsAlgClosedValuationPrimesCondition.grpProper A))).comp
      (restrictImpl le₁)) fin
    ((explicitBoundsAbelianVariety _ (IsAlgClosedValuationPrimesCondition.grpProper A) _ h8Impl).2.le.trans
      (Nat.pow_le_pow_right h8Impl.bot_lt (Nat.mul_le_mul_left 2 hA)))
    ((pIdentity_5 fin).imp fun S k γ => k (restrictImpl le₁ γ))
  obtain ⟨Y, mvPowerSeriesPderiv, hY⟩ := existsPrimeRestrict z' (le₁.trans le₂) fun γ =>
    natDegreeEqQ _ (z₁ _ ⟨(hSpecMapEqCover (restrictImpl le₂ γ)).1 γ.2, γ.2 _ (le₂ hζ)⟩)
  obtain ⟨L, _, hToNNRealIdentity, hYIdentityPowLePowRight, hFixingSubgroupEqIntermediateField_2⟩ :=
    BotLtDvdMulTheory.yIdentity_2 Y.Φ (submoduleLePow_8 h32).1
    ((submoduleLePow_8 h32).2.trans
    (Nat.pow_le_pow_right h32.bot_lt (show _ ≤ 2 * (32 * b) by omega))) (Y.avImpl.cont _ h32)
  have deg : finrank ℚ L ≤ factorialInProof_21 b := (hYIdentityPowLePowRight.trans (Nat.mul_le_mul_left _ (logSubmatrixDet.trans
    (Nat.mul_le_mul_left _ (logInProof_16.trans (Nat.mul_le_mul_right _ hb)))))).trans le_self_add
  have factorialBound : 32 * b + 2 ≤ factorialInProof_21 b := le_add_self
  have mulEqIsOfFinOrder {w : PlaceImpl K} (E : SubalgebraValuationCondition w) (lt : n < E.p) {γ : algebraicClosureInProof_2 K}
    (h : ExplicitBoundsCondition_4 E.e 1 γ.1) (a : ℕ) (R : AlgebraMapCarrier (IsAlgClosedValuationPrimesCondition.grpProper A))
      (c : ¬ E.p ∣ a) : a • R = 0 → γ • R = R :=
        good w ⟨E.p, E.e, E.above⟩ lt γ ⟨⟨E.p, E.e, E.above⟩, h⟩ a R
    fun d => c (Int.natCast_dvd_natCast.1 ((E.iffAboveAlgebraicClosure _).1 d))
  obtain ⟨S, s₁, s₂⟩ := unionEqNumberField K n
  have metricStrictBound := logLeTowerConst_2 deg S fun w hw hf γ ⟨F, h⟩ => by
    let E : SubalgebraValuationCondition w := ⟨F.p, F.e, F.above⟩
    have odd (j : ℕ) : ¬ E.p ∣ 2 ^ j :=
      fun c => hf ((E.iffAboveAlgebraicClosure _).2 (Int.natCast_dvd_natCast.2
      ((E.prime.out.dvd_of_dvd_pow c).trans (Nat.dvd_factorial two_pos (by omega)))))
    have h₁ := hSpecMapEqCover_2 γ (zIdentity_23 E (fun d =>
      odd 4 (Int.natCast_dvd_natCast.1 ((E.iffAboveAlgebraicClosure _).1 d))) h honeImpl)
    have h₂ := (hSpecMapEqCover ⟨γ.1, h₁⟩).2 fun R => mulEqIsOfFinOrder E (s₁ w hw F) h _ R (odd 3)
    exact (hFixingSubgroupEqIntermediateField_2 ⟨γ.1, h₂⟩).2 (hY ⟨γ.1, h₂⟩ _ E.prime.out (mulEqIsOfFinOrder E (s₁ w hw F) h) _ (odd 5))
  exact mvPowerSeriesPderiv ▸ existsInjLab Y hToNNRealIdentity (fun γ => (hFixingSubgroupEqIntermediateField_2 (restrictImpl hToNNRealIdentity γ)).1 γ.2)
    ⟨le_add_right (le_add_right deg),
    le_add_left (natAbsLeFactorial hK s₂ metricStrictBound)⟩ (le_trans (by omega) factorialBound) deg (fun w E γ lt h =>
      hY (restrictImpl hToNNRealIdentity γ) _ E.prime.out
        (mulEqIsOfFinOrder (w := PlaceImpl.heightOneSpectrum_5 (E.e.comp (algebraMap K algebraicClosureInProof))) ⟨E.p, E.e, fun _ =>
        Iff.rfl⟩
        (lt_of_le_of_lt (le_add_right le_add_self) lt) h)) hP

end

open Matrix NumberField Module

theorem finrankIdentity_13 {a n b M : ℕ} (hM : M ≠ 0) (h8Impl : 8 ∣ M) (hn : a ≤ b) (hb : M ≤ b) :
    NumberFieldDimCondition_5 a n fun {g} Λ => ∀ (W : Matrix (Fin g) (Fin g) ℂ) (T : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g →
      ℂ)),
      IsSymmPosDefCondition W → (∀ z, z ∈ addSubgroupInProof_3 W ↔ T z ∈ Λ) →
        ∃ (L : intermediateFieldAlgebraicClosure_2) (_ : NumberField L) (z : MatrixRootIntermediateFieldData g M L), z.Ω = W ∧
        finrank ℚ L ≤ BotLtDvdMulTheory.factorialInProof_4 b ∧
          Real.log |(discr L : ℝ)| ≤ (BotLtDvdMulTheory.towerConstImpl (BotLtDvdMulTheory.factorialInProof_4 b) *
            (n * n.factorial + n + 1) : ℕ) := by
  rintro K _ A σ U t u ha hA hK good x W T hW weierstrassPIdentity
  obtain ⟨S, out, size⟩ := unionEqNumberField K n
  obtain ⟨e, ε, _, _, X, ρ, k, rfl, -, q⟩ :=
    IsAlgClosedValuationPrimesCondition.inlInrDet_2 (A := IsAlgClosedValuationPrimesCondition.grpProper A) (g := topologicalKrullDimUnbotD A)
    (u := u)
    (N := LinearMap.toMatrix' T.toLinearMap) rfl ⟨x.1, x.2, x.3, x.4⟩ hW
    (by rw [LinearMap.det_toMatrix']; exact T.isUnit_det'.ne_zero) one_ne_zero
    (fun z o => ((weierstrassPIdentity z).2 (by rwa [LinearMap.toMatrix'_mulVec] at o)).imp fun _ => Eq.symm)
    fun a => by rw [one_smul, LinearMap.toMatrix'_mulVec]; exact (weierstrassPIdentity _).1 ⟨a, rfl⟩
  obtain ⟨L, _, y, e, deg, metricStrictBound⟩ :=
    grpProperLift (ha.trans hn) (hA.trans hn) hM hb h8Impl
    (fun w hw γ i => i.elim fun E _ => good w E (out w hw E) γ i)
      (k.minpolyIdentityLinearMapGt one_ne_zero q) (by omega) one_ne_zero
    (by omega) fun _ => k.submoduleConditionGt_2 one_ne_zero q
  exact ⟨L, inferInstance, y, e, deg, metricStrictBound.trans (dLeFactorial hK size).2⟩

theorem NumberFieldLogHeightCondition_4.heightLeFinrank_3 {g M c D Y : ℕ} {C : ℕ → ℕ} (h : NumberFieldLogHeightCondition_4 g M C) {L : intermediateFieldAlgebraicClosure_2}
    [NumberField L]
    (z : MatrixRootIntermediateFieldData g M L) (hc : C (finrank ℚ L) ≤ c) (metricStrictBound : Real.log |(discr L : ℝ)| ≤ Y) :
    Height.logHeight z.y ≤ (c * (1 + Y) + D : ℕ) := by
  have : 0 ≤ Real.log |(discr L : ℝ)| := (Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm
  push_cast
  refine (h L z).trans (le_add_of_le_of_nonneg ?_ D.cast_nonneg)
  gcongr

end ExplicitAbelianVarieties

end
