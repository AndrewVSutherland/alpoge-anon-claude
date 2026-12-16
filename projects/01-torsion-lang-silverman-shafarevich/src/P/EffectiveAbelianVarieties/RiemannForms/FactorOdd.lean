import P.EffectiveAbelianVarieties.RiemannForms.ComputableNumberFieldCondition2
import P.EffectiveAbelianVarieties.RiemannForms.Factorial2
import P.EffectiveAbelianVarieties.RiemannForms.ComputableFactorial2
import P.EffectiveAbelianVarieties.RiemannForms.CancelBlockDiagonal
import P.EffectiveAbelianVarieties.RiemannForms.SubringMatrixAddSubgroupConditionMono
import P.EffectiveAbelianVarieties.RiemannForms.ExistsIsIntegralFunctionField

namespace ExplicitAbelianVarieties

theorem NumberFieldExpCondition_3.mono {g H H' : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} (h : NumberFieldExpCondition_3 H Ω) (le : H ≤ H') : NumberFieldExpCondition_3 H' Ω :=
  have ⟨L, _, i, y, κ, e, d, k⟩ := h
  ⟨L, ‹_›, i, y, κ, e, d.trans le, k.trans (Nat.cast_le.2 le)⟩

section
open BotLtDvdMulTheory AlgebraicNumberSetting AllData ComplexTori.T ThetaCharacteristics.K ChartsAndUniformization subgroupInProof_3 Matrix Module ThetaConstants ThetaConstants.repEqZero NumberField

theorem existsInjLab {K L : snocLast} [NumberField K] [NumberField L] {e ε g D n} (Y : Ab K e ε (Fin g)) (le : K ≤ L)
    (fix : ∀ γ : DualCondition L, quotientAddGroupMkSurjective Y.Φ (AlgebraicNumberSetting.finrankBound le γ) 32) (hL : finrank ℚ L ≤ n ∧ (discr L).natAbs ≤ n) (hg : g ≤ D)
    (hD : finrank ℚ L ≤ D)
    (existsMvPolynomialTotalDegree : ∀ (w : MatrixSubmoduleArithmeticAction L) (E : RankMatrixCondition w) (γ : DualCondition L), n < E.p → SubalgebraMatrixCondition E.e 1 γ.1 → ∀ m, ¬ E.p ∣ m →
      quotientAddGroupMkSurjective Y.Φ (AlgebraicNumberSetting.finrankBound le γ) m) {P : ∀ {g}, AddSubgroup (Fin g → ℂ) → Prop} (hP : NumberFieldDimCondition_5 D n P) :
    ∃ Λ, P Λ ∧ AddSubgroupCondition_2 Λ (addSubgroupInProof_3 Y.Ω) := by
  obtain ⟨B, c, v, ρ, b₁, -, inj, b₂, b₃⟩ := lab_2.rangeIdentity_10 (Φ := Y.Φ.comp (AlgebraicNumberSetting.finrankBound le)) Y.minpolyIdentity fun γ a _ o => by
    obtain ⟨c, q⟩ := repEqZero.mulIdentity_133 Y (fix γ) o
    obtain ⟨s, -, hs⟩ := lab_2.mulAssocDotProductAddEq Y.minpolyIdentity a
    refine ⟨c, fun c0 => (lab_2.tor Y.minpolyIdentity).ne _ (hs.trans (smul_eq_zero_of_right _ (funext fun b => ?_))), funext q⟩
    have := q b
    rw [c0, zero_mul, map_eq_zero] at this
    exact (congrArg e this).trans e.map_zero
  obtain rfl : AllData.dim B = g := (b₁.dim (lab_2.tor Y.minpolyIdentity)).trans (by simp)
  obtain ⟨a⟩ := dimImp L B
  obtain ⟨r, hr⟩ := a.exp (e.comp (algebraMap L AlgebraicNumbers))
  obtain ⟨T, hT⟩ := b₁.exp (lab_2.tor Y.minpolyIdentity) hr
  refine ⟨r.ker, hP L ⟨B.X, B.grp, B.proper, B.integral⟩ _ a.U a.t r hD hg hL (fun w E lt γ ⟨F, h⟩ m R o y => ?_)
    ⟨hr.1, hr.2, hr.3, hr.4⟩, T.toLinearEquiv, fun y => ?_⟩
  · let F' : RankMatrixCondition w := ⟨F.p, F.e, F.above⟩
    have nd : ¬ F.p ∣ m := fun c => o ((F'.valuationIff_4 _).2 (Int.natCast_dvd_natCast.2 c))
    have eq : F.p = E.p := (Nat.prime_dvd_prime_iff_eq F.prime.out E.prime.out).1 (Int.natCast_dvd_natCast.1
      ((F'.valuationIff_4 _).1 ((RankMatrixCondition.valuationIff_4 ⟨E.p, E.e, E.above⟩ _).2 dvd_rfl)))
    obtain ⟨s, hs⟩ := b₂ R (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨m, Nat.pos_of_ne_zero fun c => nd (c ▸ dvd_zero _), y⟩)
    subst hs
    refine (b₃ γ s).symm.trans (congrArg ρ (existsMvPolynomialTotalDegree w F' γ (lt.trans_eq eq.symm) h _ nd s (inj ?_)))
    rw [map_nsmul, map_zero]
    exact y
  rw [AddMonoidHom.mem_ker, hT, ← AddMonoidHom.mem_ker, b₁.ker]
  exact ⟨fun ⟨m, o⟩ => ⟨(m ∘ .inl, m ∘ .inr), .trans (by simp [fromCols_mulVec, ThetaCharacteristics.K.mapsToIdentity]; rfl) o⟩,
    fun ⟨m, o⟩ => ⟨Sum.elim m.1 m.2, .trans (by simp [fromCols_mulVec, ThetaCharacteristics.K.mapsToIdentity]; rfl) o⟩⟩

def towerConstFactorial_2 (b n : ℕ) : ℕ := factorialInProof_21 b + n + 3 ^ (towerConstImpl (factorialInProof_21 b) * (n * n.factorial + n + 1))

theorem matrixNumberField (b n : ℕ) : NumberFieldDimCondition_5 b n fun {g} Λ => ∃ Ω : Matrix (Fin (8 * g)) _ ℂ, MatrixAddSubgroupCondition Λ Ω ∧
    (∀ M c, M ≠ 0 → 8 ∣ M → b ≤ c → M ≤ c → ∃ (L : snocLast) (_ : NumberField L) (z : MatrixRootIntermediateFieldData (8 * g) M L), z.Ω = Ω ∧
      finrank ℚ L ≤ factorialInProof_4 c ∧
        Real.log |(discr L : ℝ)| ≤ (towerConstImpl (factorialInProof_4 c) * (n * n.factorial + n + 1) : ℕ)) ∧
    ∀ P : ∀ {g}, AddSubgroup (Fin g → ℂ) → Prop, NumberFieldDimCondition_5 (factorialInProof_21 b) (towerConstFactorial_2 b n) P →
      ∃ Λ', P Λ' ∧ AddSubgroupCondition_2 Λ' (addSubgroupInProof_3 (matrixInProof_220 Ω)) := by
  intro K _ A σ U t u hb hA hK good x
  obtain ⟨e, rfl⟩ : ∃ e : AlgebraicNumbers →+* ℂ, e.comp (algebraMap K AlgebraicNumbers) = σ := by
    let _ := σ.toAlgebra
    have : Algebra.IsAlgebraic ℚ AlgebraicNumbers := AlgebraicClosure.isAlgebraic ℚ
    have : Algebra.IsAlgebraic K AlgebraicNumbers := .tower_top (K := ℚ) K
    exact ⟨_, (IsAlgClosed.lift : AlgebraicNumbers →ₐ[K] ℂ).comp_algebraMap⟩
  obtain ⟨ε, hε⟩ := ThetaConstants.K.algebraicNumbersIdentity_2 e
  obtain ⟨_, _, X, π, k⟩ := existsNumberField (g := GaloisIsCommMonObjOfIsProperOfTheory.dim A) (comapIffValuation A) hε rfl
  obtain ⟨W, φ, l, ψ, χ, z, z₁, z₂, z₃, hLtTwoPowSelf, hPowIdentity_23, hPowIdentity_26⟩ := aevalAevalEqEvalEval (n := Fin (8 * GaloisIsCommMonObjOfIsProperOfTheory.dim A)) k
    (Fintype.equivOfCardEq (by simp))
  obtain ⟨N, Q, p₁, p₂, p₃⟩ := matrixFromCols_3 k z.sg z₂ z₃ hPowIdentity_23 hLtTwoPowSelf hPowIdentity_26 (U := U) (t := t) (u := u)
    ⟨x.1, x.2, x.3, x.4⟩
  have : DiscreteTopology u.ker := (allData K (comapIffValuation A) U t _ u ⟨x.1, x.2, x.3, x.4⟩).1
  have logLeFinrank : Countable u.ker := TopologicalSpace.separableSpace_iff_countable.1 inferInstance
  have algebraMapEqA : Q * N = 1 := mulEqOne_41 (Λ := u.ker) logLeFinrank fun v =>
    (u.map_sub _ _).trans (sub_eq_zero.2 (p₁ v))
  refine ⟨W, ⟨z.sg, N, Q, algebraMapEqA, fun _ ⟨m, o⟩ => o ▸ p₂ m,
    fun v => (p₃ v).trans (exists_congr fun _ => eq_comm)⟩, fun M c M₀ h8Impl hc hM => ?_, fun P hP => ?_⟩
  · obtain ⟨S, out, size⟩ := unionEqNumberField K n
    obtain ⟨L, _, y, e, deg, metricStrictBound⟩ := liftNumberField (hb.trans hc) (hA.trans hc) M₀ hM h8Impl
      (fun w hw γ i => i.elim fun E _ => good w E (out w hw E) γ i) z (by omega) one_ne_zero (by omega)
      fun γ a b => z₁ γ ⟨b, a⟩
    exact ⟨L, inferInstance, y, e, deg, metricStrictBound.trans (dLeFactorial hK size).2⟩
  obtain ⟨φ', z', natDegreeEqQ⟩ := existsSubfieldMatrix z
  have honeImpl : ε (1 / 8) ^ 16 = 1 := e.injective (by
    rw [map_pow, hε, map_one, ex, ← Complex.exp_nat_mul, ← Complex.exp_two_pi_mul_I]
    congr 1
    push_cast
    ring)
  obtain ⟨K₁, _, le₁, hζ, logInProof_16, hSpecMapEqCover_2⟩ := zIdentity_5 (K := K) (by norm_num) honeImpl
  have h8Impl : (8 : ℕ) ≠ 0 := by norm_num
  have h32 : (32 : ℕ) ≠ 0 := by norm_num
  have fin := E3.nsmulAddMonoidHomInProof ChartsAndUniformization.finInf (comapIffValuation A) h8Impl
  obtain ⟨K₂, _, le₂, logSubmatrixDet, hSpecMapEqCover⟩ := yIdentity_2
    ((DistribMulAction.toAddMonoidEnd (DualCondition K) (AllData.MatrixMvPolynomialMatrixZeroLocus (comapIffValuation A))).comp (AlgebraicNumberSetting.finrankBound le₁)) fin
    ((ChartsAndUniformization.finInf _ (comapIffValuation A) _ h8Impl).2.le.trans (Nat.pow_le_pow_right h8Impl.bot_lt (Nat.mul_le_mul_left 2 hA)))
    ((E3.pIdentity_2 fin).imp fun S k γ => k (AlgebraicNumberSetting.finrankBound le₁ γ))
  obtain ⟨Y, mvPowerSeriesPderiv, hY⟩ := flatLeCard z' (le₁.trans le₂) fun γ =>
    natDegreeEqQ _ (z₁ _ ⟨(hSpecMapEqCover (AlgebraicNumberSetting.finrankBound le₂ γ)).1 γ.2, γ.2 _ (le₂ hζ)⟩)
  obtain ⟨L, _, hToNNRealIdentity, hYIdentityPowLePowRight, hFixingSubgroupEqIntermediateField_2⟩ := yIdentity_2 Y.Φ (submoduleLePow_4 h32).1 ((submoduleLePow_4 h32).2.trans
    (Nat.pow_le_pow_right h32.bot_lt (show _ ≤ 2 * (32 * b) by omega))) (Y.avImpl.cont _ h32)
  have deg : finrank ℚ L ≤ factorialInProof_21 b := (hYIdentityPowLePowRight.trans (Nat.mul_le_mul_left _ (logSubmatrixDet.trans
    (Nat.mul_le_mul_left _ (logInProof_16.trans (Nat.mul_le_mul_right _ hb)))))).trans le_self_add
  have factorialBound : 32 * b + 2 ≤ factorialInProof_21 b := le_add_self
  have mulEqIsOfFinOrder {w : MatrixSubmoduleArithmeticAction K} (E : RankMatrixCondition w) (lt : n < E.p) {γ : DualCondition K} (h : SubalgebraMatrixCondition E.e 1 γ.1) (a : ℕ) (R : AllData.MatrixMvPolynomialMatrixZeroLocus (comapIffValuation A))
      (c : ¬ E.p ∣ a) : a • R = 0 → γ • R = R := good w ⟨E.p, E.e, E.above⟩ lt γ ⟨⟨E.p, E.e, E.above⟩, h⟩ a R
    fun d => c (Int.natCast_dvd_natCast.1 ((E.valuationIff_4 _).1 d))
  obtain ⟨S, s₁, s₂⟩ := unionEqNumberField K n
  have metricStrictBound := logLeTowerConst deg S fun w hw hf γ ⟨F, h⟩ => by
    let E : RankMatrixCondition w := ⟨F.p, F.e, F.above⟩
    have odd (j : ℕ) : ¬ E.p ∣ 2 ^ j := fun c => hf ((E.valuationIff_4 _).2 (Int.natCast_dvd_natCast.2
      ((E.prime.out.dvd_of_dvd_pow c).trans (Nat.dvd_factorial two_pos (by omega)))))
    have h₁ := hSpecMapEqCover_2 γ (AlgebraicNumbersCondition.zIdentity_15 E (fun d => odd 4 (Int.natCast_dvd_natCast.1 ((E.valuationIff_4 _).1 d))) h honeImpl)
    have h₂ := (hSpecMapEqCover ⟨γ.1, h₁⟩).2 fun R => mulEqIsOfFinOrder E (s₁ w hw F) h _ R (odd 3)
    exact (hFixingSubgroupEqIntermediateField_2 ⟨γ.1, h₂⟩).2 (hY ⟨γ.1, h₂⟩ _ E.prime.out (mulEqIsOfFinOrder E (s₁ w hw F) h) _ (odd 5))
  exact mvPowerSeriesPderiv ▸ existsInjLab Y hToNNRealIdentity (fun γ => (hFixingSubgroupEqIntermediateField_2 (AlgebraicNumberSetting.finrankBound hToNNRealIdentity γ)).1 γ.2) ⟨le_add_right (le_add_right deg),
    le_add_left (natAbsLeFactorial hK s₂ metricStrictBound)⟩ (le_trans (by omega) factorialBound) deg (fun w E γ lt h =>
      hY (AlgebraicNumberSetting.finrankBound hToNNRealIdentity γ) _ E.prime.out (mulEqIsOfFinOrder (w := PadicAlgClNormedFieldTheory.isPrimeIffEval (E.e.comp (algebraMap K AlgebraicNumbers))) ⟨E.p, E.e, fun _ => Iff.rfl⟩
        (lt_of_le_of_lt (le_add_right le_add_self) lt) h)) hP

end

open Matrix NumberField Module BotLtDvdMulTheory AlgebraicNumberSetting ThetaConstants ThetaConstants.repEqZero subgroupInProof_3

theorem finrankIdentity_13 {a n b M : ℕ} (hM : M ≠ 0) (h8Impl : 8 ∣ M) (hn : a ≤ b) (hb : M ≤ b) :
    NumberFieldDimCondition_5 a n fun {g} Λ => ∀ (W : Matrix (Fin g) (Fin g) ℂ) (T : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ)),
      ThetaCharacteristics.K.subringMvPolynomial W → (∀ z, z ∈ addSubgroupInProof_3 W ↔ T z ∈ Λ) → ∃ (L : snocLast) (_ : NumberField L) (z : MatrixRootIntermediateFieldData g M L), z.Ω = W ∧
        finrank ℚ L ≤ factorialInProof_4 b ∧
          Real.log |(discr L : ℝ)| ≤ (towerConstImpl (factorialInProof_4 b) * (n * n.factorial + n + 1) : ℕ) := by
  rintro K _ A σ U t u ha hA hK good x W T hW weierstrassPIdentity
  obtain ⟨S, out, size⟩ := unionEqNumberField K n
  obtain ⟨e, ε, _, _, X, ρ, k, rfl, -, q⟩ := inlInrDet (A := comapIffValuation A) (g := GaloisIsCommMonObjOfIsProperOfTheory.dim A) (u := u)
    (N := LinearMap.toMatrix' T.toLinearMap) rfl ⟨x.1, x.2, x.3, x.4⟩ hW
    (by rw [LinearMap.det_toMatrix']; exact T.isUnit_det'.ne_zero) one_ne_zero
    (fun z o => ((weierstrassPIdentity z).2 (by rwa [LinearMap.toMatrix'_mulVec] at o)).imp fun _ => Eq.symm)
    fun a => by rw [one_smul, LinearMap.toMatrix'_mulVec]; exact (weierstrassPIdentity _).1 ⟨a, rfl⟩
  obtain ⟨L, _, y, e, deg, metricStrictBound⟩ := liftNumberField (ha.trans hn) (hA.trans hn) hM hb h8Impl
    (fun w hw γ i => i.elim fun E _ => good w E (out w hw E) γ i) (k.detNeAlgebraMap one_ne_zero q) (by omega) one_ne_zero
    (by omega) fun _ => k.natDegreeEqQ one_ne_zero q
  exact ⟨L, inferInstance, y, e, deg, metricStrictBound.trans (dLeFactorial hK size).2⟩

theorem NumberFieldLogHeightCondition_4.heightLeFinrank_3 {g M c D Y : ℕ} {C : ℕ → ℕ} (h : NumberFieldLogHeightCondition_4 g M C) {L : snocLast} [NumberField L]
    (z : MatrixRootIntermediateFieldData g M L) (hc : C (finrank ℚ L) ≤ c) (metricStrictBound : Real.log |(discr L : ℝ)| ≤ Y) :
    Height.logHeight z.y ≤ (c * (1 + Y) + D : ℕ) := by
  have : 0 ≤ Real.log |(discr L : ℝ)| := (Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm
  push_cast
  refine (h L z).trans (le_add_of_le_of_nonneg ?_ D.cast_nonneg)
  gcongr

theorem computableGtMatrix_3 {M : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (h : ComputableCondition_2 M C) (level : ∀ g, factorialInProof_6 g ∣ M g) (b : ℕ) :
    ∃ H : ℕ → ℕ, Computable H ∧ ∀ n, NumberFieldDimCondition_5 b n fun {g} Λ => ∃ (Ω : Matrix (Fin (8 * g)) _ ℂ) (j : _),
      MatrixAddSubgroupCondition Λ Ω ∧ NumberFieldExpCondition_3 (H n) Ω ∧ BijectiveCondition (matrixInProof_84 Ω) j ∧ SubringMatrixAddSubgroupCondition j (-J _ ℤ) (H n) := by
  obtain ⟨S, hS, s⟩ := existsIsIntegralFunctionField
  obtain ⟨m, hm⟩ := ((Set.finite_Iic (32 * b)).image M).bddAbove
  generalize hD : factorialInProof_4 (factorialInProof_21 b + m) = D
  obtain ⟨c, hc⟩ := (((Set.finite_Iic (32 * b)).prod (Set.finite_Iic D)).image fun x => C x.1 x.2).bddAbove
  obtain ⟨e, he⟩ := ((Set.finite_Iic (32 * b)).image fun g => M g ^ g * M g ^ g * (M g ^ g * M g ^ g)).bddAbove
  obtain ⟨W, hW, w⟩ : ∃ W : ℕ → ℕ, Computable W ∧ ∀ H, W H =
      ((flatMapComputableGt ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1)).map List.length).sum :=
    ⟨_, AlgebraicNumberSetting.affineHeightIdeal.computableGtSum (AlgebraicNumberSetting.affineHeightIdeal.map computableGtPow_2 (AlgebraicNumberSetting.affineHeightIdeal.computableGt_3 .snd)), fun _ => rfl⟩
  obtain ⟨Y, hY, y⟩ : ∃ Y : ℕ → ℕ, Computable Y ∧ ∀ n, Y n =
      towerConstImpl D * (towerConstFactorial_2 b n * (towerConstFactorial_2 b n).factorial + towerConstFactorial_2 b n + 1) := by
    have : Computable (towerConstFactorial_2 b) := by
      unfold towerConstFactorial_2
      generalize towerConstImpl _ = τ
      generalize factorialInProof_21 b = d
      fun_prop
    generalize towerConstImpl D = τ, towerConstFactorial_2 b = P at this ⊢
    exact ⟨fun n => τ * (P n * (P n).factorial + P n + 1), by fun_prop, fun _ => rfl⟩
  refine ⟨fun n => S ((W (3 ^ (c * (1 + Y n) + D)) + 1) ^ e + 16 * b) + 3 ^ (c * (1 + Y n) + D), by fun_prop,
    fun n K _ A σ U t u hb hA hK good x => ?_⟩
  have g₁ : 8 * GaloisIsCommMonObjOfIsProperOfTheory.dim A ≤ 32 * b := by omega
  have g₄ : 8 * GaloisIsCommMonObjOfIsProperOfTheory.dim A * 4 ≤ 32 * b := by omega
  obtain ⟨Ω, factor, own, k⟩ := matrixNumberField b n K A σ U t u hb hA hK good x
  obtain ⟨j, mapsToIdentity, pr⟩ := existsMatrixOfReal factor.1
  refine ⟨Ω, j, factor, ?_, mapsToIdentity, ?_⟩
  · obtain ⟨M₀, h8Impl, θ⟩ := h (8 * GaloisIsCommMonObjOfIsProperOfTheory.dim A)
    obtain ⟨L, _, z, rfl, deg, metricStrictBound⟩ := own _ (factorialInProof_21 b + m) M₀ h8Impl
      (le_add_right (le_add_left (by omega))) (le_add_left (hm ⟨_, g₁, rfl⟩))
    rw [hD] at deg metricStrictBound
    have le : n ≤ towerConstFactorial_2 b n := le_add_right le_add_self
    exact (z.ltPowSelf M₀ h8Impl (le_add_left deg) (θ.heightLeFinrank_3 z (hc ⟨(_, _), ⟨g₁, deg⟩, rfl⟩)
      (metricStrictBound.trans (Nat.cast_le.2 (by rw [y]; gcongr))))).mono le_add_self
  obtain ⟨M₀, h8Impl, θ⟩ := h (8 * GaloisIsCommMonObjOfIsProperOfTheory.dim A * 4)
  obtain ⟨Λ, p, T, hT⟩ := k _ (finrankIdentity_13 (b := factorialInProof_21 b + m) M₀ h8Impl le_self_add
    (le_add_left (hm ⟨_, g₄, rfl⟩)))
  refine (s _ j _ _ (le_add_left (by rw [Fintype.card_sum, Fintype.card_fin]; omega)) pr (mapsToIdentity.existsSubalgebraAlgebraicIndependent.formDet
    (H := 3 ^ (c * (1 + Y n) + D)) M₀ h8Impl (level _) (le_add_right ?_) fun V ⟨hV, N, hN, weierstrassPIdentity⟩ => ?_)).mono le_self_add
  · rw [sumInProof_5, ← w]
    exact (Nat.pow_le_pow_left (Nat.le_succ _) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (he ⟨_, g₄, rfl⟩))
  obtain ⟨L, _, z, rfl, deg, metricStrictBound⟩ := p V ((N.toLinearEquiv' (N.invertibleOfIsUnitDet hN.isUnit)).trans T.symm)
    hV fun z => by
      rw [weierstrassPIdentity, ← iffAddSubgroupMatrix, ← hT, LinearEquiv.trans_apply, T.apply_symm_apply]
      rfl
  rw [hD] at deg metricStrictBound
  rw [← y] at metricStrictBound
  exact ⟨L, ‹_›, z, rfl, (le_add_left deg).trans (Nat.lt_pow_self (by decide)).le,
    mulHeightLePow (θ.heightLeFinrank_3 z (hc ⟨(_, _), ⟨g₄, deg⟩, rfl⟩) metricStrictBound)⟩

theorem computableCondition_43 (f : ComputableAddSubgroupCondition_5) (q : ComputableNumberFieldCondition_8) {M : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (h : ComputableCondition_2 M C)
    (level : ∀ g, factorialInProof_6 g ∣ M g) : ComputableCondition_36 := fun b => by
  obtain ⟨F, hF, f⟩ := f
  obtain ⟨Q, hQ, q⟩ := q
  obtain ⟨S, hS, s⟩ := computableGtMatrix_3 h level b
  have := computableInProof_2
  obtain ⟨k, hk, e⟩ : ∃ k : ℕ → ℕ, Computable k ∧ ∀ n, F (S n + 16 * b) = k n := ⟨_, by fun_prop, fun _ => rfl⟩
  have hH : Computable fun n => Q (factorialTowerConst (b + 8 + (k n).factorial) + S n + (9 * b + (k n).factorial)) + k n := by
    fun_prop
  refine ⟨_, _, hH, computableGtPow_2.comp hH, fun n K _ A σ U t u hb hA hK good x => ?_⟩
  obtain ⟨W, j, factor, low, mapsToIdentity, span⟩ := s n K A σ U t u hb hA hK good x
  obtain ⟨Ω, N, mvPowerSeriesPderiv, hN, ker, exp, inside⟩ := f _ _ (S n + 16 * b) _ W j (by omega) factor mapsToIdentity (span.mono le_self_add)
  rw [e] at exp inside
  have k₀ := (k n).factorial_ne_zero
  obtain ⟨T, out, -⟩ := unionEqNumberField K n
  obtain ⟨_, ε, _, _, X, ρ, B, rfl, -, r⟩ := inlInrDet (A := comapIffValuation A) (g := GaloisIsCommMonObjOfIsProperOfTheory.dim A) (u := u) rfl
    ⟨x.1, x.2, x.3, x.4⟩ mvPowerSeriesPderiv hN k₀ (fun z o => (ker z o).imp fun _ => Eq.symm)
    fun m => (u.map_nsmul _ _).symm.trans (exp _ ⟨m, rfl⟩)
  obtain ⟨L, _, z, eq, deg, -⟩ := liftNumberField (n := b + 8 + (k n).factorial) (R := 8) (hb.trans (by omega))
    (by omega) (by decide) (by omega) dvd_rfl (fun w hw γ i => i.elim fun E _ => good w E (out w hw E) γ i) (B.detNeAlgebraMap k₀ r)
    (by omega) k₀ le_add_self fun _ => B.natDegreeEqQ k₀ r
  have low := (eq ▸ q _ _ _ (factorialTowerConst (b + 8 + (k n).factorial) + S n + (9 * b + (k n).factorial)) L z W
    (le_add_left (by omega)) k₀ (le_add_right (le_add_right (le_add_right deg))) factor.1
    (low.mono (le_add_right le_add_self)) (eq.symm ▸ inside) : NumberFieldExpCondition_3 _ X.Ω).mono (le_self_add (b := k n))
  refine ⟨_, N, mvPowerSeriesPderiv, hN, ker, fun v hvImpl => ?_, low, low.polynomialMvPolynomial_10⟩
  obtain ⟨a, ha⟩ := Nat.factorial_dvd_factorial (Nat.le_add_left (k n)
    (Q (factorialTowerConst (b + 8 + (k n).factorial) + S n + (9 * b + (k n).factorial))))
  rw [ha, mul_nsmul]
  exact nsmul_mem (exp v hvImpl) a

end ExplicitAbelianVarieties
