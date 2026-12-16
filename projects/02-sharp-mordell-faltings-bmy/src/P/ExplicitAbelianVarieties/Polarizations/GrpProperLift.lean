import P.ExplicitAbelianVarieties.TorsionGaloisAction.PrimeAlgebraicNumbersCondition
import P.ExplicitAbelianVarieties.AbelianVarietyFoundations.LogLeTowerConst
import P.ExplicitAbelianVarieties.ThetaHeightBounds.Tangent

section

open ExplicitBounds.GroundNumberFieldCondition ExplicitBounds.ThetaFunctions
open Matrix Module
noncomputable section
namespace ExplicitBounds.AbelianVarietyImpl.IsAlgClosedValuationPrimesCondition

variable {K M L : intermediateFieldAlgebraicClosure_2} [NumberField K] [NumberField M] [NumberField L] {A : IrredInlCondition K}
    {e : algebraicClosureInProof →+* ℂ}
  {ε : ℚ → algebraicClosureInProof} {g l : ℕ} {X : AddMonoidEndSubmoduleAltData M e ε (Fin g)}
    {π : ExplicitBoundsCarrier (Fin g) →+ AlgebraMapCarrier A} {n ι : Type} [Fintype n]
  [DecidableEq n] [Fintype ι] {W : Matrix n n ℂ} {φ : ι → ExplicitBoundsCarrier n →ₗ[ℚ] ExplicitBoundsCarrier (Fin g)}

theorem MatrixIsoLowQuotientAddGroupData.cardIdentity (z : MatrixIsoLowQuotientAddGroupData X π W φ l) (le : K ≤ L) (f : ∀ γ : algebraicClosureInProof_2 L,
    SubmoduleCondition_41 ε π φ (restrictImpl le γ)) :
    ∃ Y : AddMonoidEndSubmoduleAltData L e ε n, Y.Ω = W ∧ (∀ γ (a a' : ExplicitBoundsCarrier n),
      (∀ i, restrictImpl le γ • π (φ i a) = π (φ i a')) → Y.Φ γ a = a') ∧
      ∀ m, PrimeAlgebraicNumbersCondition_2 (fun (γ : algebraicClosureInProof_2 K) (P : AlgebraMapCarrier A) => γ • P) m →
        PrimeAlgebraicNumbersCondition_2 (fun γ => Y.Φ γ) m := by
  classical
  obtain ⟨c, θ, minpolyIdentity, law⟩ := z.existsSubmoduleConditionSubmodule
  let w : algebraicClosureInProof_2 L →* AddMonoid.End (AlgebraMapCarrier A) :=
    (DistribMulAction.toAddMonoidEnd (algebraicClosureInProof_2 K) (AlgebraMapCarrier A)).comp (restrictImpl le)
  let ρ : ι → ExplicitBoundsCarrier n →+ AlgebraMapCarrier A := fun i => π.comp (φ i).toAddMonoidHom
  have t : ∀ γ a, ∃ a', ∀ i, w γ (ρ i a) = ρ i a' := fun γ a => by
    obtain ⟨N, inlInr_2, hN⟩ := mNeSubmodule a
    obtain ⟨U, -, u⟩ := law _ (f γ) N inlInr_2
    exact ⟨U a, u a hN⟩
  have low : ∀ a, (∀ i, ρ i a = 0) → a ∈ submoduleInProof_55 n := z.low
  have up : ∀ a ∈ submoduleInProof_55 n, ∀ i, l • ρ i a = 0 :=
    fun a ha i => (map_nsmul π _ _).symm.trans (z.up a ha i)
  obtain ⟨Φ, hΦ⟩ := existsAddMonoidEnd_2 w ρ (submoduleInProof_55 n) low t fun γ a ha => by
    obtain ⟨U, v, u⟩ := law _ (f γ) 1 one_ne_zero
    exact ⟨U a, v.1 a ha, u a (by rwa [one_smul])⟩
  obtain ⟨k, d, hd, natDegreeBound⟩ := coprimeDvdPow (r := 2) l z.iso.ne
  have fx : ∀ γ : algebraicClosureInProof_2 L, (∀ (j : ℕ) (P : AlgebraMapCarrier A), 2 ^ j • P = 0 →
    restrictImpl le γ • P = P) →
      ∀ j, ExplicitBoundsCondition_5 Φ γ (2 ^ j) := fun γ q j y hy => by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine sub_eq_zero.1 (xEqZero_16 (j := j) hd ?_ (by
      rw [smul_sub, ← map_nsmul, hy]; simp))
    rw [smul_sub, ← map_nsmul, ← QuotientAddGroup.mk_nsmul, sub_eq_zero]
    refine hΦ γ _ _ fun i => q (k + j) _ ?_
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hy
    obtain ⟨s, hs⟩ := natDegreeBound
    have := up _ hy i
    rw [map_nsmul] at this
    rw [map_nsmul, smul_smul, pow_add, mul_right_comm, mul_comm _ d, hs, mul_comm l, mul_smul,
      mul_smul, this, smul_zero]
  have avImpl : AlgebraicClosureAddMonoidEndConstr ε θ Φ := by
    refine leftNeZeroOfMulInjective_2 minpolyIdentity ⟨fun γ N inlInr_2 => ?_, fun N inlInr_2 => ?_⟩ ?_
    · obtain ⟨U, v, u⟩ := law _ (f γ) N inlInr_2
      exact ⟨U, v, fun a ha => hΦ γ _ _ (u a ha)⟩
    · choose S hS using fun x : FactorialCarrier n N × ι =>
        pIdentity_7 (ρ x.2 (explicitBounds_9 x.1))
      refine ⟨Finset.univ.biUnion S, fun γ q y hy => ?_⟩
      obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hy
      obtain ⟨b, hb⟩ := subMemSubmodule_3 inlInr_2 hy
      rw [QuotientAddGroup.eq_iff_sub_mem.2 hb]
      exact hΦ γ _ _ fun i => hS (b, i) (restrictImpl le γ) fun x hx =>
        q x (Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, hx⟩)
    · exact z.factorialBoundIdentity.pIdentity_20.imp fun m hm γ i => fx γ (hm _ i)
  refine ⟨⟨θ, Φ, W, c, avImpl, minpolyIdentity⟩, rfl, hΦ, fun m u p _ i γ lt fr N y nd hy => ?_⟩
  have pp : p.Prime := Fact.out
  obtain ⟨s, l', q, e₁⟩ := Nat.exists_eq_pow_mul_and_not_dvd z.iso.ne p pp.ne_one
  obtain ⟨x, v, e₂⟩ := Nat.isCoprime_iff_coprime.2 ((pp.coprime_iff_not_dvd.2 nd).pow_left s)
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
  have e₃ : (a : ExplicitBoundsCarrier n ⧸ submoduleInProof_55 n) = x • (p ^ s • a : ExplicitBoundsCarrier n) := by
    rw [QuotientAddGroup.mk_nsmul, ← add_zero (x • _), ← smul_zero v, ← hy, ← natCast_zsmul,
      ← natCast_zsmul, smul_smul, smul_smul, ← add_smul, e₂, one_smul]
  change Φ γ _ = _
  rw [e₃, map_zsmul]
  refine congrArg _ (hΦ γ _ _ fun j => u p i (restrictImpl le γ) lt fr (l' * N) _
    (fun r => (pp.dvd_mul.1 r).elim q nd) ?_)
  have := up _ ((QuotientAddGroup.eq_zero_iff (N • a)).1 hy) j
  rw [map_nsmul, smul_smul] at this
  rw [map_nsmul, smul_smul, mul_comm, ← mul_assoc, ← e₁, this]

end ExplicitBounds.AbelianVarietyImpl.IsAlgClosedValuationPrimesCondition

end

end

section

open ExplicitBounds.AbelianVarietyImpl ExplicitBounds.DimCondition ExplicitBounds.GroundNumberFieldCondition ExplicitBounds.ThetaFunctions
namespace ExplicitBounds.BotLtDvdMulTheory

open Matrix Module NumberField

theorem liftNumberField_2 {K M : intermediateFieldAlgebraicClosure_2} [NumberField K] [NumberField M]
    {A : OverSpecGrpData K} {n R : ℕ}
    (hK : finrank ℚ K ≤ n) (hA : topologicalKrullDimUnbotD A ≤ n) (hR : R ≠ 0) (idealAbsNorm_16 : R ≤ n) (hRDivisibility_2 : 8 ∣ R)
    {S : Finset (heightOneSpectrum_2 K)} (good : ∀ w ∉ S, RangePointsCondition A w) {e ε} {X : AddMonoidEndSubmoduleAltData M e ε
      (Fin (topologicalKrullDimUnbotD A))}
    {π} {g l m : ℕ} {ι : Type} [Fintype ι] {W : Matrix (Fin g) (Fin g) ℂ} {φ : ι → _}
    (z : IsAlgClosedValuationPrimesCondition.MatrixIsoLowQuotientAddGroupData (A := IsAlgClosedValuationPrimesCondition.grpProper A) X π W φ l) (hg : g ≤ 8 * n) (hm : m ≠ 0)
      (hmn : m ≤ n)
    (lift : ∀ γ : algebraicClosureInProof_2 K, γ.1 (ε (1 / 8)) = ε (1 / 8) →
      (∀ P : AlgebraMapCarrier (IsAlgClosedValuationPrimesCondition.grpProper A), (8 * m) • P = 0 → γ • P = P) →
        IsAlgClosedValuationPrimesCondition.SubmoduleCondition_41 ε π φ γ) :
    ∃ (L : intermediateFieldAlgebraicClosure_2) (_ : NumberField L) (y : ExplicitAbelianVarieties.MatrixRootIntermediateFieldData g R L), y.Ω = W ∧
      finrank ℚ L ≤ factorialInProof_4 n ∧
      K ≤ L ∧ ∀ w ∉ S, ¬ AsIdealCondition w (factorialInProof_4 n).factorial → ∀ γ, ExplicitBoundsDimConditionCondition_2 w γ → ∀ x ∈ L,
        γ.1 x = x := by
  have hε := X.minpolyIdentity.ex
  have hR' : (R : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hR
  have honeImpl : ε (1 / R ^ 2) ^ (2 * R ^ 2) = 1 := e.injective (by
    rw [map_pow, hε, map_one, expInProof_3, ← Complex.exp_nat_mul, ← Complex.exp_two_pi_mul_I]
    congr 1
    push_cast
    field_simp)
  have height : ε (1 / 8) = ε (1 / R ^ 2) ^ (R * (R / 8)) := e.injective (by
    rw [map_pow, hε, hε, expInProof_3, expInProof_3, ← Complex.exp_nat_mul, Nat.cast_mul,
      Nat.cast_div_charZero hRDivisibility_2]
    congr 1
    push_cast
    field_simp)
  have hN : 2 * R ^ 2 ≠ 0 := by positivity
  have hNBound_4 : 2 * R ^ 2 ≤ 2 * n ^ 2 := by gcongr
  obtain ⟨K₁, _, le₁, hζ, logInProof_16, hSpecMapEqCover_2⟩ := zIdentity_5 (K := K) hN honeImpl
  have h8Impl : 8 * m ≠ 0 := by omega
  have fin := nsmulAddMonoidHomInProof_2 explicitBoundsAbelianVariety
    (IsAlgClosedValuationPrimesCondition.grpProper A) h8Impl
  obtain ⟨K₂, _, le₂, logSubmatrixDet, hSpecMapEqCover⟩ := yIdentity_2
    ((DistribMulAction.toAddMonoidEnd (algebraicClosureInProof_2 K) (AlgebraMapCarrier (IsAlgClosedValuationPrimesCondition.grpProper A))).comp
      (restrictImpl le₁)) fin
    ((explicitBoundsAbelianVariety _ (IsAlgClosedValuationPrimesCondition.grpProper A) _ h8Impl).2.le.trans
      ((Nat.pow_le_pow_right h8Impl.bot_lt
      (Nat.mul_le_mul_left 2 hA)).trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left 8 hmn) _)))
    ((pIdentity_5 fin).imp fun S k γ => k (restrictImpl le₁ γ))
  obtain ⟨Y, rfl, hY⟩ := existsPrimeRestrict z (le₁.trans le₂) fun γ =>
    lift _ (γ.2 _ (le₂ (by rw [height]; exact pow_mem hζ _))) ((hSpecMapEqCover (restrictImpl le₂ γ)).1 γ.2)
  obtain ⟨L, _, hToNNRealIdentity, hYIdentityPowLePowRight, hFixingSubgroupEqIntermediateField_2⟩ :=
    yIdentity_2 Y.Φ (submoduleLePow_8 hN).1
    (((submoduleLePow_8 hN).2.trans (Nat.pow_le_pow_right hN.bot_lt
    (Nat.mul_le_mul_left 2 hg))).trans (Nat.pow_le_pow_left hNBound_4 _)) (Y.avImpl.cont _ hN)
  have mem (b : FactorialCarrier (Fin g) R) : Y.θ (explicitBounds_9 b) ∈ L :=
    zMemK_3 fun γ =>
    wittVectorSubmoduleMembershipEq Y.avImpl (g := restrictImpl hToNNRealIdentity γ) hR ((hFixingSubgroupEqIntermediateField_2 _).1 γ.2)
      (submoduleMembership_13 hR b)
  have deg : finrank ℚ L ≤ factorialInProof_4 n := (hYIdentityPowLePowRight.trans (Nat.mul_le_mul_left _ (logSubmatrixDet.trans
    (Nat.mul_le_mul_left _ (logInProof_16.trans (Nat.mul_le_mul hK hNBound_4)))))).trans (Nat.le_add_right _ n)
  have hn : n ≤ factorialInProof_4 n := Nat.le_add_left n _
  generalize factorialInProof_4 n = D at deg hn
  refine ⟨L, inferInstance, ⟨Y.Ω, e.comp (algebraMap _ _), fun b => ⟨_, mem b⟩, z.sg,
    ⟨⟨_, hToNNRealIdentity (le₂ hζ)⟩, (hε _).trans (by
      simp)⟩, Y.c, (algebraicClosureNeZero Y.minpolyIdentity 0).elim fun _ => left_ne_zero_of_mul,
    funext fun b => ?_⟩, rfl, deg,
    (le₁.trans le₂).trans hToNNRealIdentity, fun w hw hf γ h => ?_⟩
  · rw [ExplicitAbelianVarieties.intermediateFieldInProof_3, show explicitBounds_4 b = explicitBounds_6 (explicitBounds_9 b) by
      ext <;> simp [explicitBounds_4, explicitBounds_6, explicitBounds_9], Y.minpolyIdentity.polynomialMvPolynomial]
    rfl
  obtain ⟨F, h⟩ := h
  let E : SubalgebraValuationCondition w := ⟨F.p, F.e, F.above⟩
  have hp := E.prime.out
  have hbig {a : ℕ} (ha : a ≠ 0) (han : a ≤ n) : ¬ E.p ∣ a := fun c => hf ((E.iffAboveAlgebraicClosure _).2
    (Int.natCast_dvd_natCast.2 (c.trans (Nat.dvd_factorial ha.bot_lt (han.trans hn)))))
  have hValueEqZero_17 := hbig hR idealAbsNorm_16
  have coprimeCard : ¬ E.p ∣ 2 * R ^ 2 := fun c => hValueEqZero_17 ((hp.dvd_mul.1 c).elim
    (fun c => c.trans (.trans (by norm_num) hRDivisibility_2)) hp.dvd_of_dvd_pow)
  have hRangeNotMem {a : ℕ} (c : PrimeSubmoduleDepCondition_3 w a) : E.p ∣ a :=
    Int.natCast_dvd_natCast.1 ((E.iffAboveAlgebraicClosure _).1 c)
  have mulEqIsOfFinOrder (a : ℕ) (P : AlgebraMapCarrier (IsAlgClosedValuationPrimesCondition.grpProper A)) (c : ¬ E.p ∣ a) :
    a • P = 0 → (⟨γ.1, γ.2⟩ : algebraicClosureInProof_2 K) • P = P :=
    good w hw γ ⟨F, h⟩ a P (mt hRangeNotMem c)
  have h₁ := hSpecMapEqCover_2 γ (zIdentity_23 E (mt hRangeNotMem coprimeCard) h honeImpl)
  have h₂ := (hSpecMapEqCover ⟨γ.1, h₁⟩).2 fun P => mulEqIsOfFinOrder _ P fun c =>
    (hp.dvd_mul.1 c).elim (fun c => hValueEqZero_17 (c.trans hRDivisibility_2)) (hbig hm hmn)
  exact (hFixingSubgroupEqIntermediateField_2 ⟨γ.1, h₂⟩).2 (hY ⟨γ.1, h₂⟩ _ hp mulEqIsOfFinOrder _ coprimeCard)

theorem grpProperLift {K M : intermediateFieldAlgebraicClosure_2} [NumberField K] [NumberField M]
    {A : OverSpecGrpData K} {n R : ℕ}
    (hK : finrank ℚ K ≤ n) (hA : topologicalKrullDimUnbotD A ≤ n) (hR : R ≠ 0) (idealAbsNorm_16 : R ≤ n) (hRDivisibility_2 : 8 ∣ R)
    {S : Finset (heightOneSpectrum_2 K)} (good : ∀ w ∉ S, RangePointsCondition A w) {e ε} {X : AddMonoidEndSubmoduleAltData M e ε
      (Fin (topologicalKrullDimUnbotD A))}
    {π} {g l m : ℕ} {ι : Type} [Fintype ι] {W : Matrix (Fin g) (Fin g) ℂ} {φ : ι → _}
    (z : IsAlgClosedValuationPrimesCondition.MatrixIsoLowQuotientAddGroupData (A := IsAlgClosedValuationPrimesCondition.grpProper A) X π W φ l) (hg : g ≤ 8 * n) (hm : m ≠ 0)
      (hmn : m ≤ n)
    (lift : ∀ γ : algebraicClosureInProof_2 K, γ.1 (ε (1 / 8)) = ε (1 / 8) →
      (∀ P : AlgebraMapCarrier (IsAlgClosedValuationPrimesCondition.grpProper A), (8 * m) • P = 0 → γ • P = P) →
        IsAlgClosedValuationPrimesCondition.SubmoduleCondition_41 ε π φ γ) :
    ∃ (L : intermediateFieldAlgebraicClosure_2) (_ : NumberField L) (y : ExplicitAbelianVarieties.MatrixRootIntermediateFieldData g R L), y.Ω = W ∧
      finrank ℚ L ≤ factorialInProof_4 n ∧
      Real.log |(discr L : ℝ)| ≤ towerConstImpl (factorialInProof_4 n) *
        (∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)| + 1) := by
  obtain ⟨L, _, y, h₁, h₂, -, h₃⟩ :=
    liftNumberField_2 hK hA hR idealAbsNorm_16 hRDivisibility_2 good z hg hm hmn lift
  exact ⟨L, _, y, h₁, h₂, logLeTowerConst_2 h₂ S h₃⟩

end ExplicitBounds.BotLtDvdMulTheory

end
