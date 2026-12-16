import P.PadicFrobeniusMethod.FrobeniusLiftConnections.SubmoduleConditionCondition
import P.PadicFrobeniusMethod.WeightSupportedMatrices.YToLoc
import P.PadicFrobeniusMethod.WeightSupportedMatrices.SpanSingletonLeSpanSingletonX
import P.PadicFrobeniusMethod.TorusFrobeniusComparison.Module

set_option autoImplicit false
noncomputable section
namespace PureShimura.FrobeniusDivisibility
open Matrix PureShimura.PadicFrobenius PureShimura.PadicFrobenius.FrobeniusMatrices PureShimura.PadicFrobenius.K PureShimura.PadicFrobenius.A PureShimura.PadicFrobenius.submoduleInProof_18
open matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero idealEqFinrank)
open SubgroupZModCondition (isAlgebraicIff)
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {p d : ℕ} {α β : FlipCondition D.n ℚ} {σ : ℂ ≃+* ℂ} {y y' : MatrixMvPolynomialCondition D.n ℝ} {u : ℕ → FlipCondition D.n ℤ}

theorem evalEqZero_2 (auImpl : ChevalleyGroups.SubfieldCountableCondition) : SubalgebraForAllDataCondition_2 := fun _ _ H s => (matrixValuationSubring auImpl s).elim fun c g => ⟨c + 1, c.succ_pos, fun _ R k k' _ _ _ _ x x' a u h => by
  replace u : IsUnit (c.factorial : R) := isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.factorial_dvd_factorial c.le_succ)) u
  have key : ∀ (k : Type) [Field k] (x : R →+* k), a.map x ∈ ChevalleyGroups.G H ⊤ ⊤ ↔ a.map (algebraMap R (FractionRing R)) ∈ ChevalleyGroups.G H ⊤ ⊤ :=
    fun k _ x => by
      have := RingHom.ker_isPrime x
      let L := Localization.AtPrime (RingHom.ker x)
      have u' : IsUnit (c.factorial : L) := map_natCast (algebraMap R L) _ ▸ u.map _
      have t : ∀ (k : Type) [Field k] (z : R →+* k), (∀ s : (RingHom.ker x).primeCompl, IsUnit (z s)) →
          (a.map z ∈ ChevalleyGroups.G H ⊤ ⊤ ↔ a.map (algebraMap R L) ∈ ChevalleyGroups.G H ⊤ ⊤) := fun k _ z i => by
        rw [← IsLocalization.lift_comp (S := L) i]
        exact ⟨g.desc (IsLocalization.lift i) u' (aevalIdentity_7 (Λ := ⊤) ⟨h, fun _ _ _ => trivial⟩ (algebraMap R L)),
          ChevalleyGroups.mapMatrixMemTop (IsLocalization.lift i) (g.two u')⟩
      exact (t k x fun s => Ne.isUnit s.2).trans (t _ _ fun s => Ne.isUnit ((map_ne_zero_iff _ (IsFractionRing.injective R _)).2
        (ne_zero_of_map (f := x) s.2))).symm
  exact fun m => (key k' x').2 ((key k x).1 m)⟩
theorem adjoinEqTop (matrixMvPolynomial : ChevalleyGroups.MorGtSubringCondition) (arithmeticActionIdentity_3 : SubLieCondition) (topEquivFin : IntegralBoundCenCondition) : BallAlgebraicIndependentCondition := fun D s _ H p _ _ _ _ e σ hp h3 h q ⟨f1, f2, _⟩ => by
  have := Fact.mk hp
  obtain ⟨S, s1, -⟩ := B.bijectiveKer (L.detNeZero D.mem) (e ▸ σ.isKillingDistinct) f1 f2
  exact (B.mulIdentity_110 s1 f2 (B.submoduleIff_12.1 (B.kMemSubmonoid h3 matrixMvPolynomial arithmeticActionIdentity_3 (matrixMemExistsSingle h q)))).imp fun _ v => ⟨B.addBound_29 topEquivFin σ (e ▸ v.1), v.2⟩
theorem isLocalizationExistInteger_2 (h : ∀ A, (∀ y ∈ D.X, AdelicGaloisAction.HdImpl D y (zeroLocusGt A)) → α *ᵥ zeroLocusGt A = zeroLocusGt A) : artinLSeriesFilter D α := fun a t => by
  obtain ⟨b, e⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) a
  choose A e using e
  have e' : zeroLocusGt A = (b.1 : ℚ) • a := funext fun i => (e i).trans (zsmul_eq_mul _ _)
  have := h A fun y m => by
    rw [AdelicGaloisAction.HdImpl, e', show isAdicCompleteIdeal ((b.1 : ℚ) • a) = (b.1 : ℝ) • isAdicCompleteIdeal a from funext fun i => by simp [isAdicCompleteIdeal], mulVec_smul, t y m, smul_zero]
  rw [e', mulVec_smul] at this
  exact smul_right_injective _ (Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero b.2)) this
theorem subalgebraIdentity_2 {γ : memPts D.n} (g : γ ∈ D.subMembership 3) (h : y ∈ D.X) : C.SrcTgtCoreConditionToRData (.refl ℂ) y (arithmeticAction γ y) fun _ => γ.1 :=
  (C.one y h _ _).2 ⟨γ, g, rfl, fun _ _ _ _ => by simp⟩
theorem ofRealIdentity_13 : SubMembershipFrameCondition := fun D C => have X := mem_connectedComponentIn D.mem
  ⟨fun γ g => isLocalizationExistInteger_2 fun A t => funext fun i => ((Int.castRingHom ℚ).map_mulVec _ A i).symm.trans (congrArg Int.cast (sub_eq_zero.1
    (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (((C.wf _ _ _ _ (subalgebraIdentity_2 g X)).2.2.2.2 _ (Nat.succ_pos _) A).2 t i) (Nat.lt_succ_self _)))),
  fun s y E d d' α β f h h' t t' q => mulVec_injective (funext fun x => by
    by_contra n
    rw [← sub_eq_zero] at n
    set w := α *ᵥ x - β *ᵥ x with hw
    have m : ∀ α : FlipCondition D.n ℚ, Rat.castHom ℂ ∘ (α *ᵥ x) = idealEqFinrank α *ᵥ (Rat.castHom ℂ ∘ x) := fun α => (ringHomMapMulVecEq _ α x).symm
    have z : ∀ y ∈ D.X, AdelicGaloisAction.HdImpl D y w := fun y c => funext fun i => Complex.ofReal_injective (by
      have := congrFun ((f.2.2.1 (Rat.castHom ℂ ∘ (α *ᵥ x) - Rat.castHom ℂ ∘ (β *ᵥ x))).1 (by
        rw [m, m, mulVec_sub, mulVec_mulVec, mulVec_mulVec, show E * idealEqFinrank α = E * idealEqFinrank β from q, sub_self]) y c) i
      simpa [Dt.ofRealIdentity_2, ad, mulVec, dotProduct, Matrix.sum_apply, comapIdentity, isAdicCompleteIdeal, w] using this)
    have k : ∀ {d α}, DenEqvCondition D D d α → artinLSeriesFilter D α → (α *ᵥ x) ⬝ᵥ isKillingDistinct D.L ℚ *ᵥ w = x ⬝ᵥ isKillingDistinct D.L ℚ *ᵥ w := fun {_ α} h t => by
      conv_lhs => rw [← t w z, ← vecMul_transpose α x, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, L.MvPolynomialIsHomogeneousCondition.isKillingDistinct h.2.1.1 (mulEqOne_3 h)]
    have o : w ⬝ᵥ isKillingDistinct D.L ℚ *ᵥ w = 0 := (sub_dotProduct _ _ _).trans (sub_eq_zero.2 ((k h t).trans (k h' t').symm))
    have := D.mem.2.dotProduct_mulVec_pos (x := isAdicCompleteIdeal w) fun c => n (funext fun i => Rat.cast_eq_zero.1 (congrFun c i))
    rw [neg_mulVec, ← mulVec_mulVec, add_mulVec, smul_mulVec, sq, ← mulVec_mulVec, z _ X, mulVec_zero, smul_zero, add_zero, one_mulVec,
      dotProduct_neg, neg_pos] at this
    exact this.ne (by simpa [mulVec, dotProduct, isKillingDistinct, isAdicCompleteIdeal] using congrArg (Rat.cast : ℚ → ℝ) o))⟩
theorem subMembershipArithmeticAction : ValuationSubringSubMembership := fun D C p v α y X γ g h σ y' u f m M j c => by
  have x : ∀ γ ∈ D.subMembership 3, ∀ y ∈ D.X, arithmeticAction γ y ∈ D.X := fun γ g y X => arithmeticActionMulIdentity γ y ▸ (subMembershipAddIff g).2.1.2 y X
  obtain ⟨γ₁, g₁, a, ⟨k, A, b⟩, o⟩ := h σ y' _ f (C.mul _ _ _ _ _ _ _ (subalgebraIdentity_2 (inv_mem g) (x γ g y X)) ((arithmeticActionIdentity_2 γ y).symm ▸ m)) M j c
  have e : ∀ U, isAlgebraicIff γ₁.1 * (α * isAlgebraicIff γ.1) - isAlgebraicIff U = (isAlgebraicIff γ₁.1 * α - isAlgebraicIff (U * γ⁻¹.1)) * isAlgebraicIff γ.1 := fun U => by
    rw [sub_mul, ← mulIdentity_7, Units.inv_mul_cancel_right, mul_assoc]
  refine ⟨γ₁, g₁, ((mulIdentity_6 α _ y).trans (congrArg _ (arithmeticActionMulIdentity γ y))).symm ▸ a, ⟨k, A * γ.1, (congrArg _ (e _)).trans ?_⟩, fun z i t => ?_⟩
  · exact (smul_mul_assoc _ _ _).symm.trans ((congrArg (· * _) b).trans ((smul_mul_assoc _ _ _).trans (congrArg _ (mulIdentity_7 _ _).symm)))
  · rw [show matrixInProof_3.isAlgebraicIff γ₁.1 * (α * matrixInProof_3.isAlgebraicIff γ.1) - matrixInProof_3.isAlgebraicIff (u _) = _ from e _, castEqMatrix, ← mulVec_mulVec]
    refine o _ (fun i' => show ∑ l, idealEqFinrank (isAlgebraicIff γ.1) i' l * z l ∈ v.V from sum_mem fun l _ => mul_mem (by simp [isAlgebraicIff]) (i l)) fun y X => ?_
    have := congrArg (· *ᵥ z) (B.mapMatrixInProof (Rat.castHom ℂ) (subMembershipAddIff g).2.1.1 (comapIdentity (arithmeticAction γ⁻¹ y)))
    simp only [← mulVec_mulVec, show ad D.L ℂ _ *ᵥ z = 0 from t _ (x _ (inv_mem g) y X), mulVec_zero] at this
    rw [← arithmeticActionIdentity_2 γ⁻¹ y, inv_inv, Dt.ofRealIdentity_2]
    refine (congrArg (ad D.L ℂ · *ᵥ _) (funext fun i => ?_)).trans this.symm
    simp [comapIdentity, arithmeticAction, algebraMapIffMul, mulVec, dotProduct]
variable [Fact p.Prime] (h3 : 3 < p)
include h3
omit h3 in
theorem existsSubfield_7 (m : C.SrcTgtCoreConditionToRData σ y y' u) : ∃ a : FlipCondition D.n (expAevalIdentity p), subfieldInProof_3 u a :=
  mvPolynomialIffHyperfilter mvPolynomialIsHomogeneous (fun M => matrixInProof_10 p (isAlgebraicIff (u M))) fun M M' c _ d => matrixInProof_338 ((C.wf _ _ _ _ m).2.2.2.1 M M' c d)
theorem subfieldMatrix_2 (m : C.SrcTgtCoreConditionToRData σ y y' u) (l : subfieldInProof_3 u (matrixInProof_10 p β)) : artinLSeriesFilter D β := isLocalizationExistInteger_2 fun A t => funext fun i =>
  have k : subfieldInProof_3 (fun _ => of fun i _ => A i) (matrixInProof_10 p (isAlgebraicIff (of fun i _ => A i))) := fun _ _ _ => expSym_3
  congrFun₂ (matrixIdentity_52 ((matrixIdentity_17 _ _).trans (aEqB_69 h3 (subfieldGtMul l k)
    (tendstoGtMatrix_14 k fun N n i _ => ((C.wf _ _ _ _ m).2.2.2.2 N n A).2 t i)))) i i
omit h3 in
theorem existsEqvOnePos (c : d.Coprime p) (l : subfieldInProof_3 u (matrixInProof_10 p β)) (h : ∃ A, isAlgebraicIff A = ((d * p * d : ℕ) : ℚ) • β) : ∃ A, isAlgebraicIff A = (p : ℚ) • β := by
  obtain ⟨k, A, e⟩ := eqvInProof_5 one_pos (l 1 one_pos (Nat.coprime_one_left p))
  obtain ⟨B, b⟩ := h
  obtain ⟨s, t, q⟩ := Nat.isCoprime_iff_coprime.2 ((c.mul_left c).pow_right k)
  refine ⟨s • B + (t * p) • ((p : ℤ) ^ k • u 1 - A), Matrix.ext fun i j => ?_⟩
  have e := congrFun₂ e i j
  have b := congrFun₂ b i j
  have q := congrArg (Int.cast : ℤ → ℚ) q
  simp only [isAlgebraicIff, map_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul] at e b ⊢
  push_cast at e b q ⊢
  linear_combination s * b + t * p * e + p * β i j * q
omit h3
omit [Fact p.Prime] in
theorem fixedFieldMemIcc (fn : YUCondition) : NumberFieldSubmoduleCondition := fun D C p v r m c 𝔱 δ σ u hp h3 s hd f fx mk => by
  have := Fact.mk hp
  have l : subfieldInProof_3 u (matrixInProof_10 p δ) := fun M M0 k => by
    obtain ⟨γ, g, a, b, -⟩ := s.idealIdentity_2.1 σ c u f mk M 0 k
    rw [fx] at a
    have t := expSym_7 (fun _ => matrixInProof_126 (u (3 * M))) (matrixInProof_200 (inv_mem (((s.towerImpl M 0 k).1 c c (matrixInProof_272 (powZeroInProof (matrixInProof_187 a)))).2 γ g a).1) hp)
    have t' := mulSubZeroLeOne (fun _ => matrixInProof_127 γ⁻¹) (matrixInProof_124 hp b)
    rw [← matrixIdentity_17, ← mul_assoc, ← show algebraMapIffMul _ = _ * matrixInProof_3.isAlgebraicIff _ from mulIdentity_35 _ γ, inv_mul_cancel, mulEqOne_14, one_mul] at t'
    rw [one_mul] at t
    exact expSym_2 (matrixInProof_338 ((C.wf _ _ _ _ mk).2.2.2.1 M (3 * M) (by omega) (Dvd.intro_left 3 rfl)))
      (monoOneDivisibility (Dvd.intro_left 3 rfl) (isSymmInProof (expSym_2 t' t)))
  refine ⟨subfieldMatrix_2 h3 mk l, fun d α k hk => ?_⟩
  obtain ⟨d0, -, h1, h2, h4, h5⟩ := addIff_2.1 hk
  obtain ⟨z, u', m', -⟩ := (C.ex 3 σ three_pos dvd_rfl (s.fix σ (.inl f)).1).1 _ (h1.2 c (C.wf _ _ _ _ mk).1)
  obtain ⟨a, l'⟩ := existsSubfield_7 (p := p) m'
  obtain ⟨α', g, t, rfl⟩ := fn D D C C σ α c c z u u' h1 mk m'
  obtain ⟨β', g', t', -⟩ := fn D D C C σ α⁻¹ _ _ c u' u h2 m' (show C.SrcTgtCoreConditionToRData σ (algebraicIndependentEqZero α⁻¹ (algebraicIndependentEqZero α c)) c u by
    rwa [← mulIdentity_6, mulEqOne_2 hk, adjoinIff])
  have q := matrixIdentity_451 h3 t l l'
  have i : β' * α' = 1 := matrixIdentity_52 (aEqB_35 h3 (matrixMemSubgroupZMod hd) (by
    rw [matrixIdentity_17, mul_assoc, q, ← mul_assoc, matrixIdentity_451 h3 t' l' l, mul_assoc, matrixEqOne_8 hk, matrixIdentity_22, mul_one, one_mul]))
  obtain rfl := inv_eq_left_inv i
  have hk' := addIff_2.2 ⟨d0, mul_eq_one_comm.1 i, g, g', denEqOne t mk h4, denEqOne t' m' h5⟩
  obtain rfl : matrixInProof_10 p (α' * δ * α⁻¹) = a := by rw [matrixIdentity_17, matrixIdentity_17, q, mul_assoc, matrixEqOne_13 hk, mul_one]
  have hb := mulApplyOfRealAdd (mulApplyOfRealAdd hk' hd) (addIff hk)
  obtain ⟨-, b1Impl, b2Impl, b3Impl, b4Impl, pointSubmoduleLePow⟩ := addIff_2.1 hb
  obtain ⟨w, toSubmoduleInProof_3, hw⟩ := C.inv _ _ _ _ m'
  obtain ⟨b, lb⟩ := existsSubfield_7 (p := p) toSubmoduleInProof_3
  obtain rfl : b = _ := (inv_eq_left_inv (aEqB_69 h3 (subfieldGtMul lb l') fun M M0 _ => by
    rw [← matrixIdentity_22, ← matrixEqOne_5]; exact matrixInProof_338 (hw M M0))).symm.trans (matrixIdentity_45 hb)
  have e : α' * δ * α⁻¹ * α = α' * δ := by rw [mul_assoc, mulEqOne_2 hk, mul_one]
  exact ⟨α', _, u', hk', m', t, e, ⟨addIff_2.2 ⟨hp.pos, b1Impl, b2Impl, b3Impl, existsEqvOnePos k l' b4Impl, existsEqvOnePos k lb pointSubmoduleLePow⟩, matrixEqOne_5 ▸ eqvInProof_5 three_pos
    (expSym_2 (isSymmInProof (l' 3 three_pos (c3Impl h3))) (matrixInProof_338 (C.wf _ _ _ _ m').2.2.1)), d, α, α', k, hk, hk', e⟩, subfieldMatrix_2 h3 m' l'⟩

end PureShimura.FrobeniusDivisibility
