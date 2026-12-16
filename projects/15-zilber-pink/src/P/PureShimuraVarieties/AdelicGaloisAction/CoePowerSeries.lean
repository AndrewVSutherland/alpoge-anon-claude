import P.PadicFrobeniusMethod.WeightSupportedMatrices.AutVal
import P.PureShimuraVarieties.AdicGaloisImages.NoncommRingTwoSmul

set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section
namespace PureShimura.PadicPlaces.idealMvPolynomial_6
open Matrix MvPolynomial IntermediateField
open matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero EtaleCoordinates DomIsDomainIsUnitSubringData valuationSubringInProof DepTauCardDepData Lift)
attribute [local instance 10000] Ring.toIntAlgebra
variable {p : ℕ} [hp : Fact p.Prime] {u u' : mvPolynomialInProof_6 p} {w : valuationSubringInProof p} {D : Dt} {C : D.BaseBaseIsAlgebraicYData}

omit hp in
theorem isAlgebraicInProof_94 {R : Type} [CommRing R] (f : R →+* ℂ) {r : R} (h : IsAlgebraic ℤ r) : IsAlgebraic ℚ (f r) :=
  (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).1 (h.algHom f.toIntAlgHom)
theorem vMembership_29 {e : PowerSeries u.W →+* ℂ} {V : ValuationSubring ℂ} (h : ∀ f, e f ∈ V) (i : (p : ℂ)⁻¹ ∈ V) (q : ℚ) : (q : ℂ) ∈ V := by
  obtain ⟨n, t, ht⟩ := (PureShimura.SenOperators.G.irreducibleAssociated u).2 (x := (q.den : u.W)) (Nat.cast_ne_zero.2 q.den_nz)
  have a := congrArg (e.comp PowerSeries.C) ht
  rw [map_mul, map_pow, map_natCast, map_natCast] at a
  rw [Rat.cast_def, ← a, div_eq_mul_inv, mul_inv, ← _root_.inv_pow, ← map_units_inv]
  exact mul_mem (intCast_mem V _) (mul_mem (pow_mem i n) (h _))
theorem valuationSubringIffValuation {e : PowerSeries u.W →+* ℂ} (h : ∀ f, IsAlgebraic ℚ (e f) → e f = (PowerSeries.constantCoeff f : u.W).1) {s : ℂ →+* ℂ}
    (g : MvPolynomialAevalCondition_7 u e u' s) (f : ∀ a, IsAlgebraic ℚ a → s a = a) : UnivImageCondition u u' := by
  have k : ∀ b : ℤ_[p], IsAlgebraic ℚ (u.j b) → u'.j b = u.j b := fun b a => by
    have t := coeffEqSupport (isAdicCompleteIdeal_6 u') (jW u') (fun n => dvd_sub_comm.1 (Ideal.mem_span_singleton.1 (b.appr_spec n)))
      ((s.comp ((e.comp PowerSeries.C).comp (jW u))).codRestrict u'.W fun _ => (g _).1)
    have c : e (PowerSeries.C (jW u b)) = u.j b := (h _ (isAlgebraicInProof_94 (e.comp PowerSeries.C) ((isAlgebraic_algHom_iff u.W.subtype.toIntAlgHom
      Subtype.val_injective).1 ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 a)))).trans (by rw [PowerSeries.constantCoeff_C]; rfl)
    exact (congrArg Subtype.val t).symm.trans ((congrArg s c).trans (f _ a))
  intro b a
  rcases le_total ‖b‖ 1 with l | l
  · exact k ⟨b, l⟩ a
  · have := k ⟨b⁻¹, (norm_inv b).trans_le (inv_le_one_of_one_le₀ l)⟩ ((map_inv₀ u.j b).symm ▸ a.inv)
    exact inv_injective ((map_inv₀ _ b).symm.trans (this.trans (map_inv₀ _ b)))
def submoduleResidueField (D : Dt) (g : FlipCondition D.n ℤ_[p]) : Prop := ∀ j, ∃ γ ∈ D.subMembership 3, ∀ k k', (p : ℤ_[p]) ^ j ∣ g k k' - (γ.1 k k' : ℤ_[p])
omit hp in
theorem idealIdentity_122 {γ : memPts D.n} (h : γ ∈ D.subMembership 3) : L.MvPolynomialIsHomogeneousCondition D.L (L.idealIdentity ℂ γ) := by
  induction h using Subgroup.closure_induction with
  | mem γ h => exact L.idealIdentityIdentity_3 h.1
  | one => exact fun x => by rw [L.idealIdentityEqOne, one_mul, mul_one, one_mulVec]
  | mul a b _ _ s t => exact L.idealIdentityIdentity_2 (R := ℂ) a b ▸ s.mul t
  | inv a _ s => exact s.fderivIdentity (L.idealIdentityIdentity a).1
variable {S : mvPolynomialInProof_6 p → (valuationSubringArithmeticAction → FlipCondition D.n ℤ_[p]) → FlipCondition D.n ℂ} {Q : MvPolynomial (Fin D.n) ℚ}
theorem cjImpl (hS : MatrixMatrixCondition_2 S) (i : ∀ γ ∈ D.subMembership 3, subalgebraInProof Q (matrixInProof_3.isAlgebraicIff γ.1)) (q : ℚ_[p]) : ∃ P, ∀ (u : mvPolynomialInProof_6 p) g y θ, submoduleResidueField D g → Val C S u y θ →
    ∃ ρ, u.InlCondition ∅ ρ ∧ (∀ σ ∈ u.G ∅, ∃ a, intermediateFieldMatrix C σ y y a ∧ ∀ b, a * g = g * b → ρ σ = b) ∧ ev u.j P (S u ρ) = aeval θ Q - u.j q := by
  obtain ⟨P, hP⟩ := lam D.L.c (L.injectiveLieAlgebra (R := ℚ) D.mem) Q q
  refine ⟨P, fun u g y θ c ⟨_, ρ, m, r, e⟩ => ?_⟩
  have k := subringInProof_23 u.v.ν u.j (fun a => (u.hj a).2) D.L.c Q g fun k => let ⟨γ, h, d⟩ := c k; ⟨γ.1, fun x => ⟨idealIdentity_122 h x, by
    have := i γ h ℂ (algebraMap ℚ ℂ) x
    rwa [show (matrixInProof_3.isAlgebraicIff γ.1).map (algebraMap ℚ ℂ) = γ.1.map (Int.cast : ℤ → ℂ) by ext; simp] at this⟩, d⟩
  obtain ⟨g, rfl⟩ := (c 1).elim fun _ h => mvPolynomialIdentity h.2
  have r' : u.InlCondition ∅ fun σ => g⁻¹.1 * ρ σ * g.1 := ⟨r.1, by simp [r.2.1], fun σ a τ b => by simp [r.2.2.1 σ a τ b, mul_assoc],
    fun ε h => (r.2.2.2 _ (half_pos h)).imp fun b t => ⟨t.1, fun σ a f i i' => by
      have := small g⁻¹.1 g.1 (half_pos h).le (fun i j => (t.2 σ a f i j).le) i i'
      rw [mul_sub, sub_mul, mul_one, g.inv_mul] at this
      exact this.trans_lt (half_lt_self h)⟩⟩
  refine ⟨_, r', fun σ a => ⟨_, m σ a, fun b t => by rw [mul_assoc, t, g.inv_mul_cancel_left]⟩, hP u.j _ _ θ k
    ((g.isUnit.map PadicInt.Coe.ringHom.mapMatrix).map u.j.mapMatrix) ((hS.valuationIdentity_10 u ∅ _ ρ (evalEqFderivGt g.1) r' r fun σ _ => ?_).trans
      (congrArg (· * _) e))⟩
  refine (map_mul PadicInt.Coe.ringHom.mapMatrix _ _).symm.trans (.trans (congrArg _ ?_) (map_mul PadicInt.Coe.ringHom.mapMatrix _ _))
  rw [mul_assoc, g.mul_inv_cancel_left]
variable {s : DepTauCardDepData} {K : IntermediateField ℚ ℂ} {N : ℕ}
theorem mulIdentity_75 (linearMapMulRight : SubmoduleSubalgebraCondition_3) {g : DomIsDomainIsUnitSubringData C s K N} {x : g.R →+* ℂ} {y E} (o : g.subringInProof_3 x y E) (V : ValuationSubring ℂ) (m : ∀ r, x r ∈ V.toSubring)
    (t : V.toSubring →+* ℂ) (f : IsAlgebraicPrimeCondition t) (q : ∀ q : ℚ, (q : ℂ) ∈ V) : (∃ y' E', g.subringInProof_3 (t.comp (x.codRestrict _ m)) y' E') ∧
    ∀ y' E', g.subringInProof_3 (t.comp (x.codRestrict _ m)) y' E' → ∃ c : FlipCondition D.n ℤ_[p], submoduleResidueField D c ∧ ∀ (σ σ' : valuationSubringArithmeticAction) a a', (∀ z, σ z ∈ V ↔ z ∈ V) →
      (∀ z z' : V.toSubring, σ z = z' → σ' (t z) = t z') → intermediateFieldMatrix C σ y y a → intermediateFieldMatrix C σ' y' y' a' → a' * c = c * a :=
  ⟨(g.all _).2 fun a => (f ⟨_, m _⟩ (isAlgebraicInProof_94 (x.comp g.o) a.isIntegral.isAlgebraic)).trans ((g.all x).1 ⟨y, E, o⟩ a),
    fun y' _ o' => linearMapMulRight D C p V t y y' g.i (fun j => ⟨_, m (g.f j)⟩) f q (baseThreePosMem o).1 (baseThreePosMem o').1 fun j =>
      ⟨((g.fr _ _ _ o).2.2.1 j).symm, ((g.fr _ _ _ o').2.2.1 j).symm⟩⟩
variable {𝒢 : Set (DomIsDomainIsUnitSubringData C s K N)} {𝔱 : CoeffConstantZeroCondition D.n} {𝒜 : Set (EtaleCoordinates w C s 3)}
theorem InsertRangeCondition.constantCoeffEqAlgebraMap (A : InsertRangeCondition 𝒢 𝔱 𝒜) (finrankEqSubmodule : submoduleInProof_12 u w) (valuationEqMinpoly : PadicFrobenius.CoprimeSubalgebraConditionCondition) (adjoinEqIntermediateField : MatrixRangeCondition) (padDom : SubmoduleIsDomainCondition) (rep : PrimrecSubringCondition) (linearMapMulRight : SubmoduleSubalgebraCondition_3) (hS : MatrixMatrixCondition_2 S)
    (i : ∀ γ ∈ D.subMembership 3, subalgebraInProof Q (matrixInProof_3.isAlgebraicIff γ.1)) {α : ℤ_[p]} (X : EncArrTopEncData C S Q (u.j α)) {b} (hb : b ∈ 𝒜) {i₀ f₀} (c₀ : matrixInProof_3.OverSpecOpensData b i₀ f₀)
    {e O} (ar : MetricBallCondition u e O) {V : ValuationSubring ℂ} (l : O ≤ V.toSubring) {t : V.toSubring →+* ℂ} (finiteTypeEqSpec : IsAlgebraicPrimeCondition t)
    (mapMulMulNeZeroEq : ∀ f (a : V.toSubring), a.1 = e f → t a = (PowerSeries.constantCoeff f : u.W).1)
    (hV : ∀ a, a ∈ V ↔ ∃ b c : O, t (Subring.inclusion l c) ≠ 0 ∧ a * c = b) {q : ℚ_[p]}
    (hq : ∀ (u' : mvPolynomialInProof_6 p) s' (x : b.R →+* u'.W) q', MvPolynomialAevalCondition_7 u e u' s' → UnivImageCondition u u' → (∀ r, (p : u'.W) ∣ x r → (p : b.R) ∣ r) →
      subringInProof_34 C S Q u' (fun l => x (f₀ l)) q' → q' = u'.j q) {y θ} (isIntegralZMod : matrixInProof_3.MvPolynomialIsHomogeneousCondition_4 w C y) (v : Val C S u y θ) : aeval θ Q = u.j q := by
  obtain ⟨a, ha, g, -, j, x, E, inrLeValuation, o⟩ := A.ballContinuousAt y isIntegralZMod
  have algebraMapRatFunc : ∀ r, (x r : ℂ) ∈ u.W := fun r => (u.hW _).2 ⟨(X.axImpl u _).1 fun σ h => congrArg Subtype.val (DFunLike.congr_fun
    (A.aevalEqU ha inrLeValuation.isTranscendenceBasisEqTrdeg o (σ.restrict w.V w.V fun z => by rw [finrankEqSubmodule, finrankEqSubmodule, h.1]).toRingHom (fun z => (PadicPlaces.A.valuationStrictBound_2 finrankEqSubmodule).2 (by
      obtain ⟨c, m, n⟩ := u.existsMvPolynomialTotalDegree.2 z ((finrankEqSubmodule _).1 z.2)
      have := u.v.sumLeMul (z - c) (-σ (z - c))
      rw [AbsoluteValue.map_neg, h.1, max_self, map_sub, h.2.1 c m, neg_sub, sub_add_sub_cancel] at this
      exact this.trans_lt n)) fun l => Subtype.ext (h.2.1 _ ((congrArg (· ∈ u.K) ((inrLeValuation.isTranscendenceBasisEqTrdeg x y E o).2 l)).mpr (v.1.2.2 _ _)))) r), (finrankEqSubmodule _).1 (x r).2⟩
  obtain ⟨F, subfieldInProof_4, hF⟩ := (padDom p u w finrankEqSubmodule _ a.R a.t ⟨a.aevalMemSubmodule_2, a.tendstoGtCompletion⟩ (A.dom a ha) a.etaleLam).2 ((w.V.subtype.comp x).codRestrict u.W algebraMapRatFunc)
  have eVImpl : ∀ f, e f ∈ V.toSubring := fun f => l ((ar.int _).2 (isIntegral_algebraMap (x := (⟨_, f, rfl⟩ : e.range))))
  have singleIdentity : ∀ f, IsAlgebraic ℚ (e f) → e f = (PowerSeries.constantCoeff f : u.W).1 := fun f h =>
    (finiteTypeEqSpec ⟨_, eVImpl f⟩ h).symm.trans (mapMulMulNeZeroEq f _ rfl)
  have x0 : t.comp (((e.comp F).comp j).codRestrict _ fun _ => eVImpl _) = w.V.subtype.comp (x.comp j) := RingHom.ext fun r =>
    (mapMulMulNeZeroEq (F (j r)) _ rfl).trans (congrArg Subtype.val (DFunLike.congr_fun subfieldInProof_4 (j r)))
  obtain ⟨E₀, finiteIndexInProof_14⟩ := inrLeValuation x y E o
  obtain ⟨y₁, E₁, o₁⟩ := (g.all ((e.comp F).comp j)).2 fun c => (finiteTypeEqSpec ⟨_, eVImpl _⟩ (isAlgebraicInProof_94 (((e.comp F).comp j).comp g.o)
    c.isIntegral.isAlgebraic)).symm.trans ((DFunLike.congr_fun x0 (g.o c)).trans ((g.all _).1 ⟨y, E₀, finiteIndexInProof_14⟩ c))
  let 𝔽 : Subfield ℂ := ⨅ σ : starStarMulEq e, RingHom.eqLocusField σ.1.toRingHom (RingHom.id ℂ)
  have mF : ∀ z, z ∈ 𝔽 ↔ ∀ σ ∈ starStarMulEq e, σ z = z := fun z => Subfield.mem_iInf.trans Subtype.forall
  have iooCarrier : ∀ f, e f ∈ 𝔽 := fun f => (mF _).2 fun σ h => h f
  have sF : {σ : valuationSubringArithmeticAction | ∀ z ∈ 𝔽, σ z = z} = starStarMulEq e := Set.ext fun σ => ⟨fun h f => h _ (iooCarrier f), fun h z m => (mF z).1 m σ h⟩
  have ez : e (PowerSeries.C (jW u α)) = u.j α := (singleIdentity _ (isAlgebraicInProof_94 (e.comp PowerSeries.C) ((isAlgebraic_algHom_iff u.W.subtype.toIntAlgHom
      Subtype.val_injective).1 ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 X.al)))).trans (by rw [PowerSeries.constantCoeff_C]; rfl)
  obtain ⟨ρ, hMulEqOneLeMulOfOneLeOfOneLe_3, hSec_6⟩ := (rep D C p).2.2 𝔽 y₁ ⟨(baseThreePosMem o₁).1, X.subringInProof_18 _ (ez ▸ iooCarrier _), fun k k' => by
    have := (aevalIffEval_2 o₁).evalLePow k' k
    rw [rtImpl] at this
    rw [this]; exact div_mem (iooCarrier _) (iooCarrier _)⟩
  rw [sF] at hSec_6
  replace hMulEqOneLeMulOfOneLeOfOneLe_3 : ∀ σ ∈ starStarMulEq e, intermediateFieldMatrix C σ y₁ y₁ (ρ σ) := fun σ h => hMulEqOneLeMulOfOneLeOfOneLe_3 σ (sF.ge h)
  obtain ⟨P, hP⟩ := cjImpl (C := C) hS i q
  obtain ⟨c, cc, hc⟩ := (mulIdentity_75 (p := p) linearMapMulRight o₁ V (fun _ => eVImpl _) t finiteTypeEqSpec fun r => (hV r).2 ⟨r.num, r.den, by
    rw [map_natCast, map_natCast]; exact Nat.cast_ne_zero.2 r.den_nz, by
      rw [SubringClass.coe_natCast, SubringClass.coe_intCast]; exact_mod_cast r.mul_den_eq_num⟩).2 y E₀ (x0.symm ▸ finiteIndexInProof_14)
  obtain ⟨ρ₀, r₀, m₀, e₀⟩ := hP u c y θ cc v
  rw [← sub_eq_zero, ← e₀]
  refine hS.constantCoeffEqAlgebraMap u e O (t.comp (Subring.inclusion l)) ρ ρ₀ P ar ⟨hSec_6.1, hSec_6.2.1, fun ε h => (hSec_6.2.2 ε h).imp fun _ h => ⟨trivial, h.2⟩⟩
    (fun V' m pi σ h n => ?_) (fun f a h => mapMulMulNeZeroEq f _ h) r₀ (fun σ h σ' h' k => ?_) fun u' s' ρ' g' r' k' => ?_
  · obtain ⟨t', ft', z⟩ := adjoinEqIntermediateField.2.2.2 V' (vMembership_29 m pi)
    obtain ⟨⟨y', E', o'⟩, H⟩ := mulIdentity_75 (p := p) linearMapMulRight o₁ V' (fun _ => m _) t' ft' (vMembership_29 m pi)
    obtain ⟨c, cc, hc⟩ := H y' E' o'
    have := hc σ (RingEquiv.refl ℂ) _ 1 (adjoinLeSubmodule V' n) (fun a a' q => (sub_eq_zero.1 ((map_sub _ _ _).symm.trans ((z (a' - a)).2
      (by rw [AddSubgroupClass.coe_sub, ← q]; exact n _ a.2)))).symm) (hMulEqOneLeMulOfOneLeOfOneLe_3 σ h) ⟨fun _ => 1, (C.one y' (baseThreePosMem o').1 _ _).2
        ⟨1, one_mem _, by simp [arithmeticAction], fun _ _ _ _ => by simp⟩, fun _ k k' => by
          by_cases d : k = k' <;> simp [one_apply, d]⟩
    exact ((cc 1).elim fun _ h => mvPolynomialIdentity h.2).mul_left_cancel (by rw [← this, one_mul, mul_one])
  · obtain ⟨a', m', z⟩ := m₀ σ' h'
    have fx : ∀ a ∈ e.range, σ a = a := fun _ ⟨f, q⟩ => q ▸ h f
    obtain ⟨k1Impl, k2Impl⟩ := iffInjectiveMapZero_2 l t hV (fun a m => (ar.int _).2 (evalEqZero_7 _ fx ((ar.int _).1 m)))
      (fun a m => (ar.int _).2 (evalEqZero_7 _ (fun a m => σ.symm_apply_eq.2 (fx a m).symm) ((ar.int _).1 m))) k
    exact z _ (hc σ σ' _ _ k1Impl k2Impl (hMulEqOneLeMulOfOneLeOfOneLe_3 σ h) m')
  obtain ⟨τ, hτ⟩ := adjoinEqIntermediateField.2.2.1 s'
  obtain ⟨lamSubmodule, iso⟩ := (adjoinEqIntermediateField.2.1 p u').1 τ
  obtain ⟨s₂, rfl⟩ : ∃ s₂ : ℂ →+* ℂ, s' = τ.toRingHom.comp s₂ := ⟨τ.symm.toRingHom.comp s', RingHom.ext fun a => by simp⟩
  have f₂ : ∀ a, IsAlgebraic ℚ a → s₂ a = a := fun a h => τ.injective (hτ a h).symm
  have g₂ : MvPolynomialAevalCondition_7 u e lamSubmodule s₂ := fun f => by
    rw [lamSubmodule.hW, ← iso.1, ← iso.2, ← u'.hW]; exact g' f
  have elimMono := valuationSubringIffValuation singleIdentity g₂ f₂
  obtain ⟨w₂, p₂, -⟩ := (adjoinEqIntermediateField.2.1 p lamSubmodule).2
  obtain ⟨submoduleInProof_2⟩ := idealEquivResidueField p₂
  haveI := existsIntermediateFieldCountable w₂.V
  obtain ⟨x₂, i₂, q₂⟩ := A.valuationStrictBound ha valuationEqMinpoly hb inrLeValuation.isTranscendenceBasisEqTrdeg c₀ (isAdicCompleteIdeal_6 lamSubmodule) submoduleInProof_2 (((s₂.comp e).comp F).codRestrict lamSubmodule.W fun _ => (g₂ _).1)
    fun r d => hF r ((g₂ _).2.1 ((w1Impl lamSubmodule).1 d))
  obtain ⟨⟨y₂, E₂, o₂⟩, H⟩ := mulIdentity_75 (p := p) linearMapMulRight o₁ ⊤ (fun _ => trivial) (s₂.comp (Subring.subtype _)) (fun a => f₂ a) fun _ => trivial
  obtain ⟨c₂, hCoe, hc₂⟩ := H y₂ E₂ o₂
  have pt : Pt C y₂ fun l => x₂ (f₀ l) := (aevalIffEval_2 o₂).smImpl fun l => congrArg Subtype.val (q₂ l)
  obtain ⟨θ₂, v₂⟩ := X.val (u := lamSubmodule) (elimMono _ X.al ▸ (lamSubmodule.hj _).1) pt fun l => ((lamSubmodule.hW _).1 (x₂ _).2).1
  obtain ⟨ρ₂, r₂, m₂, e₂⟩ := hP lamSubmodule c₂ y₂ θ₂ hCoe v₂
  rw [hq lamSubmodule s₂ x₂ _ g₂ elimMono i₂ ⟨y₂, θ₂, pt, v₂, rfl⟩, sub_self] at e₂
  rw [hS.nat lamSubmodule u' τ.toRingHom ∅ ∅ ρ₂ ρ' iso.1 (fun a => (iso.2 a).2) r₂ r' fun σ₂ h₂ σ' h' k => ?_,
    ← show τ.toRingHom.comp lamSubmodule.j = u'.j from RingHom.ext fun b => PadicPlaces.A.subEqZeroEqZeroEq lamSubmodule u' τ.toRingHom iso.1 b]
  · exact (hom_eval₂ P lamSubmodule.j τ.toRingHom _).symm.trans ((congrArg _ e₂).trans (map_zero _))
  have fx : ∀ f, σ₂ (s₂ (e f)) = s₂ (e f) := fun f => h₂.2.1 _ ((lamSubmodule.hW _).1 (g₂ f).1).1
  obtain ⟨σ, hσ⟩ := transitionMapImpl s₂ e.range ar.alg σ₂ fun _ ⟨f, q⟩ => q ▸ fx f
  have h : σ ∈ starStarMulEq e := fun f => s₂.injective ((hσ _).trans (fx f))
  obtain ⟨a', m', z⟩ := m₂ σ₂ h₂
  exact (k' σ h σ' h' fun a a' q => k ⟨s₂ a, trivial⟩ ⟨s₂ a', trivial⟩ ((hσ a).symm.trans (congrArg s₂ q))).trans
    (z _ (hc₂ σ σ₂ _ _ (fun _ => Iff.rfl) (fun a a' q => (hσ a).symm.trans (congrArg s₂ q)) (hMulEqOneLeMulOfOneLeOfOneLe_3 σ h) m')).symm
omit hp in
theorem isIntegralToSubring (valuationEqMinpoly : PadicFrobenius.CoprimeSubalgebraConditionCondition) (aut : SiegelModularVarieties.F.SubfieldCountableCondition) (fn : YUCondition) (good : SpecialPointFrobenius.SubMembershipValuationCondition) (ballLtDim : PrimeMvPolynomialCondition_5) (adjoinEqIntermediateField : MatrixRangeCondition) (charZeroCharZeroOfInjectiveRingHom_2 : PowerSeriesSubringCondition) (uSInProof : UMvPolynomialCondition)
    (padDom : SubmoduleIsDomainCondition) (rep : PrimrecSubringCondition) (inr : SubmonoidInrGtCondition) (linearMapMulRight : SubmoduleSubalgebraCondition_3) (matrixEqExp : PtsCardCarrierCondition) (S : EvenAevalIdentityValuationData) (env : PadicFrobenius.TopSubgroupCondition S) : UniformBoundsGeneralPosition S := fun D selImpl => by
  obtain ⟨G, c, ζ, al, ev⟩ := env D selImpl
  obtain ⟨ad, cn, -⟩ := G.factorialBound
  have le : D.subDep D.y₀ ≤ G.𝔱 := sInf_le ad.2
  obtain ⟨k, ⟨-, fd, powMemAddSubmonoid, rk⟩, -⟩ := (good D (S.C D)).2 D.y₀ ⟨ad.1, Submodule.span_eq_bot.2 fun _ ⟨x, m, x', m', e⟩ =>
    e.trans ((cn x).1 (le m) x' (le m'))⟩
  haveI := G.addGtCard.2.2.2.fin.2.1
  haveI := adjoin.finiteDimensional al.isIntegral
  obtain ⟨z, z1Impl, z2Impl⟩ := PadicPlaces.A.monicEqAlgebraMap (k ⊔ (G.K₁ ⊔ ℚ⟮ζ⟯))
  refine ⟨c + 2, z, z1Impl, fun p hp u w AevalIffMatrixCondition Q y y' θ θ' hc cp hz finrankEqSubmodule hS hQ i i' v v' => ?_⟩
  have hK := fun a (h : a ∈ G.K₁ ⊔ ℚ⟮ζ⟯) => z2Impl u.j.fieldRange hz a ((le_sup_right : _ ≤ k ⊔ _) h)
  obtain ⟨e, e1, rfl⟩ := ev p u.v (by omega) cp (by
    obtain ⟨b, rfl⟩ := hK ζ ((le_sup_right : _ ≤ G.K₁ ⊔ _) (mem_adjoin_simple_self ℚ ζ))
    exact PadicPlaces.A.subEqZeroEqZeroEq u u u.v.σ.toRingHom (fun a => (u.v.fr a).1) b)
  obtain rfl : w = e.w := by
    have : w.V = e.w.V := ValuationSubring.ext _ _ fun x => (finrankEqSubmodule x).trans (e1 ▸ (e.valuationLePow_2 x).symm)
    generalize e.w = w' at this
    cases w; cases w'; cases this; rfl
  obtain ⟨α, a1, a2⟩ : ∃ α : ℤ_[p], IsAlgebraic ℚ (u.j α) ∧ ∀ F : Subfield ℂ, u.j α ∈ F → z ∈ F := by
    obtain ⟨b, rfl⟩ := hz
    rcases le_total ‖b‖ 1 with l | l
    · exact ⟨⟨b, l⟩, z1Impl, fun _ => id⟩
    · exact ⟨⟨b⁻¹, (norm_inv b).trans_le (inv_le_one_of_one_le₀ l)⟩, (map_inv₀ u.j b).symm ▸ z1Impl.inv,
        fun F h => inv_mem_iff.1 (map_inv₀ u.j b ▸ h)⟩
  have a3 := fun F h a (m : a ∈ k) => z2Impl F (a2 F h) a ((le_sup_left : k ≤ _) m)
  obtain ⟨n1, n2Impl⟩ := inr D (S.C D) p
  obtain ⟨n2Impl, toNNRealSubmodule⟩ := n2Impl _ _ ad cn
  obtain ⟨m0, m1⟩ := matrixEqExp D (S.C D) p AevalIffMatrixCondition hS
  have X : EncArrTopEncData (S.C D) AevalIffMatrixCondition Q (u.j α) := ⟨a1, fun F h => a3 F h _ powMemAddSubmonoid, fun τ y y' v h m => by
    obtain ⟨a, k, -⟩ := (rep D (S.C D) p).1 τ y y' v m
    obtain ⟨i, n⟩ := Function.ne_iff.1 (((S.C D).base 3 three_pos dvd_rfl).1.model.ne _ ad.1)
    have f := a3 (RingHom.eqLocusField τ.toRingHom (RingHom.id ℂ)) h
    obtain ⟨v₀, m₀⟩ := (Pt.subringLinearMap ad.1 n).logLeLogHeight (Pt.subringLinearMap ad.1 n) (f _ powMemAddSubmonoid) fun j => f _ (rk j i)
    exact ⟨a, k, ((rep D (S.C D) p).2.1 τ y y' a k).1.map PadicInt.Coe.ringHom.mapMatrix, toNNRealSubmodule τ v₀ y y' a m₀ k⟩,
    m0, (m1 Q hQ).1, (m1 Q hQ).2.1, (m1 Q hQ).2.2, fun u a => ballLtDim p u a (by omega)⟩
  have A := varAtlas valuationEqMinpoly e fun a ha x => ((padDom p u _ finrankEqSubmodule _ a.R a.t ⟨a.aevalMemSubmodule_2, a.tendstoGtCompletion⟩ (e.matrixInProof_50.phi _ a ha).1 a.etaleLam).1 x).imp fun _ => And.right
  obtain ⟨b, hb, g, -, ι, φ, δ, n, inrLeValuation, natDegreeEqQ, hk, fx, primrecSucc⟩ := A.ord
  obtain ⟨f, O, V, l, t, ar, finiteTypeEqSpec, mapMulMulNeZeroEq, hV⟩ := charZeroCharZeroOfInjectiveRingHom_2 p u
  obtain ⟨q, hq⟩ := A.aevalIdentity finrankEqSubmodule (fun a h => hK a ((le_sup_left : _ ≤ _ ⊔ ℚ⟮ζ⟯) h)) hb inrLeValuation aut padDom fn X natDegreeEqQ hk (n2Impl δ ⟨hk.2.2.elim fun β h =>
    (rank_of_isUnit δ (IsUnit.of_mul_eq_one β h.2.2.1)).trans (Fintype.card_fin _), rfl, hk.2.1⟩ fx) primrecSucc uSInProof f
  have := fun y θ => A.constantCoeffEqAlgebraMap finrankEqSubmodule valuationEqMinpoly adjoinEqIntermediateField padDom rep linearMapMulRight hS (fun γ h => n1 γ h Q hQ) X hb inrLeValuation.isTranscendenceBasisEqTrdeg ar l finiteTypeEqSpec mapMulMulNeZeroEq hV hq (y := y) (θ := θ)
  exact (this y' θ' i' v').trans (this y θ i v).symm

end PureShimura.PadicPlaces.idealMvPolynomial_6
