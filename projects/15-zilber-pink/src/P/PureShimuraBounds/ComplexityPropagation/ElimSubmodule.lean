import P.PadicFrobeniusMethod.FrobeniusLiftConnections.AddSubgroup2
import P.PadicFrobeniusMethod.FrobeniusLiftConnections.BaseCondition

set_option autoImplicit false
noncomputable section
namespace PureShimura.FrobeniusDivisibility.N
open Matrix PureShimura.PadicFrobenius PureShimura.PadicFrobenius.FrobeniusMatrices PureShimura.PadicFrobenius.K PureShimura.PadicFrobenius.A PureShimura.PadicFrobenius.submoduleInProof_18 PureShimura.GradedRingModels
open matrixInProof_3 (valuationSubringInProof EtaleCoordinates DenEqvCondition algebraicIndependentEqZero idealEqFinrank isAlgebraicIff OverSpecOpensData)
open IntegralExpansions (subringInProof_21 subringInProof_5 OverValuationCondition)
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {p : ℕ} [Fact p.Prime] {e : mvPolynomialInProof_2 C p} {d : ℕ} {a : EtaleCoordinates e.v C e.s 3} {α : FlipCondition D.n ℚ}
  {x : a.R →+* e.v.V} {y y' : MatrixMvPolynomialCondition D.n ℝ} {E E' : Matrix (Fin e.s.N) (Fin D.n) ℂ} {u : ℕ → FlipCondition D.n ℤ}

theorem existsSubring_9 (m : a ∈ e.𝒜 3) (o : a.subringInProof_3 x y E) (h : C.SrcTgtCoreConditionToRData e.σ y y' u) : ∃ E', a.subringInProof_3 (e.σ'.comp x) y' E' := by
  obtain ⟨-, X, s, -, q⟩ := (C.ex 3 _ three_pos dvd_rfl (e.oneLtLog.fix _ (.inl e.traceEqSum.1)).1).2 _ _ _ h (C.wf _ _ _ _ h).2.2.1
  obtain ⟨i, f, co, -⟩ := e.F.fn 3 a m
  obtain ⟨⟨-, n, -⟩, t⟩ := co _ _ _ o
  exact existsSubring_3 co m X (s := s * e.σ (C.θ 3 y i)) fun l => by
    rw [q, RingHom.comp_apply, e.traceEqSum.2, t, mul_assoc, ← map_mul, mul_div_cancel₀ _ n]; rfl
theorem subringEqIsRegular {δ₀} (c : d.Coprime p) (h : DenEqvCondition D D d δ₀) (fx : algebraicIndependentEqZero δ₀ e.c = e.c) (hd : DenEqvCondition D D p e.δ) (weierstrassPIdentity : ∀ k, e.E₀ * idealEqFinrank δ₀ = comapIffValuation e k * e.E₀ →
    ∃ g, (p : ℂ) • (e.E₀ * idealEqFinrank e.δ) = comapIffValuation e (derivationSubmodule p e.H e.μ _ * g) * e.E₀) : ∃ E' G, e.a₀.subringInProof_3 (e.σ'.comp e.x₀) e.c E' ∧
      (p : ℂ) • (E' * idealEqFinrank e.δ) = comapIffValuation e G * e.E₀ ∧ IsRegular G.det ∧ ∃ g, G = derivationSubmodule p e.H e.μ _ * g := by
  obtain ⟨m, o⟩ := e.hSubringMembership
  obtain ⟨u, mk⟩ := (e.oneLtLog.fix _ (.inl e.traceEqSum.1)).2
  obtain ⟨E', o'⟩ := existsSubring_9 m o mk
  obtain ⟨k, E₁, o₁, q₁⟩ := subalgebraConditionGt m c h (fx.symm ▸ o)
  obtain ⟨g, q⟩ := weierstrassPIdentity k (toPIdentity m (fx ▸ o₁) o ▸ q₁)
  obtain ⟨k', t⟩ := subalgebraConditionGt m c (mulOneMatrix h.1) ((adjoinIff e.c).symm ▸ o')
  have f := (submoduleInProof_28.subgroupEquiv_2 ⟨d, 1, c, mulOneMatrix h.1, t⟩ m).2
  obtain ⟨E₂, o₂, q₂⟩ := t
  rw [adjoinIff] at o₂
  rw [singleIdentity_4, Matrix.mul_one] at q₂
  have z : (p : ℂ) • (E₂ * idealEqFinrank e.δ) = comapIffValuation e (k' * (derivationSubmodule p e.H e.μ _ * g)) * e.E₀ := by
    rw [q₂, Matrix.mul_assoc, ← Matrix.mul_smul, q, ← Matrix.mul_assoc, ← map_mul]
  refine ⟨E₂, _, o₂, z, .of_ne_zero fun n => ?_, _, by
    rw [← mul_assoc, (e.K.valuationLtOne _ _ e.pad.2 (Ideal.mem_span_singleton_self _)).mvPolynomialEq f, mul_assoc]⟩
  obtain ⟨w, finsuppStrictBound, w1Impl⟩ := exists_vecMul_eq_zero_iff.2 ((e.v.V.subtype.map_det _).symm.trans ((congrArg _ n).trans (map_zero _)))
  have := congrArg (of (fun _ : Fin e.s.N => w) * · * idealEqFinrank e.δ⁻¹) z
  simp only [← Matrix.mul_assoc _ _ e.E₀, show of (fun _ => w) * comapIffValuation e _ = 0 from Matrix.ext fun _ => congrFun w1Impl, Matrix.zero_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, mulEqOne_7 hd, Matrix.mul_one, smul_eq_zero, Nat.cast_eq_zero, hd.1.ne', false_or] at this
  exact finsuppStrictBound (funext fun i => congrFun₂ (gIdentity o₂ (this.trans (Matrix.zero_mul _).symm)) i i)
theorem mulIdentity_556 (fixedFieldMemIcc : NumberFieldSubmoduleCondition) (hd : DenEqvCondition D D p e.δ) (fx : algebraicIndependentEqZero e.δ e.c = e.c) (finiteIndexInProof_14 : e.a₀.subringInProof_3 (e.σ'.comp e.x₀) e.c E')
    (q₀ : (p : ℂ) • (E' * idealEqFinrank e.δ) = comapIffValuation e e.G₀ * e.E₀) : artinLSeriesFilter D e.δ ∧ ∀ a ∈ e.𝒜 3, ∀ x d α k, Nat.Coprime d p → DenEqvCondition D D d α → SubringSubmoduleCondition_7 a x α k →
      ∃ α' β, DenEqvCondition D D d α' ∧ β * α = α' * e.δ ∧ artinLSeriesFilter D β ∧ addSubgroupLam a β x k (algebraicIndependentEqZero α e.c) := by
  obtain ⟨u, mk⟩ := (e.oneLtLog.fix _ (.inl e.traceEqSum.1)).2
  refine (fixedFieldMemIcc D C p _ _ _ _ _ _ _ u Fact.out e.K.hp.2 e.oneLtLog hd e.traceEqSum.1 fx mk).imp_right fun t a m x d α k c h w => ?_
  obtain ⟨α', β, u', a1, a2, a3, a4Impl, ackBound_2, ackBound_3⟩ := t d α c h
  have r := analyticAtGtDet (submoduleInProof_28.subgroupEquiv_2 ⟨d, α, c, h, w⟩ m).1
  obtain ⟨E, o, q⟩ := w
  obtain ⟨F, o'⟩ := existsSubring_9 m o a2
  have s := e.F.sg _ _ (.inl e.traceEqSum.1) e.traceEqSum.2 _ e.hSubringMembership.1 a m d α α' _ _ _ _ _ _ _ _ _ _ _ h e.hSubringMembership.2 o mk a2 a3 finiteIndexInProof_14 o' q
  refine ⟨α', β, a1, a4Impl, ackBound_3, ackBound_2, E, F, o, by rwa [← mulIdentity_6, a4Impl, mulIdentity_6, fx], ?_⟩
  rw [← Matrix.mul_one E, ← mul_one (idealEqFinrank β), ← mulEqOne_7 h, ← Matrix.mul_assoc E, q, ← Matrix.mul_assoc (comapIffValuation e _), ← Matrix.mul_assoc (comapIffValuation e _),
    ← map_mul, nonsing_inv_mul_cancel_right _ _ r, map_mul, Matrix.mul_assoc _ _ e.E₀, ← q₀, ← mul_assoc, ← castEqMatrix, a4Impl, castEqMatrix,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, s, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc _ E',
    show comapIffValuation e (k.map e.σ') = (comapIffValuation e k).map e.σ from Matrix.ext fun _ _ => e.traceEqSum.2 _]
theorem matrixSubfield {i f} (co : OverSpecOpensData a i f) (o : a.subringInProof_3 x y E) {h : MvPolynomial (Fin (C.r 3)) ℤ} (n : IsUnit (x (MvPolynomial.aeval f h))) :
    matrixInProof_3.subfieldInProof_2 e.v C (h.map (Int.castRingHom _)) y := ⟨i, (co _ _ _ o).1, by
  have : (e.v.V.subtype.comp x).comp (MvPolynomial.aeval f).toRingHom = (MvPolynomial.aeval (R := e.v.V)
      fun j => C.θ 3 y j / C.θ 3 y i).toRingHom.comp (MvPolynomial.map (Int.castRingHom _)) :=
    MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) fun j => by simp [(co _ _ _ o).2]
  exact (congrArg _ (DFunLike.congr_fun this h)).symm.trans ((e.v.V.valuation_eq_one_iff _).1 n)⟩
theorem subringInProof_79 {V : ValuationSubring ℂ} {κ : Type} {F G : MvPowerSeries κ ℂ} (h : subringInProof_21 V F) (h' : subringInProof_21 V G) : subringInProof_21 V (F * G) := fun a => by
  classical
  rw [MvPowerSeries.coeff_mul]
  exact sum_mem fun _ _ => mul_mem (h _) (h' _)
theorem algebraMapIdentity_5 (subMembershipArithmeticAction : ValuationSubringSubMembership) {T : subgroupInProof} {o : SubgroupMatRangeMatData T D} {m : T.AlgebraicNumbersMatrixIntermediate} {ε : m.κ ≃ Fin (C.r 3)} {δ : T.G} (hδ : e.δ = o.mat δ) (is : Is o 1 C 3 m)
    (inj : ∀ x, (m.Pt e.v.V x → ∃ I τ, OverValuationCondition m e.v.V x I τ) ∧ ∀ I τ, OverValuationCondition m e.v.V x I τ → ∀ a : m.A e.v.V ⊤, subringInProof_21 e.v.V (τ a.1))
    (adjoinIffDetMatrix : ∀ x, matrixInProof_3.MvPolynomialIsHomogeneousCondition_4 e.v C (o.pr x) → ∃ t : ℂˣ, m.Pt e.v.V (t • x)) (submoduleEqM : LieSubmoduleSubmoduleCondition_2.DenArithmeticActionCondition e.v C o m δ)
    (valuationLePow : ∀ y, m.Pt e.v.V y → ∃ s : ℂˣ, m.Pt e.v.V (s • δ • y)) (measureInProof_2 : a ∈ e.𝒜 3) {i f} (co : OverSpecOpensData a i f)
    (exp : ∀ x y E I τ, a.subringInProof_3 x (o.pr y) E → OverValuationCondition m e.v.V y I τ → ∃ Θ : a.R →+* IntegralExpansions.matrixInProof_9 T ℂ, (∀ r, subringInProof_21 e.v.V (Θ r) ∧
      MvPowerSeries.constantCoeff (Θ r) = x r) ∧ ∀ j l, Θ (f j) * τ (m.z (ε.symm l)) = Θ (f l) * τ (m.z (ε.symm j)))
    {B : Type} [CommRing B] {ι : a.R →+* B} {subringInProof_3 g} (addBound_2 : matrixInProof_3.MatrixSubringCondition_25 a ι subringInProof_3 g o m ε.symm f) : IsAlgebraicCoeffCondition a ι subringInProof_3 g i f :=
    fun s φ x y E γ c s1 l n s2 h q => by
  have X := (subringMatrix_2 h).choose_spec.1
  obtain ⟨y, rfl, pt⟩ : ∃ z, o.pr z = y ∧ m.Pt e.v.V z := by
    obtain ⟨z, rfl⟩ := o.im.1.ge X
    exact (adjoinIffDetMatrix z (subringMatrix_2 h)).elim fun t u => ⟨_, ((o.im.2 _ _).2 ⟨t, rfl⟩).symm, u⟩
  obtain ⟨I, τ, isMaximalIffAlgebraMap⟩ := (inj y).1 pt
  obtain ⟨Θ, t1, t2⟩ := exp x y E I τ h isMaximalIffAlgebraMap
  obtain ⟨g', hg⟩ := (o.inj.2 _).2 ⟨1, subMembershipAddIff c⟩
  have lamBinEntropy : g'⁻¹ ∈ m.Γ := inv_mem ((is.subMembership g').2 ⟨γ, c, (one_mul _).trans (hg.trans (mul_one _).symm)⟩)
  have valuationSubringValuation : ∀ j, T.ρ g'⁻¹ (m.z j) = m.z j := fun j => (m.full _).2 (Algebra.subset_adjoin ⟨j, rfl⟩) _ lamBinEntropy
  have ev : ∀ (g : T.G) y f, T.ev (g • y) f = T.ev y (T.ρ g⁻¹ f) := fun g y f => by
    rw [← T.algebraicNumbersIdentity g (T.ρ g⁻¹ f), ← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, AlgEquiv.one_apply]
  have memSupportIffCoeffSum : ∀ c, T.ρ g'⁻¹ (m.optionEquivLeftEqZero c) = m.optionEquivLeftEqZero c := fun c => by simp only [subgroupInProof.AlgebraicNumbersMatrixIntermediate.optionEquivLeftEqZero, Finsupp.prod, map_prod, map_pow, valuationSubringValuation]
  have pt' : m.Pt e.v.V (g' • y) := by simpa only [subgroupInProof.AlgebraicNumbersMatrixIntermediate.Pt, ev, valuationSubringValuation, memSupportIffCoeffSum] using pt
  have f1 : f i = 1 := (den measureInProof_2).eq e.pad.1 valuationIdentity_7 primrecEqAdd fun x ⟨_, _, _, _, _, _, u, _⟩ => Subtype.ext (((co _ _ _ u).2 i).trans
    ((div_self (co _ _ _ u).1.2.1).trans (by simp)))
  have s1' : ∀ r, s (ι r) = r := DFunLike.congr_fun s1
  have k := addBound_2 _ y (δ * g') I τ (Θ.comp s) (by rwa [map_mul, hg, ← hδ]) isMaximalIffAlgebraMap (fun r => (t1 _).2) (by
    simpa only [RingHom.comp_apply, s1'] using t2) i
  have k1Impl : ∀ j, τ (T.ρ (δ * g')⁻¹ (m.z j)) = Θ (φ (f (ε j))) * τ (T.ρ (δ * g')⁻¹ (m.z (ε.symm i))) := fun j =>
    mul_left_cancel₀ (a := Θ (s (g i))) (fun z => n (Subtype.ext ((t1 _).2.symm.trans (z ▸ map_zero _)))) (by
      simpa only [RingHom.comp_apply, ε.symm_apply_apply, ← mul_assoc, ← map_mul, ← s2] using k (ε j))
  have k2Impl : ∀ j, τ (m.z j) = Θ (f (ε j)) * τ (m.z (ε.symm i)) := fun j => by simpa [f1] using t2 i (ε j)
  have un : ∀ (g : T.G) {F : m.κ → _} {w}, (∀ j, τ (T.ρ g⁻¹ (m.z j)) = F j * w) → IsUnit w := fun g F w r => by
    obtain ⟨J, u, -⟩ := m.imm (g • y)
    rw [map_mul, ev, ← isMaximalIffAlgebraMap.2.2.1, r, map_mul] at u
    exact MvPowerSeries.isUnit_iff_constantCoeff.2 (right_ne_zero_of_mul (left_ne_zero_of_mul u)).isUnit
  obtain ⟨w, hw⟩ := un _ k1Impl
  obtain ⟨t, ht⟩ := valuationLePow _ pt'
  rw [hδ]
  refine subMembershipArithmeticAction D C p _ _ _ X γ c ?_
  rw [← arithmeticActionMulIdentity, ← hg, ← o.eqv]
  refine submoduleEqM.colIdentitySubringValuation 1 (T.ρ δ⁻¹) _ I (τ.comp (T.ρ g'⁻¹)) (fun x f => by rw [one_smul, ev]) ⟨pt', ?_, fun f => (isMaximalIffAlgebraMap.2.2.1 _).trans (ev _ _ _).symm,
    fun b => by rw [ev, valuationSubringValuation]; exact (congrArg τ (valuationSubringValuation _)).trans (isMaximalIffAlgebraMap.2.2.2 b)⟩ ⟨τ (m.z (ε.symm i)) ^ p * w⁻¹.1, t,
    ((un 1 (by simpa using k2Impl)).pow p).mul w⁻¹.isUnit, ht, fun j a => ?_⟩
  · simpa only [IntegralExpansions.prodMemF, ev, map_mul, valuationSubringValuation, memSupportIffCoeffSum, m.matrixMorGt I _ lamBinEntropy] using isMaximalIffAlgebraMap.2.1
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.1 (l (f (ε j)))
  have : τ (m.z (ε.symm i)) ^ p * w⁻¹.1 * τ (T.ρ g'⁻¹ (T.ρ δ⁻¹ (m.z j))) - τ (T.ρ g'⁻¹ (m.z j)) ^ p =
      MvPowerSeries.C (p : ℂ) * (τ (m.z (ε.symm i) ^ p) * Θ r) := by
    rw [← AlgEquiv.mul_apply, ← map_mul T.ρ, ← _root_.mul_inv_rev, k1Impl, ← hw, valuationSubringValuation, k2Impl j, eq_add_of_sub_eq hr, map_add, map_mul, map_pow, map_pow,
      map_natCast, map_natCast]
    linear_combination τ (m.z (ε.symm i)) ^ p * (p * Θ r + Θ (f (ε j)) ^ p) * w.inv_mul
  refine (congrArg (fun F => e.v.V.valuation (MvPowerSeries.coeff a F)) this).trans_lt ?_
  rw [MvPowerSeries.coeff_C_mul, map_mul]
  exact (mul_le_of_le_one_right' ((e.v.V.valuation_le_one_iff _).2 (subringInProof_79 ((inj y).2 I τ isMaximalIffAlgebraMap
    ⟨_, pow_mem (Subring.subset_closure (.inr ⟨_, rfl⟩)) p⟩) (t1 r).1 a))).trans_lt e.v.lt

theorem elimSubmodule_4 {ℱ : ℕ → ℕ} {S : EvenAevalIdentityValuationData} (equivFinInProof : PureShimuraBounds.submoduleCompletion ℱ) (idealEqLog : FrobeniusLifts.PrimeIsDomainCondition) (sec : FrobeniusLifts.ValuationConditionSubCondition) (inj : IntegralExpansions.ValuationSubringAevalCondition) (etaleLamExistsMatrix : IsUnitDetCondition) (sIdentity_11 : IdealSpanCondition_7) (ofRealIdentity_13 : SubMembershipFrameCondition)
    (subMembershipArithmeticAction : ValuationSubringSubMembership) (fixedFieldMemIcc : NumberFieldSubmoduleCondition) (detNeDiagonal : ValuationSubringIsHomogeneous_2) (ind : BallAlgebraicIndependentCondition) (adjoinIffDetMatrix : PureShimuraBounds.M.ElimMvPolynomialCondition ℱ S) (weierstrassPIdentity : PureShimuraBounds.M.SubmoduleCondition_11 ℱ) : PureShimuraBounds.M.MvPolynomialAevalCondition_5 (PureShimuraBounds.casesZero ℱ) S := by
  intro D 𝔱 T o m x R elimInProof_5 z₀ _ ε _ s l H μ N K 𝒢 sh smImpl p hp n₀ v r m₀ δ g 𝒜 F
  have b := elimInProof_5.2.1
  have is := z₀.is
  let hHIdentity_2 : submoduleInProof_7 := ⟨s, l, H, μ, sh.2.1, sh.1.symm, sh.2.2⟩
  obtain ⟨d, δ₀, dl, h₀, f₀, weierstrassPIdentity⟩ := weierstrassPIdentity D _ 𝔱 R elimInProof_5
  replace adjoinIffDetMatrix := (adjoinIffDetMatrix D _ 3 T o m R z₀).2
  rw [sh.1] at smImpl
  obtain ⟨c, cl, -, inc⟩ := subalgebraGtAdd equivFinInProof _ _ H sh.2.1 R elimInProof_5.1.1 smImpl
  have k := subfieldInProof_5 FrobeniusLifts.idealSpan_4 FrobeniusLifts.contDiffAtEqFderiv_2 FrobeniusLifts.idealIdentity
  have mor := FrobeniusLifts.algebIdentityImp_3
  have can := FrobeniusLifts.overEqLift
  have ext := FrobeniusLifts.algebraMapIdentity_23
  have n : (¬ p ∣ d ∧ ℱ R < p) ∧ c + valuationLePow k hHIdentity_2 + valuationLePow FrobeniusLifts.starIdentity_3 hHIdentity_2 + valuationLePow mor hHIdentity_2 + valuationLePow can hHIdentity_2 + valuationLePow ext hHIdentity_2 < p := by
    have := equivFinInProof.subMemSubmodule elimInProof_5.1.1
    have := equivFinInProof.mul (ℱ R) (a := 99) (c := ℱ R)
    have := (PureShimuraBounds.subalgebraInProof_2.valuationBound_19 sh.2.1 smImpl (PureShimuraBounds.subalgebraInProof_2.rBound_8 elimInProof_5.1.1)).trans (PureShimuraBounds.subalgebraInProof_2.subgroupAckBound equivFinInProof elimInProof_5.1.1)
    have : valuationLePow k hHIdentity_2 ≤ _ := findLeB _ (baseConditionGt _ _ H sh.2.1)
    have : valuationLePow FrobeniusLifts.starIdentity_3 hHIdentity_2 ≤ _ := findLeB _ (FrobeniusLifts.baseCondition_3 _ _ H sh.2.1)
    have : valuationLePow mor hHIdentity_2 ≤ _ := findLeB _ (FrobeniusLifts.baseCondition_4 _ _ H sh.2.1)
    have : valuationLePow can hHIdentity_2 ≤ _ := findLeB _ (FrobeniusLifts.baseCondition_6 _ _ H sh.2.1)
    have : valuationLePow ext hHIdentity_2 ≤ _ := findLeB _ (FrobeniusLifts.baseCondition _ _ H sh.2.1)
    beta_reduce at cl
    exact ⟨⟨Nat.not_dvd_of_pos_of_lt h₀.1 (by omega), by omega⟩, by omega⟩
  obtain ⟨u, -, valuationLePow_2⟩ := g.isAdicCompleteIdeal.2
  have traceEqSum : v.ValuationValuationSubringCondition u.σ := fun a h => by
    have := (u.fr a).2 ((valuationLePow_2 a).1 h)
    by_cases z : u.σ a - a ^ p = 0
    · simp [z]
    rwa [← not_le, ← inv_le_one₀ (u.ν.pos z), ← map_inv₀, ← valuationLePow_2, ← ValuationSubring.valuation_le_one_iff, map_inv₀,
      inv_le_one₀ ((Valuation.pos_iff _).2 z), not_le] at this
  obtain ⟨_, _, -, ⟨i, ch, -⟩, -⟩ := g.oneLtLog.idealIdentity_2.2
  obtain ⟨a₀, m₀', x₀, E₀, finiteIndexInProof_14⟩ := F.cover 1 _ (Nat.coprime_one_left p) ⟨i, ch⟩
  let e : _ → mvPolynomialInProof_2 (S.C D) p := fun G => ⟨hHIdentity_2, v, _, 𝔱, _, r, _, N, K, 𝒢, 𝒜, F.toIntermediateFieldAllSubringXData, g.isRelPrimeBind.1, g.oneLtLog.toArithmeticCondition,
    ⟨.of_ne_zero (Nat.cast_ne_zero.2 hp.out.ne_zero), g.isAdicCompleteIdeal.1⟩, u.σ, (u.σ.toRingHom.comp v.V.subtype).codRestrict v.V fun a =>
      (valuationLePow_2 _).2 ((u.fr _).1.trans_le ((valuationLePow_2 _).1 a.2)), ⟨traceEqSum, fun _ => rfl⟩, a₀, x₀, E₀, ⟨m₀', finiteIndexInProof_14⟩, G, use k (by omega), idealEqLog, mor, can,
    by omega, by omega, by omega⟩
  have st := fun β h => (g.submoduleEqM.adjoinLeSubmodule β h).imp_left (pow_one p ▸ · : _ → DenEqvCondition D D p β)
  have hd := (st _ ⟨1, one_mem _, 1, one_mem _, by rw [show isAlgebraicIff _ = _ from mulEqOne_14, one_mul, mul_one]⟩).1
  obtain ⟨fx, weierstrassPIdentity⟩ := weierstrassPIdentity p v _ _ hp.out n.1.1 g.oneLtLog.mulEqPow_2
  obtain ⟨E', G, o', q, hSubmoduleIff⟩ := subringEqIsRegular (e := e 0) (hp.out.coprime_iff_not_dvd.2 n.1.1).symm h₀ f₀ hd fun k w =>
    derivationSubmoduleEqSubalgebra (e := e 0) v.V ▸ weierstrassPIdentity s E₀ k (a₀.fr _ _ _ finiteIndexInProof_14).2.1 w
  obtain ⟨fderivEqAdd, rangeLeStar⟩ := mulIdentity_556 (e := e G) fixedFieldMemIcc hd fx o' q
  obtain ⟨j, h, h1, h2, h3⟩ := g.submoduleEqM.one
  obtain ⟨j', h', h4, h5, h6Impl⟩ := detNeDiagonal D _ p v r _ _ _ g.isAdicCompleteIdeal.2 traceEqSum (g.oneLtLog.fix _ (.inl traceEqSum)).1 g.oneLtLog.dense.1 j h h1 h2
  obtain ⟨κ, cr⟩ := F.stabInProof_12
  refine ⟨_, valuationBound_3 (e := e G) ⟨⟨ext, (by omega : valuationLePow ext hHIdentity_2 < p)⟩, sec, etaleLamExistsMatrix, sIdentity_11, rangeLeStar, hSubmoduleIff, fun a measureInProof_2 i f co => ⟨_, F.evalDistinct a measureInProof_2 i f co j' h' h4 h5, fun x y E w z =>
    (h3 y (h6Impl y (matrixSubfield (e := e G) co w z))).imp fun _ t => ⟨t.1, t.2.2⟩⟩, fun β w => ⟨(st β w).1, (st β w).2.1, ?_⟩⟩ (fun a measureInProof_2 => ?_)
    ofRealIdentity_13 fderivEqAdd ind fun R k k' _ _ _ _ x x' g t => inc ⊤ R k k' x x' g ?_⟩
  · obtain ⟨γ, g1, γ', g2, rfl⟩ := w
    exact ⟨1, _, _, Nat.coprime_one_left p, addIff (subMembershipAddIff g1), subMembershipAddIff g2, by
      rw [mul_assoc, mul_assoc, show isAlgebraicIff γ.1 * (algebraMapIffMul γ)⁻¹ = 1 from mulEqOne_3 (subMembershipAddIff g1), mul_one]; rfl⟩
  · obtain ⟨i, f, co, -⟩ := F.fn 3 a measureInProof_2
    obtain ⟨B, _, ι, subringInProof_3, ε', g', c1, c2, c3Impl⟩ := cr 3 1 _ g.submoduleEqM.adjoinLeSubmodule a measureInProof_2 i f co
    exact ⟨i, f, B, _, ι, subringInProof_3, g', κ, ε', co, c1, c3Impl a measureInProof_2 i f co, algebraMapIdentity_5 (e := e G) subMembershipArithmeticAction rfl is (fun x => (inj T m _ p g.finiteDimensionalEqFinrank.valuationLtOne x).imp_right
      fun t I τ c a => (t I τ c a).1) (fun x => ((adjoinIffDetMatrix p hp.out n.1.2 v.V v.lt v.lt).2.1 x).1) g.submoduleEqM (g.finiteDimensionalEqFinrank.valuationLePow δ) measureInProof_2 co (F.exp a measureInProof_2 i f co) c2⟩
  · have := t.2
    exact FrobeniusLifts.valuationEqOne_36 (Ideal.mem_span_singleton_self _) (hp.out.coprime_factorial_of_lt (by omega)).symm

end PureShimura.FrobeniusDivisibility.N

