import P.PadicFrobeniusMethod.EffectiveSizeLevels.UnitsToSubmonoid
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.EffectiveInputBounds.NatAbsLeMul
import P.PadicFrobeniusMethod.EffectiveSizeLevels.MatrixSubring3
import P.PadicFrobeniusMethod.EffectiveSizeLevels.ToSubringCondition
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.ChevalleyGroups.TwoValMulTheory
open Matrix PureShimura.L Decompositions
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
variable {n l : ℕ} {H : SingleSubmoduleSpanCoprimeData n l} {Λ : LtImpl l} {F : Type} [Field F] {O : ValuationSubring F} {v u : Fˣ} {g g' : FlipCondition n F} {r s : ℤ}
  {i j : Fin n} {a : Fin n → ℤ}
theorem sumEqZero_37 (σ : Std H) : PureShimuraBounds.Y.matrixInProof_7 ((PureShimuraBounds.Y.subringInProof_5 n).depGt ((PureShimuraBounds.Y.subringInProof_5 l).depGt (PureShimuraBounds.Y.subringInProof_5 H))) (PureShimuraBounds.Y.mvPolynomialInProof_3 1) PureShimuraBounds.Y.subringInProof_5 fun (D : ℕ) => 0 < D ∧ ∀ r : Fin n → ℤ, ∃ x, ∑ j, (D * r j + H.wt j ⬝ᵥ x) • H.wt j = 0 := by
  obtain ⟨M, bM, hM⟩ : ∃ M : Matrix (Fin l) (Fin l) ℤ, (∀ i j, (M i j).natAbs ≤ n * (n * n)) ∧ ∀ x, M *ᵥ x = ∑ a, (H.wt a ⬝ᵥ x) • H.wt a :=
    ⟨of fun k k' => ∑ a, H.wt a k * H.wt a k', PureShimuraBounds.EffectiveWitnesses.natAbsLeMul_2 σ, fun x => funext fun k => by
      simp only [mulVec, dotProduct, of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)⟩
  have := PureShimuraBounds.EffectiveWitnesses.relativeInequalityAtSubring_2 bM
  refine ⟨M.det.natAbs, Int.natAbs_pos.2 fun z => ?_, fun r => ?_⟩
  · obtain ⟨x, x0, e⟩ := exists_mulVec_eq_zero_iff.2 z
    exact x0 (qEqZero_8 σ (by simpa only [hM, sum_dotProduct, sq, smul_dotProduct, smul_eq_mul, zero_dotProduct] using congrArg (· ⬝ᵥ x) e))
  obtain ⟨s, e⟩ := Int.dvd_natAbs.2 (dvd_refl M.det)
  refine ⟨-(s • M.adjugate *ᵥ ∑ j, r j • H.wt j), ?_⟩
  simp only [add_smul, Finset.sum_add_distrib, ← hM, mul_smul, ← Finset.smul_sum]
  rw [mulVec_neg, mulVec_smul, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, smul_smul, e, mul_comm, add_neg_cancel]
variable (φ : MemToSubringFacToSubringData O v)
include φ
variable (γ : TopSubringTopEquivLeftInvEqRightData H O.toSubring) (h : g ∈ G H Λ ⊤) (c : ∀ j, H.wt j ≠ 0 → submoduleResidueField O v g j (a j))
include γ h c
omit φ γ h c
theorem factorialTor : PadicFrobenius.SubmoduleMatrixCondition_19 := fun s => by
  have σ := s.hH.1
  obtain ⟨c0, c1, h0⟩ := σ.matrixSubring_3
  obtain ⟨D, D0Impl, hD⟩ := sumEqZero_37 σ
  refine ⟨s.s.N.factorial * D, c0 + s.s.N, by positivity, fun p e mvPolynomialSubring hp F E hasImpl Λ ϱ B tor valuationLePow => ?_⟩
  subst mvPolynomialSubring
  obtain ⟨-, -, -, -, submoduleInProof_20⟩ := hasImpl.base
  have pr := E.isDiscreteValuationRingNeTop.2.2.2.2.1
  have u := isRelPrimeBind E (N := c0.factorial) (pr.coprime_iff_not_dvd.2 fun z => (pr.dvd_factorial.1 z).not_gt (by omega)).symm
  have γ : TopSubringTopEquivLeftInvEqRightData e.H E.W.toSubring := ⟨(h0 c0 le_rfl _ u).1, (h0 c0 le_rfl _ u).2⟩
  have finiteIndexInProof_23 := equivFinInProof E γ
  have hEquivFinIdentity_2 := finiteIndexInProof_23.map F.subtype
  have δ := hEquivFinIdentity_2.d.toTwoFamGenSymData
  have φ := isUnitMemMaximalIdeal E.isDiscreteValuationRingNeTop.2.1
  have oneLtValuation : ∀ t ∈ T e.H (⊤ : Subring ℂ), ∀ τ, e.subsemiringDep τ → (ϱ * t)⁻¹ * (ϱ * t).map τ ∈ rangeFilter e.H Λ ⊤ := fun t a τ i => by
    obtain ⟨t', b, c⟩ := Decompositions.mulEqOne_12 a
    rw [Matrix.mul_inv_rev, inv_eq_right_inv c, Matrix.map_mul, mul_assoc, ← mul_assoc ϱ⁻¹]
    exact rangeFilter.mul (rangeFilter.tor b) (rangeFilter.mul (hEquivFinIdentity_2.d.gMemRangeFilter (tor.2.2 τ i)) (rangeFilter.tor (maxBoundComapMem (τ : ℂ →+* ℂ) (fun _ _ => trivial) a)))
  choose k hk using σ.base.1
  choose r hr using valueNeZero_27 (mulIdentity_117 δ tor.1).2.1
  obtain ⟨t, t1, t2, t3Impl⟩ : ∃ t ∈ T e.H (⊤ : Subring ℂ), (∀ i, (ϱ * t) (r (k i)) (k i) = 1) ∧ ∀ i j, IsAlgebraic e.K ((ϱ * t) i j) := by
    have al : ∀ i j, ϱ i j ∈ algebraicClosure e.K ℂ := fun i j => mem_algebraicClosure_iff.2 ((tor.2.1 i j).elim fun P a =>
      ⟨P.map (Subfield.inclusion inf_le_left), Polynomial.map_ne_zero a.1, by
        rw [Polynomial.aeval_def, Polynomial.eval₂_map]; exact a.2⟩)
    refine ⟨_, logBoundMemSubring fun i => (Units.mk0 _ (hr (k i)))⁻¹, fun i => ?_, fun i j => mem_algebraicClosure_iff.1 ?_⟩
    · rw [logBound_4, mul_diagonal, hk, singleIdentity_13]; exact mul_inv_cancel₀ (hr _)
    rw [logBound_4, mul_diagonal]
    exact mul_mem (al i j) (sMembership_2 (S := (algebraicClosure e.K ℂ).toSubmonoid.units)
      (fun i => ⟨(algebraicClosure e.K ℂ).inv_mem (al _ _), al _ _⟩) _).1
  obtain ⟨g1, g2, continuousLinearMapInProof⟩ := mulIdentity_117 δ (mul_mem tor.1 (Decompositions.gMembership t1))
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : Subgroup (ℂ ≃+* ℂ), ∀ τ, τ ∈ Γ ↔ e.subsemiringDep τ ∧ ∀ a ∈ e.K, τ a = a :=
    ⟨{ carrier := {τ | e.subsemiringDep τ ∧ ∀ a ∈ e.K, τ a = a}
       one_mem' := ⟨fun _ => rfl, fun _ _ => rfl⟩
       mul_mem' := fun {a b} p q => ⟨fun x => (p.1 (b x)).trans (q.1 x), fun x m => (congrArg a (q.2 x m)).trans (p.2 x m)⟩
       inv_mem' := fun {a} p => ⟨fun x => (p.1 _).symm.trans (congrArg _ (a.apply_symm_apply x)),
         fun x m => a.symm_apply_eq.2 (p.2 x m).symm⟩ }, fun _ => Iff.rfl⟩
  have valuationSubringInProof_2 := fun τ : Γ => oneLtValuation t t1 τ.1 ((hΓ _).1 τ.2).1
  choose π hπ using fun τ : Γ => existsMatrix_16 δ (valuationSubringInProof_2 τ).1 (valuationSubringInProof_2 τ).2.choose_spec.1
  have rtImpl := fun i j => hasImpl.root _ (dvd_mul_right _ D) Γ _ (MonoidHom.mk' π fun a b => equivElimEq (mulIdentity_117 δ (valuationSubringInProof_2 _).1).2.1 (hπ _) (by
    obtain ⟨⟨w, p, q⟩, w', p', q'⟩ := And.intro (hπ a) (hπ b)
    refine ⟨w'.trans w, ?_, fun j => ⟨(q _).1.trans (congrArg w (q' j).1), fun z => (congrArg (π a) ((q' j).2 z)).trans ((q j).2 z)⟩⟩
    convert p.mul (g' := Matrix.map _ a.1) fun i j f => (congrArg a.1 (p' i j f)).trans (map_zero _) using 1
    rw [Matrix.map_mul (L := (ϱ * t)⁻¹), mul_assoc, overEqLift (oneIdentity_15 a.1 g2)]
    rfl)) hΓ (by rw [Nat.card_perm, Nat.card_fin]) _ (t3Impl i j) fun τ (z : π τ = 1) => by
      obtain ⟨w, p, q⟩ := hπ τ
      obtain ⟨y, -, f⟩ := coeffIff.1 (hEquivFinIdentity_2.d.tor (A := ⊤) (logBoundDiagonal δ (valuationSubringInProof_2 τ).1) (mulIdentity_117 δ (valuationSubringInProof_2 τ).1).2.1
        (fun i j f => p i j fun y => f (sub_eq_zero.2 (by rw [y, ← (q j).1, z]; rfl))) fun _ => trivial)
      replace f := (overEqLift g2 _).symm.trans (congrArg _ f)
      obtain rfl : y = 1 := funext fun i => Units.ext (by
        have := existsNeZeroInjective f (r (k i)) (k i)
        rwa [map_apply, logBound_4, mul_diagonal, t2, map_one, one_mul, hk, singleIdentity_13, eq_comm] at this)
      exact existsNeZeroInjective (f.trans (by rw [oneIdentity_18, mul_one])) i j
  rw [Nat.mul_div_cancel_left _ (Nat.factorial_pos _)] at rtImpl
  obtain ⟨g, hg⟩ : ∃ g : FlipCondition _ F, g.map F.subtype = ϱ * t := ⟨of fun i j => ⟨_, (rtImpl i j).1⟩, rfl⟩
  have g0Impl := subStrictBound finiteIndexInProof_23 F.subtype (hg ▸ mul_mem tor.1 (Decompositions.gMembership t1))
  have v0 : 0 < e.v.ν (F.subtype E.v.1) := e.v.ν.pos ((map_ne_zero _).2 E.v.ne_zero)
  have evalIff_4 : ∀ z : ℤ, e.v.ν (F.subtype (E.v ^ z).1) = e.v.ν (F.subtype E.v.1) ^ z := fun z => by
    rw [Units.val_zpow_eq_zpow_val, map_zpow₀, map_zpow₀]
  choose a ha using fun j => existsUnivFilter_3 φ (j := j) (D := D) (mulIdentity_117 finiteIndexInProof_23.d.toTwoFamGenSymData g0Impl).2.1 fun i z => by
    obtain ⟨x, f⟩ := (rtImpl i j).2 (hg ▸ (map_ne_zero F.subtype).2 z)
    have : e.v.ν (F.subtype ((E.v ^ (D * x))⁻¹ * Units.mk0 _ z).1) = 1 := by
      rw [Units.val_mul, map_mul, map_mul, ← _root_.zpow_neg, evalIff_4, _root_.zpow_neg]
      exact (inv_mul_eq_one₀ (zpow_ne_zero _ v0.ne')).2 (f.symm.trans (by rw [← hg]; rfl))
    exact ⟨x, (E.v ^ (D * x))⁻¹ * Units.mk0 _ z, ⟨(submoduleInProof_20 _).2 this.le, (submoduleInProof_20 _).2 (show e.v.ν (F.subtype
      ((E.v ^ (D * x))⁻¹ * Units.mk0 _ z)⁻¹.1) ≤ 1 by
      rw [Units.val_inv_eq_inv_val, map_inv₀, map_inv₀, this, inv_one])⟩, (Units.mul_inv_cancel_left _ _).symm⟩
  obtain ⟨x, hx⟩ := hD a
  obtain ⟨b, b0Impl, b1Impl, b2Impl⟩ : ∃ b : _ → ℤ, (∀ j, e.H.wt j = 0 → b j = 0) ∧ ∑ j, b j • e.H.wt j = 0 ∧
      ∀ j, e.H.wt j ≠ 0 → submoduleResidueField E.O E.v (g * e.H.finrankEqSubmodule x E.v) j (b j) :=
    ⟨fun j => if e.H.wt j = 0 then 0 else D * a j + e.H.wt j ⬝ᵥ x, fun j z => if_pos z, (Finset.sum_congr rfl fun j _ => by
      by_cases z : e.H.wt j = 0
      · rw [z, smul_zero, smul_zero]
      · simp only [if_neg z]).trans hx, fun j z => by
        simp only [if_neg z]
        exact (ha j).mul (one_mem _) fun _ => by rw [SingleSubmoduleSpanCoprimeData.finrankEqSubmodule, mul_diagonal, Units.val_one, mul_one]⟩
  have subgroupInProof_2 := mul_mem g0Impl (Decompositions.gMembership (subringMembership_5 x E.v))
  have univPiFinset := mul_mem t1 (maxBoundComapMem F.subtype (fun _ _ => trivial) (subringMembership_5 (H := e.H) x E.v))
  have decayLog : (g * e.H.finrankEqSubmodule x E.v).map F.subtype = _ := Matrix.map_mul.trans ((congrArg (· * _) hg).trans (mul_assoc _ _ _))
  generalize g * e.H.finrankEqSubmodule x E.v = g at b2Impl subgroupInProof_2 decayLog
  refine ⟨_, univPiFinset, g, subgroupInProof_2, decayLog, fun i j => ?_, fun τ m => ?_⟩
  swap
  · obtain ⟨τ', i, f⟩ := hasImpl.ext τ m
    obtain ⟨liftExistsNatGe, impLieMem, -⟩ := mulIdentity_117 finiteIndexInProof_23.d.toTwoFamGenSymData subgroupInProof_2
    have := (rangeFilter.N δ (oneLtValuation _ univPiFinset τ' i)).2
    rw [← decayLog, inv_eq_right_inv (oneIdentity_15 F.subtype impLieMem), show (g.map F.subtype).map τ' = (g.map τ).map F.subtype from
      Matrix.ext fun _ _ => (f _).symm, ← Matrix.map_mul] at this
    replace this : g⁻¹ * g.map τ ∈ N e.H Λ ⊤ := ⟨mul_mem liftExistsNatGe (supLeMaxBoundMem (τ : F →+* F) finiteIndexInProof_23.d.two (fun _ _ => trivial) subgroupInProof_2),
      fun j z => (this j z).imp fun _ y i f => (map_eq_zero F.subtype).1 (y i f)⟩
    rcases m with rfl | rfl
    exacts [mulMemToSubring_2 φ (toSubringInProof_2 E γ) subgroupInProof_2 b2Impl b1Impl (E.s : F →+* F) (fun a => (E.iso a).1.2) (one_mem _) (unitsEqMul_2 E) this,
      mulMemToSubring_2 φ (toSubringInProof_2 E γ) subgroupInProof_2 b2Impl b1Impl (E.τ : F →+* F) (fun a => (E.iso a).2.1.2) (zModMemSubring E) (unitsEqMul E) this]
  obtain ⟨y, -, f⟩ := coeffIff.1 univPiFinset
  replace f : ∀ i j, F.subtype (g i j) = ϱ i j * subMemSubmodule y (e.H.wt j) := fun i j => (existsNeZeroInjective (decayLog.trans (congrArg _ f)) i j).trans
    (mul_diagonal _ _ _ _)
  have p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 pr.one_lt
  by_cases z : e.H.wt j = 0
  · refine (submoduleInProof_20 _).2 (show e.v.ν (F.subtype ((p : F) ^ ((c0 + e.s.N) * B) * g i j)) ≤ 1 from ?_)
    rw [map_mul, f, z, oneIdentity_16, Units.val_one, mul_one, map_mul, map_pow, map_pow, map_natCast, e.v.hp.2, inv_pow,
      inv_mul_le_iff₀ (by positivity), mul_one]
    exact (valuationLePow i j).trans (pow_le_pow_right₀ p1.le (Nat.le_mul_of_pos_left _ (by omega)))
  generalize e.s.N.factorial * D = ε at *
  have lp : Real.log p = ε * -Real.log (e.v.ν (F.subtype E.v.1)) := by
    rw [mul_neg, ← Real.log_pow, ← map_pow, ← map_pow, E.isDiscreteValuationRingNeTop.2.2.2.1, map_natCast, e.v.hp.2, Real.log_inv, neg_neg]
  have y0Impl : ∀ w, 0 < e.v.ν (subMemSubmodule y w).1 := fun w => e.v.ν.pos (Units.ne_zero _)
  obtain ⟨logLeNatAbs, hl⟩ : ∃ logLeNatAbs : (Fin e.l → ℤ) →+ ℝ, ∀ w, logLeNatAbs w = Real.log (e.v.ν (subMemSubmodule y w).1) := ⟨.mk' (fun w => Real.log (e.v.ν (subMemSubmodule y w).1)) fun a b => by
    beta_reduce
    rw [addEqMul_4, Units.val_mul, map_mul, Real.log_mul (y0Impl a).ne' (y0Impl b).ne'], fun _ => rfl⟩
  have mvPolynomialInProof := (pos_iff_pos_of_mul_pos (lp ▸ Real.log_pos p1)).1 (Nat.cast_pos.2 E.isDiscreteValuationRingNeTop.2.2.2.2.2)
  have lo : ∀ j, e.H.wt j ≠ 0 → -(B * ε * -Real.log (e.v.ν (F.subtype E.v.1))) ≤
      b j * -Real.log (e.v.ν (F.subtype E.v.1)) + logLeNatAbs (e.H.wt j) := fun j z => by
    obtain ⟨i, x, m, q⟩ := (b2Impl j z).2
    have := Real.log_le_log (zpow_pos v0 _) (show _ ≤ p ^ B * e.v.ν (subMemSubmodule y (e.H.wt j)).1 by
      rw [← evalIff_4 (b j), ← q, map_mul, map_mul, f, map_mul]
      exact (mul_le_of_le_one_right (by positivity) ((submoduleInProof_20 _).1 m)).trans (mul_le_mul_of_nonneg_right (valuationLePow i j) (y0Impl _).le))
    rw [Real.log_zpow, Real.log_mul (by positivity) (y0Impl _).ne', Real.log_pow, lp, ← hl] at this
    linarith
  have := distIdentity_47 (β := B * ε) mvPolynomialInProof (by positivity) logLeNatAbs b1Impl (fun i => (em (e.H.wt i = 0)).elim (fun z => by
    rw [b0Impl i z, z, map_zero, Int.cast_zero, zero_mul, add_zero, abs_zero]; positivity) fun z => abs_le.2 ⟨lo i z, by
      obtain ⟨i', q⟩ := topInProof σ i
      have a1 := lo i' (valueNeZero_30 q z)
      have a2 : (b i + b i' : ℝ) ≤ 0 := by exact_mod_cast addNonpos_3 φ (toSubringInProof_2 E γ) subgroupInProof_2 b2Impl z q
      rw [eq_neg_of_add_eq_zero_right q, map_neg] at a1
      linarith [mul_nonpos_of_nonpos_of_nonneg a2 mvPolynomialInProof.le]⟩) j
  replace this : -(e.s.N * (B * ε) : ℤ) ≤ b j := by exact_mod_cast this
  have := mul_mem ((b2Impl j z).1 i) ((φ.pow (b j + (ε * ((c0 + e.s.N) * B) : ℕ))).2 (by
    push_cast
    linarith [show (0 : ℤ) ≤ ε * (c0 * B) by positivity]))
  rwa [mul_assoc, ← Units.val_mul, ← _root_.zpow_add, neg_add_cancel_left, zpow_natCast, Units.val_pow_eq_pow_val, pow_mul,
    E.isDiscreteValuationRingNeTop.2.2.2.1, mul_comm] at this
end PureShimura.ChevalleyGroups.TwoValMulTheory
