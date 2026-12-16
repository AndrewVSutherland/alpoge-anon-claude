import P.SiegelThetaBounds.ThetaNullValues.ValuationSubringValueGroupCondition
import P.SiegelModularVarieties.ThetaValueFields.HaveINeZero
import P.SiegelModularVarieties.ThetaValueFields.ColIdentityReplace
import P.SiegelModularVarieties.ThetaValueFields.ValuationSubring
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.ThetaGaloisOrbits.subgroupInProof_6
open Matrix Complex SiegelModularVarieties Filter Topology Metric
open SiegelModularVarieties.SequenceOfBlowupsCondition (submoduleInProof_9 sym inrIdentitySubmodule ZModTailDistSigData MvPolynomialSubgroupMemZeroLocusData HsInProof inrIdentity submoduleInProof_13)
open SiegelModularVarieties.IntegralClosureBounds (subringInProof_15 subringInProof_12 submoduleMatrix_5 val mvPolynomialInProof_8 ModelInProof SubmoduleLiftCondition IsSaturatedImpl HsImpl submoduleInProof_10)
open SiegelModularVarieties.GaloisOrbitLemmas (LtImpl aevalIdentity_2 matrixInProof_49 CardSubalgebraCondition Dv Bd CardNatAbsCondition mvPolynomialInProof_16 mvPolynomialInProof_26 padicIntDistinct CardInrIdentityCondition AnalyticOnNhdSubfieldCondition mvPolynomialEqLam ArithmeticSubmoduleMatrixCondition finrankBound AnalyticOnNhdPolynomialCondition TendstoComapCondition ValuationLamCondition finSuccEquivIdentity aMembership_5)
variable {g r M m n : ℕ}

theorem mPos (h : Lw g M) : 0 < M := let ⟨_, _, h, _⟩ := h.2.1 g (.inl rfl); h.maxIdentity.1
theorem submatrixEqCond (j : Bool) (A B : Pt (g + r)) : (boundedDegreeMembership A B).submatrix (ixImpl j) (ixImpl j) = cond j B A := by
  ext a b; cases j <;> simp [boundedDegreeMembership, ixImpl]
theorem analyticAtSubmodule (j : Bool) (v : submoduleInProof_9 (subgroupEquiv g r)) :
    AnalyticAt ℂ (fun v : submoduleInProof_9 (subgroupEquiv g r) => (fun a b => tj j v a b : Fin (g + r) → Fin (g + r) → ℂ)) v := by
  refine AnalyticAt.pi fun a => AnalyticAt.pi fun b => ?_
  simp only [tj, sym, submatrix_apply, of_apply]
  split_ifs
  all_goals exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : SequenceOfBlowupsCondition.matrixInProof_34 (subgroupEquiv g r) => ℂ) _).analyticAt v
theorem analyticAtGt_49 (b1Impl : B1Impl) (j : Bool) {v : submoduleInProof_9 (subgroupEquiv g r)} (h : tj j v ∈ detEqUniv g r) (y : idealMvPowerSeries_2 (g + r) → ℚ) :
    AnalyticAt ℂ (fun v => linearIndependentEqInl (tj j v) y) v :=
  AnalyticAt.comp (g := fun T' : Fin (g + r) → Fin (g + r) → ℂ => linearIndependentEqInl (Matrix.of T') y)
    (f := fun v a b => tj j v a b) (((b1Impl g r).1 _ h).2.2.1 y) (analyticAtSubmodule j v)
theorem analyticAtGt_17 (b1Impl : B1Impl) (j : Bool) {v : submoduleInProof_9 (subgroupEquiv g r)} (h : tj j v ∈ detEqUniv g r) {c₀ : toLexInProof g M}
    (h0 : OptimalSubvarieties.co M (tj j v) (none, c₀) ≠ 0) (L : ℕ) (a : LtImpl (g + r)) : AnalyticAt ℂ (fun v => mulNotMemNonunits L c₀ (tj j v) a) v :=
  (analyticAtGt_49 b1Impl j h _).div (analyticAtGt_49 b1Impl j h _) h0
theorem inrLeMul_2 {L : ℕ} {a : LtImpl (g + r)} (h : submoduleInProof_39 L a) : ∑ j, |a (.inr (Fin.natAdd g j))| ≤ 4 * L * r := by
  obtain ⟨b, ⟨o, μ, h1, h2⟩, h3⟩ := h
  have : ∀ j, |a (.inr (Fin.natAdd g j))| ≤ 4 * L := fun j => by
    have v : inlIdentity o j = 0 ∨ inlIdentity o j = 1 := by
      cases o with
      | none => exact .inl rfl
      | some p => simp only [inlIdentity, Option.elim]; split_ifs <;> simp
    have e := h2 j
    rw [h3, abs_mul]
    rcases v with v | v <;> rw [v] at e
    · rw [show b _ = 0 by exact_mod_cast e.trans (mul_zero _)]; simp
    · rw [show b _ = μ by exact_mod_cast e.trans (mul_one _)]; norm_num; exact h1
  simpa [mul_comm] using Finset.sum_le_card_nsmul Finset.univ _ _ fun j _ => this j
theorem memNonunitsIffOrGt {F F' : Type} [Field F] [Field F'] {A : Subring F} (φ : A →+* F') {I : submoduleSubmoduleZMod g r M m} {C X : ℕ}
    {ξ : Fin m → F} (hξ : ∀ i, ξ i ∈ A) {t : ExpCondition_3 g r M} (h : Is I C X ξ t) : Is I C X (fun i => val φ (ξ i)) t := by
  have pr : ∀ (s : Finset (elimAddCases g r M)) (f : elimAddCases g r M → Fin m) i, ξ i * ∏ c ∈ s, ξ (f c) = 1 →
      val φ (ξ i) * ∏ c ∈ s, val φ (ξ (f c)) = 1 := fun s f i e => by
    rw [← IntegralClosureBounds.prodIdentity_4 φ s fun c _ => hξ (f c), ← IntegralClosureBounds.algebraMapInProof_2 φ (hξ _) (prod_mem fun c _ => hξ _), e, IntegralClosureBounds.valuationEqOne]
  rcases t with ⟨U, c₁⟩ | ⟨Z, a, c₁⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := h
    exact ⟨h1, pr _ _ _ h2, pr _ _ _ h3, by simp only [h4, IntegralClosureBounds.valuationBound_11 φ (hξ _) (hξ _)], fun c => by
      simp only [← IntegralClosureBounds.valuationBound_11 φ (hξ _) (hξ _), ← IntegralClosureBounds.algebraMapInProof_2 φ (hξ _) (hξ _), h5]⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6Impl, h7, h8Impl⟩ := h
    exact ⟨h1, h2, h3, by simp only [h4], fun c => by simp only [h5], fun c hc => by simp only [h6Impl c hc, IntegralClosureBounds.valueEqZero_2],
      fun c hc => ⟨by simp only [← IntegralClosureBounds.valuationEqUnder φ (hξ _), ← IntegralClosureBounds.algebraMapInProof_2 φ (pow_mem (hξ _) _) (hξ _), (h7 c hc).1],
        by simp only [← IntegralClosureBounds.algebraMapInProof_2 φ (hξ _) (hξ _), (h7 c hc).2, IntegralClosureBounds.valuationEqOne]⟩, h8Impl⟩
theorem valuationEqOne_85 {O : ValuationSubring ℂ} {ι : Type} {s : Finset ι} {f : ι → ℂ} {x : ℂ} (hx : O.valuation x ≤ 1)
    (hf : ∀ i, O.valuation (f i) ≤ 1) (e : x * ∏ i ∈ s, f i = 1) {i : ι} (hi : i ∈ s) : O.valuation (f i) = 1 := by
  classical
  rw [← Finset.mul_prod_erase _ _ hi, mul_left_comm] at e
  refine SiegelModularVarieties.GaloisOrbitLemmas.R.isUnitIdentity (hf i) ?_ e
  rw [map_mul, map_prod]
  exact mul_le_one' hx (Finset.prod_le_one' fun _ _ => hf _)

section
variable {𝕃 : Type} [Field 𝕃] [CharZero 𝕃] {I : submoduleSubmoduleZMod g r M m} {c₀ : toLexInProof g M} {T : Fin (n + 1) → 𝕃} {ξ : Fin m → 𝕃}
  {c Y : ℕ} {MatrixCenDecData : MvPolynomial (Fin (n + 1)) ℤ} {𝒮 : Set (TM g r n m)} {Γ : Subgroup (submoduleAddSubmonoid (subgroupEquiv g r))}
  {ρ : Bool → Γ →* submoduleAddSubmonoid (g + r)} {p : TM g r n m} {C' X Z N : ℕ} {t : ExpCondition_3 g r M} {S : Fin m → ℂ} {ev : subringInProof_12 T →+* ℂ}
theorem condDistinct (C : CastCharZeroIntegerData I c₀ T ξ c Y MatrixCenDecData 𝒮 Γ ρ) (j : Bool) (hp : p ∈ 𝒮) : tj j p.2.1 ∈ detEqUniv g r ∧
    OptimalSubvarieties.co M (tj j p.2.1) (none, c₀) ≠ 0 ∧
      ∀ k, p.2.2 (cond j (I.u' k) (I.u k)) = F.totalDegreeEqAeval (OptimalSubvarieties.co M) (none, c₀) (tj j p.2.1) k := by
  obtain ⟨a1, a2, a3, a4Impl, -, ackBound_3⟩ := (C.pts p hp).1
  cases j
  exacts [⟨a1, a3, fun c => (ackBound_3 c).1⟩, ⟨a2, a4Impl, fun c => (ackBound_3 c).2⟩]
theorem inrIdentityEqArithmeticAction (withReducibleInProof_5 : SequenceOfBlowupsCondition.SubmoduleSubalgebraSubringCondition) (matrixIdentity_5 : LieCondition) (C : CastCharZeroIntegerData I c₀ T ξ c Y MatrixCenDecData 𝒮 Γ ρ) (γ : Γ) (hp : p ∈ 𝒮) (j : Bool) :
    tj j (inrIdentity γ.1 p.2).1 = arithmeticActionImpl (ρ j γ).1 (tj j p.2.1) := by
  obtain ⟨δ, -, e, h⟩ := (matrixIdentity_5 g r g r).2.1 _ _ ((C.comapIffValuation.grp γ).2.2 false) ((C.comapIffValuation.grp γ).2.2 true)
  have h1 := ((withReducibleInProof_5 _ p.2.1).2 γ.1 ((C.comapIffValuation.evalEqFderiv.mem p hp).2 _ γ.2)).2.1
  have h2 := h _ (condDistinct C false hp).1 _ (condDistinct C true hp).1
  rw [← (C.comapIffValuation.detEqFromCols p hp).2, e, ← (C.comapIffValuation.grp γ).1, ← h1] at h2
  change (sym (submoduleInProof_13 γ.1 p.2.1)).submatrix _ _ = _
  rw [h2, submatrixEqCond]; cases j <;> rfl
theorem mulIdentity_33 (withReducibleInProof_5 : SequenceOfBlowupsCondition.SubmoduleSubalgebraSubringCondition) (C : CastCharZeroIntegerData I c₀ T ξ c Y MatrixCenDecData 𝒮 Γ ρ) (x a : Γ) (hp : p ∈ 𝒮) :
    inrIdentity (x * a).1 p.2 = inrIdentity x.1 (inrIdentity a.1 p.2) :=
  Prod.ext ((((withReducibleInProof_5 _ p.2.1).2 a.1 ((C.comapIffValuation.evalEqFderiv.mem p hp).2 _ a.2)).2.2.2 x.1).2) rfl
theorem valueNeZero_104 (C : CastCharZeroIntegerData I c₀ T ξ c Y MatrixCenDecData 𝒮 Γ ρ) (hp : p ∈ 𝒮) : p.1 none ≠ 0 := fun e =>
  (C.comapIffValuation.evalEqFderiv.mem p hp).1 (by simp [mvPolynomialInProof_16, mvPolynomialInProof_26, e])
theorem coreConditionCoeffMembership (C : CastCharZeroIntegerData I c₀ T ξ c Y MatrixCenDecData 𝒮 Γ ρ) (j : Bool) (γ : Γ) : CoreCondition 4 (coeffMembership (ρ j γ).1) 1 := fun a b =>
  dvd_trans (by norm_num) ((C.st j γ).2 a b)
theorem subringMembership_37 (D : Dt I C' t S X Z T ξ ev N) (i : Fin m) : ξ i ∈ subringInProof_12 T := aMembership_5 D.mod.pos (D.mod.hs i).1
theorem subringEqMvPolynomial (D : Dt I C' t S X Z T ξ ev N) (C : CastCharZeroIntegerData I c₀ T ξ c Y MatrixCenDecData 𝒮 Γ ρ) (hp : p ∈ 𝒮) : Is I C' X p.2.2 t ∧
    (∀ i, p.2.2 i ∈ subringInProof_12 p.1) ∧ ∀ Q : MvPolynomial (Fin m) ℤ, T 0 = ξ I.z * MvPolynomial.aeval ξ Q →
      p.1 none = p.2.2 I.z * MvPolynomial.aeval p.2.2 Q := by
  obtain ⟨-, φ, a, b⟩ := C.pts p hp
  have b' : p.2.2 = _ := funext b
  refine ⟨b' ▸ memNonunitsIffOrGt φ (subringMembership_37 D) D.ty, fun i => ?_, fun Q hQ => ?_⟩
  · rw [a, b i]
    exact IntegralClosureBounds.aMemO_2.2 fun O h h' => IntegralClosureBounds.aMemO_2.1 (SiegelModularVarieties.GaloisOrbitLemmas.R.mvPolynomialAevalMem φ (subringMembership_37 D i)) O
      (fun k => by simpa only [finSuccEquivIdentity] using h (finSuccEquiv n k)) h'
  · have := finSuccEquivIdentity (fun i => val φ (T i)) 0
    rw [finSuccEquiv_zero, ← a] at this
    rw [this, hQ, IntegralClosureBounds.algebraMapInProof_2 φ (subringMembership_37 D _) (IntegralClosureBounds.aevalMemAdjoin _ (subringMembership_37 D) Q), IntegralClosureBounds.mvPolynomialIdentity_3 φ (subringMembership_37 D), b']
theorem powMemSubring_2 (hi : ValuationSubringValueGroupCondition) (lw : Lw g M) (D : Dt I C' t S X Z T ξ ev N) (C : CastCharZeroIntegerData I c₀ T ξ c Y MatrixCenDecData 𝒮 Γ ρ) : ∃ e₀ : ℕ → ℕ,
    ∀ p ∈ 𝒮, ∀ (j : Bool) (L k E : ℕ) (a : LtImpl (g + r)), 0 < L → ∑ i, |a (.inr (Fin.natAdd g i))| ≤ 4 * L * k →
      (t.isLeft ∨ e₀ k ≤ E) → p.1 none ^ E * mulNotMemNonunits L c₀ (tj j p.2.1) a ∈ subringInProof_12 p.1 := by
  obtain ⟨e, hi⟩ := hi
  refine ⟨fun k => X * (e * (k ^ 2 + 1)), fun p hp j L k E a hL ha hE => IntegralClosureBounds.aMemO_2.2 fun O h1 h2 => ?_⟩
  obtain ⟨ty, aMembership, natDegreeBound⟩ := subringEqMvPolynomial D C hp
  obtain ⟨p1, p2, p3Impl⟩ := condDistinct C j hp
  have mem : ∀ i, p.2.2 i ∈ O := fun i => IntegralClosureBounds.aMemO_2.1 (aMembership i) O h1 h2
  have le : ∀ i, O.valuation (p.2.2 i) ≤ 1 := fun i => (O.valuation_le_one_iff _).2 (mem i)
  have w1Impl : O.valuation (p.1 none) ≤ 1 := (O.valuation_le_one_iff _).2 (h1 _)
  have v2 : O.valuation 2 = 1 := SiegelModularVarieties.GaloisOrbitLemmas.R.isUnitIdentity (b := 2⁻¹) ((O.valuation_le_one_iff _).2 (by simpa using h2 2))
    ((O.valuation_le_one_iff _).2 (by simpa using h2 2⁻¹)) (by norm_num)
  have key := fun B hB hU => hi g r M c₀ lw.1 (mPos lw) _ p1 O B p2 v2 hB (fun c => p3Impl c ▸ mem _) hU L k a hL ha
  rw [← O.valuation_le_one_iff, map_mul, map_pow]
  rcases t with ⟨U, c₁⟩ | ⟨Z₀, o, c₁⟩
  · refine mul_le_one' (pow_le_one' w1Impl _) ((key 1 le_rfl ⟨U, ty.1, fun c hc => ?_⟩).trans_eq (one_pow _))
    rw [one_mul, ← p3Impl]
    cases j
    exacts [(valuationEqOne_85 (le _) (fun _ => le _) ty.2.1 hc).ge, (valuationEqOne_85 (le _) (fun _ => le _) ty.2.2.1 hc).ge]
  · obtain ⟨-, oneMemPow, powBoundInProof, -, oneBound, -, mulBoundInProof_4, ⟨U, u1, primrecGtUnpair⟩, -⟩ := ty
    obtain ⟨Q, -, hQ⟩ := D.div
    have finsuppStrictBound : 0 < O.valuation (p.1 none) ^ X := pow_pos (zero_lt_iff.2 ((map_ne_zero _).2 (valueNeZero_104 C hp))) _
    have wz : O.valuation (p.1 none) ≤ O.valuation (p.2.2 I.z) := by
      rw [natDegreeBound Q hQ, map_mul]
      exact mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (IntegralClosureBounds.aevalMemAdjoin O mem Q))
    have := key _ ((one_le_inv₀ finsuppStrictBound).2 (pow_le_one' w1Impl X)) ⟨U, u1, fun c hc => by
      have hc' := mulBoundInProof_4 c (Finset.disjoint_left.1 primrecGtUnpair hc)
      have e1 : p.2.2 (cond j (I.u' c) (I.u c)) = p.2.2 (I.u c) := by cases j; exacts [rfl, oneBound c]
      have e2 := congrArg O.valuation hc'.1
      rw [map_pow, map_mul, map_pow, SiegelModularVarieties.GaloisOrbitLemmas.R.isUnitIdentity (le _) (le _) hc'.2, mul_one] at e2
      rw [le_inv_mul_iff₀ finsuppStrictBound, mul_one, ← p3Impl, e1]
      calc _ ≤ O.valuation (p.2.2 I.z) ^ X := pow_le_pow_left' wz X
        _ ≤ O.valuation (p.2.2 I.z) ^ o c := pow_le_pow_right_of_le_one' (le _) (powBoundInProof c)
        _ ≤ _ := e2 ▸ (pow_le_pow_right_of_le_one' (le _) oneMemPow).trans_eq (pow_one _)⟩
    refine (mul_le_mul' (pow_le_pow_right_of_le_one' w1Impl (hE.resolve_left (by simp))) this).trans_eq ?_
    rw [pow_mul, ← mul_pow, mul_inv_cancel₀ finsuppStrictBound.ne', one_pow]
end
end OptimalSubvarieties.ThetaGaloisOrbits.subgroupInProof_6
