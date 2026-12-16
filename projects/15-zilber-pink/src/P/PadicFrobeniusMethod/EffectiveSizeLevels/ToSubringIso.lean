import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.SubringMembership
set_option autoImplicit false
noncomputable section
namespace PureShimura.ChevalleyGroups.TwoValMulTheory
open Matrix PureShimura.L Decompositions IsLocalRing
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
open PadicFrobenius (matrixInProof_24)
variable {n l : ℕ} {H : SingleSubmoduleSpanCoprimeData n l} {Λ Λ' : LtImpl l} {ν μ : Fin l → ℤ} {p ε : ℕ} {K F : Type} [Field K] [Field F] (E : matrixInProof_24 p ε K F)
  {g b : FlipCondition n K} {ϱ realInProof_38 : FlipCondition n F}
variable (H) in
def ToSubringRangeCondition : Prop := ∀ Λ, ∀ g ∈ G H Λ E.O.toSubring, ((List.range ε).map fun j => g.map (E.τ ^ j : F ≃+* F)).prod = 1 →
  ∃ k ∈ G H Λ E.O.toSubring, ∃ ν, k * g = H.finrankEqSubmodule ν E.ζ * k.map E.τ
variable (H) in
def ToSubringIntCondition : Prop := ∀ Λ, ∀ g ∈ G H Λ E.W.toSubring, ∃ h ∈ G H Λ E.W.toSubring, h * g = h.map E.σ
theorem toSubringMembership (a) (h : a ∈ E.W.toSubring) : E.σ a ∈ E.W.toSubring := (E.int _).1 (E.overSpec.1 a ▸ (E.iso _).1.2 ((E.int a).2 h))
theorem CsImpl (g : FlipCondition n K) : (g.map E.σ).map E.ι = (g.map E.ι).map E.s := Matrix.ext fun _ _ => (E.overSpec.1 _).symm
theorem MvPolynomialTotalDegreeCondition (g : FlipCondition n K) : (g.map E.ι).map E.τ = g.map E.ι := Matrix.ext fun _ _ => (E.overSpec.2.2.2.2.2.2.1 _).2 ⟨_, rfl⟩
theorem unitsEqMul_2 : Units.map (E.s : F →+* F) E.v = 1 * E.v := Units.ext (E.overSpec.2.1.trans (one_mul _).symm)
theorem unitsEqMul : Units.map (E.τ : F →+* F) E.v = E.ζ * E.v := Units.ext E.overSpec.2.2.1
theorem unitsIdentity_9 : Units.map (E.σ : K →+* K) E.ϖ = E.ϖ := Units.ext (show E.σ E.ϖ.1 = _ by rw [E.isDiscreteValuationRingNeTop.2.2.1, map_natCast])
theorem submoduleIdentity_83 (ν) : (H.finrankEqSubmodule ν E.v).map E.s = H.finrankEqSubmodule ν E.v := (mapMatrixEqUnits (E.s : F →+* F) ν _).trans (by rw [unitsEqMul_2, one_mul])
theorem mulIdentity_1260 (ν) : (H.finrankEqSubmodule ν E.v).map E.τ = H.finrankEqSubmodule ν E.ζ * H.finrankEqSubmodule ν E.v := (mapMatrixEqUnits (E.τ : F →+* F) ν _).trans (by rw [unitsEqMul, ofIsomorphicEquiv])
theorem subalgebraToRingHomEq (ν) : (H.finrankEqSubmodule ν E.ϖ).map E.σ = H.finrankEqSubmodule ν E.ϖ := (mapMatrixEqUnits (E.σ : K →+* K) ν _).trans (by rw [unitsIdentity_9])
theorem tailIdentityMatrixEq : mapDomainEqDegree H ν E (g.map E.σ) = (mapDomainEqDegree H ν E g).map E.s := by simp only [tailIdentity, Matrix.map_mul, submoduleIdentity_83, CsImpl]
variable (γ : TopSubringTopEquivLeftInvEqRightData H E.W.toSubring)
include γ
theorem submoduleMatrixTwo {c} (u : IsUnit (c.factorial : E.W.toSubring)) (h : ∀ Λ (O : Type) [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    [IsAdicComplete (maximalIdeal O) O] [IsAlgClosed (ResidueField O)] (σ : O →+* O) (q : ℕ) (θ : FlipCondition _ O), 2 ≤ q →
    SubringLamCondition c (⊤ : Subring O) → (∀ a, σ a - a ^ q ∈ maximalIdeal O) → Lie.IsUnitCondition H.L θ → (∀ i j, θ i j ≠ 0 → (H.wt i ∈ Λ ↔ H.wt j ∈ Λ)) →
    ∀ g ∈ G H Λ (⊤ : Subring O), ∃ h ∈ G H Λ (⊤ : Subring O), h * g * θ = θ * h.map σ) : ToSubringIntCondition H E := fun Λ g a => by
  obtain ⟨M, m, rfl⟩ := Decompositions.gEqSubtype γ.d.two a
  have := E.isDiscreteValuationRingNeTop.1.1
  have := E.tendstoGtCompletion.1
  have := E.tendstoGtCompletion.2.2.1
  obtain ⟨y, y1Impl, y2⟩ := h Λ E.W (((E.σ : K →+* K).comp E.W.subtype).codRestrict E.W fun a => toSubringMembership E _ a.2) p 1
    E.isDiscreteValuationRingNeTop.2.2.2.2.1.two_le (subringInProof_78 u) (fun a => (isLocalRingIffValuation E.isDiscreteValuationRingNeTop.1 _).2 (addBoundZMod E (r := ε - 1) (by
      have := ((E.iso _).2.2 ((E.int _).2 a.2)).1
      rw [E.overSpec.1, ← map_pow, ← map_sub, div_eq_mul_inv, ← Units.val_inv_eq_inv_val, ← _root_.zpow_neg_one] at this
      rwa [map_mul, ← _root_.zpow_neg_one, powIdentity_97, mul_right_comm, ← Units.val_mul, ← _root_.zpow_add, mul_comm,
        show (ε : ℤ) * -1 + (ε - 1) = -1 by ring]) (by omega))) ⟨isUnit_one, submonoidDepCondition⟩
    (fun i j f => by rw [show i = j from by_contra fun z => f (one_apply_ne z)]) M m
  rw [mul_one, one_mul] at y2
  exact ⟨_, generalLinearGroupMembership γ.d.two y1Impl, (map_mul _ _ _).symm.trans (congrArg E.W.toSubring.subtype.mapMatrix y2)⟩
theorem canonicalHeights_11 {c} (u : IsUnit (c.factorial : E.W.toSubring)) (u' : IsUnit (ε : E.W.toSubring)) (h : ∀ Λ (O : Type) [CommRing O]
    [IsLocalRing O] [IsAdicComplete (maximalIdeal O) O] [IsAlgClosed (ResidueField O)] (τ : O →+* O) (e : ℕ) (ζ : Oˣ),
    SubringLamCondition c (⊤ : Subring O) → IsUnit (e : O) → IsPrimitiveRoot (residue O ζ) e → ζ ^ e = 1 → τ ^ e = 1 →
    (∀ a, τ a - a ∈ maximalIdeal O) → ∀ g ∈ G H Λ (⊤ : Subring O), ((List.range e).map fun j => g.map (τ ^ j : O →+* O)).prod = 1 →
    ∃ k ∈ G H Λ (⊤ : Subring O), ∃ ν, k * g = H.finrankEqSubmodule ν ζ * k.map τ) : ToSubringRangeCondition H E := fun Λ g a b => by
  obtain ⟨M, m, rfl⟩ := Decompositions.gEqSubtype (toSubringInProof_2 E γ).d.two a
  have := E.tendstoGtCompletion.2.1
  have := E.tendstoGtCompletion.2.2.2
  obtain ⟨τ, t1⟩ : ∃ τ : E.O →+* E.O, ∀ a, (τ a).1 = E.τ a :=
    ⟨((E.τ : F →+* F).comp E.O.subtype).codRestrict E.O fun a => (E.iso _).2.1.2 a.2, fun _ => rfl⟩
  have t2 : ∀ (j : ℕ) a, ((τ ^ j) a).1 = (E.τ ^ j : F ≃+* F) a := fun j a => by
    induction j with
    | zero => rfl
    | succ j ih => rw [pow_succ', pow_succ']; exact (t1 _).trans (congrArg _ ih)
  obtain ⟨ζ, z1Impl⟩ : ∃ ζ : E.Oˣ, Units.map (E.O.subtype : E.O →* F) ζ = E.ζ := ⟨⟨⟨_, (zModMemSubring E).1⟩, ⟨_, (zModMemSubring E).2⟩,
    Subtype.ext E.ζ.mul_inv, Subtype.ext E.ζ.inv_mul⟩, rfl⟩
  have z2Impl : ζ ^ ε = 1 := Units.map_injective (f := (E.O.subtype : E.O →* F)) Subtype.val_injective (by
    rw [map_pow, z1Impl, map_one, E.overSpec.2.2.2.2.2.1])
  obtain ⟨k, k1Impl, ν, k2Impl⟩ := h Λ E.O τ ε ζ (subringInProof_78 (map_natCast (jW E) _ ▸ u.map (jW E) :)) (map_natCast (jW E) _ ▸ u'.map (jW E) :)
    ⟨by rw [← map_pow, ← Units.val_pow_eq_pow_val, z2Impl, Units.val_one, map_one], fun i f => E.overSpec.2.2.2.2.2.2.2 i (by
      rw [← map_pow, ← sub_eq_zero, ← map_one (residue E.O), ← map_sub, residue_eq_zero_iff, isLocalRingIffValuation E.isDiscreteValuationRingNeTop.2.1] at f
      rwa [div_eq_inv_mul, ← Units.val_inv_eq_inv_val, ← z1Impl])⟩ z2Impl
    (RingHom.ext fun a => Subtype.ext ((t2 ε a).trans (by rw [E.overSpec.2.2.2.2.1]; rfl))) (fun a => (isLocalRingIffValuation E.isDiscreteValuationRingNeTop.2.1 _).2 (by
      have := ((E.iso _).2.2 a.2).2.1
      rwa [div_eq_inv_mul, ← Units.val_inv_eq_inv_val, ← t1] at this)) M m
    (map_injective Subtype.val_injective (show E.O.subtype.mapMatrix _ = E.O.subtype.mapMatrix _ by
      rw [map_list_prod, List.map_map, map_one, ← b]
      exact congrArg _ (List.map_congr_left fun j _ => Matrix.ext fun _ _ => t2 j _)))
  refine ⟨_, generalLinearGroupMembership (toSubringInProof_2 E γ).d.two k1Impl, ν, (map_mul _ _ _).symm.trans ((congrArg E.O.subtype.mapMatrix k2Impl).trans ?_)⟩
  rw [map_mul, mapMatrixEqUnits, z1Impl]
  exact congrArg _ (Matrix.ext fun _ _ => t1 _)
theorem fieldIdentity (ta : ToSubringRangeCondition H E) (le : Λ' ≤ Λ) (h : ϱ ∈ G H Λ ⊤) (e : ϱ * realInProof_38 = 1) (a : realInProof_38 * ϱ.map E.τ ∈ G H Λ' E.O.toSubring) :
    ∃ g ∈ G H Λ (⊤ : Subring K), ∃ ν, (∀ i, |H.wt i ⬝ᵥ ν| ≤ ε) ∧ ∃ k ∈ G H Λ' E.O.toSubring, ϱ = g.map E.ι * (H.finrankEqSubmodule ν E.v * k) := by
  have c : ∀ N, ((List.range N).map fun j => (realInProof_38 * ϱ.map E.τ).map (E.τ ^ j : F ≃+* F)).prod = realInProof_38 * ϱ.map (E.τ ^ N : F ≃+* F) :=
    fun N => by
      induction N with
      | zero => exact (mul_eq_one_comm.1 e).symm
      | succ N ih => rw [List.prod_range_succ, ih, Matrix.map_mul, mul_assoc, overEqLift (oneIdentity_15 _ e), pow_succ]; rfl
  obtain ⟨k, k1Impl, ν, k2Impl⟩ := ta _ _ a (by rw [c, E.overSpec.2.2.2.2.1]; exact mul_eq_one_comm.1 e)
  obtain ⟨η, b⟩ := matrixGt_24 γ.d.hasFDerivAtIdentity (toAffinePoint_6 E) ν
  rw [← sub_add_cancel ν ((ε : ℤ) • η), ← singleEqMul, smulIdentity, zpow_natCast, E.overSpec.2.2.2.2.2.1, singleIdentity_10, mul_one] at k2Impl
  generalize ν - (ε : ℤ) • η = ν at b k2Impl
  obtain ⟨k3, k4, k5⟩ := mulIdentity_117 (equivFinInProof E γ).d.toTwoFamGenSymData k1Impl
  obtain ⟨g, hg⟩ := totalDegreeIffEval E (M := ϱ * (k⁻¹ * H.finrankEqSubmodule (-ν) E.v)) (by
    rw [Matrix.map_mul, Matrix.map_mul, mulIdentity_1260, ← overEqLift e (ϱ.map _), ← overEqLift k5 (realInProof_38 * _), k2Impl]
    simp only [mul_assoc, overEqLift (oneIdentity_15 E.τ k4), overEqLift (powIdentity_13 ν E.ζ)])
  exact ⟨g, subStrictBound (dotProductInProof E γ) E.ι (hg ▸ mul_mem h (mul_mem (biSupMonoComapLe le (diffHj le_top k3)) (Decompositions.gMembership (subringMembership_5 _ _)))), ν, b, k, k1Impl, by
    simp only [hg, mul_assoc, overEqLift (mulEqOne_24 ν E.v), k5, mul_one]⟩
theorem existsSubring_21 (L : ∀ v ∈ Λ', (ε : ℤ) ∣ v ⬝ᵥ ν) (h : g ∈ G H Λ' ⊤) : ∃ j ∈ G H Λ' (⊤ : Subring K), mapDomainEqDegree H ν E j = g.map E.ι := by
  obtain ⟨j, hj⟩ := totalDegreeIffEval E (M := H.finrankEqSubmodule ν E.v * g.map E.ι * H.finrankEqSubmodule (-ν) E.v) (Matrix.ext fun a b => by
    rw [map_apply, mulEqPow_8, dotProduct_neg, ← sub_eq_add_neg, ← sub_dotProduct, map_apply]
    refine (E.overSpec.2.2.2.2.2.2.1 _).2 ((eq_or_ne (g a b) 0).elim (fun z => ⟨0, by simp [z]⟩) fun z => ?_)
    obtain ⟨r, e⟩ := L _ (by_contra fun f => z (gMemSubmodule h a b f))
    exact ⟨_, by rw [e, ← powIdentity_97, ← map_mul]⟩)
  exact ⟨j, subStrictBound (dotProductInProof E γ) E.ι (hj ▸ mul_mem (mul_mem (Decompositions.gMembership (subringMembership_5 _ _)) (topMembership_5 E γ h)) (Decompositions.gMembership (subringMembership_5 _ _))), by
    simp only [tailIdentity, hj, mul_assoc, overEqLift (mulEqOne_24 ν E.v), mulEqOne_24, mul_one]⟩
theorem toSubringMembership_9 (la : ToSubringIntCondition H E) (hν : ∀ i, |H.wt i ⬝ᵥ ν| ≤ ε) (h : submoduleSubmonoidEnd H Λ E.W.toSubring E.ϖ g 0) (c : mapDomainEqDegree H ν E g ∈ subringInProof_86 E.O.toSubring) :
    ∃ j ∈ G H Λ (⊤ : Subring K), mapDomainEqDegree H ν E j ∈ G H Λ E.O.toSubring ∧ j⁻¹ * g * j.map E.σ ∈ G H Λ E.W.toSubring := by
  have hBsInProof := (dotProductInProof E γ).d.toTwoFamGenSymData
  obtain ⟨Λ', L⟩ : ∃ Λ' : LtImpl l, ∀ v, v ∈ Λ' ↔ v ∈ Λ ∧ (ε : ℤ) ∣ v ⬝ᵥ ν := ⟨Λ ⊓ (AddSubgroup.zmultiples (ε : ℤ)).comap
    (AddMonoidHom.mk' (· ⬝ᵥ ν) fun a b => add_dotProduct a b ν), fun v => and_congr_right' Int.mem_zmultiples_iff⟩
  have le : Λ' ≤ Λ := fun v a => ((L v).1 a).1
  obtain ⟨k, k1Impl, k2Impl⟩ := evalIffAeval E γ hν L h c
  obtain ⟨y, y1Impl, y2⟩ := la _ k k1Impl
  obtain ⟨hRLeY, maxInProof, ofRealInv⟩ := mulIdentity_117 hBsInProof y1Impl
  obtain ⟨j, j1Impl, j2Impl⟩ := existsSubring_21 E γ (ν := ν) (fun v a => ((L v).1 a).2) (diffHj le_top hRLeY)
  replace j1Impl := biSupMonoComapLe le j1Impl
  obtain ⟨hValuationSubringGtPowerSeries, hPowerSeriesGt, gcdCondition_10⟩ := mulIdentity_117 hBsInProof j1Impl
  refine ⟨j, j1Impl, j2Impl ▸ toSubringMembership_2 E γ (biSupMonoComapLe le hRLeY), xGtFromCols E γ hν (mul_mem (mul_mem hValuationSubringGtPowerSeries h.zModIff)
    (supLeMaxBoundMem (E.σ : K →+* K) hBsInProof.two (fun _ _ => trivial) j1Impl)) ?_⟩
  have := k2Impl.cjImpl ((subringIff_23 E).2 (mMemSubring γ y1Impl)) ((subringIff_23 E).2 (mMemSubring γ (supLeMaxBoundMem (E.σ : K →+* K) hBsInProof.two (toSubringMembership E) hRLeY)))
  rw [← Matrix.map_mul, ← Matrix.map_mul, y2, RingHom.coe_coe, oneIdentity_15 E.σ maxInProof, Matrix.map_one _ E.ι.map_zero E.ι.map_one] at this
  rwa [map_mul, map_mul, tailIdentityMatrixEq, j2Impl, ← CsImpl, left_inv_eq_right_inv (show mapDomainEqDegree H ν E j⁻¹ * y⁻¹.map E.ι = 1 by
    rw [← j2Impl, ← map_mul, gcdCondition_10, map_one]) (oneIdentity_15 E.ι ofRealInv)]
theorem cardBound_65 (ta : ToSubringRangeCondition H E) (la : ToSubringIntCondition H E) (hp : 2 * ε < p) (c : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1)
    (hb : ToMonoidHomUnderTheory.AddMonoidAlgebraCondition H Λ E.W.toSubring E.ϖ μ b) (bs : b.map E.σ = b) (h : ϱ ∈ G H Λ ⊤) (e : ϱ * realInProof_38 = 1)
    (d : realInProof_38 * b.map E.ι * ϱ ∈ T H ⊤) (a : realInProof_38 * ϱ.map E.s ∈ N H Λ E.O.toSubring) (a' : realInProof_38 * ϱ.map E.τ ∈ N H Λ E.O.toSubring) :
    ∃ (w : diagonalFMembershipDiagonal l) (m : ℕ → Fin l → ℤ), ProjectiveVarietiesCondition H w (realInProof_38 * ϱ.map E.τ) ∧ (∀ i v, w v ⬝ᵥ m (i + 1) = v ⬝ᵥ m i) ∧ m ε = m 0 ∧
      (∀ i a, |H.wt a ⬝ᵥ m i| ≤ 1) ∧ (∃ s ∈ G H Λ E.W.toSubring, ∃ w, ProjectiveVarietiesCondition H w s ∧ ∀ v, w v ⬝ᵥ m 0 = v ⬝ᵥ μ) ∧
      ∃ g ∈ G H Λ (⊤ : Subring K), ∃ ν, (∀ i, |H.wt i ⬝ᵥ ν| ≤ ε) ∧ (∃ k ∈ G H (evalGt Λ (∑ i ∈ Finset.range ε, m i)) E.O.toSubring,
        ϱ = g.map E.ι * (H.finrankEqSubmodule ν E.v * k)) ∧ ∃ y : FlipCondition n K, g⁻¹ * (y * g).map E.σ ∈ G H Λ E.W.toSubring ∧
        realInProof_38 * y.map E.ι * ϱ ∈ T H E.O.toSubring ∧ realInProof_38 * y.map E.ι * ϱ * logBound_4 H (sumIffAeval E m) = realInProof_38 * b.map E.ι * ϱ := by
  have σ := γ.d.hasFDerivAtIdentity
  have hBsInProof := (dotProductInProof E γ).d.toTwoFamGenSymData
  have finiteIndexInProof_23 := (equivFinInProof E γ).d.toTwoFamGenSymData
  have hMapMatrix := toSubringInProof_2 E γ
  have φ := isUnitMemMaximalIdeal E.isDiscreteValuationRingNeTop.2.1
  have ψ := isUnitMemMaximalIdeal E.isDiscreteValuationRingNeTop.1
  obtain ⟨w, hw⟩ := existsToSubringSubtype hMapMatrix a'
  obtain ⟨w', hw'⟩ := existsToSubringSubtype hMapMatrix a
  have o : padicIntIffValuation w ^ ε = 1 := oneIdentity_195 σ fun i => by_contra fun f => one_ne_zero ((one_apply_eq i).symm.trans
    ((existsNeZeroInjective (show 1 = realInProof_38 * ϱ.map (E.τ ^ ε : F ≃+* F) by rw [E.overSpec.2.2.2.2.1]; exact (mul_eq_one_comm.1 e).symm) i i).trans
      (computableGtPow_5 E.τ e hw ε i i (Ne.symm f))))
  obtain ⟨χ, x1, x2Impl⟩ := aevalIdentity_3 (H := H) E.isDiscreteValuationRingNeTop.2.2.2.2.2 o
  have lv : ∀ {M : FlipCondition n F} {w η}, M ∈ N H Λ E.O.toSubring → ProjectiveVarietiesCondition H w M → (∀ v, w v ⬝ᵥ η = v ⬝ᵥ η) → M ∈ G H (evalGt Λ η) E.O.toSubring :=
    fun a b c => fderivInProof hMapMatrix.x hMapMatrix.d a.1 fun i j f => b i j fun z => f (by rw [z, c])
  obtain ⟨g, g0Impl, ν, hν, k, k1Impl, r⟩ := fieldIdentity E γ ta (Λ' := evalGt Λ χ) inf_le_left h e (lv a' hw x1)
  obtain ⟨g1, g2, continuousLinearMapInProof⟩ := mulIdentity_117 hBsInProof g0Impl
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = H.finrankEqSubmodule ν E.v * k := ⟨_, rfl⟩
  have hEMembership_2 : θ ∈ G H (evalGt Λ χ) ⊤ := hθ ▸ mul_mem (Decompositions.gMembership (subringMembership_5 _ _)) (diffHj le_top k1Impl)
  obtain ⟨hStarIdentity, valuationSubringInProof_117, hLinInProof⟩ := mulIdentity_117 finiteIndexInProof_23 hEMembership_2
  rw [← hθ] at r
  obtain rfl : realInProof_38 = θ⁻¹ * g⁻¹.map E.ι := left_inv_eq_right_inv (mul_eq_one_comm.1 e) (r ▸ mulEqOne_6 (oneIdentity_15 E.ι g2) valuationSubringInProof_117)
  have pairIdentity : ∀ y : FlipCondition n K, θ⁻¹ * g⁻¹.map E.ι * y.map E.ι * ϱ = θ⁻¹ * (g⁻¹ * y * g).map E.ι * θ := fun y => by
    simp only [r, Matrix.map_mul, mul_assoc]
  obtain ⟨μ', t1, t2, t3Impl⟩ := evalGtIdentity γ ψ c hb g0Impl (η := χ) (subStrictBound (dotProductInProof E γ) E.ι (by
    have := mul_mem (mul_mem hEMembership_2 (Decompositions.gMembership d)) hStarIdentity
    rwa [pairIdentity, mul_assoc θ⁻¹, overEqLift valuationSubringInProof_117, mul_assoc _ θ, valuationSubringInProof_117, mul_one] at this))
  choose D hD using evalIdentity_3 w
  have m1 : ∀ i v, w v ⬝ᵥ D^[i + 1] μ' = v ⬝ᵥ D^[i] μ' := fun i v => by rw [Function.iterate_succ_apply', hD]
  have prodEqMul : D^[ε] μ' = D^[0] μ' := by
    have : ∀ i v, (padicIntIffValuation w ^ i) v ⬝ᵥ D^[i] μ' = v ⬝ᵥ μ' := fun i v => by
      induction i with
      | zero => rfl
      | succ i ih => rw [pow_succ', ← ih]; exact m1 i _
    exact dotProduct_eq _ _ fun v => by rw [dotProduct_comm, dotProduct_comm _ v]; exact (o ▸ this ε v :)
  have maxLeMaxRightMap : ∀ i a, |H.wt a ⬝ᵥ D^[i] μ'| ≤ 1 := fun i => by
    induction i with
    | zero => exact t2
    | succ i ih =>
      intro j
      obtain ⟨j', f, -⟩ := (hw.fderivIdentity (mulIdentity_117 finiteIndexInProof_23 a'.1).2.1).ex finiteIndexInProof_23 (mulIdentity_117 finiteIndexInProof_23 a'.1).1 j
      rw [← w.apply_symm_apply (H.wt j), m1, ← f]
      exact ih j'
  refine ⟨w, fun i => D^[i] μ', hw, m1, prodEqMul, maxLeMaxRightMap, t3Impl, ?_⟩
  change submoduleSubmonoidEnd _ _ _ _ _ ((fun i => D^[i] μ') 0) at t1
  change ∀ i v, _ ⬝ᵥ (fun i => D^[i] μ') (i + 1) = _ ⬝ᵥ (fun i => D^[i] μ') i at m1
  change (fun i => D^[i] μ') ε = (fun i => D^[i] μ') 0 at prodEqMul
  change ∀ i a, |_ ⬝ᵥ (fun i => D^[i] μ') i| ≤ 1 at maxLeMaxRightMap
  generalize (fun i => D^[i] μ') = m at *
  have modelInProof : ∀ v, w v ⬝ᵥ ∑ i ∈ Finset.range ε, m i = v ⬝ᵥ ∑ i ∈ Finset.range ε, m i := fun v => by
    conv_lhs => rw [← toAdditiveInProof m prodEqMul]
    simp only [dotProduct_sum, m1]
  obtain ⟨t, s1, s2, k₀, s3Impl, s4Impl, -⟩ := subgroupEquivEval E valuationSubringInProof_117 (w := w) (by
    rwa [r, Matrix.map_mul, MvPolynomialTotalDegreeCondition, mul_assoc, overEqLift (oneIdentity_15 E.ι continuousLinearMapInProof)] at hw) γ hν k1Impl hθ m1 prodEqMul maxLeMaxRightMap (fun i f => x2Impl _ modelInProof i f.2) hp
  obtain ⟨cardGt, synthInstanceCheckSynthOrder, valuationSubringMembership⟩ := mulIdentity_117 hBsInProof s1
  have univPiFinset : submoduleSubmonoidEnd H (evalGt Λ χ) E.W.toSubring E.ϖ (g⁻¹ * b * g * t⁻¹) 0 := add_neg_cancel (m 0) ▸ t1.mul (submoduleSubmonoidEnd.fderivIdentity hBsInProof (by
    have := ((submoduleSubmonoidEnd.G s4Impl).subalgebraGtMul (.finrankEqSubmodule (ϖ := E.ϖ) (m 0))).addZeroSubmoduleMatrix (.G (mulIdentity_117 hBsInProof s3Impl).1)
    rwa [mul_assoc _ (H.finrankEqSubmodule (-m 0) _), mulEqOne_24, mul_one, mul_assoc, (mulIdentity_117 hBsInProof s3Impl).2.1, mul_one] at this) synthInstanceCheckSynthOrder)
  have f1 : θ⁻¹ * (g⁻¹ * b * g * t⁻¹).map E.ι * θ * logBound_4 H (sumIffAeval E m) = θ⁻¹ * g⁻¹.map E.ι * b.map E.ι * ϱ := by
    rw [pairIdentity, mul_assoc _ θ, ← mul_one (θ * _), ← hLinInProof, ← mul_assoc (θ * _), ← s2, ← mul_assoc, mul_assoc θ⁻¹, ← Matrix.map_mul,
      mul_assoc _ t⁻¹, valuationSubringMembership, mul_one]
  generalize g⁻¹ * b * g * t⁻¹ = y at univPiFinset f1
  obtain ⟨η, u, u1, primrecGtUnpair⟩ := toSubringEqMul_2 φ d
  have i1Impl := subringMembership hMapMatrix φ (E.τ : F →+* F) (fun a => (E.iso a).2.1.2) (zModMemSubring E) (unitsEqMul E) e (MvPolynomialTotalDegreeCondition E b) a'.1 hw u1 primrecGtUnpair
  have i2Impl := subringMembership hMapMatrix φ (E.s : F →+* F) (fun a => (E.iso a).1.2) (one_mem _) (unitsEqMul_2 E) e ((CsImpl E b).symm.trans (by rw [bs])) a.1 hw' u1 primrecGtUnpair
  obtain ⟨u', wittVector, u4⟩ : ∃ u' ∈ T H E.O.toSubring, θ⁻¹ * y.map E.ι * θ = u' * H.finrankEqSubmodule (η - ∑ i ∈ Finset.range ε, m i) E.v := by
    refine ⟨_, mul_mem u1 (coeffIff.2 ⟨fun s => (∏ i ∈ Finset.range ε, (-E.ζ ^ i) ^ m i s)⁻¹, fun s => inv_mem (prod_mem fun i _ =>
      zpow_mem (show -E.ζ ^ i ∈ E.O.toSubring.toSubmonoid.units from ⟨E.O.toSubring.neg_mem (pow_mem (zModMemSubring E) i).1,
        E.O.toSubring.neg_mem (pow_mem (zModMemSubring E) i).2⟩) _), rfl⟩),
      (IsUnit.of_mul_eq_one _ (logBoundEqOne (H := H) (sumIffAeval E m))).mul_right_cancel ?_⟩
    rw [f1, primrecGtUnpair, logBoundIdentity_2, logBoundIdentity_2, mul_assoc, mul_assoc, logBoundIdentity, logBoundIdentity]
    refine congrArg (u * logBound_4 H ·) (funext fun s => ?_)
    simp only [Pi.mul_apply, sumIffAeval, zzImpl, ← neg_mul, mul_zpow, Finset.prod_mul_distrib, Pi.sub_apply, Finset.sum_apply]
    rw [mul_left_comm (E.v ^ _), inv_mul_cancel_left, show ∏ i ∈ Finset.range ε, E.v ^ m i s = E.v ^ ∑ i ∈ Finset.range ε, m i s by
      induction Finset.range ε using Finset.cons_induction <;> simp [*, _root_.zpow_add], ← _root_.zpow_add, sub_add_cancel]
  obtain rfl : η = ∑ i ∈ Finset.range ε, m i := sub_eq_zero.1 (qEqZero_10 (Λ := evalGt Λ χ) σ (sub_zero (η - _) ▸ subMemAddSubgroup φ hMapMatrix
    ((submoduleSubmonoidEnd.G (Decompositions.gMembership wittVector)).subalgebraGtMul (.finrankEqSubmodule _)) (u4 ▸ submoduleSubmonoidEnd.cjImpl φ finiteIndexInProof_23 hEMembership_2 valuationSubringInProof_117 (univPiFinset.map E.ι hBsInProof.two fun a => (E.int a).2).aevalIff))
      fun i f => x2Impl _ (fun v => by rw [dotProduct_sub, dotProduct_sub]; exact congrArg₂ _ (i1Impl v) (modelInProof v)) i f.2)
  rw [sub_self, oneIdentity_29, mul_one] at u4
  have le : ∀ i, H.wt i ∈ evalGt Λ χ → H.wt i ∈ evalGt Λ (∑ i ∈ Finset.range ε, m i) := fun i f => subalgebraIff.2 ⟨f.1, x2Impl _ modelInProof i f.2⟩
  have n1 := lv a hw' i2Impl
  have f2 : (g⁻¹ * g.map E.σ).map E.ι = θ * (θ⁻¹ * g⁻¹.map E.ι * ϱ.map E.s) * θ⁻¹.map E.s := by
    simp only [r, Matrix.map_mul, CsImpl, mul_assoc, overEqLift valuationSubringInProof_117, oneIdentity_15 E.s valuationSubringInProof_117, mul_one]
  obtain ⟨k2Impl, k3, k4⟩ := mulIdentity_117 finiteIndexInProof_23 k1Impl
  obtain ⟨j, j1Impl, j2Impl, hValuationSubringGtPowerSeries⟩ := toSubringMembership_9 E γ la hν ((evalGtToSubring γ ψ (E.σ : K →+* K) (toSubringMembership E) (unitsIdentity_9 E) g0Impl (subStrictBound (dotProductInProof E γ) E.ι (f2.symm ▸
    mul_mem (mul_mem (gMembership_10 hEMembership_2 le) (diffHj le_top n1)) (supLeMaxBoundMem (E.s : F →+* F) finiteIndexInProof_23.two (fun _ _ => trivial) (gMembership_10 hStarIdentity le))))).subalgebraGtMul
      ((univPiFinset.mono le).map (E.σ : K →+* K) hBsInProof.two (toSubringMembership E)).aevalIff) (by
    convert mMemSubring hMapMatrix (mul_mem (mul_mem (gMembership_10 k1Impl le) n1) (supLeMaxBoundMem (E.s : F →+* F) finiteIndexInProof_23.two (fun a => (E.iso a).1.2)
      (mul_mem (Decompositions.gMembership wittVector) (gMembership_10 k2Impl le)))) using 1
    rw [RingHom.coe_coe, RingHom.coe_coe, tailIdentity, Matrix.map_mul, f2, CsImpl, ← u4, mul_assoc _ θ k⁻¹,
      show θ * k⁻¹ = H.finrankEqSubmodule ν E.v by rw [hθ, mul_assoc, k3, mul_one], show k = H.finrankEqSubmodule (-ν) E.v * θ by rw [hθ, overEqLift (mulEqOne_24 _ _)]]
    simp only [Matrix.map_mul, submoduleIdentity_83, mul_assoc])
  obtain ⟨hPowerSeriesGt, gcdCondition_10, hMulLeMulOfNonnegLeftIdentity_7⟩ := mulIdentity_117 finiteIndexInProof_23 j2Impl
  have f3Impl : g⁻¹ * (g * y * g⁻¹) * g = y := by rw [mul_assoc g, overEqLift continuousLinearMapInProof, mul_assoc, continuousLinearMapInProof, mul_one]
  refine ⟨_, mul_mem g0Impl (biSupMonoComapLe inf_le_left j1Impl), ν, hν, ⟨_, mul_mem hPowerSeriesGt (gMembership_10 k1Impl le), ?_⟩, g * y * g⁻¹, ?_,
    by rw [pairIdentity, f3Impl, u4]; exact wittVector, by rw [pairIdentity, f3Impl, f1]⟩
  · rw [r, hθ, Matrix.map_mul, mul_assoc, ← mul_assoc (j.map _), ← overEqLift (powIdentity_13 ν E.v) (j.map E.ι * _), ← mul_assoc (H.finrankEqSubmodule (-ν) _),
      ← tailIdentity, mul_assoc, overEqLift gcdCondition_10]
  · convert biSupMonoComapLe inf_le_left hValuationSubringGtPowerSeries using 1
    simp only [Matrix.mul_inv_rev, mul_assoc, overEqLift continuousLinearMapInProof, Matrix.map_mul, RingHom.coe_coe]
end PureShimura.ChevalleyGroups.TwoValMulTheory
