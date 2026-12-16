import P.SiegelModularVarieties.AnalyticDiscs.SubmoduleCondition2
import P.SiegelModularVarieties.ProductLieSubalgebras.ToCFinSumFinEquiv
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.ThetaGaloisOrbits
open Matrix Complex Filter Topology Metric SiegelModularVarieties SiegelModularVarieties.GaloisOrbitLemmas
open SiegelModularVarieties.SequenceOfBlowupsCondition (nonUnitalSubalgebra submoduleInProof_9 sym isTranscendenceBasisEqTrdeg submoduleInProof_11 submoduleInProof_13 castAddNatAdd castMatrix castMatrixMatrix ZModTailDistSigData inrIdentitySubmodule inrIdentity MvPolynomialSubgroupMemZeroLocusData HsInProof)
open MvPolynomial (eval)
open SiegelModularVarieties.InrInlCondition
open SiegelModularVarieties.SequenceOfBlowupsCondition (PderivGtCondition)
open OptimalSubvarieties.ThetaGaloisOrbits.ExpLieCondition (tLeNatAbs LamTwoExpToSubmoduleData ArtinLSeriesCarrier_2)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

section
variable {κ κ' : ℝ} {a b c : Pt g}
theorem eqvInProof (h : Eqv κ a b) : Eqv κ b a := fun x => (h x).symm
theorem eqvE (h : Eqv κ a b) (h' : Eqv κ' b c) (h0 : 0 ≤ κ) (h1 : 0 ≤ κ') : Eqv (κ * κ') a c := fun x =>
  ⟨(h' x).1.trans ((mul_le_mul_of_nonneg_left (h x).1 h1).trans_eq (by ring)),
    (h x).2.trans ((mul_le_mul_of_nonneg_left (h' x).2 h0).trans_eq (by ring))⟩
theorem eqvInProof_10 (h : Eqv κ a b) (ha : a ∈ pNeEval g) (hb : b ∈ pNeEval g) (e : κ ≤ κ') : Eqv κ' a b := fun x =>
  ⟨(h x).1.trans (mul_le_mul_of_nonneg_right e (aevalIdentityNonneg a ha x)),
    (h x).2.trans (mul_le_mul_of_nonneg_right e (aevalIdentityNonneg b hb x))⟩
theorem eqvArithmeticAction_2 (valuationEqOne_5 : AevalIdentityArithmeticAction) (h : Eqv κ a b) (ha : a ∈ pNeEval g) (hb : b ∈ pNeEval g) (h1 : 1 ≤ κ) (γ : submoduleAddSubmonoid g) :
    Eqv κ (arithmeticActionImpl γ.1 a) (arithmeticActionImpl γ.1 b) :=
  let ⟨_, _, E⟩ := valuationEqOne_5 g; (((E a ha).2.2.2 b hb).2 κ h1 h).2.2.2.1 γ
theorem arithmeticActionEqA (l2Impl : TendstoFilterCondition) (γ : submoduleAddSubmonoid g) (h : a ∈ pNeEval g) : arithmeticActionImpl γ.1 a ∈ pNeEval g ∧ arithmeticActionImpl γ⁻¹.1 (arithmeticActionImpl γ.1 a) = a := by
  have h1 := ((l2Impl g).2.2.2 _ ((l2Impl g).2.1 γ).1).2 a h
  have e : derivationInProof γ⁻¹.1 * derivationInProof γ.1 = 1 := (Matrix.map_mul (f := Int.castRingHom ℚ)).symm.trans
    ((congrArg (fun x : submoduleAddSubmonoid g => derivationInProof x.1) (inv_mul_cancel γ)).trans (Matrix.map_one _ Int.cast_zero Int.cast_one))
  rw [(l2Impl g).1, (l2Impl g).1, ← h1.2.2 _ ((l2Impl g).2.1 γ⁻¹).1, e]
  exact ⟨h1.1, ((l2Impl g).2.2.1 a).1⟩
end
theorem xLePow {m n E : Type} [Norm E] {A : Matrix m n E} {B B' : ℝ} (h : Bd B A) (e : B ≤ B') : Bd B' A :=
  fun p q => (h p q).trans e
theorem powIdentity_852 {R : Type} [Zero R] {m n : ℕ} {P : R → Prop} {A B : Matrix (Fin m) (Fin n) R} (h0 : P 0)
    (hA : ∀ a b, P (A a b)) (hB : ∀ a b, P (B a b)) (a b) : P (powIdentity_2 A B a b) := by
  simp only [powIdentity_2, submatrix_apply]
  rcases finSumFinEquiv.symm a with a | a <;> rcases finSumFinEquiv.symm b with b | b
  exacts [hA a b, h0, h0, hB a b]
theorem existsLamBaseVar (l1 : coefficientNormImpl) (l2Impl : TendstoFilterCondition) (prodEqMul : CharZeroSymplecticGroupCondition) (maxLeMaxRightMap : MorGtIsSymmCondition) (modelInProof : DetMatrixCondition) (g r : ℕ) : ∃ c : ℕ, ∀ T ∈ detEqUniv g r, ∀ (lam B : ℝ)
    (γ : submoduleAddSubmonoid (g + r)), baseVarInProof γ → 2 ≤ B → |lam + 1| ≤ B → up lam T ∈ pNeEval (g + r) → Bd B (grImpl (arithmeticActionImpl γ.1 T)) →
    Bd (B ^ c) (ofRealIdentity (arithmeticActionImpl γ.1 (up (lam + 1) T))) := by
  obtain ⟨c, H⟩ := existsLam_2 l1 maxLeMaxRightMap modelInProof g r
  refine ⟨c, fun T hT lam B γ hγ h1 h2 h3 h4 => ?_⟩
  obtain ⟨a1, -, a3⟩ := arithmeticActionIdentity_51 l2Impl prodEqMul maxLeMaxRightMap hγ hT
  have := (arithmeticActionEqA l2Impl γ h3).1
  rw [up, a3 _ (isSymmInProof_6 _)] at this ⊢
  exact H _ a1 lam B h1 h2 (lamInProof_27 this) h4
theorem powBoundInProof_732 (c₀ c₁ c₂ c₄ : ℕ) (C : ℝ) : ∃ c : ℕ, ∀ X Y : ℝ, 2 ≤ X →
    Y = c₂ * ((X + X ^ c₁) ^ c₀ + X * X ^ c₁ + 1) + 4 * (X ^ c₁ + 2 * X + 2) + C → 2 * (Y + Y ^ c₄) ≤ X ^ c := by
  have hB : ∀ i : {X : ℝ // 2 ≤ X}, 2 ≤ i.1 := fun i => i.2
  have x := HFCondition.idImpl hB
  have w := x.pow hB c₁
  have y := (((HFCondition.const hB (c₂ : ℝ)).mul (((((x.add hB w).pow hB c₀).add hB (x.mul w))).add hB (HFCondition.const hB 1))).add hB
    ((HFCondition.const hB 4).mul ((w.add hB ((HFCondition.const hB 2).mul x)).add hB (HFCondition.const hB 2)))).add hB (HFCondition.const hB C)
  obtain ⟨c, hc⟩ := (HFCondition.const hB 2).mul (y.add hB (y.pow hB c₄))
  exact ⟨c, fun X Y hX e => e ▸ (le_abs_self _).trans (hc ⟨X, hX⟩)⟩
theorem cardGtSum {t : ℝ} {n : ℕ} (h : 2 * t ≤ n) : Real.exp t ≤ 2 ^ n := by
  have := Real.exp_bound_div_one_sub_of_interval (x := 1 / 2) (by norm_num) (by norm_num)
  calc Real.exp t ≤ Real.exp (n * (1 / 2)) := Real.exp_le_exp.2 (by linarith)
    _ ≤ 2 ^ n := by rw [Real.exp_nat_mul]; gcongr; linarith
theorem lamMemTendsto {β : ℂ → Pt (g + r)} {b : Pt (g + r)} (lam : ℝ) (h : TendstoAtTopCondition β b)
    (hβ : ∀ u ∈ HsInProof, up lam (β u) ∈ pNeEval (g + r)) : up (lam + 1) b ∈ pNeEval (g + r) ∧
      Tendsto (fun y : ℝ => isTranscendenceBasisEqTrdeg (up (lam + 1) (β (y * I)))) atTop (𝓝 (isTranscendenceBasisEqTrdeg (up (lam + 1) b))) := by
  refine ⟨lamMemAdd h.1 fun x => ?_, ?_⟩
  · have c1 : Continuous fun T : Pt (g + r) => x ⬝ᵥ (up lam T).map im *ᵥ x :=
      continuous_const.dotProduct (((continuous_id.add continuous_const).matrix_map continuous_im).matrix_mulVec
        continuous_const)
    refine ge_of_tendsto ((c1.tendsto b).comp h.2) ?_
    filter_upwards [eventually_gt_atTop 0] with y hy
    exact lamInProof_27 (hβ _ (by simpa [HsInProof] using hy)) x
  · have c1 : Continuous fun T : Pt (g + r) => isTranscendenceBasisEqTrdeg (up (lam + 1) T) :=
      continuous_pi fun p => (continuous_id.add continuous_const).matrix_elem p.1.1 p.1.2
    exact (c1.tendsto b).comp h.2

section
variable {d e : Type} [Fintype d] [Fintype e] {c₀ : ℕ} {X : ℝ} {h : MvPolynomial d ℤ} {S : Set (inrIdentitySubmodule (subgroupEquiv g r) d e)}
  {Γ : Subgroup (submoduleAddSubmonoid (subgroupEquiv g r))} {ρ : Bool → Γ →* submoduleAddSubmonoid (g + r)} (comapIffValuation : submonoidEnd_2 c₀ X h S Γ ρ)
include comapIffValuation
theorem exactsBaseVarMem (hCardBound_3 : LieCondition) {p} (hp : p ∈ S) (j : Bool) : tj j p.2.1 ∈ detEqUniv g r := by
  have := ((hCardBound_3 g r g r).1 _ _).1.1 ((comapIffValuation.detEqFromCols p hp).2 ▸ (comapIffValuation.detEqFromCols p hp).1)
  cases j
  exacts [this.1, this.2]
theorem baseVarInProof_7 (hCardBound_3 : LieCondition) (γ : Γ) : baseVarInProof (g := g + g) (r := r + r) γ.1 := by
  obtain ⟨δ, h1, h2, -⟩ := (hCardBound_3 g r g r).2.1 _ _ ((comapIffValuation.grp γ).2.2 false) ((comapIffValuation.grp γ).2.2 true)
  rwa [show γ.1 = δ from Subtype.ext ((comapIffValuation.grp γ).1.trans h2.symm)]
theorem symEqArithmeticAction_2 (withReducibleInProof_5 : SequenceOfBlowupsCondition.SubmoduleSubalgebraSubringCondition) (γ : Γ) {p} (hp : p ∈ S) : sym (submoduleInProof_13 γ.1 p.2.1) = arithmeticActionImpl γ.1.1 (sym p.2.1) :=
  ((withReducibleInProof_5 _ p.2.1).2 γ.1 ((comapIffValuation.evalEqFderiv.mem p hp).2 _ γ.2)).2.1
theorem submoduleEqArithmeticAction (withReducibleInProof_5 : SequenceOfBlowupsCondition.SubmoduleSubalgebraSubringCondition) (hCardBound_3 : LieCondition) (γ : Γ) {p} (hp : p ∈ S) (j : Bool) :
    tj j (submoduleInProof_13 γ.1 p.2.1) = arithmeticActionImpl (ρ j γ).1 (tj j p.2.1) := by
  obtain ⟨δ, -, e, h⟩ := (hCardBound_3 g r g r).2.1 _ _ ((comapIffValuation.grp γ).2.2 false) ((comapIffValuation.grp γ).2.2 true)
  have h2 := h _ (exactsBaseVarMem comapIffValuation hCardBound_3 hp false) _ (exactsBaseVarMem comapIffValuation hCardBound_3 hp true)
  rw [← (comapIffValuation.detEqFromCols p hp).2, e, ← (comapIffValuation.grp γ).1, ← symEqArithmeticAction_2 comapIffValuation withReducibleInProof_5 γ hp] at h2
  ext a b
  rw [tj, h2, submatrix_apply, condIdentity_3]; cases j <;> rfl
theorem coreCondition_26 (j : Bool) (γ : Γ) : CoreCondition 4 (ρ j γ).1 1 := by
  have := coreConditionSubmatrix (injectiveInProof_18 j) (comapIffValuation.grp γ).2.1
  rwa [(comapIffValuation.grp γ).1, show (rootMultiplicityEqD (ρ false γ).1 (ρ true γ).1).submatrix (Sum.map (ixImpl j) (ixImpl j)) (Sum.map (ixImpl j) (ixImpl j)) =
    (ρ j γ).1 by ext p q; rw [submatrix_apply, condIdentity_5]; cases j <;> rfl] at this
theorem symSubgroupEquiv (maxLeMaxRightMap : MorGtIsSymmCondition) (hCardBound_3 : LieCondition) {p} (hp : p ∈ S) {R : ℝ} (h1 : 1 ≤ R) (h2 : ‖p.1‖ ≤ Real.exp R) :
    up (g := g + g) (r := r + r) (X * R) (sym p.2.1) ∈ pNeEval (subgroupEquiv g r) ∧ ∀ j, up (X * R) (tj j p.2.1) ∈ pNeEval (g + r) := by
  refine ⟨(lamIff maxLeMaxRightMap (comapIffValuation.detEqFromCols p hp).1 _).2 ?_, fun j => (lamIff maxLeMaxRightMap (exactsBaseVarMem comapIffValuation hCardBound_3 hp j) _).2 (comapIffValuation.low p hp R h1 h2 j)⟩
  rw [(comapIffValuation.detEqFromCols p hp).2, morGtToRowsEq (exactsBaseVarMem comapIffValuation hCardBound_3 hp false) (exactsBaseVarMem comapIffValuation hCardBound_3 hp true), mvPolynomialPrime _ _ im rfl, ← powIdentityEqOne (m := r),
    powIdentityIdentity_2, powIdentityIdentity_5]
  exact (fromBlocksPosDef_3 (comapIffValuation.low p hp R h1 h2 false) (comapIffValuation.low p hp R h1 h2 true)).submatrix finSumFinEquiv.symm.injective

theorem adjoinMembershipEqCoeffMembership (l2Impl : TendstoFilterCondition) (addBound_3 : LieSubmoduleCondition) (j2Impl : SequenceOfBlowupsCondition.NumberFieldIsCMCondition) (hValuationSubringGtPowerSeries : SequenceOfBlowupsCondition.IdealCondition) (withReducibleInProof_5 : SequenceOfBlowupsCondition.SubmoduleSubalgebraSubringCondition) (dbImpl : MapsToCondition) (sumBound : SequenceOfBlowupsCondition.MatrixIdealConditionCondition) (ht : KroneckerMapMatrixCondition)
    (k4 : SequenceOfBlowupsCondition.IntermediateFieldSubgroupEquiv) (mon : SequenceOfBlowupsCondition.SubmoduleCondition_7) (coreInProof_8 : SequenceOfBlowupsCondition.SubgroupLieSubalgebraCondition) (prodEqMul : CharZeroSymplecticGroupCondition) (maxLeMaxRightMap : MorGtIsSymmCondition) (hCardBound_3 : LieCondition) (withReducibleInProof_7 : MvPolynomialSubgroupCondition_26) :
    (∃ π, MemBaseVarCoeffMembershipData ρ π (adjoinMembership_2 S)) ∧ (∃ π : Γ →* submoduleAddSubmonoid (g + g), (∀ γ, (π γ).1 = coeffMembership (g := g + g) (r := r + r) γ.1.1) ∧
      FamImpl (fun _ => π) ((fun (T : Pt ((g + g) + (r + r))) _ => rankLeMinpoly T) '' ((fun p => sym p.2.1) '' S))) ∧
    ∀ p ∈ S, ∀ q ∈ S, ∃ (n : ℕ) (c : Fin n → ℂ) (γ : Fin n → Γ), ∀ Y : matrixSymplecticGroup ((g + g) + (r + r)) ℚ, LowLieCondition Y →
      (grImpl (sym p.2.1) - grImpl (sym q.2.1)) * OptimalSubvarieties.toC Y - OptimalSubvarieties.toC Y * (grImpl (sym p.2.1) - grImpl (sym q.2.1)) =
        ∑ i, c i • OptimalSubvarieties.toC (derivationInProof (γ i).1.1 * Y * derivationInProof (γ i)⁻¹.1.1 - Y) := by
  choose π hπ using fun j => coeffMembershipIdentity_14 prodEqMul (ρ j) fun γ => (comapIffValuation.grp γ).2.2 j
  obtain ⟨π₂, hπ₂⟩ := coeffMembershipIdentity_14 (g := g + g) (r := r + r) prodEqMul Γ.subtype (baseVarInProof_7 comapIffValuation hCardBound_3)
  let Z : PderivGtCondition S Γ (g + g) := ⟨matrixGt_13 (Fin.castAdd (r + r)), π₂,
    fun p hp => ⟨analyticAtMatrixGt _ _, show sym _ ∈ pNeEval _ by rw [symIdentity_24]; exact (comapIffValuation.detEqFromCols p hp).1.2⟩, fun γ p hp => by
      show isTranscendenceBasisEqTrdeg (rankLeMinpoly (g := g + g) (r := r + r) (sym (submoduleInProof_13 γ.1 p.2.1))) = isTranscendenceBasisEqTrdeg (arithmeticActionImpl (π₂ γ).1 (sym (matrixGt_13 _ p.2.1)))
      rw [symEqArithmeticAction_2 comapIffValuation withReducibleInProof_5 γ hp, (arithmeticActionIdentity_51 l2Impl prodEqMul maxLeMaxRightMap (baseVarInProof_7 comapIffValuation hCardBound_3 γ) (comapIffValuation.detEqFromCols p hp).1).2.1, hπ₂, symIdentity_24]
      rfl⟩
  have f4 : ∀ γ : Γ, CoreCondition 4 (Z.π γ).1 1 := fun γ => by
    show CoreCondition 4 (π₂ γ).1 1
    rw [hπ₂]; exact coreConditionSubmatrix (Fin.castAdd_injective _ _) (comapIffValuation.grp γ).2.1
  obtain ⟨C, hC⟩ := comapIffValuation.two
  obtain ⟨𝔩, d1, d2⟩ := withReducibleInProof_7 (g + g) (r + r) d e _ S Γ |C| comapIffValuation.evalEqFderiv comapIffValuation.conn (fun p hp => (comapIffValuation.detEqFromCols p hp).1)
    (fun γ hγ => baseVarInProof_7 comapIffValuation hCardBound_3 ⟨γ, hγ⟩) fun p hp R h1 h2 h3 => by
      have := fun j a b => (hC p hp R h1 h2 h3 j a b).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith))
      rw [(comapIffValuation.detEqFromCols p hp).2, morGtToRowsEq (exactsBaseVarMem comapIffValuation hCardBound_3 hp false) (exactsBaseVarMem comapIffValuation hCardBound_3 hp true)]
      exact powIdentity_852 (P := fun z : ℂ => |z.im| ≤ |C| * R) (by rw [zero_im, abs_zero]; positivity) (this false) (this true)
  have hm := fun p hp q hq => toCIdentity_16 d2 (d1 p hp q hq)
  refine ⟨⟨π, ?_, fun j γ => ⟨(comapIffValuation.grp γ).2.2 j, hπ j γ⟩, ?_, ?_, ?_⟩, ⟨π₂, hπ₂, ?_⟩, hm⟩
  · rintro _ ⟨p, hp, rfl⟩ j; exact exactsBaseVarMem comapIffValuation hCardBound_3 hp j
  · rintro γ _ ⟨p, hp, rfl⟩
    exact ⟨_, comapIffValuation.evalEqFderiv.intermediateFieldAlgebraicNumbers γ.1 γ.2 p hp, funext fun j => submoduleEqArithmeticAction comapIffValuation withReducibleInProof_5 hCardBound_3 γ hp j⟩
  · have := famGtSym j2Impl hValuationSubringGtPowerSeries dbImpl sumBound ht k4 mon coreInProof_8 addBound_3 comapIffValuation.evalEqFderiv comapIffValuation.conn Z π ⟨fun p hp => ⟨fun j => isTranscendenceBasisEqTrdeg (rankLeMinpoly (tj j p.2.1)), ?_⟩,
      fun γ => ?_⟩ f4
    · rw [adjoinMembership_2, Set.image_image]
      convert this using 4 with p _ j
      show _ = sym (matrixGt_13 (supIdentity j) (matrixGt_13 (Fin.castAdd (r + r)) p.2.1))
      rw [symIdentity_24, symIdentity_24]
      ext a b
      simp only [rankLeMinpoly, tj, submatrix_apply, castAddIdentity_3]
    · show isTranscendenceBasisEqTrdeg (rankLeMinpoly (g := g + g) (r := r + r) (sym p.2.1)) =
        isTranscendenceBasisEqTrdeg (powIdentity_2 (sym (isTranscendenceBasisEqTrdeg (rankLeMinpoly (tj false p.2.1)))) (sym (isTranscendenceBasisEqTrdeg (rankLeMinpoly (tj true p.2.1)))))
      rw [symIdentity_2 (τ := rankLeMinpoly _) (exactsBaseVarMem comapIffValuation hCardBound_3 hp false).2.1, symIdentity_2 (τ := rankLeMinpoly _) (exactsBaseVarMem comapIffValuation hCardBound_3 hp true).2.1,
        ← submatrixIdentityEq, ← (comapIffValuation.detEqFromCols p hp).2]
    · simp only [hπ]
      exact (hπ₂ γ).trans ((congrArg coeffMembership (comapIffValuation.grp γ).1).trans (coeffMembershipIdentity_9 fun j => (ρ j γ).1))
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    obtain ⟨n, c, γ, H⟩ := hm p hp q hq
    refine ⟨n, c, γ, fun Y hY => ?_⟩
    have := H Y hY
    simp only [fun γ => (comapIffValuation.grp γ).1, map_inv] at this
    simp only [← (comapIffValuation.detEqFromCols p hp).2, ← (comapIffValuation.detEqFromCols q hq).2]
    exact this
  · have := famGtSym_2 j2Impl hValuationSubringGtPowerSeries sumBound ht k4 mon coreInProof_8 addBound_3 comapIffValuation.evalEqFderiv comapIffValuation.conn Z f4
    rw [Set.image_image]
    convert this using 4 with p j
    exact (symIdentity_24 _ _).symm
end
end OptimalSubvarieties.ThetaGaloisOrbits
