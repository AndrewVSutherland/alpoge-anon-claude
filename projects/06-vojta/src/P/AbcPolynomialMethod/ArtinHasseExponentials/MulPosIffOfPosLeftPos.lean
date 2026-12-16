import P.AbcPolynomialMethod.ArtinHasseExponentials.ArithmeticCondition

open Filter MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules ArithmeticProofFramework.PrimePowerModules.WittCellGeometry FiniteMassSubmoduleSystem SubmoduleSystem

namespace PrimeSubfieldCondition_20
variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ} {Ω : FiniteMassSubmoduleSystem.{0} (intermediateFieldAlgebraicClosure p)} {κ : ℝ}

omit [Fintype B] [DecidableEq B] in
private theorem measurableGt_25 (β : B) : Measurable fun ω : subringInProof B => (ω β).1 := (measurable_pi_apply β).fst

private theorem cellBound_2 (X : MatrixMvPolynomialMatrixZeroLocus p Ω j κ) (P : IdealIndRenameBindData) {E F : Set (subringInProof B)} (hE : MeasurableSet E)
    (hF : MeasurableSet F) (h : E ∩ P.subringPadicAlgCl ⊆ F) : X.algebraicIndependentEqZero P (X.C.cell E) ≤ X.algebraicIndependentEqZero P (X.C.cell F) := by
  have hM : MeasurableSet (P.subringInProof_28 : Set (subringInProof B)) := P.measurableSetSubring
  have hK := hM.diff P.measurableSetSubring_2
  rw [SumMapRangeIndexPolyTheory.finrankBoundIff, MatrixMvPolynomialMatrixZeroLocus.M, MatrixMvPolynomialMatrixZeroLocus.submoduleMatrix_5, ← X.C.hCellIdentity _ _ hE hM, ← X.C.hCellIdentity _ _ hF hM,
    ← X.C.hCellIdentity_2 _ _ (hF.inter hM) hK]
  refine X.C.cellBound (hE.inter hM) ((hF.inter hM).union hK) (Filter.Eventually.of_forall fun ω hω => ?_)
  by_cases hR : ω ∈ P.subringPadicAlgCl
  exacts [Or.inl ⟨h ⟨hω.1, hR⟩, hω.2⟩, Or.inr ⟨hω.2, hR⟩]

variable (p) in
private def subringInProof_68 (P : IdealIndRenameBindData) (D : ℕ) (H : Set (B → ℕ)) : Set (subringInProof B) :=
  {ω | ∃ h ∈ H, ∀ β, MatrixMvPolynomialMatrixZeroLocus.mvPolynomialEqZero (p := p) P D ω β = h β}

omit [DecidableEq B] [Fact p.Prime] in
private theorem measurableSetSubring_10 (P : IdealIndRenameBindData) (D : ℕ) (H : Set (B → ℕ)) : MeasurableSet (subringInProof_68 p P D H) := by
  have m : Measurable (MatrixMvPolynomialMatrixZeroLocus.mvPolynomialEqZero (p := p) P D : subringInProof B → B → ℤ) :=
    Measurable.of_eval fun β => ((measurableGt_25 β).mul_const _).floor.const_sub _
  exact m (MeasurableSet.of_discrete (s := {k | ∃ h ∈ H, ∀ β, k β = (h β : ℤ)}))

variable (p B) in
private def piFinsetRange_4 (P : IdealIndRenameBindData) (D : ℕ) : Finset (B → ℕ) := Fintype.piFinset fun _ =>
  Finset.range ((⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ - ⌊(P.A - P.R) * (p : ℝ) ^ D⌋).toNat + 1)

omit [Fact p.Prime] in
private theorem subringMembership_88 (P : IdealIndRenameBindData) (D : ℕ) {ω : subringInProof B} (hω : ω ∈ P.subringPadicAlgCl) :
    ω ∈ subringInProof_68 p P D (piFinsetRange_4 B p P D) := by
  have hq : (0 : ℝ) ≤ (p : ℝ) ^ D := by positivity
  have normLeEval : ∀ β, ⌊(P.A - P.R) * (p : ℝ) ^ D⌋ ≤ ⌊(ω β).1 * (p : ℝ) ^ D⌋ ∧
      ⌊(ω β).1 * (p : ℝ) ^ D⌋ ≤ ⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ := fun β => by
    have hvImpl := hω.1 β
    have hx := hω.2 β
    simp only [morGt] at hvImpl
    exact ⟨Int.floor_mono (mul_le_mul_of_nonneg_right (by linarith [hvImpl.1, hx.2]) hq),
      Int.floor_mono (mul_le_mul_of_nonneg_right (by linarith [hvImpl.2, hx.1]) hq)⟩
  refine ⟨fun β => (MatrixMvPolynomialMatrixZeroLocus.mvPolynomialEqZero (p := p) P D ω β).toNat, Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun β => ?_),
    fun β => ?_⟩
  · have := normLeEval β
    rw [Finset.mem_range, MatrixMvPolynomialMatrixZeroLocus.mvPolynomialEqZero]
    omega
  · have := normLeEval β
    simp only [MatrixMvPolynomialMatrixZeroLocus.mvPolynomialEqZero]
    omega

omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem castSubCastNatCast (P : IdealIndRenameBindData) (D : ℕ) {ω : subringInProof B} {β : B} {h : ℕ} (e : MatrixMvPolynomialMatrixZeroLocus.mvPolynomialEqZero (p := p) P D ω β = h) :
    |P.y ω β * (p : ℝ) ^ D - h| < 1 := by
  have e' : ((⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ : ℝ) - ⌊(ω β).1 * (p : ℝ) ^ D⌋) = h := by
    simpa only [MatrixMvPolynomialMatrixZeroLocus.mvPolynomialEqZero, Int.cast_sub, Int.cast_natCast] using congrArg ((↑) : ℤ → ℝ) e
  rw [← e', IdealIndRenameBindData.y, sub_mul, abs_lt]
  constructor <;> linarith [Int.floor_le ((P.A + P.Δ) * (p : ℝ) ^ D), Int.lt_floor_add_one ((P.A + P.Δ) * (p : ℝ) ^ D),
    Int.floor_le ((ω β).1 * (p : ℝ) ^ D), Int.lt_floor_add_one ((ω β).1 * (p : ℝ) ^ D)]

omit [Fintype B] [DecidableEq B] in
private theorem powBoundInProof_448 (D : ℕ) {d : B → ℕ} {β : B} {h c : ℕ} (l : h * p ^ j β ≤ d β + c * p ^ j β) :
    (h : ℝ) ≤ WittCellGeometry.comapInProof p j D d β * (p : ℝ) ^ D + c := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have e : (WittCellGeometry.comapInProof p j D d β * (p : ℝ) ^ D + c) * (p : ℝ) ^ j β = d β + c * (p : ℝ) ^ j β := by
    rw [WittCellGeometry.comapInProof, pow_add]
    field_simp
  refine le_of_mul_le_mul_right ?_ (pow_pos hp (j β))
  rw [e]
  exact_mod_cast l

omit [Fintype B] [DecidableEq B] in
private theorem oneLeCastOut (P : IdealIndRenameBindData) {D s : ℕ} (hs : s ≤ p ^ D) {ω : subringInProof B} {β : B} {h : ℕ} {d : B → ℕ}
    (e : MatrixMvPolynomialMatrixZeroLocus.mvPolynomialEqZero (p := p) P D ω β = h) (l : h * p ^ j β ≤ d β ∧ d β ≤ h * p ^ j β + s) :
    |P.y ω β - WittCellGeometry.comapInProof p j D d β| ≤ 2 := by
  have hp : (1 : ℝ) ≤ p := Nat.one_le_cast.2 (Fact.out : p.Prime).pos
  have hq : (1 : ℝ) ≤ (p : ℝ) ^ D := one_le_pow₀ hp
  have hj : (0 : ℝ) < (p : ℝ) ^ j β := by positivity
  have low : (h : ℝ) ≤ WittCellGeometry.comapInProof p j D d β * (p : ℝ) ^ D := by
    simpa using powBoundInProof_448 (j := j) (c := 0) D (l.1.trans (Nat.le_add_right _ _))
  have high : WittCellGeometry.comapInProof p j D d β * (p : ℝ) ^ D ≤ h + (p : ℝ) ^ D := by
    have e : WittCellGeometry.comapInProof p j D d β * (p : ℝ) ^ D * (p : ℝ) ^ j β = d β := by
      rw [WittCellGeometry.comapInProof, pow_add]
      field_simp
    refine le_of_mul_le_mul_right ?_ hj
    rw [e]
    have : d β ≤ (h + p ^ D) * p ^ j β :=
      l.2.trans (add_mul h _ _ ▸ Nat.add_le_add_left
        (hs.trans (Nat.le_mul_of_pos_right _ (pow_pos (Fact.out : p.Prime).pos _))) _)
    exact_mod_cast this
  have := abs_lt.1 (castSubCastNatCast P D e)
  rw [abs_le]
  constructor <;> refine le_of_mul_le_mul_right ?_ (zero_lt_one.trans_le hq) <;> nlinarith [this.1, this.2]

section Lift
variable {M : FiniteMassSubmoduleSystem.{0} (intermediateFieldAlgebraicClosure p)} {c s : ℕ} {w : SubReadSurjReadData M j c} {η : ℝ} (g : LiftSubLiftInfCellData w s η)
omit [Fintype B] in
private theorem monotoneLift : Monotone g.lift := fun S S' h => by
  rw [← inf_eq_left, ← g.lift_inf, inf_eq_left.2 h]

omit [Fintype B] in
private theorem liftEqSucc : g.lift ⊥ = ⊥ :=
  CompleteRankLattice.aEqBot (L := g.N.Sub Unit) ((g.logLePow ⊥).trans_eq (by rw [FiniteMassSubmoduleSystem.rank_bot, mul_zero]))
end Lift

private theorem oneBound_117 (X : MatrixMvPolynomialMatrixZeroLocus p Ω j κ) (P : IdealIndRenameBindData) (S : Ω.Sub Unit) : rank (X.algebraicIndependentEqZero P S) ≤ 1 := by
  have top : rank (⊤ : Ω.Sub Unit) = 1 := by
    rw [← X.C.hCellEqTop, ← subCardEq, X.C.hCellEqReal _ .univ, X.law, probReal_univ]
  have h₁ : rank (S ⊓ X.M P) ≤ rank (⊤ : Ω.Sub Unit) := strictMono_rank.monotone le_top
  have h₂ : 0 ≤ rank (S ⊓ X.submoduleMatrix_5 P) := ENNReal.toReal_nonneg
  rw [SumMapRangeIndexPolyTheory.finrankBoundIdentity]
  linarith

private theorem sumIdentity_180 (T : Finset B) (ω : subringInProof B) : natDegreeNeEval (aevalIdentity_3 T) 0 ω = ∑ β ∈ T, (ω β).1 := by
  simp [WittCellGeometry.natDegreeNeEval, WittCellGeometry.aevalIdentity_3, apply_ite ((↑) : ℝ≥0 → ℝ), ite_mul]

section Window
variable {X : MatrixMvPolynomialMatrixZeroLocus p Ω j κ} {P : IdealIndRenameBindData} {D c s : ℕ} {η : ℝ} {w : SubReadSurjReadData (X.FlipCondition P) j (c + 1)} (g : LiftSubLiftInfCellData w s η)
  (hw : ∀ H : Set (B → ℕ),
    w.G.intermediateFieldGt H = X.algebraicIndependentEqZero P (X.C.cell {ω | ∃ h ∈ H, ∀ β, MatrixMvPolynomialMatrixZeroLocus.mvPolynomialEqZero (p := p) P D ω β = h β}))

omit [DecidableEq B] [Fact p.Prime] in
private theorem measurableSetBound (d : B → ℕ) :
    MeasurableSet (P.subringPadicAlgCl ∩ {ω : subringInProof B | ∀ β, |P.y ω β - WittCellGeometry.comapInProof p j D d β| ≤ 2}) := by
  refine P.measurableSetSubring_2.inter ?_
  rw [Set.ofPred_forall]
  exact .iInter fun β =>
    measurableSet_le (((measurable_pi_apply β).comp P.measurableSubring).sub_const _).abs measurable_const

include hw
private theorem cellBound_4 {H : Set (B → ℕ)} {F : Set (subringInProof B)} (hF : MeasurableSet F)
    (h : subringInProof_68 p P D H ∩ P.subringPadicAlgCl ⊆ F) : w.G.intermediateFieldGt H ≤ X.algebraicIndependentEqZero P (X.C.cell F) :=
  (hw H).trans_le (cellBound_2 X P (measurableSetSubring_10 P D H) hF h)

private theorem maxBound_3 (hs : s ≤ p ^ D) (d : B → ℕ) :
    g.a.G.intermediateFieldGt {d} ≤ g.lift (X.algebraicIndependentEqZero P (X.C.cell (P.subringPadicAlgCl ∩ {ω | ∀ β, |P.y ω β - WittCellGeometry.comapInProof p j D d β| ≤ 2}))) := by
  refine (g.liftBound d).trans (monotoneLift g (cellBound_4 hw (measurableSetBound d) ?_))
  rintro ω ⟨⟨h, hh, e⟩, hω⟩
  exact ⟨hω, fun β => oneLeCastOut P hs (e β) (hh β)⟩

private theorem liftLeSub (hs : s ≤ p ^ D) (E : Set (subringInProof B)) (hE : MeasurableSet E) : g.lift (X.algebraicIndependentEqZero P (X.C.cell E)) ≤
    g.a.G.intermediateFieldGt {d | ∃ ω ∈ E ∩ P.subringPadicAlgCl, ∀ β, |P.y ω β - WittCellGeometry.comapInProof p j D d β| ≤ 2} := by
  have cover : X.algebraicIndependentEqZero P (X.C.cell E) ≤ w.G.intermediateFieldGt {h | ∃ ω ∈ E ∩ P.subringPadicAlgCl, ∀ β, MatrixMvPolynomialMatrixZeroLocus.mvPolynomialEqZero (p := p) P D ω β = h β} := by
    rw [hw]
    refine cellBound_2 X P hE (measurableSetSubring_10 (B := B) P D _) fun ω hω => ?_
    obtain ⟨h, -, e⟩ := subringMembership_88 (p := p) P D hω.2
    exact ⟨h, ⟨ω, hω, e⟩, e⟩
  refine (monotoneLift g cover).trans ((g.liftLePow _).trans (g.a.G.sBoundSubLe ?_))
  rintro d ⟨h, ⟨ω, hω, e⟩, hd⟩ -
  exact ⟨ω, hω, fun β => oneLeCastOut P hs (e β) (hd β)⟩

private theorem addBound_510 (hs : s ≤ p ^ D) (d : B → ℕ) (hd : g.a.G.π d ≠ 0) (β : B) :
    WittCellGeometry.comapInProof p j D d β ≤ P.R + P.Δ + 2 := by
  by_contra! hβ
  have empty : P.subringPadicAlgCl ∩ {ω : subringInProof B | ∀ β, |P.y ω β - WittCellGeometry.comapInProof p j D d β| ≤ 2} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun ω ⟨hω, isOpenMemTarget⟩ => ?_
    have h₁ := (abs_le.1 (isOpenMemTarget β)).1
    have h₂ := (hω.1 β).1
    simp only [IdealIndRenameBindData.y, morGt] at h₁ h₂
    linarith [(hω.2 β).2]
  have := maxBound_3 g hw hs d
  rw [empty, X.C.cellEqBot, MatrixMvPolynomialMatrixZeroLocus.algebraicIndependentEqZero, botIdentity_5, liftEqSucc g, le_bot_iff, WittCellGeometry.SubalgebraEndIdemSupportIdentityData.intermediateFieldGt, WittCellGeometry.SubalgebraEndIdemSupportIdentityData.inlIdentitySumEqSingleEq,
    ComplSubsetComplComplUnionTheory.subIff_8] at this
  exact hd this

private theorem idealSpanLeLift_4 (u : SubalgebraEndPolyMeasurableSetCell X D c) (hc : c + 2 ≤ p ^ D)
    (hU : ∀ ξ S, S ≤ X.M P → (X.algebraicIndependentEqZero P S).subInProof_3 (w.U ξ).1 = X.algebraicIndependentEqZero P (S.subInProof_3 (u.U ξ).1))
    (x : WittCoordinatePolynomials.Pt p B (intermediateFieldAlgebraicClosure p)) {T : Finset B} (hT : T.Nonempty) {Y : ℝ → Ω.Sub Unit}
    (hY : ∀ a, (X.Y 0 (aevalIdentity_3 T) 0 a).subInProof_3 (u.U x).1 ≤ Y (a - c / (p : ℝ) ^ D))
    (d : B → ℕ) (a : ℝ) (ha : a ≤ ∑ β ∈ T, (P.A + P.Δ - 3 - WittCellGeometry.comapInProof p j D d β)) :
    (g.a.G.intermediateFieldGt {d}).subInProof_3 (idealSpan g.a.T x) ≤ g.lift (X.algebraicIndependentEqZero P (Y a)) := by
  have hq : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) D
  have hc' : (c : ℝ) + 2 ≤ (p : ℝ) ^ D := by exact_mod_cast hc
  have hM : MeasurableSet (P.subringInProof_28 : Set (subringInProof B)) := P.measurableSetSubring
  have hL : MeasurableSet {ω : subringInProof B | a + c / (p : ℝ) ^ D ≤ natDegreeNeEval (aevalIdentity_3 T) 0 ω} :=
    measurableSet_le measurable_const (measurableInProof_4 _ _)
  have cover : w.G.intermediateFieldGt {h | ∀ β, h β * p ^ j β ≤ d β + (c + 1) * p ^ j β} ≤
      X.algebraicIndependentEqZero P (X.M P ⊓ X.Y 0 (aevalIdentity_3 T) 0 (a + c / (p : ℝ) ^ D)) := by
    have cut : X.M P ⊓ X.Y 0 (aevalIdentity_3 T) 0 (a + c / (p : ℝ) ^ D) =
        X.C.cell (P.subringInProof_28 ∩ {ω | a + c / (p : ℝ) ^ D ≤ natDegreeNeEval (aevalIdentity_3 T) 0 ω}) := by
      rw [X.oneIdentity_7]
      exact (X.C.hCellIdentity _ _ hM hL).symm
    rw [cut]
    refine cellBound_4 hw (hM.inter hL) ?_
    rintro ω ⟨⟨h, hh, e⟩, hω⟩
    refine ⟨fun β => ⟨(hω.1 β).1, (hω.2 β).1⟩, ?_⟩
    have hz : ∀ β, P.A + P.Δ - 3 - WittCellGeometry.comapInProof p j D d β + 1 ≤ (ω β).1 := fun β => by
      have h₁ := (abs_lt.1 (castSubCastNatCast P D (e β))).2
      have h₂ := powBoundInProof_448 (j := j) D (hh β)
      have h₃ : P.y ω β ≤ WittCellGeometry.comapInProof p j D d β + 1 := le_of_mul_le_mul_right (by push_cast at h₂; nlinarith) hq
      simp only [IdealIndRenameBindData.y] at h₃
      linarith
    have sum := Finset.sum_le_sum fun β (_ : β ∈ T) => hz β
    have card : (1 : ℝ) ≤ T.card := Nat.one_le_cast.2 hT.card_pos
    have small : (c : ℝ) / (p : ℝ) ^ D ≤ 1 := (div_le_one hq).2 (by linarith)
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at sum
    rw [Set.mem_ofPred_eq, sumIdentity_180]
    linarith
  refine (g.move _ d).trans (monotoneLift g ((ComplSubsetComplComplUnionTheory.monotoneLLe _ cover).trans ?_))
  rw [hU _ _ inf_le_left]
  refine (subInProof_31 _ Unit).mono ((ComplSubsetComplComplUnionTheory.monotoneLLe _ inf_le_right).trans ((hY _).trans_eq ?_))
  rw [add_sub_cancel_right]

private theorem idealSpanLeLift_3 (u : SubalgebraEndPolyMeasurableSetCell X D c) (hc : c + 2 ≤ p ^ D)
    (hU : ∀ ξ S, S ≤ X.M P → (X.algebraicIndependentEqZero P S).subInProof_3 (w.U ξ).1 = X.algebraicIndependentEqZero P (S.subInProof_3 (u.U ξ).1))
    (z : B → ℤ) (T : Finset B) (d : B → ℕ) (a : ℝ) (ha : a ≤ ∑ β ∈ T, (P.A + P.Δ - 3 - WittCellGeometry.comapInProof p j D d β)) :
    (g.a.G.intermediateFieldGt {d}).subInProof_3 (idealSpan g.a.T (WittCoordinatePolynomials.wittVector_2 p (intermediateFieldAlgebraicClosure p) z)) ≤ g.lift (X.algebraicIndependentEqZero P (X.Y z (aevalIdentity_3 T) 0 a)) := by
  rcases T.eq_empty_or_nonempty with rfl | hT
  · have : X.Y z (aevalIdentity_3 ∅) 0 a = ⊤ := by
      rw [X.fix z _ _ a fun β => by simp [aevalIdentity_3], X.oneIdentity_7, ← X.C.hCellEqTop]
      exact congrArg _ (Set.eq_univ_of_forall fun ω => by simpa [sumIdentity_180] using ha)
    rw [this, MatrixMvPolynomialMatrixZeroLocus.algebraicIndependentEqZero, topIdentity_6, g.lift_top]
    exact le_top
  exact idealSpanLeLift_4 g hw u hc hU _ hT (u.pt z T) d a ha
end Window

end PrimeSubfieldCondition_20

open PrimeSubfieldCondition_20 in
theorem mulPosIffOfPosLeftPos : PrimeSubfieldCondition_20 := by
  intro p _ B _ _ j Ω κ X P hP c
  have hΔ : 0 < P.Δ := (mul_pos_iff_of_pos_left hP.ε_pos).1 (by linarith [hP.factorialBound])
  have hη : 0 < P.ε ^ 2 * (P.r * P.Δ ^ Fintype.card B) := by
    have := hP.ε_pos
    have := hP.r_pos
    positivity
  obtain ⟨s, hs⟩ := existsOutPrime_2 (p := p) j (c + 1) hη
  filter_upwards [eventually_ge_atTop s, eventually_ge_atTop (c + 2)] with D boundedDegree_140 hComputableGt u
  have pow : D ≤ p ^ D := (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
  obtain ⟨w, hw, hU⟩ := primeLeIcc u P
  obtain ⟨g⟩ := hs _ w
  refine ⟨{
    N := g.N
    a := g.a
    lift S := g.lift (X.algebraicIndependentEqZero P S)
    mono := (monotoneLift g).comp (subInProof_31 (X.diffSdiffSubsetLe P) Unit).mono
    lift_inf S S' h := by rw [← g.lift_inf, MatrixMvPolynomialMatrixZeroLocus.algebraicIndependentEqZero, leInfSubmoduleSystemEq _ ((Sub.nIdentity _).trans_le h)]
    hLiftIdentity S := congrArg g.lift (SumMapRangeIndexPolyTheory.leAntisymmInfLeLeftEq _ S)
    lift_top := by rw [MatrixMvPolynomialMatrixZeroLocus.algebraicIndependentEqZero, topIdentity_6, g.lift_top]
    hLiftBound S := (SumMapRangeIndexPolyTheory.finrankBoundIdentity _ S).ge.trans (g.hLiftBound _)
    logLePow S := by
      rw [← SumMapRangeIndexPolyTheory.finrankBoundIdentity (X.diffSdiffSubsetLe P)]
      refine (g.logLePow _).trans ?_
      nlinarith [oneBound_117 X P S]
    top := addBound_510 g hw (boundedDegree_140.trans pow)
    liftBound_2 := maxBound_3 g hw (boundedDegree_140.trans pow)
    liftLeComap := liftLeSub g hw (boundedDegree_140.trans pow)
    move := idealSpanLeLift_3 g hw u (hComputableGt.trans pow) hU }, ?_⟩
  intro x T Y hT hY d a ha
  exact idealSpanLeLift_4 g hw u (hComputableGt.trans pow) hU x hT hY d a ha

end Arithmetic.AllDegreesForm
