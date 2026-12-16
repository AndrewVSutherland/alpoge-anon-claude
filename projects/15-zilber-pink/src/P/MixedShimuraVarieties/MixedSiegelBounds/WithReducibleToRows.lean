import P.MixedShimuraVarieties.MixedSiegelBounds.SubringConditionCondition
import P.MixedShimuraVarieties.MixedSiegelBounds.CutOutInWeight
import P.MixedShimuraVarieties.MixedSiegelBounds.AevalNeIdeal

set_option autoImplicit false
noncomputable section
namespace MixedSiegelBounds.ProjectiveVarietiesImpl
open Matrix Complex MvPolynomial Filter Topology
open SiegelModularVarieties OptimalSubvarieties SiegelModularVarieties.MumfordTateBounds.T
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

abbrev W (g r : ℕ) := matrixSymplecticGroup g ℝ × subringInProof_9 g r ℝ × subalgebraInProof_3 r ℝ
def ValuationSubmonoidCondition (w : W g r) (T : Pt (g + r)) : Prop := T ∈ detEqUniv g r ∧ SubIffCondition_2 w.1 (rankLeMinpoly T) ∧ morGt T = w.2.1 ∧ ssImpl T = matrixInProof_12 w.2.2
abbrev subringMvPolynomial (G : ℕ) := Unit ⊕ AlgebraicNumbersCondition G
def algebraMapLeMul {G : ℕ} (x : subringMvPolynomial G → ℂ) : Pt G := of fun i j => x (.inr (i, j))
def MvPolynomialTotalDegreeCondition_2 (w u : W g r) (d : ℂ) (T : Pt (g + r)) : Prop :=
  (matrixInProof_36 0 + -(rankLeMinpoly T * fromCols (0 : Pt g) (1 : Pt g))) * (matrixInProof_12 w.1 + d • matrixInProof_12 u.1) * (matrixInProof_37 0 + fromRows (1 : Pt g) (0 : Pt g) * rankLeMinpoly T) = (0 : Pt g) ∧ Tᵀ = T ∧
    zzImpl T = (matrixInProof_36 0 + -(rankLeMinpoly T * fromCols (0 : Pt g) (1 : Pt g))) * (matrixInProof_12 w.2.1 + d • matrixInProof_12 u.2.1) ∧
    T.submatrix (Fin.natAdd g) (Fin.natAdd g) + (2 : ℂ)⁻¹ • ((matrixInProof_12 w.2.1.toRows₂ + d • matrixInProof_12 u.2.1.toRows₂)ᵀ * zzImpl T +
      (zzImpl T)ᵀ * (matrixInProof_12 w.2.1.toRows₂ + d • matrixInProof_12 u.2.1.toRows₂)) = matrixInProof_12 w.2.2 + d • matrixInProof_12 u.2.2

theorem cutOutInWeightInl (w u : W g r) : CutOutInWeightImpl 3 {x | MvPolynomialTotalDegreeCondition_2 w u (x (.inl ())) (algebraMapLeMul x)} := by
  have a : divisorsImageImage 1 fun x => rankLeMinpoly (algebraMapLeMul (G := g + r) x) := divisorsImageImage.existsArithmeticAbelianHeights _
  have b : divisorsImageImage 1 fun x => zzImpl (algebraMapLeMul (G := g + r) x) := divisorsImageImage.existsArithmeticAbelianHeights _
  have c : divisorsImageImage 1 fun x => algebraMapLeMul (G := g + r) x := divisorsImageImage.existsArithmeticAbelianHeights _
  have e : divisorsImageImage 1 fun x => (algebraMapLeMul (G := g + r) x).submatrix (Fin.natAdd g) (Fin.natAdd g) := divisorsImageImage.existsArithmeticAbelianHeights _
  have l := (divisorsImageImage.const (matrixInProof_36 0)).add (a.mul (divisorsImageImage.const (k := 0) (fromCols (0 : Pt g) (1 : Pt g)))).existsCharZeroIsAlgClosed
  exact (((l.mul (divisorsImageImage.natDegreeNeEval _ _ _)).mul ((divisorsImageImage.const _).add ((divisorsImageImage.const (k := 0) _).mul a))).aevalEqRange (divisorsImageImage.const _)).depGt
    ((c.algebraicIndependentEqZero.mono.aevalEqRange c.mono).depGt ((b.mono.aevalEqRange (l.mul (divisorsImageImage.natDegreeNeEval _ _ _)).mono).depGt ((e.mono.add
      ((((divisorsImageImage.natDegreeNeEval _ _ _).algebraicIndependentEqZero.mul b).add (b.algebraicIndependentEqZero.mul (divisorsImageImage.natDegreeNeEval _ _ _))).smul _).mono).aevalEqRange (divisorsImageImage.natDegreeNeEval _ _ _).mono)))

theorem bifIffProdIdentity (h1 : coefficientNormImpl) (expLeNorm : MorGtIsSymmCondition) (w u : W g r) (s : ℝ) {T : Pt (g + r)} (hT : T ∈ detEqUniv g r) :
    MvPolynomialTotalDegreeCondition_2 w u s T ↔ ValuationSubmonoidCondition (w + s • u) T := by
  have e : ∀ {m n : Type} (A B : Matrix m n ℝ), matrixInProof_12 A + (s : ℂ) • matrixInProof_12 B = matrixInProof_12 (A + s • B) := fun A B => by
    ext; simp [matrixInProof_12]
  have oneMemPow : matrixInProof_36 0 + -(rankLeMinpoly T * fromCols (0 : Pt g) (1 : Pt g)) = matrixInProof_36 (rankLeMinpoly T) := by rw [mul_fromCols]; ext i (j | j) <;> simp [matrixInProof_36]
  have powBoundInProof : matrixInProof_37 0 + fromRows (1 : Pt g) (0 : Pt g) * rankLeMinpoly T = matrixInProof_37 (rankLeMinpoly T) := by rw [fromRows_mul]; ext (i | i) j <;> simp [matrixInProof_37]
  have z : ∀ (τ : Pt g) (v : subringInProof_9 g r ℝ) S, zzImpl (mvPolynomialEqAeval τ v S) = matrixInProof_36 τ * matrixInProof_12 v := fun τ v S => by ext; simp [zzImpl, mvPolynomialEqAeval]
  have k : ∀ v, zzImpl T = matrixInProof_36 (rankLeMinpoly T) * matrixInProof_12 v ↔ morGt T = v := fun v => ⟨fun h => by
    obtain ⟨-, a, b, -⟩ := (expLeNorm g r).2.1 (rankLeMinpoly T) hT.2 v 0 isSymm_zero
    rw [← b, morGt, morGt, a, z, h], fun h => by rw [← h, ← z _ _ (ssImpl T), ((expLeNorm g r).1 T hT).1]⟩
  rw [MvPolynomialTotalDegreeCondition_2, oneMemPow, powBoundInProof, e, e, e, e, k]
  refine ⟨fun h => ⟨hT, (matrixIff_27 h1 hT.2).2 h.1, h.2.2.1, ?_⟩, fun h => ⟨(matrixIff_27 h1 hT.2).1 h.2.1, hT.1, h.2.2.1, ?_⟩⟩
  · rw [ssImpl, h.2.2.1]; exact h.2.2.2
  · have := h.2.2.2
    rwa [ssImpl, h.2.2.1] at this

theorem isSymmInProof_2 (p q : subringInProof_9 g r ℝ) : (bkImpl p q).IsSymm := by
  simp only [bkImpl, IsSymm, transpose_sub, transpose_mul, transpose_transpose, J_transpose, Matrix.neg_mul, Matrix.mul_neg,
    Matrix.mul_assoc]
  abel
theorem singleEqInr (h1 : coefficientNormImpl) {τ : Pt g} (h : τ ∈ pNeEval g) {a c : ℝ} (q : ∀ i k, |matrixInProof_17 τ i k| ≤ a) (c0 : 0 < c) (ha : a ≤ c)
    (hc : Fintype.card (idealMvPowerSeries_2 g) * a ≤ c) : submoduleInProof_3 c⁻¹ (matrixInProof_17 τ) fun _ => 1 := by
  refine ⟨isHermitian_iff_isSymm.1 ((h1 g).1 τ h).2.2.1.1, fun _ => one_pos,
    fun i k => inv_mul_le_one_of_le₀ ((q i k).trans ha) c0.le, fun m => ?_⟩
  have := (posDefNegInjective h1 h (fun i k => matrixIdentity_255 τ ▸ (mulBoundInProof_18 q i k).1) c0 hc).2.dotProduct_mulVec_nonneg m
  rw [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul, sub_nonneg] at this
  simp only [one_mul, sq]
  exact this
theorem surjectiveEqMatrix (h2 : TendstoFilterCondition) (γ : submoduleAddSubmonoid g) {τ : Pt g} (h : τ ∈ pNeEval g) (hs : (matrixInProof_17 (arithmeticActionImpl γ.1 τ)).IsSymm) :
    matrixInProof_17 τ * matrixInProof_33 γ⁻¹.1 = (matrixInProof_17 (arithmeticActionImpl γ.1 τ) * matrixInProof_33 γ.1)ᵀ := by
  have i2Impl : (matrixInProof_33 γ.1)ᵀ * J (Fin g) ℝ * matrixInProof_33 γ.1 = J (Fin g) ℝ := by
    have := congrArg matrixInProof_33 (SymplecticGroup.mem_iff'.1 γ.2)
    rw [mulIdentity_21, mulIdentity_21, ← toRDerivation (J _ _), oneApplyCastInjectiveEq, toRIdentity_7] at this
    exact this
  rw [transpose_mul, hs.eq, matrixInProof_17, matrixInProof_17, toRIdentity h2 γ h]
  linear_combination (norm := noncomm_ring) i2Impl * ofRealIdentity τ * matrixInProof_33 γ⁻¹.1
theorem oneBound_306 : ∀ i k, |J (Fin g) ℝ i k| ≤ 1 := fun i k => by
  simpa only [mul_one] using (mulBoundInProof_18 (A := 1) (a := 1) (fun i k => by rw [one_apply]; split_ifs <;> simp) i k).1

variable (f : MumfordTateBounds.Frame) (l2Impl : CharZeroSymplecticGroupCondition) (expLeNorm : MorGtIsSymmCondition)
include f expLeNorm

theorem mulMembershipEqToR {γ : submoduleAddSubmonoid (g + r)} {γ₀ : submoduleAddSubmonoid g} {b c} (hc : c.IsSymm) (e : derivationInProof γ.1 = mulMembership (derivationInProof γ₀.1) b c) {T : Pt (g + r)}
    (hT : T ∈ detEqUniv g r) : arithmeticActionImpl γ.1 T ∈ detEqUniv g r ∧ rankLeMinpoly (arithmeticActionImpl γ.1 T) = arithmeticActionImpl γ₀.1 (rankLeMinpoly T) ∧
      morGt (arithmeticActionImpl γ.1 T) = matrixInProof_33 γ₀.1 * morGt T + matrixInProof_4 b ∧
      ssImpl (arithmeticActionImpl γ.1 T) = ssImpl T + matrixInProof_12 (matrixInProof_4 c + (2 : ℝ)⁻¹ • bkImpl (matrixInProof_4 b) (matrixInProof_33 γ₀.1 * morGt T)) := by
  obtain ⟨a1, a2, -⟩ := (expLeNorm g r).1 T hT
  have s := ((f.hL2 g).2.1 γ₀).1
  have := ((expLeNorm g r).2.1 _ hT.2 (morGt T) _ a2).2.2.2.2 _ s b c hc
  rw [show T.submatrix _ _ = rankLeMinpoly T from rfl, a1, ← e, ← (f.hL2 _).1, ← (f.hL2 _).1, toRDerivation] at this
  rw [this]
  refine ((expLeNorm g r).2.1 _ ((f.hL2 g).1 _ _ ▸ (((f.hL2 g).2.2.2 _ s).2 _ hT.2).1) _ _ (a2.add (IsSymm.map
    ((hc.map _).add (IsSymm.smul ?_ _)) _))).imp_right (And.imp_right (And.imp_right And.left))
  exact isSymmInProof_2 _ _

include l2Impl
omit f expLeNorm in
theorem isSymmInProof_11 {γ : submoduleAddSubmonoid (g + r)} (h : baseVarInProof γ) {γ₀ b c} (e : derivationInProof γ.1 = mulMembership γ₀ b c) : c.IsSymm := by
  obtain ⟨γ', -, b', c', s, e'⟩ := (((l2Impl g r).1 ℚ).1 _).1 ((l2Impl g r).2.2.1 γ h).1
  have k := (reindex _ _).injective (e.symm.trans e')
  rw [fromBlocks_inj, fromBlocks_inj] at k
  obtain rfl := (fromCols_inj k.2.1).2
  rwa [sub_left_injective k.2.2.2.2.1]

theorem move {γ : submoduleAddSubmonoid (g + r)} (h : baseVarInProof γ) (w u : W g r) : ∃ w' u' : W g r, ∀ s : ℝ, ∀ T ∈ detEqUniv g r,
    ValuationSubmonoidCondition (w' + s • u') (arithmeticActionImpl γ.1 T) ↔ ValuationSubmonoidCondition (w + s • u) T := by
  obtain ⟨-, γ₀, b, c, -, e⟩ := (l2Impl g r).2.2.1 γ h
  have hc := isSymmInProof_11 l2Impl h e
  generalize b.map (Int.cast : ℤ → ℚ) = b, (2 : ℚ)⁻¹ • c.map (Int.cast : ℤ → ℚ) = c at e hc
  refine ⟨(matrixInProof_33 γ₀.1 * w.1 * matrixInProof_33 γ₀⁻¹.1, matrixInProof_33 γ₀.1 * w.2.1 + matrixInProof_4 b, w.2.2 + (matrixInProof_4 c + (2 : ℝ)⁻¹ • bkImpl (matrixInProof_4 b)
    (matrixInProof_33 γ₀.1 * w.2.1))), (matrixInProof_33 γ₀.1 * u.1 * matrixInProof_33 γ₀⁻¹.1, matrixInProof_33 γ₀.1 * u.2.1, u.2.2 + (2 : ℝ)⁻¹ • bkImpl (matrixInProof_4 b)
    (matrixInProof_33 γ₀.1 * u.2.1)), fun s T hT => ?_⟩
  obtain ⟨a1, a2, a3, a4Impl⟩ := mulMembershipEqToR f expLeNorm hc e hT
  have i1Impl := mulEqOne_13 γ₀
  have ackBound_2 : ofRealIdentity (rankLeMinpoly (arithmeticActionImpl γ.1 T)) = _ := a2 ▸ toRIdentity f.hL2 γ₀ hT.2
  generalize matrixInProof_33 γ₀.1 = A, matrixInProof_33 γ₀⁻¹.1 = A' at *
  have e1 : morGt (arithmeticActionImpl γ.1 T) = A * w.2.1 + matrixInProof_4 b + s • (A * u.2.1) ↔ morGt T = w.2.1 + s • u.2.1 := by
    rw [a3, add_right_comm, add_left_inj, ← Matrix.mul_smul, ← Matrix.mul_add]
    exact ⟨fun h => by simpa [← Matrix.mul_assoc, i1Impl] using congrArg (A' * ·) h, congrArg _⟩
  refine and_congr (iff_of_true a1 hT) (and_congr (and_congr (iff_of_true a1.2 hT.2) ?_)
    ((and_congr_left' e1).trans (and_congr_right fun h => ?_)))
  · show _ * (_ + s • _) = (_ + s • _) * _ ↔ ofRealIdentity (rankLeMinpoly T) * (_ + s • _) = (_ + s • _) * ofRealIdentity (rankLeMinpoly T)
    rw [ackBound_2, ← smul_mul_assoc, ← mul_smul_comm, ← add_mul, ← mul_add]
    generalize w.1 + s • u.1 = t
    change A * ofRealIdentity (rankLeMinpoly T) * A' * _ = _ * (A * ofRealIdentity (rankLeMinpoly T) * A') ↔ _
    have k : ∀ x y, A * x * A' * (A * y * A') = A * (x * y) * A' := fun x y => by
      linear_combination (norm := noncomm_ring) A * x * i1Impl * y * A'
    rw [k, k, (IsUnit.of_mul_eq_one _ i1Impl).mul_left_inj, (IsUnit.of_mul_eq_one_right _ i1Impl).mul_right_inj]
  · rw [a4Impl, h, ← add_left_inj (matrixInProof_12 (matrixInProof_4 c + (2 : ℝ)⁻¹ • bkImpl (matrixInProof_4 b) (A * (w.2.1 + s • u.2.1)))) (b := ssImpl T)]
    refine Eq.congr_right ?_
    ext
    simp [matrixInProof_12, bkImpl, Matrix.mul_add, Matrix.add_mul]
    ring

theorem valuationIdentity_6 {M R : ℕ} (G : SiegelOptimalBounds.ValuationCondition g M R) (hr : r ≤ R) : ∃ Γ : Finset (submoduleAddSubmonoid (g + r)), Γ.card ≤ SiegelOptimalBounds.E 12 R ∧
    ∀ T ∈ detEqUniv g r, (matrixInProof_17 (rankLeMinpoly T)).trace ≤ R → (∀ i j, |morGt T i j| ≤ R) → (∀ i j, |(ssImpl T i j).re| ≤ R) →
      ∃ γ ∈ Γ, baseVarInProof γ ∧ MorGtSubringCondition (arithmeticActionImpl γ.1 T) := by
  obtain ⟨hR, hκ⟩ := SiegelOptimalBounds.containsSpecialLinearLeR G
  obtain ⟨c, -, -, polynomialEqMvPolynomial, c0, hcR, -⟩ := SiegelOptimalBounds.spanBoundLeExp G
  obtain ⟨c', hAevalEqDFunLike, c1, s4Impl⟩ := cardFactorial_3 g c c0 R hR hκ hcR
  have p2 : (0 : ℝ) < SiegelOptimalBounds.E 2 R := Nat.cast_pos.2 (lt_of_lt_of_le (by norm_num) (hR.E 2))
  obtain ⟨C, hCardEqPolynomialIdentity, cardGt⟩ := mulBoundInProof_53 (κ := idealMvPowerSeries_2 g) f.frameInProof_2 (inv_pos.2 p2) (hR.E 2) (SiegelOptimalBounds.up (SiegelOptimalBounds.integralBoundEqMin hR (by
    simp only [Fintype.card_sum, Fintype.card_fin]; repeat' first | exact SiegelOptimalBounds.Le.subInProof_2 (by with_reducible assumption) | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.polynomialInProof (by with_reducible assumption) (by positivity) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.evalLePow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.intermediateFieldGt | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulIdentityNatAbs | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.valuationBound_8 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulInvRoot | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvPow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvDiv) | exact SiegelOptimalBounds.Le.ackBound | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ackBound))) (inv_inv _).le
  rw [SiegelOptimalBounds.addIdentity_3] at hCardEqPolynomialIdentity
  obtain ⟨Γ, S1, S2Impl⟩ := countImpl (SiegelOptimalBounds.E 10 R) (fun (d : idealMvPowerSeries_2 g × idealMvPowerSeries_2 g ⊕ idealMvPowerSeries_2 g × Fin r ⊕ Fin r × Fin r → ℤ) (γ : submoduleAddSubmonoid (g + r)) =>
    derivationInProof γ.1 = mulMembership (derivationInProof (of fun i j => d (.inl (i, j)))) ((of fun i j => d (.inr (.inl (i, j)))).map Int.cast)
      ((2 : ℚ)⁻¹ • (of fun i j => d (.inr (.inr (i, j)))).map Int.cast))
    fun d p q a b => Subtype.ext (injectiveInProof_6 (a.trans b.symm))
  have io := SiegelOptimalBounds.cardBound_14 hR hκ
  have intermediateFieldFrame := SiegelOptimalBounds.rBound 0 R
  refine ⟨Γ, S1.trans (SiegelOptimalBounds.polynomialIdentity_2 (k := 11) hR (by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have := SiegelOptimalBounds.cardLeMinpoly 11 hκ; have := SiegelOptimalBounds.cardLeMinpoly 11 hr; have := SiegelOptimalBounds.up (k := 11) (le_refl (SiegelOptimalBounds.E 10 R)); repeat' first | exact SiegelOptimalBounds.Le.subInProof_2 (by with_reducible assumption) | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.polynomialInProof (by with_reducible assumption) (by positivity) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.evalLePow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.intermediateFieldGt | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulIdentityNatAbs | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.valuationBound_8 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulInvRoot | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvPow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvDiv) | exact SiegelOptimalBounds.Le.ackBound | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ackBound)), fun T hT t1 t2 t3Impl => ?_⟩
  obtain ⟨γ, hγ, j⟩ : ∃ γ, baseVarInProof γ ∧ MorGtSubringCondition (arithmeticActionImpl γ.1 T) := by
    obtain ⟨γ₀, j⟩ := G.red.1 _ hT.2
    obtain ⟨γ, hγ, c, e, hc⟩ := (l2Impl g r).2.2.2 γ₀ (-(matrixInProof_33 γ₀.1 * morGt T).map Int.floor) ((ssImpl T).map re + (2 : ℝ)⁻¹ • bkImpl
      (matrixInProof_4 ((-(matrixInProof_33 γ₀.1 * morGt T).map Int.floor).map Int.cast)) (matrixInProof_33 γ₀.1 * morGt T)) ((((expLeNorm g r).1 T hT).2.1.map _).add
      ((isSymmInProof_2 _ _).smul _))
    obtain ⟨a1, a2, a3, a4Impl⟩ := mulMembershipEqToR f expLeNorm (isSymmInProof_11 l2Impl hγ e) e hT
    refine ⟨γ, hγ, a1, a2 ▸ j, fun i k => ?_, fun i k => le_trans (le_of_eq ?_) ((hc i k).trans (by norm_num))⟩
    · rw [a3]
      generalize matrixInProof_33 γ₀.1 * morGt T = X
      show |X i k + (((-⌊X i k⌋ : ℤ) : ℚ) : ℝ)| ≤ 1
      push_cast
      exact abs_le.2 ⟨by linarith [Int.floor_le (X i k)], by linarith [Int.lt_floor_add_one (X i k)]⟩
    · rw [a4Impl]
      exact congrArg abs ((add_assoc (ssImpl T i k).re (c i k) _).symm.trans (add_right_comm _ _ _))
  obtain ⟨-, γ₀, b, x, -, e⟩ := (l2Impl g r).2.2.1 γ hγ
  obtain ⟨-, a2, a3, a4Impl⟩ := mulMembershipEqToR f expLeNorm (isSymmInProof_11 l2Impl hγ e) e hT
  obtain ⟨-, -, q, -⟩ := (f.hL1Impl g).1 (rankLeMinpoly T) hT.2
  have q1Impl := fun i k => (oneLeTrace q.posSemidef i k).trans t1
  have fractionRingAlgebraMap : MatrixIsSymmHermiteHermiteData c (arithmeticActionImpl γ₀.1 (rankLeMinpoly T)) := polynomialEqMvPolynomial ▸ G.red.2.1 _ (a2 ▸ j.2.1)
  have b1Impl : ∀ i k, |matrixInProof_33 γ₀.1 i k| ≤ SiegelOptimalBounds.E 8 R := fun i k => (cardGt (matrixInProof_17 (rankLeMinpoly T)) _ (fun _ => 1) _ γ₀.1 γ₀⁻¹.1
    (2 * Fintype.card (idealMvPowerSeries_2 g) + 1) (singleEqInr f.hL1Impl hT.2 q1Impl p2 (SiegelOptimalBounds.xBound_4 2 le_rfl) (SiegelOptimalBounds.xLeAdd (k := 1) hR (by
      have := SiegelOptimalBounds.up (k := 1) intermediateFieldFrame; repeat' first | exact SiegelOptimalBounds.Le.subInProof_2 (by with_reducible assumption) | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.polynomialInProof (by with_reducible assumption) (by positivity) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.evalLePow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.intermediateFieldGt | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulIdentityNatAbs | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.valuationBound_8 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulInvRoot | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvPow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvDiv) | exact SiegelOptimalBounds.Le.ackBound | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ackBound)))
    ((f.frameInProof_2 _ Unit _ _ _ c1 (s4Impl _ fractionRingAlgebraMap).1).1 _ (inv_pos.2 p2) (inv_le_of_inv_le₀ c1 hAevalEqDFunLike)) (by positivity)
    (surjectiveEqMatrix f.hL2 γ₀ hT.2 (s4Impl _ fractionRingAlgebraMap).1.1) (by rw [mulEqOne_13, trace_one]; linarith) i k).trans
    (SiegelOptimalBounds.mulLeAdd_6 (k := 7) hR (SiegelOptimalBounds.castLeRBound hCardEqPolynomialIdentity) (by positivity) (by have := SiegelOptimalBounds.up (k := 7) io; repeat' first | exact SiegelOptimalBounds.Le.subInProof_2 (by with_reducible assumption) | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.polynomialInProof (by with_reducible assumption) (by positivity) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.evalLePow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.intermediateFieldGt | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulIdentityNatAbs | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.valuationBound_8 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulInvRoot | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvPow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvDiv) | exact SiegelOptimalBounds.Le.ackBound | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ackBound))
  have b2Impl := spanLeCard_2 b1Impl t2
  have hLeReflIdentity := le_refl (SiegelOptimalBounds.E 8 R)
  have b3Impl : ∀ i k, |matrixInProof_4 (b.map Int.cast) i k| ≤ SiegelOptimalBounds.E 9 R := fun i k => by
    rw [← sub_eq_of_eq_add' a3]
    exact ((abs_sub _ _).trans (add_le_add (j.2.2.1 i k) (b2Impl i k))).trans (SiegelOptimalBounds.xLeAdd (k := 8) hR (by have := SiegelOptimalBounds.up (k := 8) io; have := SiegelOptimalBounds.up (k := 8) intermediateFieldFrame; repeat' first | exact SiegelOptimalBounds.Le.subInProof_2 (by with_reducible assumption) | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.polynomialInProof (by with_reducible assumption) (by positivity) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.evalLePow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.intermediateFieldGt | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulIdentityNatAbs | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.valuationBound_8 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulInvRoot | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvPow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvDiv) | exact SiegelOptimalBounds.Le.ackBound | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ackBound))
  have rangeInProof_5 := oneBound_306 (g := g)
  refine ⟨γ, S2Impl (Sum.elim (fun p => γ₀.1 p.1 p.2) (Sum.elim (fun p => b p.1 p.2) fun p => x p.1 p.2)) γ ?_ e, hγ, j⟩
  rintro (p | p | ⟨i, k⟩)
  · exact SiegelOptimalBounds.castLeRBound (b1Impl p.1 p.2)
  · exact SiegelOptimalBounds.castLeRBound ((congrArg abs (Rat.cast_intCast (b p.1 p.2))).ge.trans (b3Impl p.1 p.2))
  have b4Impl := (abs_sub _ _).trans (add_le_add (spanLeCard_2 (spanLeCard_2 (A := (matrixInProof_33 γ₀.1 * morGt T)ᵀ) (fun i k => b2Impl k i) rangeInProof_5) b3Impl i k)
    (spanLeCard_2 (spanLeCard_2 (A := (matrixInProof_4 (b.map Int.cast))ᵀ) (fun i k => b3Impl k i) rangeInProof_5) b2Impl i k))
  have pointSubmoduleLePow : (x i k : ℝ) = 2 * (ssImpl (arithmeticActionImpl γ.1 T) i k).re - 2 * (ssImpl T i k).re - bkImpl (matrixInProof_4 (b.map Int.cast)) (matrixInProof_33 γ₀.1 * morGt T) i k := by
    rw [a4Impl]
    generalize bkImpl (matrixInProof_4 (b.map Int.cast)) (matrixInProof_33 γ₀.1 * morGt T) = y
    show _ = 2 * ((ssImpl T i k).re + ((((2 : ℚ)⁻¹ * (x i k : ℚ) : ℚ) : ℝ) + 2⁻¹ * y i k)) - _ - _
    push_cast
    ring
  refine (congrArg abs pointSubmoduleLePow).trans_le (((abs_sub _ _).trans (add_le_add (b := 2 + 2 * (R : ℝ)) ?_ b4Impl)).trans
    (SiegelOptimalBounds.xLeAdd (k := 9) hR (by have := le_refl (SiegelOptimalBounds.E 9 R); have := SiegelOptimalBounds.up (k := 9) io; have := SiegelOptimalBounds.up (k := 9) intermediateFieldFrame; have := SiegelOptimalBounds.up (k := 9) hLeReflIdentity; repeat' first | exact SiegelOptimalBounds.Le.subInProof_2 (by with_reducible assumption) | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.polynomialInProof (by with_reducible assumption) (by positivity) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.evalLePow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.intermediateFieldGt | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulIdentityNatAbs | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.valuationBound_8 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulInvRoot | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvPow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvDiv) | exact SiegelOptimalBounds.Le.ackBound | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ackBound)))
  have := abs_le.1 (j.2.2.2 i k)
  have := abs_le.1 (t3Impl i k)
  exact abs_le.2 ⟨by linarith, by linarith⟩

end MixedSiegelBounds.ProjectiveVarietiesImpl
