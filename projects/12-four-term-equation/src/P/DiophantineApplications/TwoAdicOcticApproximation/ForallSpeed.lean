import P.DiophantineApplications.TwoAdicOcticApproximation.PairedWronskianRatio

noncomputable section
namespace Arithmetic.TwoAdicEighthPowers
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs

variable {K : Type} {F : Type} [NormedField K] [Field F] [Algebra K F]
local notation "ι" => algebraMap K F

theorem mvPolynomialEqPow_2 (q : ℝ) (n m : ℕ) (h : q * n = m) : mvPolynomialInProof_3 q ^ n = (1 / 2) ^ m := by
  rw [mvPolynomialInProof_3, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), neg_mul, h, Real.rpow_neg (by norm_num),
    Real.rpow_natCast, one_div, inv_pow]
theorem mPos_2 (q : ℝ) : 0 < mvPolynomialInProof_3 q := Real.rpow_pos_of_pos two_pos _

section
variable {t : F} [ValuationTacticClass K t]
local notation "A" => subringInProof_32 K t
local notation "T" => sumIffAeval K t
def KillingFormToSubmoduleCondition.SrcCompatAevalIffTgtData (R : KillingFormToSubmoduleCondition K t) (L : List (ℕ × A)) : Prop :=
  R.ValuationCondition 1 (fun _ => 1) ∧ R.ValuationCondition 1 R.T ∧ L.Forall fun q => R.ValuationCondition q.1 fun x => R.ρ x q.2
def g0Impl (x z : A) : A := (x ^ 4 + 1 - T ^ 4 - z ^ 4) * (z ^ 4 - 1) + (x ^ 4 - T ^ 4) * T ^ 4 - (z ^ 4 - 1)
variable (K t) in
structure RealDepData where
  (x z x' t' z' p : A)
  hp : p = z * x' - x * z'
  mvPolynomialInProof_10 : subgroupEquiv 1 x
  existsIsUnitFactorial : subgroupEquiv 1 z
  subgroupEquiv_9 : subgroupEquiv 2 x'
  gt' : subgroupEquiv 2 t'
  subgroupEquiv_12 : subgroupEquiv 2 z'
  gp : subgroupEquiv 2 p
  subgroupEquiv_8 : subgroupEquiv 2 (T * x' - x * t')
  subgroupEquiv_10 : subgroupEquiv 2 (z * t' - T * z')
  eq : x ^ 8 + 1 = T ^ 8 + z ^ 8
  totalDegreeIdentity : x ^ 7 * x' = T ^ 7 * t' + z ^ 7 * z'
  speed : pairedWronskianRatio (p - x * z) < 1
  h2 : ‖(2 : K)‖ = 1 / 2
  spec : Spec K t
  red : ∀ L : List (ℕ × A), (L.Forall fun q => subgroupEquiv q.1 q.2) → ∃ R : KillingFormToSubmoduleCondition K t, R.SrcCompatAevalIffTgtData L
  subInProof : ∀ (L : List (ℕ × A)) (μ π s y₀ y₁ : A), (L.Forall fun q => subgroupEquiv q.1 q.2) → addSubgroupLam π → pairedWronskianRatio (2 : A) ≤ pairedWronskianRatio (μ ^ 4) →
    pairedWronskianRatio (z - 1) ≤ pairedWronskianRatio μ → pairedWronskianRatio (x - T) ≤ pairedWronskianRatio μ → pairedWronskianRatio (2 * μ ^ 2) < pairedWronskianRatio π → subgroupEquiv 3 y₀ → subgroupEquiv 3 y₁ →
    pairedWronskianRatio (g0Impl x z * p - π * s - T ^ 7 * y₀ - y₁) < pairedWronskianRatio π → ∃ R : KillingFormToSubmoduleCondition K t, R.SrcCompatAevalIffTgtData L ∧ ∃ y y', R.ValuationCondition 3 y ∧ R.ValuationCondition 3 y' ∧
      ∀ v, R.ρ v s = R.T v ^ 7 * y v + y' v

variable {D : Derivation K F F}
def toFiniteUnion (L : List (ℕ × A)) : Set (ℕ × F) := {(1, 1), (1, t)} ∪ (fun q : ℕ × A => (q.1, (q.2 : F))) '' {q | q ∈ L}
theorem toFiniteUnion_2 (L : List (ℕ × A)) : (toFiniteUnion L).Finite := (Set.toFinite _).union ((List.finite_toSet L).image _)
theorem Frame.hasImpl {Φ : Frame D t} {L : List (ℕ × A)} (h : Φ.SignIdentityWittVectorCondition (toFiniteUnion L)) (hL : L.Forall fun q => subgroupEquiv q.1 q.2) :
    ∃ o, (Φ.polynomialIdentity o).SrcCompatAevalIffTgtData L := by
  have o : Φ.ValuationCondition 1 fun _ => 1 := h (1, 1) (Or.inl (Or.inl rfl)) (placeMax.mono placeMax.ackMembership zero_le_one) (sqrtBoundLeRfl ackMembershipIdentity_3.le)
  refine ⟨o, (Frame.ValuationCondition.polynomialIdentity o o).congr fun x => submoduleEqW.symm,
    Frame.ValuationCondition.polynomialIdentity o (h (1, t) (Or.inl (Or.inr rfl)) placeMax.sumIffAeval (sqrtBoundLeRfl oneBound_82)), ?_⟩
  rw [List.forall_iff_forall_mem] at hL ⊢
  exact fun q hq => Frame.ValuationCondition.polynomialIdentity o (h _ (Or.inr ⟨q, hq, rfl⟩) (hL q hq) (sqrtBoundLeRfl q.2.2))

namespace RealDepData
variable (C : RealDepData K t)
include C
theorem n2Impl : pairedWronskianRatio (2 : A) = 1 / 2 := nonnegativeEqNorm_2.trans C.h2
theorem valueNeZero_38 : (2 : A) ≠ 0 := nonnegativeNeZero (by rw [C.n2Impl]; norm_num)
theorem eighthPowerDifference : (C.z ^ 8 - 1) * C.p = T ^ 7 * -(C.z * (T * C.x' - C.x * C.t')) + C.x * C.z' := by
  rw [C.hp]; linear_combination -C.z * C.x' * C.eq + C.z * C.x * C.totalDegreeIdentity
theorem matrixInProof_104 {y y' : A} (hy : subgroupEquiv 3 y) (hy' : subgroupEquiv 3 y') : max (pairedWronskianRatio y) (pairedWronskianRatio y') ≤ pairedWronskianRatio (T ^ 7 * y + y') := by
  refine le_of_not_gt fun h => ?_
  obtain ⟨c, hc, e⟩ := primrecSuccNonneg_4 y y'
  have c0 : c ≠ 0 := nonnegativeNeZero (((isOfFinOrderLeSpan _).trans_lt h).trans_eq e.symm)
  obtain ⟨u, rfl, -, isUnitDet_2⟩ := hc.mulIdentity_10 ((le_max_left _ _).trans_eq e.symm)
  obtain ⟨u', rfl, -, hLogMax⟩ := hc.mulIdentity_10 ((le_max_right _ _).trans_eq e.symm)
  obtain ⟨R, -, -, h1, h2⟩ := C.red [(3, u), (3, u')] ⟨isUnitDet_2 _ hy, hLogMax _ hy'⟩
  have h3 : pairedWronskianRatio (T ^ 7 * u + u') < 1 := hc.nonnegativeLtOne (((congrArg pairedWronskianRatio (by ring)).trans_lt h).trans_eq e.symm)
  have h4 : ∀ v, R.ρ v u = 0 ∧ R.ρ v u' = 0 := fun v => by
    have := R.z h3 v
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this
    have b : R.ρ v u = 0 := submoduleCompletion.aevalIff (j := 3) (y := R.ρ v u') (R.submoduleMembership_4 v) (submoduleCompletion.topInProof_8 7) (h1.1 v) (h2.1 v)
      (by c2 (R.G v).two, this) (by decide)
    exact ⟨b, by simpa [b] using this⟩
  exact (max_lt (hc.valuationStrictBound_2 c0 ((R.ker _).2 fun v => (h4 v).1)) (hc.valuationStrictBound_2 c0 ((R.ker _).2 fun v => (h4 v).2))).ne e.symm
theorem subInProof_6 {π s y y' : A} (hπ : addSubgroupLam π) (hy : subgroupEquiv 3 y) (hy' : subgroupEquiv 3 y') (h : pairedWronskianRatio (π * s - (T ^ 7 * y + y')) < pairedWronskianRatio π) :
    ∃ u u', subgroupEquiv 3 u ∧ subgroupEquiv 3 u' ∧ ∀ (R : KillingFormToSubmoduleCondition K t) v, R.ρ v s = R.T v ^ 7 * R.ρ v u + R.ρ v u' := by
  have h1 := (C.matrixInProof_104 hy hy').trans ((congrArg pairedWronskianRatio (by ring)).trans_le (nonnegativeLeR (nonnegativeBound π s) h.le))
  obtain ⟨u, rfl, -, isUnitDet_2⟩ := hπ.mulIdentity_10 ((le_max_left _ _).trans h1)
  obtain ⟨u', rfl, -, hLogMax⟩ := hπ.mulIdentity_10 ((le_max_right _ _).trans h1)
  refine ⟨u, u', isUnitDet_2 _ hy, hLogMax _ hy', fun R v => ?_⟩
  have := R.z (hπ.nonnegativeLtOne (g := s - (T ^ 7 * u + u')) ((congrArg pairedWronskianRatio (by ring)).trans_lt h)) v
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this
  exact sub_eq_zero.1 this
theorem logMax_2 {π s y y' : A} (hπ : addSubgroupLam π) (hy : subgroupEquiv 3 y) (hy' : subgroupEquiv 3 y')
    (h : pairedWronskianRatio ((C.z ^ 8 - 1) * C.p - π * s - T ^ 7 * y - y') < pairedWronskianRatio π) :
    ∃ u u', subgroupEquiv 3 u ∧ subgroupEquiv 3 u' ∧ ∀ (R : KillingFormToSubmoduleCondition K t) v, R.ρ v s = R.T v ^ 7 * R.ρ v u + R.ρ v u' := by
  refine C.subInProof_6 (y := -(C.z * (T * C.x' - C.x * C.t')) - y) (y' := C.x * C.z' - y') hπ
    (((C.existsIsUnitFactorial.mul C.subgroupEquiv_8).existsCharZeroIsAlgClosed).intermediateFieldGt hy) ((C.mvPolynomialInProof_10.mul C.subgroupEquiv_12).intermediateFieldGt hy') ?_
  rw [← nonnegativeIdentity]; exact (congrArg pairedWronskianRatio (by rw [C.eighthPowerDifference]; ring)).trans_lt h
theorem mvPolynomialIffMatrix {u g : A} (h : ∀ (R : KillingFormToSubmoduleCondition K t) v, R.ρ v u ≠ 0) : pairedWronskianRatio (u * g) = pairedWronskianRatio g := by
  refine le_antisymm (nonnegativeBound_3 u g) (le_of_not_gt fun a => ?_)
  obtain ⟨c, hc, e⟩ := nonnegativeIdentity_4 g
  have c0 : c ≠ 0 := nonnegativeNeZero (((isOfFinOrderLeSpan _).trans_lt a).trans_eq e.symm)
  obtain ⟨r, rfl, -⟩ := hc.mulIdentity_10 e.ge
  obtain ⟨R, -⟩ := C.red [] trivial
  have h3 : pairedWronskianRatio (u * r) < 1 := hc.nonnegativeLtOne (((congrArg pairedWronskianRatio (by ring)).trans_lt a).trans_eq e.symm)
  refine (hc.valuationStrictBound_2 c0 ((R.ker r).2 fun v => ?_)).ne e.symm
  have := R.z h3 v
  rw [map_mul] at this
  exact (mul_eq_zero.1 this).resolve_left (h R v)
end RealDepData
end

variable {D : Derivation K F F} {a : Fin 4 → F} {la : K}
theorem IndepCondition.adjugateEqDet (h : IndepCondition D a la) (i : Fin 4) : a i ∈ placeMax K (a 1) 1 := fun u hu => by
  have := h.filterInProof_10 u hu 3 1 (by decide)
  rw [h.one, map_one] at this
  rw [pow_one, this]; exact Finset.le_sup (f := fun i => u (a i)) (Finset.mem_univ i)
theorem IndepCondition.mvPolynomialIdentity_8 (h : IndepCondition D a la) (i j : Fin 4) : natDegreeEqEval D a la i j ∈ placeMax K (a 1) 2 := placeMax.evalLePow (fun u hu => by
  obtain ⟨m, m0, hm⟩ : ∃ m, m ≠ 0 ∧ u m = max 1 (u (a 1)) := by
    rcases le_total (u (a 1)) 1 with b | b
    · exact ⟨1, one_ne_zero, by simp [max_eq_left b]⟩
    · exact ⟨a 1, h.bindEqAdd.ne 1, (max_eq_right b).symm⟩
  have b : ∀ i, u (a i / m) ≤ 1 := fun i => by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 (u.ne_zero_iff.2 m0)), hm]; simpa using h.adjugateEqDet i u hu
  have e : coordinateWronskian D a j i = m ^ 2 * (a j / m * D (a i / m) - a i / m * D (a j / m)) := by
    obtain ⟨f, hf⟩ : ∃ f, a i = m * f := ⟨a i / m, by field_simp⟩
    obtain ⟨g, hg⟩ : ∃ g, a j = m * g := ⟨a j / m, by field_simp⟩
    rw [coordinateWronskian, hf, hg, mul_div_cancel_left₀ _ m0, mul_div_cancel_left₀ _ m0]
    simp only [Derivation.leibniz, smul_eq_mul]; ring
  rw [e, map_mul, map_pow, hm]
  refine mul_le_of_le_one_right' (u.map_sub_le ?_ ?_) <;> rw [map_mul] <;>
    exact mul_le_one' (b _) (h.flow.reg u hu _ (b _))) la
theorem IntermediateFieldValMaskMaskData.fieldIdentity (h : IntermediateFieldValMaskMaskData D a la) (G : Set (ℕ × F)) (hG : G.Finite) : ∃ Φ : Frame D (a 1), Φ.SignIdentityWittVectorCondition G := by
  have l : ∀ i j, Le K (a 1) (a i - a j) 1 := fun i j w hw c hc =>
    w.map_sub_le ((h.1.le i i).1 w hw c hc) ((h.1.le j j).1 w hw c hc)
  have z : (0 : F) ∈ placeMax K (a 1) 3 := fun u _ => by simp
  obtain ⟨Φ, h1, -⟩ := h.2.2 G 1 0 1 0 0 hG (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by norm_num)) le_rfl
    (by have := l 2 3; rwa [h.1.one] at this) (l 0 1) (by simp) z z (fun w _ c _ => by simp)
  exact ⟨Φ, h1⟩
theorem IntermediateFieldValMaskMaskData.comapIdentity_2 (h : IntermediateFieldValMaskMaskData D a la) : ValuationTacticClass K (a 1) := (h.fieldIdentity ∅ Set.finite_empty).choose.comapIdentity_2
theorem IntermediateFieldValMaskMaskData.basicInProof [IsAlgClosed K] [CharZero K] (h2 : ‖(2 : K)‖ = 1 / 2) (h : IntermediateFieldValMaskMaskData D a la) [ValuationTacticClass K (a 1)] :
    ∃ C : RealDepData K (a 1), (C.x : F) = a 0 ∧ (C.z : F) = a 2 ∧ (C.p : F) = natDegreeEqEval D a la 0 2 ∧ (C.z' : F) = natDegreeEqEval D a la 2 3 ∧
      ((sumIffAeval K (a 1) * C.x' - C.x * C.t' : subringInProof_32 K (a 1)) : F) = natDegreeEqEval D a la 0 1 := by
  haveI : CharZero F := (RingHom.charZero_iff (algebraMap K F).injective).1 inferInstance
  have hs := h.1
  have q : ∀ i j, a j * natDegreeEqEval D a la i 3 - a i * natDegreeEqEval D a la j 3 = natDegreeEqEval D a la i j := fun i j => by
    simp only [natDegreeEqEval, coordinateWronskian, hs.one, Derivation.map_one_eq_zero]; ring
  have e8 : a 0 ^ 8 + 1 = a 1 ^ 8 + a 2 ^ 8 := by simpa [hs.one] using hs.bindEqAdd.eq
  let X : Fin 4 → subringInProof_32 K (a 1) := fun i => ⟨a i, (hs.le i i).1.derivativeInProof_2⟩
  let P : Fin 4 → Fin 4 → subringInProof_32 K (a 1) := fun i j => ⟨natDegreeEqEval D a la i j, (hs.le i j).2.derivativeInProof_2⟩
  refine ⟨⟨X 0, X 2, P 0 3, P 1 3, P 2 3, P 0 2, Subtype.ext (q 0 2).symm, hs.adjugateEqDet 0, hs.adjugateEqDet 2, hs.mvPolynomialIdentity_8 0 3, hs.mvPolynomialIdentity_8 1 3,
    hs.mvPolynomialIdentity_8 2 3, hs.mvPolynomialIdentity_8 0 2, ?_, ?_, Subtype.ext e8, Subtype.ext ?_, hs.speed.isUnitIffEval h2 one_pos, h2, h.2.1, fun L hL => ?_,
    ?_⟩, rfl, rfl, rfl, rfl, q 0 1⟩
  · have := hs.mvPolynomialIdentity_8 0 1
    rw [← q 0 1] at this; exact this
  · have := hs.mvPolynomialIdentity_8 1 2
    rw [← q 1 2] at this; exact this
  · show a 0 ^ 7 * natDegreeEqEval D a la 0 3 = a 1 ^ 7 * natDegreeEqEval D a la 1 3 + a 2 ^ 7 * natDegreeEqEval D a la 2 3
    have := congrArg D e8
    simp only [map_add, Derivation.leibniz_pow, Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul,
      Nat.cast_ofNat, Nat.add_one_sub_one] at this
    simp only [natDegreeEqEval, coordinateWronskian, hs.one, Derivation.map_one_eq_zero]
    linear_combination (1 / 8 * (ι la)⁻¹) * this
  · obtain ⟨Φ, hΦ⟩ := h.fieldIdentity _ (toFiniteUnion_2 L)
    obtain ⟨o, b⟩ := Frame.hasImpl hΦ hL
    exact ⟨_, b⟩
  · rintro L μ π s y₀ y₁ hL ⟨c, hc⟩ m1 prodEqMul maxLeMaxRightMap modelInProof g1 g2 sizeInProof
    have notBallCountable : pairedWronskianRatio π = ‖c‖ := by rw [pairedWronskianRatio, hc, ofRealEqComapIdentity]
    have p0 : 0 < ‖c‖ := ((isOfFinOrderLeSpan _).trans_lt sizeInProof).trans_eq notBallCountable
    have c0 : ι c ≠ 0 := (map_ne_zero _).2 (norm_pos_iff.1 p0)
    have e : ι (-1) * eeImpl a ^ 2 * natDegreeEqEval D a la 0 2 / 2 - a 1 ^ 7 * y₀ - y₁ =
        (g0Impl (X 0) (X 2) * P 0 2 - π * s - sumIffAeval K (a 1) ^ 7 * y₀ - y₁ : subringInProof_32 K (a 1)) + ι c * s := by
      show _ = ((a 0 ^ 4 + 1 - a 1 ^ 4 - a 2 ^ 4) * (a 2 ^ 4 - 1) + (a 0 ^ 4 - a 1 ^ 4) * a 1 ^ 4 - (a 2 ^ 4 - 1)) *
        natDegreeEqEval D a la 0 2 - π * s - a 1 ^ 7 * y₀ - y₁ + _
      rw [hc, map_neg, map_one, eeImpl]
      linear_combination (-natDegreeEqEval D a la 0 2 / 2) * e8
    rw [primrecSuccNonneg_2, nonnegativeEqNorm_2, h2] at m1
    rw [(addSubgroupLam.contDiffAtEqFderiv_2 2).primrecSuccNonneg_3, primrecSuccNonneg_2, nonnegativeEqNorm_2, notBallCountable] at modelInProof
    obtain ⟨Φ, hΦ, y, y', h3, h4, h5⟩ := h.2.2 (toFiniteUnion L) (pairedWronskianRatio μ) (-1) c y₀ y₁ (toFiniteUnion_2 L)
      (le_of_pow_le_pow_left₀ four_ne_zero (isOfFinOrderLeSpan _) (by rw [mvPolynomialEqPow_2 _ 4 1 (by norm_num), pow_one]; exact m1))
      (succGt _) (sqrtBoundLeRfl prodEqMul) (sqrtBoundLeRfl maxLeMaxRightMap) (by rwa [mul_neg_one, norm_neg]) g1 g2
      (sqrtBoundLeRfl (by rw [e, ← notBallCountable, ← hc]; exact ad sizeInProof.le (nonnegativeBound π s)))
    obtain ⟨o, b⟩ := Frame.hasImpl hΦ hL
    refine ⟨_, b, _, _, Frame.ValuationCondition.polynomialIdentity o h3, Frame.ValuationCondition.polynomialIdentity o h4, fun v => ?_⟩
    have b1Impl := Φ.le v (sumIffAeval K (a 1) ^ 7)
    rw [KillingFormToSubmoduleCondition.T, ← map_pow]
    refine ((submoduleIffToR (Φ.le v s) (Valuation.map_add_le _ (eNNRealBound_2 b1Impl (h3.le v)) (h4.le v))).2 ?_).trans
      ((submoduleIdentity_15 (eNNRealBound_2 b1Impl (h3.le v)) (h4.le v)).trans (congrArg (· + _) (submoduleIdentity_6 b1Impl (h3.le v))))
    have b2Impl := valuationIff_32.1 (show isUnitIffEval K (a 1) (_ / ι c) < 1 by rw [prodIdentity_29, div_lt_one p0, ← notBallCountable]; exact sizeInProof) _ (Φ.algebraicIndependentIdentity v)
    have b3Impl := Valuation.map_sub_lt _ (h5 v) b2Impl
    rw [e, add_div, mul_div_cancel_left₀ _ c0] at b3Impl
    convert b3Impl using 2
    show (s : F) - (a 1 ^ 7 * y v + y' v) = _
    ring

end Arithmetic.TwoAdicEighthPowers
