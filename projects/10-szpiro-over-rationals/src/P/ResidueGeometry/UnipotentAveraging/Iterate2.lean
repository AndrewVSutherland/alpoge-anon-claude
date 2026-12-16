module
public import P.ResidueGeometry.UnipotentAveraging.AckMembership
public import P.ResidueGeometry.UnipotentAveraging.LamBound
public import P.ResidueGeometry.ScaleRegimes.SitesLam
public import P.ResidueGeometry.UnipotentAveraging.IsRatGtDist
public import P.ResidueGeometry.UnipotentAveraging.OneBound
public import P.ResidueGeometry.UnipotentAveraging.AckMembership2
public import P.ResidueGeometry.UnipotentAveraging.SubIffFamCondition
public import P.ResidueGeometry.UnipotentAveraging.LamBound2
public import P.ResidueGeometry.UnipotentAveraging.Iterate

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.MvPolynomialReflMoveIntegerCases
variable [Arithmetic.AbsoluteValueCastCondition.subringInProof]
open RadialMetricAction
variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {C : ℝ} {n C₀ : ℕ} (hA : NumberFieldAlgebraMapCondition d C) (h₀ : 10 ≤ C₀)
include h₀
theorem _root_.Arithmetic.AbsoluteValueCastCondition.mapsToIdentity
    [Arithmetic.AbsoluteValueCastCondition.Bd (n : ℝ)] : ∀ᶠ s : Sc in Arithmetic.AbsoluteValueCastCondition.subIff_2, ∀ (𝒮 : FamImpl A n C₀ s) (j : ℕ), j < n → ∀ (B : boxInitCondition s n C₀ j) (G y : A.M.F)
    (R D D' ε ε' ς e : ℝ), InitCondition d 𝒮 B G ε' D' → MvPolynomialSmallAevalIsLeftData d 𝒮 B y R D ε → MatrixAlgCondition B y G ς e →
    EvalGtNcardCondition (ε + ε' + ς) fun p => ∃ yo, submoduleInProof_7 (𝒮 p).T j (ε * s.lam) yo ∧
      PderivGtCondition (𝒮 p).T s j (e + 2 * ε * s.lam + 4 * ε' * s.lam) (s.logHeightLeFinrank_2 n C₀ (ex n j)) yo ∧
      dist (A.reduceFiltration p.1 y) ((𝒮 p).evalEqZero_2 (yo B.X)) ≤ ε * s.lam := by
  filter_upwards [Arithmetic.AbsoluteValueCastCondition.subIff_6,
    Arithmetic.AbsoluteValueCastCondition.arithmeticSubIff_4 n h₀] with s hs hat 𝒮 j hj B G y R D D' ε ε' ς e hG hy move
  refine ((hy.shadow.depGt hG.lift).depGt move).mono le_rfl ?_
  rintro p ⟨⟨⟨yo, sh, -, isOpenMemTarget⟩, lift⟩, move⟩
  obtain ⟨E, hE⟩ := hat _ B.naturalInProof_2 (oneBound_19 n j) p
  have weight := mul_le_mul_of_nonneg_right hs.arithmeticLeLam (dist_nonneg.trans (lift E hE))
  exact ⟨yo, sh, (resLam_3 (𝒮 p) (s.leAddLeftLamIdentityLe n C₀ _) (s.leAddLeftLamIdentityLe n C₀ _) B hj.le sh.eqv isOpenMemTarget lift move).mono
    (by linarith), isOpenMemTarget⟩
include hA
theorem _root_.Arithmetic.AbsoluteValueCastCondition.iterate (b : ℕ) (hb : 0 < b)
    [Arithmetic.AbsoluteValueCastCondition.Bd (n : ℝ)] [Arithmetic.AbsoluteValueCastCondition.Bd (C₀ : ℝ)] [Arithmetic.AbsoluteValueCastCondition.Bd (C : ℝ)] (hAddLeArithmetic_2 : 9 * b + 18 ≤ Arithmetic.AbsoluteValueCastCondition.subringInProof.al) : ∃ a : ℕ, a = 12 * b + 21 ∧ (∀ c : ℕ, 2 * c + 900 ≤ Arithmetic.AbsoluteValueCastCondition.subringInProof.be → ∃ C' : ℕ, C' = 2 * c + 899 ∧ (∀ᶠ s : Sc in Arithmetic.AbsoluteValueCastCondition.subIff_2, ∀ (𝒮 : FamImpl A n C₀ s) (j : ℕ),
    j < n → ∀ (B : boxInitCondition s n C₀ j) (G : A.M.F), InitCondition d 𝒮 B G (s.erImpl a) (s.lam ^ c) →
    ∃ y, MvPolynomialSmallAevalIsLeftData d 𝒮 B y (s.lam ^ 3) (s.lam ^ C') (s.erImpl b) ∧ MatrixAlgCondition B y G (s.erImpl b) (3 * (s.erImpl b * s.lam) + 1))) := by
  obtain ⟨a₁, hArithmetic_2, honeImpl⟩ := Arithmetic.AbsoluteValueCastCondition.ackMembership (n := n) hA h₀ (b + (2 * b + 3)) (Arithmetic.AbsoluteValueCastCondition.mvPolynomialInProof_3 (by intro _ _; omega))
  obtain ⟨a₂, hArithmeticLogBound, hstepImpl⟩ := Arithmetic.AbsoluteValueCastCondition.lamBound_26 (n := n) hA h₀ (b + (2 * b + 3)) (Arithmetic.AbsoluteValueCastCondition.mvPolynomialInProof_3 (by intro _ _; omega))
  refine ⟨a₁ + a₂, by omega, fun c hAddLeArithmetic => ?_⟩
  obtain ⟨C₁, hArithmeticMvPolynomial, honeImpl⟩ := honeImpl c (Arithmetic.AbsoluteValueCastCondition.mvPolynomialInProof_3 (by intro _ _; omega))
  obtain ⟨C₂, hHstepArithmetic, hstepImpl⟩ := hstepImpl c (Arithmetic.AbsoluteValueCastCondition.mvPolynomialInProof_3 (by intro _ _; omega))
  refine ⟨C₁ + C₂ + 2, by omega, ?_⟩
  filter_upwards [Arithmetic.AbsoluteValueCastCondition.subIff_6,
    honeImpl,
    hstepImpl,
    Arithmetic.AbsoluteValueCastCondition.aevalIdentity_9 1 (2 * b + 3) (Arithmetic.AbsoluteValueCastCondition.xLeSubring (by norm_num)) (Arithmetic.AbsoluteValueCastCondition.mvPolynomialInProof_3 (by intro _ _; omega)),
    Arithmetic.AbsoluteValueCastCondition.lamBound 1 (C₁ + C₂ + 2) (Arithmetic.AbsoluteValueCastCondition.xLeSubring (by norm_num)) (Arithmetic.AbsoluteValueCastCondition.mvPolynomialInProof_3 (by intro _ _; omega))]
    with s hs honeImpl hstepImpl hlam hJImpl 𝒮 j hj B G hG
  clear hAddLeArithmetic_2 hAddLeArithmetic hArithmetic_2 hArithmeticLogBound hArithmeticMvPolynomial hHstepArithmetic
  set ε := s.erImpl (b + (2 * b + 3)) with hε
  have hl := hs.lamStrictBound
  have ht := hs.t
  have hε0 : 0 < ε := hs.valuePos_4 _
  set M := ⌊2 * s.t ^ (2 * b + 2)⌋₊ + 1 with hM
  have hpowImpl : 1 ≤ s.t ^ (2 * b + 2) := one_le_pow₀ (by linarith)
  have hPowEqLtFloorAddOne : 2 * s.t ^ (2 * b + 2) < M := by rw [hM]; push_cast; exact Nat.lt_floor_add_one _
  have hCardLePow : (M : ℝ) ≤ s.t ^ (2 * b + 3) := by
    have := Nat.floor_le (a := 2 * s.t ^ (2 * b + 2)) (by linarith)
    rw [hM, pow_succ s.t (2 * b + 2)]
    push_cast
    nlinarith
  have normLeEval : ∀ i < M, s.lam ^ 2 + i * (4 * s.lam * s.t) ≤ s.lam ^ 3 ∧
      s.lam ^ C₁ + i * s.lam ^ C₂ ≤ s.lam ^ (C₁ + C₂ + 2) ∧ (i + 1) * ε ≤ s.erImpl b := by
    intro i hi
    have hi₁ : (i : ℝ) + 1 ≤ s.t ^ (2 * b + 3) := le_trans (by exact_mod_cast hi) hCardLePow
    have hi₂ : (i : ℝ) ≤ s.lam := by linarith
    refine ⟨?_, ?_, (mul_le_mul_of_nonneg_right hi₁ hε0.le).trans_eq (hs.powIdentity_20 _ _)⟩
    · have h₁ : (i : ℝ) * (4 * s.lam * s.t) ≤ s.lam * (4 * s.lam * s.t) := by gcongr
      have h₂ : s.lam ^ 2 * (100 * s.t) ≤ s.lam ^ 2 * s.lam := by gcongr; nlinarith [hs.lam]
      linarith [hs.lamBound_7 (show 2 < 3 by omega), hs.oneLeLam 3]
    · have h₁ : (i : ℝ) * s.lam ^ C₂ ≤ s.lam ^ (C₂ + 1) := by rw [pow_succ']; gcongr
      linarith [hs.lamBound_8 (show C₁ < C₁ + C₂ + 2 by omega)    (show C₂ + 1 < C₁ + C₂ + 2 by omega)]
  have sq : s.erImpl b ^ 2 = s.erImpl (2 * b) := by rw [Sc.erImpl, Sc.erImpl, ← pow_mul, mul_comm]
  refine (existsValuationCondition (M := M) (N := fun y => radius y ^ 2) (N₀ := (s.t * s.lam) ^ 2)
    (κ := s.erImpl (2 * b) * s.lam ^ 2 / 2)
    (St := fun i y => MvPolynomialSmallAevalIsLeftData d 𝒮 B y (s.lam ^ 2 + i * (4 * s.lam * s.t)) (s.lam ^ C₁ + i * s.lam ^ C₂) ((i + 1) * ε))
    (ValuationCondition := fun y => MatrixAlgCondition B y G (s.erImpl b) (3 * (s.erImpl b * s.lam) + 1))
    (by have := hs.valuePos_4 (2 * b); positivity) (fun _ => sq_nonneg _) ?_ ?_ ?_).elim
    fun i ⟨hi, y, hy, move⟩ => ⟨y, ratMono hs hy (normLeEval i hi).1 (normLeEval i hi).2.1 (normLeEval i hi).2.2, move⟩
  · have h₁ : s.t ^ (2 * b + 2) * s.erImpl (2 * b) = s.t ^ 2 := by
      have := hs.powIdentity_20 (2 * b) 0
      rw [zero_add, Sc.erImpl, Sc.erImpl, pow_zero] at this
      rw [pow_add, mul_right_comm, Sc.erImpl, this, one_mul]
    have h₂ := mul_lt_mul_of_pos_right hPowEqLtFloorAddOne (half_pos (mul_pos (hs.valuePos_4 (2 * b)) (pow_pos hl 2)))
    refine lt_of_eq_of_lt ?_ h₂
    rw [mul_pow, ← h₁]
    ring
  · obtain ⟨y, hy, sqrtLog_7⟩ := honeImpl 𝒮 j hj B G (arithmeticInitCondition hG (hs.powLePowOfLeOneInvPosLe (by omega)))
    exact ⟨y, by simpa using hy, pow_le_pow_left₀ (valueNonneg _) sqrtLog_7 2⟩
  · intro i hi y hy sqrtLog_7
    obtain ⟨hR, hD, he⟩ := normLeEval i hi
    have hLamEqAbsLeOfSqLeSq : radius y ≤ s.t * s.lam := (abs_le_of_sq_le_sq' sqrtLog_7 (by positivity)).2
    obtain ⟨y', Ψ, hΨ, hy', sFiniteInProof, move⟩ := hstepImpl 𝒮 j hj B G y _ _ _ (arithmeticInitCondition hG (hs.powLePowOfLeOneInvPosLe (by omega))) hy hR
      (by linarith) (by linarith [hs.mulLeOne_2 hb]) (by nlinarith)
    rcases le_or_gt Ψ ((s.erImpl b * s.lam) ^ 2) with small | largeImpl
    · have : √Ψ ≤ s.erImpl b * s.lam := Real.sqrt_le_iff.2 ⟨(mul_pos (hs.valuePos_4 b) hl).le, small⟩
      exact .inl (EvalGtNcardCondition.mono move (hs.powLePowOfLeOneInvPosLe (by omega)) fun _ hp => hp.trans (by linarith))
    · refine .inr ⟨y', ratMono hs hy' ?_ ?_ ?_, ?_⟩
      iterate 3 exact le_of_eq (by push_cast; ring)
      rw [mul_pow, sq] at largeImpl
      linarith [mul_le_mul_of_nonneg_right (hs.mulBoundInProof_8 (show 2 * b < b + (2 * b + 3) by omega)) (sq_nonneg s.lam),
        mul_pos hε0 (pow_pos hl 2)]
theorem _root_.Arithmetic.AbsoluteValueCastCondition.starIdentity {j : ℕ} (hj : j < n) (a' : ℕ)
    [Arithmetic.AbsoluteValueCastCondition.Bd (n : ℝ)] [Arithmetic.AbsoluteValueCastCondition.Bd (C₀ : ℝ)] [Arithmetic.AbsoluteValueCastCondition.Bd (C : ℝ)] (hAddLeArithmetic_2 : 9 * a' + 27 ≤ Arithmetic.AbsoluteValueCastCondition.subringInProof.al) :
    ∃ a : ℕ, a = 13 * a' + 34 ∧ (∀ c : ℕ, 2 * c + 900 ≤ Arithmetic.AbsoluteValueCastCondition.subringInProof.be → ∃ C' : ℕ, C' = 2 * c + 899 ∧ (Arithmetic.AbsoluteValueCastCondition.SubIffFamCondition_3 d n C₀ j a c → Arithmetic.AbsoluteValueCastCondition.KeepKeepData d n C₀ j a' C')) := by
  obtain ⟨a, hArithmetic_2, hitImpl⟩ := Arithmetic.AbsoluteValueCastCondition.iterate (n := n) hA h₀ (a' + 1) a'.succ_pos (Arithmetic.AbsoluteValueCastCondition.mvPolynomialInProof_3 (by intro _ _; omega))
  refine ⟨a + (a' + 1), by omega, fun c hAddLeArithmetic => ?_⟩
  obtain ⟨C', hArithmeticLogBound, hitImpl⟩ := hitImpl c (Arithmetic.AbsoluteValueCastCondition.mvPolynomialInProof_3 (by intro _ _; omega))
  refine ⟨C', by omega, fun h => ?_⟩
  filter_upwards [Arithmetic.AbsoluteValueCastCondition.subIff_6,
    Arithmetic.AbsoluteValueCastCondition.famZMod_3 (n := n) h₀ h,
    hitImpl,
    Arithmetic.AbsoluteValueCastCondition.mapsToIdentity (d := d) (n := n) h₀,
    Arithmetic.AbsoluteValueCastCondition.oneLeLam_2 (a' + 1) (Arithmetic.AbsoluteValueCastCondition.mvPolynomialInProof_3 (by intro _ _; omega))]
    with s hs lamInProof_116 hitImpl hper one 𝒮
  clear hAddLeArithmetic_2 hAddLeArithmetic hArithmetic_2 hArithmeticLogBound
  obtain ⟨B, G, hG⟩ := lamInProof_116 𝒮
  obtain ⟨y, hy, move⟩ := hitImpl 𝒮 j hj B G (arithmeticInitCondition hG (hs.powLePowOfLeOneInvPosLe (by omega)))
  have small := mul_le_mul_of_nonneg_right (hs.addBound_26 a') hs.lamStrictBound.le
  refine ⟨B.naturalInProof_3, y, hy.rat, (hper 𝒮 j hj B G y _ _ _ _ _ _ _ (arithmeticInitCondition hG (hs.powLePowOfLeOneInvPosLe (show a' + 1 ≤ _ by omega)))
    hy move).mono (by linarith [hs.addBound_26 a', hs.valuePos_4 (a' + 1)]) fun p ⟨yo, sh, hp, isOpenMemTarget⟩ =>
      ⟨yo, sh.mono (by linarith), hp.mono (by linarith), isOpenMemTarget.trans (by linarith)⟩⟩
end ArithmeticProofFramework.ResidueGeometry.MvPolynomialReflMoveIntegerCases
