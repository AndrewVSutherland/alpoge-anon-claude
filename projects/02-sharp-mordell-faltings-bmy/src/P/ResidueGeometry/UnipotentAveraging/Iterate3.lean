module
public import P.ResidueGeometry.UnipotentAveraging.AckMembership
public import P.ResidueGeometry.UnipotentAveraging.LamBound
public import P.ResidueGeometry.ScaleRegimes.SitesLam2
public import P.ResidueGeometry.UnipotentAveraging.AckMembership3
public import P.ResidueGeometry.UnipotentAveraging.LamBound3
public import P.ResidueGeometry.UnipotentAveraging.Iterate

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.MvPolynomialReflMoveIntegerCases
variable [Arithmetic.ScaleRegime.subringInProof]
open RadialMetricAction
variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {C : ℝ} {n C₀ : ℕ} (hA : NumberFieldAlgebraMapCondition d C) (h₀ : 10 ≤ C₀)
theorem _root_.Arithmetic.ScaleRegime.arithmeticInitCondition {s : Sc} {𝒮 : Arithmetic.ScaleRegime.FamImpl A n C₀ s} {j : ℕ} {B : boxInitCondition s n C₀ j} {G : A.M.F} {ε ε' D : ℝ}
    (h : Arithmetic.ScaleRegime.InitCondition d 𝒮 B G ε D) (hε : ε ≤ ε') : Arithmetic.ScaleRegime.InitCondition d 𝒮 B G ε' D := ⟨h.rat, h.lift.mono hε hε, h.off⟩
theorem _root_.Arithmetic.ScaleRegime.ratMono {s : Sc} (hs : Arithmetic.ScaleRegime.toAffinePoint_2 s) {𝒮 : Arithmetic.ScaleRegime.FamImpl A n C₀ s} {j : ℕ} {B : boxInitCondition s n C₀ j} {y : A.M.F}
    {R R' D D' ε ε' : ℝ} (h : Arithmetic.ScaleRegime.MvPolynomialSmallAevalIsLeftData d 𝒮 B y R D ε) (hR : R ≤ R') (hD : D ≤ D') (hε : ε ≤ ε') :
    Arithmetic.ScaleRegime.MvPolynomialSmallAevalIsLeftData d 𝒮 B y R' D' ε' :=
  have hl := mul_le_mul_of_nonneg_right hε hs.lamStrictBound.le
  ⟨h.rat.mono hR hD, h.hDistBound_3, h.shadow.mono hε fun _ ⟨yo, sh, range, isOpenMemTarget⟩ =>
    ⟨yo, sh.mono hl, range.mono hR, isOpenMemTarget.trans hl⟩⟩
theorem _root_.Arithmetic.ScaleRegime.resLam_3 {s : Sc} {p : Nat.Primes} (S : LamDenseIsDenseLamData (p := p) (A.res p) n s.lam (Arithmetic.ScaleRegime.subringMembership s)) {q q' : ℕ} [NeZero q]
    [NeZero q'] (hq : 2 ≤ q) (hq' : 2 ≤ q') (B : Box q q') {j : ℕ} (hj : j ≤ n) {y G : (A.res p).M.F}
    {yo : (MixedSampleSpace → ZMod q) → S.W.M.F} (eqv : Eqv yo) {δ ε e : ℝ} (isOpenMemTarget : dist y (S.evalEqZero_2 (yo B.X)) ≤ δ)
    (lift : ∀ E, FilterPrimesPrimesCondition s E (lieLeNorm B.Y) → dist G (S.evalEqZero_2 (S.T.G j E)) ≤ ε)
    (move : dist (B.g p • (y ⊞₂ hiN (Arithmetic.ScaleRegime.subringMembership s) s.lam • G)) (y ⊞₂ hiN (Arithmetic.ScaleRegime.subringMembership s) s.lam • G) ≤ e) :
    PderivGtCondition S.T s j (e + 2 * δ + 2 * (hiN (Arithmetic.ScaleRegime.subringMembership s) s.lam * ε)) q' yo := by
  set ϱ := hiN (Arithmetic.ScaleRegime.subringMembership s) s.lam
  have hX := coordInProof_3 hq B.naturalInProof_3
  have hY := locInProof_13 (coordInProof_3 hq' B.naturalInProof_2).1
  have close : ∀ E, FilterPrimesPrimesCondition s E (lieLeNorm B.Y) → dist (y ⊞₂ ϱ • G) (S.evalEqZero_2 (yo B.X ⊞₂ ϱ • S.T.G j E)) ≤ δ + ϱ * ε := by
    intro E hE
    rw [S.coneIdentityMatrixEq, S.isometryDistEqEq]
    refine (distBound _ _ _ _).trans (add_le_add isOpenMemTarget ?_)
    rw [RadialMetricAction.distIdentity]
    exact mul_le_mul_of_nonneg_left (lift E hE) ϱ.2
  have box : ∀ E, FilterPrimesPrimesCondition s E (lieLeNorm B.Y) → dist (yo (moveVar (B.g p) B.X) ⊞₂ ϱ • S.T.G j E) (yo B.X ⊞₂ ϱ • S.T.G j E) ≤
      e + 2 * δ + 2 * (ϱ * ε) := by
    intro E hE
    have hEImpl : FilterPrimesPrimesCondition s (moveVar (B.g p)⁻¹ E) (lieLeNorm B.Y) := by
      have := hE.locInProof hY (B.g p)⁻¹
      rwa [show moveVar (B.g p)⁻¹ (lieLeNorm B.Y) = lieLeNorm B.Y from
        congrArg lieLeNorm ((congrArg (moveVar (B.g p)⁻¹) (B.mvPolynomialInl_2 p).symm).trans (eIdentity _ _))] at this
    have existsMatrixFull : yo (moveVar (B.g p) B.X) ⊞₂ ϱ • S.T.G j E = B.g p • (yo B.X ⊞₂ ϱ • S.T.G j (moveVar (B.g p)⁻¹ E)) := by
      rw [isometrySmulLipschitzWithEq, smul_comm, eqv _ _ hX, (S.T.eqvReflSubmoduleMatrix j hj).eqv _ _ hEImpl.1, zIdentity_4]
    have h₁ := close _ hEImpl
    rw [← dist_smul (B.g p), dist_comm] at h₁
    rw [existsMatrixFull, ← S.distIdentity_8, S.appMapTopEq]
    linarith [close E hE, dist_triangle4 (B.g p • S.evalEqZero_2 (yo B.X ⊞₂ ϱ • S.T.G j (moveVar (B.g p)⁻¹ E)))
      (B.g p • (y ⊞₂ ϱ • G)) (y ⊞₂ ϱ • G) (S.evalEqZero_2 (yo B.X ⊞₂ ϱ • S.T.G j E))]
  intro X Y E hXY hE
  obtain ⟨g, hg⟩ := conj' (B.valuationIdentity_2 hq hq').1 hXY.1 fun c => ((B.valuationIdentity_2 hq hq').2 c).trans (hXY.2 c).symm
  obtain rfl : X = moveVar g B.X := funext fun ω => (congrArg Prod.fst (congrFun hg ω)).symm
  obtain rfl : Y = moveVar g B.Y := funext fun ω => (congrArg Prod.snd (congrFun hg ω)).symm
  have hEImpl : FilterPrimesPrimesCondition s (moveVar g⁻¹ E) (lieLeNorm B.Y) := eIdentity g (lieLeNorm B.Y) ▸ hE.locInProof (hY.locInProof g) g⁻¹
  have shift : (mvPolynomialPolynomial_2 (moveVar g B.X) fun ω => (p : ℕ) * lieLeNorm (moveVar g B.Y) ω) = moveVar g (moveVar (B.g p) B.X) := by
    rw [B.mvPolynomialInl]
    rfl
  have := box _ hEImpl
  rwa [← dist_smul g, isometrySmulLipschitzWithEq, isometrySmulLipschitzWithEq, smul_comm, eqv _ _ hX, eqv _ _ (hX.locInProof _), (S.T.eqvReflSubmoduleMatrix j hj).eqv _ _ hEImpl.1,
    zIdentity_4, ← shift] at this
include h₀
theorem _root_.Arithmetic.ScaleRegime.mapsToIdentity
    [Arithmetic.ScaleRegime.Bd (n : ℝ)] : ∀ᶠ s : Sc in Arithmetic.ScaleRegime.subIff_2, ∀ (𝒮 : Arithmetic.ScaleRegime.FamImpl A n C₀ s) (j : ℕ), j < n → ∀ (B : boxInitCondition s n C₀ j) (G y : A.M.F)
    (R D D' ε ε' ς e : ℝ), Arithmetic.ScaleRegime.InitCondition d 𝒮 B G ε' D' → Arithmetic.ScaleRegime.MvPolynomialSmallAevalIsLeftData d 𝒮 B y R D ε → Arithmetic.ScaleRegime.MatrixAlgCondition B y G ς e →
    EvalGtNcardCondition (ε + ε' + ς) fun p => ∃ yo, submoduleInProof_7 (𝒮 p).T j (ε * s.lam) yo ∧
      PderivGtCondition (𝒮 p).T s j (e + 2 * ε * s.lam + 4 * ε' * s.lam) (s.logHeightLeFinrank_2 n C₀ (ex n j)) yo ∧
      dist (A.reduceFiltration p.1 y) ((𝒮 p).evalEqZero_2 (yo B.X)) ≤ ε * s.lam := by
  filter_upwards [Arithmetic.ScaleRegime.subIff_6,
    Arithmetic.ScaleRegime.arithmeticSubIff_4 n h₀] with s hs hat 𝒮 j hj B G y R D D' ε ε' ς e hG hy move
  refine ((hy.shadow.depGt hG.lift).depGt move).mono le_rfl ?_
  rintro p ⟨⟨⟨yo, sh, -, isOpenMemTarget⟩, lift⟩, move⟩
  obtain ⟨E, hE⟩ := hat _ B.naturalInProof_2 (oneBound_19 n j) p
  have weight := mul_le_mul_of_nonneg_right hs.arithmeticLeLam (dist_nonneg.trans (lift E hE))
  exact ⟨yo, sh, (Arithmetic.ScaleRegime.resLam_3 (𝒮 p) (s.leAddLeftLamIdentityLe n C₀ _) (s.leAddLeftLamIdentityLe n C₀ _) B hj.le sh.eqv isOpenMemTarget lift move).mono
    (by linarith), isOpenMemTarget⟩
include hA
theorem _root_.Arithmetic.ScaleRegime.iterate (b : ℕ) (hb : 0 < b)
    [Arithmetic.ScaleRegime.Bd (n : ℝ)] [Arithmetic.ScaleRegime.Bd (C₀ : ℝ)] [Arithmetic.ScaleRegime.Bd (C : ℝ)] (hAddLeArithmetic_2 : 9 * b + 18 ≤ Arithmetic.ScaleRegime.subringInProof.al) : ∃ a : ℕ, a = 12 * b + 21 ∧ (∀ c : ℕ, 2 * c + 900 ≤ Arithmetic.ScaleRegime.subringInProof.be → ∃ C' : ℕ, C' = 2 * c + 899 ∧ (∀ᶠ s : Sc in Arithmetic.ScaleRegime.subIff_2, ∀ (𝒮 : Arithmetic.ScaleRegime.FamImpl A n C₀ s) (j : ℕ),
    j < n → ∀ (B : boxInitCondition s n C₀ j) (G : A.M.F), Arithmetic.ScaleRegime.InitCondition d 𝒮 B G ((Arithmetic.ScaleRegime.erImpl s) a) (s.lam ^ c) →
    ∃ y, Arithmetic.ScaleRegime.MvPolynomialSmallAevalIsLeftData d 𝒮 B y (s.lam ^ 3) (s.lam ^ C') ((Arithmetic.ScaleRegime.erImpl s) b) ∧ Arithmetic.ScaleRegime.MatrixAlgCondition B y G ((Arithmetic.ScaleRegime.erImpl s) b) (3 * ((Arithmetic.ScaleRegime.erImpl s) b * s.lam) + 1))) := by
  obtain ⟨a₁, hArithmetic_2, honeImpl⟩ := Arithmetic.ScaleRegime.ackMembership (n := n) hA h₀ (b + (2 * b + 3)) (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega))
  obtain ⟨a₂, hArithmeticLogBound, hstepImpl⟩ := Arithmetic.ScaleRegime.lamBound_26 (n := n) hA h₀ (b + (2 * b + 3)) (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega))
  refine ⟨a₁ + a₂, by omega, fun c hAddLeArithmetic => ?_⟩
  obtain ⟨C₁, hArithmeticMvPolynomial, honeImpl⟩ := honeImpl c (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega))
  obtain ⟨C₂, hHstepArithmetic, hstepImpl⟩ := hstepImpl c (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega))
  refine ⟨C₁ + C₂ + 2, by omega, ?_⟩
  filter_upwards [Arithmetic.ScaleRegime.subIff_6,
    honeImpl,
    hstepImpl,
    Arithmetic.ScaleRegime.aevalIdentity_9 1 (2 * b + 3) (Arithmetic.ScaleRegime.xLeSubring (by norm_num)) (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega)),
    Arithmetic.ScaleRegime.lamBound 1 (C₁ + C₂ + 2) (Arithmetic.ScaleRegime.xLeSubring (by norm_num)) (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega))]
    with s hs honeImpl hstepImpl hlam hJImpl 𝒮 j hj B G hG
  clear hAddLeArithmetic_2 hAddLeArithmetic hArithmetic_2 hArithmeticLogBound hArithmeticMvPolynomial hHstepArithmetic
  set ε := (Arithmetic.ScaleRegime.erImpl s) (b + (2 * b + 3)) with hε
  have hl := hs.lamStrictBound
  have ht := hs.t
  have hε0 : 0 < ε := hs.valuePos_4 _
  set M := ⌊2 * (Arithmetic.ScaleRegime.sumIffAeval s) ^ (2 * b + 2)⌋₊ + 1 with hM
  have hpowImpl : 1 ≤ (Arithmetic.ScaleRegime.sumIffAeval s) ^ (2 * b + 2) := one_le_pow₀ (by linarith)
  have hPowEqLtFloorAddOne : 2 * (Arithmetic.ScaleRegime.sumIffAeval s) ^ (2 * b + 2) < M := by rw [hM]; push_cast; exact Nat.lt_floor_add_one _
  have hCardLePow : (M : ℝ) ≤ (Arithmetic.ScaleRegime.sumIffAeval s) ^ (2 * b + 3) := by
    have := Nat.floor_le (a := 2 * (Arithmetic.ScaleRegime.sumIffAeval s) ^ (2 * b + 2)) (by linarith)
    rw [hM, pow_succ (Arithmetic.ScaleRegime.sumIffAeval s) (2 * b + 2)]
    push_cast
    nlinarith
  have normLeEval : ∀ i < M, s.lam ^ 2 + i * (4 * s.lam * (Arithmetic.ScaleRegime.sumIffAeval s)) ≤ s.lam ^ 3 ∧
      s.lam ^ C₁ + i * s.lam ^ C₂ ≤ s.lam ^ (C₁ + C₂ + 2) ∧ (i + 1) * ε ≤ (Arithmetic.ScaleRegime.erImpl s) b := by
    intro i hi
    have hi₁ : (i : ℝ) + 1 ≤ (Arithmetic.ScaleRegime.sumIffAeval s) ^ (2 * b + 3) := le_trans (by exact_mod_cast hi) hCardLePow
    have hi₂ : (i : ℝ) ≤ s.lam := by linarith
    refine ⟨?_, ?_, (mul_le_mul_of_nonneg_right hi₁ hε0.le).trans_eq (hs.powIdentity_20 _ _)⟩
    · have h₁ : (i : ℝ) * (4 * s.lam * (Arithmetic.ScaleRegime.sumIffAeval s)) ≤ s.lam * (4 * s.lam * (Arithmetic.ScaleRegime.sumIffAeval s)) := by gcongr
      have h₂ : s.lam ^ 2 * (100 * (Arithmetic.ScaleRegime.sumIffAeval s)) ≤ s.lam ^ 2 * s.lam := by gcongr; nlinarith [hs.lam]
      linarith [hs.lamBound_7 (show 2 < 3 by omega), hs.oneLeLam 3]
    · have h₁ : (i : ℝ) * s.lam ^ C₂ ≤ s.lam ^ (C₂ + 1) := by rw [pow_succ']; gcongr
      linarith [hs.lamBound_8 (show C₁ < C₁ + C₂ + 2 by omega)    (show C₂ + 1 < C₁ + C₂ + 2 by omega)]
  have sq : (Arithmetic.ScaleRegime.erImpl s) b ^ 2 = (Arithmetic.ScaleRegime.erImpl s) (2 * b) := by rw [Arithmetic.ScaleRegime.erImpl, Arithmetic.ScaleRegime.erImpl, ← pow_mul, mul_comm]
  refine (existsValuationCondition (M := M) (N := fun y => radius y ^ 2) (N₀ := ((Arithmetic.ScaleRegime.sumIffAeval s) * s.lam) ^ 2)
    (κ := (Arithmetic.ScaleRegime.erImpl s) (2 * b) * s.lam ^ 2 / 2)
    (St := fun i y => Arithmetic.ScaleRegime.MvPolynomialSmallAevalIsLeftData d 𝒮 B y (s.lam ^ 2 + i * (4 * s.lam * (Arithmetic.ScaleRegime.sumIffAeval s))) (s.lam ^ C₁ + i * s.lam ^ C₂) ((i + 1) * ε))
    (ValuationCondition := fun y => Arithmetic.ScaleRegime.MatrixAlgCondition B y G ((Arithmetic.ScaleRegime.erImpl s) b) (3 * ((Arithmetic.ScaleRegime.erImpl s) b * s.lam) + 1))
    (by have := hs.valuePos_4 (2 * b); positivity) (fun _ => sq_nonneg _) ?_ ?_ ?_).elim
    fun i ⟨hi, y, hy, move⟩ => ⟨y, Arithmetic.ScaleRegime.ratMono hs hy (normLeEval i hi).1 (normLeEval i hi).2.1 (normLeEval i hi).2.2, move⟩
  · have h₁ : (Arithmetic.ScaleRegime.sumIffAeval s) ^ (2 * b + 2) * (Arithmetic.ScaleRegime.erImpl s) (2 * b) = (Arithmetic.ScaleRegime.sumIffAeval s) ^ 2 := by
      have := hs.powIdentity_20 (2 * b) 0
      rw [zero_add, Arithmetic.ScaleRegime.erImpl, Arithmetic.ScaleRegime.erImpl, pow_zero] at this
      rw [pow_add, mul_right_comm, Arithmetic.ScaleRegime.erImpl, this, one_mul]
    have h₂ := mul_lt_mul_of_pos_right hPowEqLtFloorAddOne (half_pos (mul_pos (hs.valuePos_4 (2 * b)) (pow_pos hl 2)))
    refine lt_of_eq_of_lt ?_ h₂
    rw [mul_pow, ← h₁]
    ring
  · obtain ⟨y, hy, sqrtLog_7⟩ := honeImpl 𝒮 j hj B G (Arithmetic.ScaleRegime.arithmeticInitCondition hG (hs.powLePowOfLeOneInvPosLe (by omega)))
    exact ⟨y, by simpa using hy, pow_le_pow_left₀ (valueNonneg _) sqrtLog_7 2⟩
  · intro i hi y hy sqrtLog_7
    obtain ⟨hR, hD, he⟩ := normLeEval i hi
    have hLamEqAbsLeOfSqLeSq : radius y ≤ (Arithmetic.ScaleRegime.sumIffAeval s) * s.lam := (abs_le_of_sq_le_sq' sqrtLog_7 (by positivity)).2
    obtain ⟨y', Ψ, hΨ, hy', sFiniteInProof, move⟩ := hstepImpl 𝒮 j hj B G y _ _ _ (Arithmetic.ScaleRegime.arithmeticInitCondition hG (hs.powLePowOfLeOneInvPosLe (by omega))) hy hR
      (by linarith) (by linarith [hs.mulLeOne_2 hb]) (by nlinarith)
    rcases le_or_gt Ψ (((Arithmetic.ScaleRegime.erImpl s) b * s.lam) ^ 2) with small | largeImpl
    · have : √Ψ ≤ (Arithmetic.ScaleRegime.erImpl s) b * s.lam := Real.sqrt_le_iff.2 ⟨(mul_pos (hs.valuePos_4 b) hl).le, small⟩
      exact .inl (EvalGtNcardCondition.mono move (hs.powLePowOfLeOneInvPosLe (by omega)) fun _ hp => hp.trans (by linarith))
    · refine .inr ⟨y', Arithmetic.ScaleRegime.ratMono hs hy' ?_ ?_ ?_, ?_⟩
      iterate 3 exact le_of_eq (by push_cast; ring)
      rw [mul_pow, sq] at largeImpl
      linarith [mul_le_mul_of_nonneg_right (hs.mulBoundInProof_8 (show 2 * b < b + (2 * b + 3) by omega)) (sq_nonneg s.lam),
        mul_pos hε0 (pow_pos hl 2)]
theorem _root_.Arithmetic.ScaleRegime.starIdentity {j : ℕ} (hj : j < n) (a' : ℕ)
    [Arithmetic.ScaleRegime.Bd (n : ℝ)] [Arithmetic.ScaleRegime.Bd (C₀ : ℝ)] [Arithmetic.ScaleRegime.Bd (C : ℝ)] (hAddLeArithmetic_2 : 9 * a' + 27 ≤ Arithmetic.ScaleRegime.subringInProof.al) :
    ∃ a : ℕ, a = 13 * a' + 34 ∧ (∀ c : ℕ, 2 * c + 900 ≤ Arithmetic.ScaleRegime.subringInProof.be → ∃ C' : ℕ, C' = 2 * c + 899 ∧ (Arithmetic.ScaleRegime.SubIffFamCondition_3 d n C₀ j a c → Arithmetic.ScaleRegime.KeepKeepData d n C₀ j a' C')) := by
  obtain ⟨a, hArithmetic_2, hitImpl⟩ := Arithmetic.ScaleRegime.iterate (n := n) hA h₀ (a' + 1) a'.succ_pos (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega))
  refine ⟨a + (a' + 1), by omega, fun c hAddLeArithmetic => ?_⟩
  obtain ⟨C', hArithmeticLogBound, hitImpl⟩ := hitImpl c (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega))
  refine ⟨C', by omega, fun h => ?_⟩
  filter_upwards [Arithmetic.ScaleRegime.subIff_6,
    Arithmetic.ScaleRegime.famZMod_3 (n := n) h₀ h,
    hitImpl,
    Arithmetic.ScaleRegime.mapsToIdentity (d := d) (n := n) h₀,
    Arithmetic.ScaleRegime.oneLeLam_2 (a' + 1) (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega))]
    with s hs lamInProof_116 hitImpl hper one 𝒮
  clear hAddLeArithmetic_2 hAddLeArithmetic hArithmetic_2 hArithmeticLogBound
  obtain ⟨B, G, hG⟩ := lamInProof_116 𝒮
  obtain ⟨y, hy, move⟩ := hitImpl 𝒮 j hj B G (Arithmetic.ScaleRegime.arithmeticInitCondition hG (hs.powLePowOfLeOneInvPosLe (by omega)))
  have small := mul_le_mul_of_nonneg_right (hs.addBound_26 a') hs.lamStrictBound.le
  refine ⟨B.naturalInProof_3, y, hy.rat, (hper 𝒮 j hj B G y _ _ _ _ _ _ _ (Arithmetic.ScaleRegime.arithmeticInitCondition hG (hs.powLePowOfLeOneInvPosLe (show a' + 1 ≤ _ by omega)))
    hy move).mono (by linarith [hs.addBound_26 a', hs.valuePos_4 (a' + 1)]) fun p ⟨yo, sh, hp, isOpenMemTarget⟩ =>
      ⟨yo, sh.mono (by linarith), hp.mono (by linarith), isOpenMemTarget.trans (by linarith)⟩⟩
end ArithmeticProofFramework.ResidueGeometry.MvPolynomialReflMoveIntegerCases
