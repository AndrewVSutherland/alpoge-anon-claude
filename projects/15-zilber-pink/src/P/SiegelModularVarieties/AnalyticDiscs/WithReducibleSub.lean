import P.SiegelModularVarieties.AnalyticDiscs.ContainsSpecialLinearMvPolynomial
import P.SiegelModularVarieties.AnalyticDiscs.ContainsSpecialLinearCardCondition
import P.MumfordTateHeights.ThetaFunctions.WithReducibleRepeat
import P.SiegelModularVarieties.ProductLieSubalgebras.DetNonnegBaseVar
import P.SiegelModularVarieties.AnalyticDiscs.AdjoinMembershipEqCoeffMembership
import P.SiegelModularVarieties.ProductLieSubalgebras.GLin
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.ThetaGaloisOrbits.N
open Matrix Complex Filter Topology Metric SiegelModularVarieties SiegelModularVarieties.GaloisOrbitLemmas
open SiegelModularVarieties.SequenceOfBlowupsCondition (nonUnitalSubalgebra submoduleInProof_9 sym isTranscendenceBasisEqTrdeg submoduleInProof_11 submoduleInProof_13 castAddNatAdd castMatrix castMatrixMatrix ZModTailDistSigData inrIdentitySubmodule inrIdentity MvPolynomialSubgroupMemZeroLocusData HsInProof)
open MvPolynomial (eval)
open OptimalSubvarieties.ThetaGaloisOrbits.ExpLieCondition (tLeNatAbs MatrixDetCondition SubringLamCondition_3 SubringBaseVarCondition)
variable {g r : ℕ}

def HFCondition {ι E : Type} [Norm E] (k : ℕ) (B : ι → ℝ) (f : ι → E) : Prop := ∀ i, ‖f i‖ ≤ B i ^ k
def submonoidInProof_3 {ι m n E : Type} [Norm E] (k : ℕ) (B : ι → ℝ) (F : ι → Matrix m n E) : Prop := ∀ p q, HFCondition k B fun i => F i p q
def CoeffWeightedHomogeneousComponent {ι : Type} (R : ℕ) (B : ι → ℝ) : Prop := ∀ i, 2 ≤ B i ∧ (R : ℝ) ≤ B i
section
variable {ι E E' m n l k : Type} {B : ι → ℝ} [NormedRing E] [NormedRing E'] {f f' : ι → E} {a b c d R : ℕ}
theorem HFCondition.lamInProof_2 {f' : ι → E'} (h : HFCondition a B f) (e : ∀ i, ‖f' i‖ ≤ ‖f i‖) : HFCondition a B f' := fun i => (e i).trans (h i)
theorem HFCondition.self (h : ∀ i, ‖f i‖ ≤ B i) : HFCondition 1 B f := fun i => by simpa using h i
theorem HFCondition.mul (h : HFCondition a B f) (h' : HFCondition b B f') : HFCondition (a + b) B fun i => f i * f' i := fun i => (norm_mul_le _ _).trans (by
  rw [pow_add]; exact mul_le_mul (h i) (h' i) (norm_nonneg _) ((norm_nonneg _).trans (h i)))
theorem HFCondition.pow {f : ι → ℝ} (h : HFCondition a B f) (c : ℕ) : HFCondition (a * c) B fun i => f i ^ c := fun i => by
  rw [norm_pow, pow_mul]; exact pow_le_pow_left₀ (norm_nonneg _) (h i) c
theorem HFCondition.mvPolynomialIdentity {x : E} (h : ‖x‖ ≤ 1) : HFCondition 0 B fun _ => x := fun _ => by rwa [pow_zero]
theorem submonoidInProof_3.congr {F F' : ι → Matrix m n E} (h : submonoidInProof_3 a B F) (e : ∀ i, F' i = F i) : submonoidInProof_3 a B F' := by rwa [funext e]
theorem submonoidInProof_3.existsCharZeroIsAlgClosed {F : ι → Matrix m n E} (h : submonoidInProof_3 a B F) : submonoidInProof_3 a B fun i => -F i := fun p q =>
  (h p q).lamInProof_2 fun _ => (norm_neg _).le
theorem submonoidInProof_3.algebraicIndependentEqZero {F : ι → Matrix m n E} (h : submonoidInProof_3 a B F) : submonoidInProof_3 a B fun i => (F i)ᵀ := fun p q => h q p
theorem submonoidInProof_3.sub' {F : ι → Matrix m n E} (h : submonoidInProof_3 a B F) (x : l → m) (y : k → n) : submonoidInProof_3 a B fun i => (F i).submatrix x y :=
  fun _ _ => h _ _
theorem submonoidInProof_3.map {F : ι → Matrix m n E} (h : submonoidInProof_3 a B F) {φ : E → E'} (e : ∀ x, ‖φ x‖ ≤ ‖x‖) : submonoidInProof_3 a B fun i => (F i).map φ :=
  fun p q => (h p q).lamInProof_2 fun _ => e _
theorem submonoidInProof_3.aevalIff : submonoidInProof_3 0 B fun _ => (0 : Matrix m n E) := fun _ _ => HFCondition.mvPolynomialIdentity (norm_zero.trans_le zero_le_one)
theorem submonoidInProof_3.ackMembership [DecidableEq m] [NormOneClass E] : submonoidInProof_3 0 B fun _ => (1 : Matrix m m E) := fun p q => HFCondition.mvPolynomialIdentity (by
  rw [Matrix.one_apply]; split_ifs <;> simp)
theorem submonoidInProof_3.jjImpl {E : Type} [NormedCommRing E] [NormOneClass E] : submonoidInProof_3 0 B fun _ => J (Fin g) E := by
  rintro (p | p) (q | q)
  exacts [submonoidInProof_3.aevalIff p q, submonoidInProof_3.ackMembership.existsCharZeroIsAlgClosed p q, submonoidInProof_3.ackMembership p q, submonoidInProof_3.aevalIff p q]
theorem submonoidInProof_3.smul {F : ι → Matrix m n E} (h : submonoidInProof_3 a B F) {x : E} (e : ‖x‖ ≤ 1) : submonoidInProof_3 (0 + a) B fun i => x • F i := fun p q =>
  (HFCondition.mvPolynomialIdentity e).mul (h p q)
theorem submonoidInProof_3.xIdentity_47 {F : ι → Matrix m n E} {K : ι → ℝ} (h : HFCondition a B K) (e : ∀ i, Bd (K i) (F i)) :
    submonoidInProof_3 a B F := fun p q => h.lamInProof_2 fun i => (e i p q).trans (le_abs_self _)
theorem submonoidInProof_3.existsEncArr {F : ι → Matrix m n ℂ} (h : submonoidInProof_3 a B F) : submonoidInProof_3 a B fun i => (F i).map re := h.map abs_re_le_norm
theorem submonoidInProof_3.integrableGtNorm {F : ι → Matrix m n ℂ} (h : submonoidInProof_3 a B F) : submonoidInProof_3 a B fun i => (F i).map im := h.map abs_im_le_norm
theorem submonoidInProof_3.matrixInProof_12 {F : ι → Matrix m n ℝ} (h : submonoidInProof_3 a B F) : submonoidInProof_3 a B fun i => matrixInProof_12 (F i) := h.map fun x => (norm_real x).le
theorem submonoidInProof_3.valuationLePow {F : ι → Matrix m n E} (h : submonoidInProof_3 a B F) (e : a ≤ 65536 := by decide) :
    ∃ c ≤ 65536, ∀ i, Bd (B i ^ c) (F i) := ⟨a, e, fun i p q => h p q i⟩
variable (hB : CoeffWeightedHomogeneousComponent R B)
include hB
theorem HFCondition.mono (h : HFCondition a B f) (e : a ≤ b) : HFCondition b B f := fun i =>
  (h i).trans (pow_le_pow_right₀ (one_le_two.trans (hB i).1) e)
theorem HFCondition.contDiffAtEqFderiv_2 (x : E) (c : ℕ) (h : ‖x‖ ≤ c := by norm_num) : HFCondition c B fun _ => x := fun i =>
  h.trans (le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two (hB i).1 c))
theorem HFCondition.const (x : ℝ) (h0 : 0 ≤ x) (h : x ≤ R) : HFCondition 1 B fun _ => x := HFCondition.self fun i =>
  (Real.norm_of_nonneg h0).trans_le (h.trans (hB i).2)
theorem HFCondition.idImpl : HFCondition 1 B B := HFCondition.self fun i => (Real.norm_of_nonneg (zero_le_two.trans (hB i).1)).le
theorem HFCondition.add (h : HFCondition a B f) (h' : HFCondition b B f') : HFCondition (a + b + 1) B fun i => f i + f' i := fun i => by
  have a1 := h.mono hB (Nat.le_add_right a b) i
  have a2 := h'.mono hB (Nat.le_add_left b a) i
  refine (norm_add_le _ _).trans ?_
  rw [pow_succ]
  nlinarith [(hB i).1, (norm_nonneg _).trans a1]
theorem submonoidInProof_3.detGtFromBlocks {F₁ : ι → Matrix m n E} {F₂ : ι → Matrix m k E} {F₃ : ι → Matrix l n E} {F₄ : ι → Matrix l k E}
    (h₁ : submonoidInProof_3 a B F₁) (h₂ : submonoidInProof_3 b B F₂) (h₃ : submonoidInProof_3 c B F₃) (h₄ : submonoidInProof_3 d B F₄) :
    submonoidInProof_3 (a + b + c + d) B fun i => fromBlocks (F₁ i) (F₂ i) (F₃ i) (F₄ i) := by
  rintro (p | p) (q | q)
  exacts [(h₁ p q).mono hB (by omega), (h₂ p q).mono hB (by omega), (h₃ p q).mono hB (by omega), (h₄ p q).mono hB (by omega)]
theorem submonoidInProof_3.detNeZero_2 {F₁ : ι → Matrix m n E} {F₂ : ι → Matrix m k E} (h₁ : submonoidInProof_3 a B F₁) (h₂ : submonoidInProof_3 b B F₂) :
    submonoidInProof_3 (a + b) B fun i => fromCols (F₁ i) (F₂ i) := by
  rintro p (q | q)
  exacts [(h₁ p q).mono hB (by omega), (h₂ p q).mono hB (by omega)]
theorem submonoidInProof_3.mvPolynomialIffEval {F₁ : ι → Matrix m n E} {F₂ : ι → Matrix k n E} (h₁ : submonoidInProof_3 a B F₁) (h₂ : submonoidInProof_3 b B F₂) :
    submonoidInProof_3 (a + b) B fun i => fromRows (F₁ i) (F₂ i) := by
  rintro (p | p) q
  exacts [(h₁ p q).mono hB (by omega), (h₂ p q).mono hB (by omega)]
theorem submonoidInProof_3.add {F F' : ι → Matrix m n E} (h : submonoidInProof_3 a B F) (h' : submonoidInProof_3 b B F') : submonoidInProof_3 (a + b + 1) B fun i => F i + F' i :=
  fun p q => HFCondition.add hB (h p q) (h' p q)
theorem submonoidInProof_3.intermediateFieldGt {F F' : ι → Matrix m n E} (h : submonoidInProof_3 a B F) (h' : submonoidInProof_3 b B F') : submonoidInProof_3 (a + b + 1) B fun i => F i - F' i :=
  (submonoidInProof_3.add hB h h'.existsCharZeroIsAlgClosed).congr fun _ => sub_eq_add_neg _ _
theorem submonoidInProof_3.mul [Fintype n] {F : ι → Matrix m n E} {F' : ι → Matrix n k E} (h : submonoidInProof_3 a B F) (h' : submonoidInProof_3 b B F')
    (e : Fintype.card n ≤ R := by simp only [Fintype.card_sum, Fintype.card_fin]; omega) :
    submonoidInProof_3 (a + b + 1) B fun i => F i * F' i := fun p q i => by
  refine (norm_sum_le_of_le Finset.univ fun x _ => (h p x).mul (h' x q) i).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, pow_succ', Finset.card_univ]
  exact mul_le_mul_of_nonneg_right ((Nat.cast_le.2 e).trans (hB i).2) (pow_nonneg (zero_le_two.trans (hB i).1) _)
theorem submonoidInProof_3.ofRealIdentity {τ : ι → Pt g} (h : submonoidInProof_3 a B τ) (h' : submonoidInProof_3 b B fun i => ((τ i).map Complex.im)⁻¹) (e : g + 1 ≤ R := by omega) :
    submonoidInProof_3 (5 * (a + b + 1)) B fun i => ofRealIdentity (τ i) := fun p q => (submonoidInProof_3.detGtFromBlocks hB (h.existsEncArr.mul hB h')
  (h.integrableGtNorm.add hB ((h.existsEncArr.mul hB h').mul hB h.existsEncArr)).existsCharZeroIsAlgClosed h' (h'.mul hB h.existsEncArr).existsCharZeroIsAlgClosed p q).mono hB (by omega)
theorem submonoidInProof_3.arithmeticActionIdentity_3 {x : ι → ℂ} (h : HFCondition a B x) : submonoidInProof_3 (0 + 0 + 0 + (a + 0)) B fun i => distBound_6 g (x i • (1 : Pt r)) :=
  (submonoidInProof_3.detGtFromBlocks hB submonoidInProof_3.aevalIff submonoidInProof_3.aevalIff submonoidInProof_3.aevalIff fun p q => h.mul (submonoidInProof_3.ackMembership p q)).sub' _ _
theorem submonoidInProof_3.isUnitEqResidue {τ : ι → Pt g} (h : ∀ i, τ i ∈ pNeEval g ∧ Bd (B i) (SiegelModularVarieties.ofRealIdentity (τ i))) (e : g + 1 ≤ R := by omega) :
    submonoidInProof_3 (1 + 1 * 2) B τ := submonoidInProof_3.xIdentity_47 ((HFCondition.const hB ((g : ℝ) + 1) (by positivity) (by exact_mod_cast e)).mul
  ((HFCondition.idImpl hB).pow 2)) fun i => leTransInr _ (h i).1 _ (one_le_two.trans (hB i).1) (h i).2
end
theorem hc2Impl : ‖(2 : ℂ)⁻¹‖ ≤ 1 := by norm_num
theorem hi2Impl : ‖(2 * I)⁻¹‖ ≤ 1 := by norm_num
theorem hr2Impl : ‖(2 : ℝ)⁻¹‖ ≤ 1 := by norm_num
theorem hq2Impl : ‖(2 : ℚ)⁻¹‖ ≤ 1 := by rw [← Rat.norm_cast_real]; norm_num
theorem bLePow_9 {B : ℝ} {R : ℕ} (hR : SiegelOptimalBounds.ContainsSpecialLinearImpl R) (h : 2 ≤ B) : B ≤ B ^ R ∧ 2 ≤ B ^ R ∧ (R : ℝ) ≤ B ^ R :=
  have a := le_self_pow₀ (one_le_two.trans h) (lt_of_lt_of_le (by norm_num) hR).ne'
  ⟨a, h.trans a, le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two h R)⟩
theorem supportGtLog_2 {R c : ℕ} (hR : SiegelOptimalBounds.ContainsSpecialLinearImpl R) (h : c ≤ 65536) : R * c ≤ SiegelOptimalBounds.E 1 R :=
  SiegelOptimalBounds.integralBoundEqMin hR (SiegelOptimalBounds.Le.mul (SiegelOptimalBounds.Le.subInProof_2 le_rfl) (SiegelOptimalBounds.Le.mvPolynomialOfNat h))

theorem linSubmodule (l1 : coefficientNormImpl) (l2Impl : TendstoFilterCondition) (j2Impl : SequenceOfBlowupsCondition.NumberFieldIsCMCondition) (prodEqMul : CharZeroSymplecticGroupCondition) (maxLeMaxRightMap : MorGtIsSymmCondition) : SubringLamCondition_3 := by
  intro g r R₀ hF₀
  have hl := hF₀.lin
  let ι := {x : ℝ × submoduleInProof_9 (g + r) × ℝ // x.2.1 ∈ submoduleInProof_11 (g + r) ∧ (2 ≤ x.2.2 ∧ R₀ ≤ x.2.2) ∧ |x.1| ≤ x.2.2 ∧ Bd x.2.2 (castAddNatAdd x.2.1)}
  let B : ι → ℝ := fun i => i.1.2.2
  have hB : CoeffWeightedHomogeneousComponent R₀ B := fun i => i.2.2.1
  let T : ι → Pt (g + r) := fun i => tLeNatAbs i.1.1 i.1.2.1
  have p1 : submonoidInProof_3 _ B T := (submonoidInProof_3.isUnitEqResidue hB fun i : ι => ⟨i.2.1, i.2.2.2.2⟩).add hB
    (submonoidInProof_3.arithmeticActionIdentity_3 hB (HFCondition.self fun i => by simpa using i.2.2.2.1))
  have p2 : submonoidInProof_3 _ B fun i => rankLeMinpoly (T i) := p1.sub' _ _
  have p3Impl : submonoidInProof_3 _ B fun i => ((rankLeMinpoly (T i)).map im)⁻¹ := submonoidInProof_3.xIdentity_47 (HFCondition.idImpl hB) fun i => by
    rw [show rankLeMinpoly (T i) = rankLeMinpoly (sym i.1.2.1) from distBoundIdentity_6 _ _]
    refine detLeCard_6 (tMembership_6 i.2.1).2.2 (zero_le_two.trans (hB i).1) fun x a => ?_
    have := powLeMul_36 l1 i.2.1 i.2.2.2.2 (Fin.append x 0) (Fin.castAdd r a)
    rwa [appendIdentity, Fin.append_left] at this
  have primrecGtPair : submonoidInProof_3 _ B fun i => zzImpl (T i) := p1.sub' _ _
  have primrecGt : submonoidInProof_3 _ B fun i => morGt (T i) := submonoidInProof_3.mvPolynomialIffEval hB (primrecGtPair.existsEncArr.intermediateFieldGt hB (p2.existsEncArr.mul hB (p3Impl.mul hB primrecGtPair.integrableGtNorm))) (p3Impl.mul hB primrecGtPair.integrableGtNorm).existsCharZeroIsAlgClosed
  have mulVecAddMulVecSmul : submonoidInProof_3 _ B fun i => matrixInProof_12 (morGt (T i)).toRows₂ := submonoidInProof_3.matrixInProof_12 fun p q => primrecGt (.inr p) q
  have baseInProof : submonoidInProof_3 _ B fun i => ssImpl (T i) := (p1.sub' _ _).add hB (((mulVecAddMulVecSmul.algebraicIndependentEqZero.mul hB primrecGtPair).add hB (primrecGtPair.algebraicIndependentEqZero.mul hB mulVecAddMulVecSmul)).smul hc2Impl)
  obtain ⟨c, k₁, hc⟩ := (submonoidInProof_3.detGtFromBlocks hB (submonoidInProof_3.detGtFromBlocks hB p1 submonoidInProof_3.aevalIff submonoidInProof_3.aevalIff baseInProof) submonoidInProof_3.aevalIff submonoidInProof_3.aevalIff
    (submonoidInProof_3.detNeZero_2 hB (p2.ofRealIdentity hB p3Impl).matrixInProof_12 primrecGt.matrixInProof_12)).valuationLePow
  refine ⟨R₀ * c, supportGtLog_2 hF₀.factorialBound k₁, fun lam w hw => ⟨distBoundMembership (tMembership_6 hw) (isSymmInProof_6 _), fun γ hγ => ?_, fun B h1 h2 h3 => ?_⟩⟩
  · rw [tLeNatAbs, tLeNatAbs, symEqArithmeticAction j2Impl γ w hw, (arithmeticActionIdentity_51 l2Impl prodEqMul maxLeMaxRightMap hγ (tMembership_6 hw)).2.2 _ (isSymmInProof_6 _)]
  · have b := bLePow_9 hF₀.factorialBound h1
    have := hc ⟨(lam, w, B ^ R₀), hw, b.2, h2.trans b.1, xLePow h3 b.1⟩
    rw [pow_mul]
    exact ⟨fun p q => this (.inl (.inl p)) (.inl (.inl q)), fun p q => (norm_real _).ge.trans (this (.inr p) (.inr (.inl q))),
      fun p q => (norm_real _).ge.trans (this (.inr p) (.inr (.inr q))), fun p q => this (.inl (.inr p)) (.inl (.inr q))⟩

theorem existsLam_6 (l1 : coefficientNormImpl) (maxLeMaxRightMap : MorGtIsSymmCondition) (modelInProof : DetMatrixCondition) (g r R₀ : ℕ) (hF₀ : subringInProof_4 (g + r) R₀) : ∃ c : ℕ, c ≤ SiegelOptimalBounds.E 1 R₀ ∧
    ∀ T ∈ detEqUniv g r, ∀ lam B : ℝ, 2 ≤ B → |lam + 1| ≤ B →
    LamPosSemidefCondition lam T → Bd B (grImpl T) → Bd (B ^ c) (ofRealIdentity (up (lam + 1) T)) := by
  have hl := hF₀.lin
  let ι := {x : ℝ × Pt (g + r) × ℝ // x.2.1 ∈ detEqUniv g r ∧ (2 ≤ x.2.2 ∧ R₀ ≤ x.2.2) ∧
    |x.1 + 1| ≤ x.2.2 ∧ LamPosSemidefCondition x.1 x.2.1 ∧ Bd x.2.2 (grImpl x.2.1)}
  let B : ι → ℝ := fun i => i.1.2.2
  have hB : CoeffWeightedHomogeneousComponent R₀ B := fun i => i.2.2.1
  let T : ι → Pt (g + r) := fun i => i.1.2.1
  have hg : ∀ i : ι, Bd (B i) (analyticAtIdentity I (matrixInProof_12 (ofRealIdentity (rankLeMinpoly (T i)))) (I • matrixInProof_12 (morGt (T i)) - matrixInProof_12 (ofRealIdentity (rankLeMinpoly (T i)) * morGt (T i)))
      ((2 * I) • ssImpl (T i) - (2 : ℂ)⁻¹ • matrixInProof_12 (bkImpl (morGt (T i)) (ofRealIdentity (rankLeMinpoly (T i)) * morGt (T i))))) := fun i =>
    (modelInProof g r _ i.2.1).2.2.1 ▸ i.2.2.2.2.2
  have b1Impl : ∀ i, Bd (B i) (ofRealIdentity (rankLeMinpoly (T i))) := fun i p q => by
    have := hg i (e3Impl g r (.inl p)) (e3Impl g r (.inl q))
    rw [(inlIdentity_65 _ _ _ _).1] at this
    exact (norm_real _).ge.trans this
  have p1 : submonoidInProof_3 _ B fun i => ofRealIdentity (rankLeMinpoly (T i)) := submonoidInProof_3.xIdentity_47 (HFCondition.idImpl hB) b1Impl
  have p2 : submonoidInProof_3 _ B fun i => rankLeMinpoly (T i) := submonoidInProof_3.isUnitEqResidue hB fun i => ⟨i.2.1.2, b1Impl i⟩
  have p3Impl : submonoidInProof_3 _ B fun i => morGt (T i) := submonoidInProof_3.xIdentity_47 (HFCondition.idImpl hB) fun i p q => by
    have := (abs_im_le_norm _).trans (hg i (e3Impl g r (.inl p)) (e3Impl g r (.inr (.inr q))))
    rw [(inlIdentity_65 _ _ _ _).2.1] at this
    simpa [matrixInProof_12] using this
  have primrecGtPair : submonoidInProof_3 _ B fun i => (2 * I) • ssImpl (T i) - (2 : ℂ)⁻¹ • matrixInProof_12 (bkImpl (morGt (T i)) (ofRealIdentity (rankLeMinpoly (T i)) * morGt (T i))) :=
    submonoidInProof_3.xIdentity_47 (HFCondition.idImpl hB) fun i p q => by
      have := hg i (e3Impl g r (.inr (.inl p))) (e3Impl g r (.inr (.inr q)))
      rwa [(inlIdentity_65 _ _ _ _).2.2] at this
  have primrecGt := p1.mul hB p3Impl
  have mulVecAddMulVecSmul : submonoidInProof_3 _ B fun i => bkImpl (morGt (T i)) (ofRealIdentity (rankLeMinpoly (T i)) * morGt (T i)) :=
    ((primrecGt.algebraicIndependentEqZero.mul hB submonoidInProof_3.jjImpl).mul hB p3Impl).intermediateFieldGt hB ((p3Impl.algebraicIndependentEqZero.mul hB submonoidInProof_3.jjImpl).mul hB primrecGt)
  have baseInProof : submonoidInProof_3 _ B fun i => ssImpl (T i) := ((primrecGtPair.add hB (mulVecAddMulVecSmul.matrixInProof_12.smul hc2Impl)).smul hi2Impl).congr fun i => by
    rw [sub_add_cancel, inv_smul_smul₀ (mul_ne_zero two_ne_zero I_ne_zero)]
  have powBoundInProof_23 : submonoidInProof_3 _ B fun i => matrixInProof_36 (rankLeMinpoly (T i)) * matrixInProof_12 (morGt (T i)) := (submonoidInProof_3.detNeZero_2 hB submonoidInProof_3.ackMembership p2.existsCharZeroIsAlgClosed).mul hB p3Impl.matrixInProof_12
  have hSqrtEqMulNonneg_2 : submonoidInProof_3 _ B fun i => matrixInProof_12 (morGt (T i)).toRows₂ := submonoidInProof_3.matrixInProof_12 fun p q => p3Impl (.inr p) q
  have q1Impl : submonoidInProof_3 _ B fun i => mvPolynomialEqAeval (rankLeMinpoly (T i)) (morGt (T i)) (ssImpl (T i)) :=
    (submonoidInProof_3.detGtFromBlocks hB p2 powBoundInProof_23 powBoundInProof_23.algebraicIndependentEqZero (baseInProof.intermediateFieldGt hB (((hSqrtEqMulNonneg_2.algebraicIndependentEqZero.mul hB powBoundInProof_23).add hB (powBoundInProof_23.algebraicIndependentEqZero.mul hB hSqrtEqMulNonneg_2)).smul hc2Impl))).sub' _ _
  have q2Impl : submonoidInProof_3 _ B fun i => up (i.1.1 + 1) (T i) := (q1Impl.congr fun i => ((maxLeMaxRightMap g r).1 _ i.2.1).1.symm).add hB
    (submonoidInProof_3.arithmeticActionIdentity_3 hB (HFCondition.self fun i => by rw [norm_mul, norm_I, mul_one, norm_real]; exact i.2.2.2.1))
  have n1 := HFCondition.const hB ((g + r : ℕ) : ℝ) (Nat.cast_nonneg _) (Nat.cast_le.2 hF₀.s)
  have q3Impl : submonoidInProof_3 _ B fun i => ((up (i.1.1 + 1) (T i)).map im)⁻¹ := submonoidInProof_3.xIdentity_47
    ((HFCondition.contDiffAtEqFderiv_2 hB 1 1).add hB ((HFCondition.idImpl hB).mul ((HFCondition.contDiffAtEqFderiv_2 hB 2 2).add hB ((HFCondition.contDiffAtEqFderiv_2 hB 2 2).mul (n1.mul
      (n1.mul ((HFCondition.idImpl hB).pow _))))))) fun i =>
    lamInProof_35 l1 i.2.1 i.2.2.2.2.1 (zero_le_two.trans (hB i).1) (pow_nonneg (zero_le_two.trans (hB i).1) _) (b1Impl i)
      fun p q => q2Impl.integrableGtNorm p q i
  obtain ⟨c', k₁, hc'⟩ := (q2Impl.ofRealIdentity hB q3Impl).valuationLePow
  refine ⟨R₀ * c', supportGtLog_2 hF₀.factorialBound k₁, fun T h1 lam B h2 h3 h4 h5 => ?_⟩
  have b := bLePow_9 hF₀.factorialBound h2
  rw [pow_mul]
  exact hc' ⟨(lam, T, B ^ R₀), h1, b.2, h3.trans b.1, h4, xLePow h5 b.1⟩

theorem existsLamBaseVar_2 (l1 : coefficientNormImpl) (l2Impl : TendstoFilterCondition) (prodEqMul : CharZeroSymplecticGroupCondition) (maxLeMaxRightMap : MorGtIsSymmCondition) (modelInProof : DetMatrixCondition) (g r R₀ : ℕ) (hF₀ : subringInProof_4 (g + r) R₀) :
    ∃ c : ℕ, c ≤ SiegelOptimalBounds.E 1 R₀ ∧ ∀ T ∈ detEqUniv g r, ∀ (lam B : ℝ)
    (γ : submoduleAddSubmonoid (g + r)), baseVarInProof γ → 2 ≤ B → |lam + 1| ≤ B → up lam T ∈ pNeEval (g + r) → Bd B (grImpl (arithmeticActionImpl γ.1 T)) →
    Bd (B ^ c) (ofRealIdentity (arithmeticActionImpl γ.1 (up (lam + 1) T))) := by
  obtain ⟨c, k₁, H⟩ := existsLam_6 l1 maxLeMaxRightMap modelInProof g r R₀ hF₀
  refine ⟨c, k₁, fun T hT lam B γ hγ h1 h2 h3 h4 => ?_⟩
  obtain ⟨a1, -, a3⟩ := arithmeticActionIdentity_51 l2Impl prodEqMul maxLeMaxRightMap hγ hT
  have := (arithmeticActionEqA l2Impl γ h3).1
  rw [up, a3 _ (isSymmInProof_6 _)] at this ⊢
  exact H _ a1 lam B h1 h2 (lamInProof_27 this) h4

theorem mvPolynomialEqAlgebraMap_4 (l1 : coefficientNormImpl) (l2Impl : TendstoFilterCondition) (s4Impl : ContainsSpecialLinearSubmodule_3) (g : ℕ) {c : ℝ} (hc : 0 < c) (R₀ : ℕ) (hR₀ : SiegelOptimalBounds.ContainsSpecialLinearImpl R₀)
    (hg₀ : g ≤ R₀) (hc₀ : c⁻¹ ≤ R₀) : ∃ K : ℝ, K ≤ SiegelOptimalBounds.E 3 R₀ ∧ 1 ≤ K ∧ ∀ τ ∈ pNeEval g,
    ∀ (γ : submoduleAddSubmonoid g) (B : ℝ), 1 ≤ B → Bd B (ofRealIdentity τ) → MatrixIsSymmHermiteHermiteData c (arithmeticActionImpl γ.1 τ) → Bd (K * B) (castMatrix ℝ γ) := by
  obtain ⟨c', k₁, h', s4Impl⟩ := s4Impl g c hc R₀ hR₀ hg₀ hc₀
  have k1Impl : 0 < c⁻¹ / c' := by positivity
  have k2Impl : 0 < c'⁻¹ / c' := by positivity
  refine ⟨1 + c⁻¹ / c' + c'⁻¹ / c', (by
    have b0Impl := fun j => SiegelOptimalBounds.AbsOfNonnegLeRflCondition.subInProof_2 (j := j) (inv_nonneg.2 h'.le) (SiegelOptimalBounds.castLeRBound (k := 2) k₁)
    have b1Impl := fun j => SiegelOptimalBounds.AbsOfNonnegLeRflCondition.subInProof_2 (j := j) (inv_nonneg.2 hc.le) (SiegelOptimalBounds.xBound_4 2 hc₀)
    refine SiegelOptimalBounds.castLeRBound (SiegelOptimalBounds.xLeAdd (k := 2) hR₀ ?_)
    repeat' first
      | with_reducible exact b0Impl _
      | with_reducible exact b1Impl _
      | with_reducible apply SiegelOptimalBounds.Le.add
      | with_reducible apply SiegelOptimalBounds.Le.mul
      | with_reducible apply SiegelOptimalBounds.Le.pow
      | with_reducible apply SiegelOptimalBounds.Le.primrecGtFactorial
      | with_reducible apply SiegelOptimalBounds.Le.max
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.primeLogbPrime
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.max
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.evalLePow
      | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide)
      | (apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mvPolynomialOfNat; norm_num; done)), by linarith, fun τ hτ γ B hB hb hr => ?_⟩
  clear k₁ hc₀ hg₀ hR₀
  obtain ⟨⟨-, -, submoduleExpSym, -⟩, -⟩ := s4Impl _ hr
  have y0Impl : ∀ i, 0 < (arithmeticActionImpl γ.1 τ i i).im := fun i => hc.trans_le (hr.2.1 i)
  have yb : ∀ i, (arithmeticActionImpl γ.1 τ i i).im ≤ c'⁻¹ * B := fun i => by
    have e : castMatrix ℝ γ *ᵥ castMatrix ℝ γ⁻¹ *ᵥ Pi.single (.inl i) 1 = Pi.single (.inl i) 1 := by
      rw [mulVec_mulVec, ← castMatrixIdentity_3, mul_inv_cancel, castMatrixEqOne_3, one_mulVec]
    obtain ⟨a, ha⟩ : ∃ a, γ⁻¹.1 a (.inl i) ≠ 0 := by
      by_contra h0
      push Not at h0
      rw [show castMatrix ℝ γ⁻¹ *ᵥ Pi.single (.inl i) 1 = 0 from funext fun a => by simp only [mulVec_single_one, col_apply, castMatrix, map_apply, h0, Int.cast_zero, Pi.zero_apply], mulVec_zero] at e
      simpa using congrFun e (.inl i)
    have a1 := (aevalIdentityPos_2 l1 τ hτ B hb (castMatrix ℝ γ⁻¹ *ᵥ Pi.single (.inl i) 1) a).2
    rw [← aevalIdentityIdentity_37 l2Impl γ τ hτ, e, aevalIdentityEqMatrix_2, mulVec_single_one] at a1
    have a2 : (1 : ℝ) ≤ (γ⁻¹.1 a (.inl i) : ℝ) ^ 2 := by exact_mod_cast (one_le_sq_iff_one_le_abs _).2 (Int.one_le_abs ha)
    have a3 : c' * matrixInProof_17 (arithmeticActionImpl γ.1 τ) (.inl i) (.inl i) ≤ (arithmeticActionImpl γ.1 τ i i).im⁻¹ :=
      (mul_le_mul_of_nonneg_left (le_abs_self _) h'.le).trans (submoduleExpSym (.inl i) (.inl i))
    have a4Impl : c' ≤ B * (arithmeticActionImpl γ.1 τ i i).im⁻¹ := by
      nlinarith [mul_le_mul_of_nonneg_left (a2.trans a1) h'.le, mul_le_mul_of_nonneg_left a3 (zero_le_one.trans hB)]
    rw [← div_eq_mul_inv, le_div_iff₀ (y0Impl i)] at a4Impl
    rwa [le_inv_mul_iff₀ h']
  have q1Impl : Bd ((1 + c⁻¹ / c' + c'⁻¹ / c') * B) (matrixInProof_17 (arithmeticActionImpl γ.1 τ)) := by
    rintro (i | i) j
    · have := (le_div_iff₀' h').2 ((submoduleExpSym (.inl i) j).trans (inv_anti₀ hc (hr.2.1 i)))
      exact this.trans (by nlinarith)
    · have := (le_div_iff₀' h').2 ((submoduleExpSym (.inr i) j).trans (yb i))
      exact this.trans (by rw [mul_div_right_comm]; nlinarith)
  have q2Impl := matrixMulApply_5 _ _ q1Impl
  rw [matrixInProof_17, mul_neg, ← mul_assoc, J_squared, neg_one_mul, neg_neg] at q2Impl
  have := singleMulLeMulOfNonnegLeft l1 τ _ hr.1 _ 1 (castMatrix ℝ γ) zero_le_one (fun p q => (hb p q).trans (by nlinarith)) q2Impl
    (fun x => by rw [aevalIdentityIdentity_37 l2Impl γ τ hτ, one_pow, one_mul]) 1 le_rfl
  rwa [one_mul, mul_one] at this

theorem factorialBoundSubmatrixIdentity_2 (l1 : coefficientNormImpl) (l2Impl : TendstoFilterCondition) (s4Impl : ContainsSpecialLinearSubmodule_3) (prodEqMul : CharZeroSymplecticGroupCondition) (maxLeMaxRightMap : MorGtIsSymmCondition) : SubringBaseVarCondition := by
  intro g r c hc R₁ hF₁ hc₁
  obtain ⟨K, k₀, hK, H⟩ := mvPolynomialEqAlgebraMap_4 l1 l2Impl s4Impl g hc R₁ hF₁.factorialBound hF₁.submatrixIdentity hc₁
  have hF₀ := hF₁.up 3
  rw [← SiegelOptimalBounds.addIdentity_3 1 3]
  generalize SiegelOptimalBounds.E 3 R₁ = R₀ at k₀ hF₀ ⊢
  have hl := hF₀.lin
  let ι := {x : Pt (g + r) × submoduleAddSubmonoid (g + r) × ℝ // x.1 ∈ detEqUniv g r ∧ (2 ≤ x.2.2 ∧ R₀ ≤ x.2.2) ∧ MatrixDetCondition x.2.2 x.1 ∧ baseVarInProof x.2.1 ∧
    MorGtSubmoduleCondition c (arithmeticActionImpl x.2.1.1 x.1)}
  let B : ι → ℝ := fun i => i.1.2.2
  have hB : CoeffWeightedHomogeneousComponent R₀ B := fun i => i.2.2.1
  choose γ₀ b s e1 e2 e3Impl e4 using fun i : ι => derivationEqMulMembership_2 l2Impl prodEqMul maxLeMaxRightMap i.2.2.2.2.1 i.2.1
  have p1 : submonoidInProof_3 _ B fun i => castMatrix ℝ (γ₀ i) := submonoidInProof_3.xIdentity_47 ((HFCondition.const hB K (by linarith) k₀).mul (HFCondition.idImpl hB)) fun i =>
    H _ i.2.1.2 _ _ (one_le_two.trans (hB i).1) i.2.2.2.1.1 (by have := i.2.2.2.2.2.2.1; rwa [e2 i] at this)
  have p2 := p1.mul hB (submonoidInProof_3.xIdentity_47 (HFCondition.idImpl hB) fun i : ι => i.2.2.2.1.2.1)
  have p3Impl : submonoidInProof_3 _ B fun i => matrixInProof_4 (b i) := ((submonoidInProof_3.xIdentity_47 (F := fun i : ι => morGt (arithmeticActionImpl i.1.2.1.1 i.1.1)) (HFCondition.contDiffAtEqFderiv_2 hB 1 1)
    fun i => i.2.2.2.2.2.2.2.1).intermediateFieldGt hB p2).congr e3Impl
  have primrecGtPair : submonoidInProof_3 _ B fun i => (ssImpl (arithmeticActionImpl i.1.2.1.1 i.1.1)).map re := submonoidInProof_3.xIdentity_47 (HFCondition.contDiffAtEqFderiv_2 hB 1 1) fun i => i.2.2.2.2.2.2.2.2
  have primrecGt : submonoidInProof_3 _ B fun i => matrixInProof_4 (s i) := ((primrecGtPair.intermediateFieldGt hB (submonoidInProof_3.xIdentity_47 (HFCondition.idImpl hB) fun i : ι => i.2.2.2.1.2.2).existsEncArr).intermediateFieldGt hB
    ((((p2.algebraicIndependentEqZero.mul hB submonoidInProof_3.jjImpl).mul hB p3Impl).intermediateFieldGt hB ((p3Impl.algebraicIndependentEqZero.mul hB submonoidInProof_3.jjImpl).mul hB p2)).smul hr2Impl)).congr e4
  have q1Impl : submonoidInProof_3 _ B fun i => derivationInProof (γ₀ i).1 := fun p q => (p1 p q).lamInProof_2 fun i =>
    ((Int.norm_cast_rat _).trans (Int.norm_cast_real _).symm).le
  have q3Impl : submonoidInProof_3 _ B b := fun p q => (p3Impl p q).lamInProof_2 fun i => (Rat.norm_cast_real _).ge
  have q5 : submonoidInProof_3 _ B s := fun p q => (primrecGt p q).lamInProof_2 fun i => (Rat.norm_cast_real _).ge
  have q6 := q3Impl.algebraicIndependentEqZero.mul hB (submonoidInProof_3.jjImpl (g := g) (E := ℚ))
  have hSubmoduleIdentity_4 : submonoidInProof_3 _ B fun i => mulMembership (derivationInProof (γ₀ i).1) (b i) (s i) := submonoidInProof_3.sub' (submonoidInProof_3.detGtFromBlocks hB q1Impl (submonoidInProof_3.detNeZero_2 hB submonoidInProof_3.aevalIff q3Impl)
    (submonoidInProof_3.mvPolynomialIffEval hB (q6.mul hB q1Impl).existsCharZeroIsAlgClosed submonoidInProof_3.aevalIff)
    (submonoidInProof_3.detGtFromBlocks hB submonoidInProof_3.ackMembership (q5.intermediateFieldGt hB ((q6.mul hB q3Impl).smul hq2Impl)) submonoidInProof_3.aevalIff submonoidInProof_3.ackMembership)) _ _
  have matrixGt_5 : submonoidInProof_3 _ B fun i => i.1.2.1.1 := fun p q => ((hSubmoduleIdentity_4.congr e1) p q).lamInProof_2 fun i => (Int.norm_cast_rat _).ge
  have hSubmonoidIdentity : submonoidInProof_3 _ B fun i => i.1.2.1⁻¹.1 := (submonoidInProof_3.jjImpl.existsCharZeroIsAlgClosed.mul hB matrixGt_5.algebraicIndependentEqZero).mul hB submonoidInProof_3.jjImpl
  obtain ⟨e, k₁, he⟩ := (submonoidInProof_3.detNeZero_2 hB matrixGt_5 hSubmonoidIdentity).valuationLePow
  refine ⟨R₀ * e, supportGtLog_2 hF₀.factorialBound k₁, fun T h1 γ B h2 h3 h4 h5 => ?_⟩
  have x := bLePow_9 hF₀.factorialBound h2
  have := he ⟨(T, γ, B ^ R₀), h1, x.2, ⟨xLePow h3.1 x.1, xLePow h3.2.1 x.1, xLePow h3.2.2 x.1⟩, h4, h5⟩
  rw [pow_mul]
  exact ⟨fun p q => this p (.inl q), fun p q => this p (.inr q)⟩

theorem existsArithmeticActionEqv_2 (l2Impl : TendstoFilterCondition) (valuationEqOne_5 : ContainsSpecialLinearAevalIdentity) (G R₀ : ℕ) (hF₀ : subringInProof_4 G R₀) : ∃ C : ℝ, C ≤ SiegelOptimalBounds.E 1 R₀ ∧
    1 ≤ C ∧ ∀ τ ∈ pNeEval G, ∀ τ' ∈ pNeEval G, ∀ (α α' κ : submoduleAddSubmonoid G) (B K : ℝ),
    1 ≤ K → Bd B (ofRealIdentity (arithmeticActionImpl α.1 τ)) → Bd B (ofRealIdentity (arithmeticActionImpl α'.1 τ')) → Eqv K τ' (arithmeticActionImpl κ.1 τ) → Bd (C * B * K) (α' * κ * α⁻¹).1 := by
  obtain ⟨C, k₁, hC, E⟩ := valuationEqOne_5 G R₀ hF₀.factorialBound hF₀.s
  have am : ∀ (γ : submoduleAddSubmonoid G), ∀ τ ∈ pNeEval G, arithmeticActionImpl γ.1 τ ∈ pNeEval G := fun γ τ h => by
    rw [(l2Impl G).1]; exact (((l2Impl G).2.2.2 _ ((l2Impl G).2.1 γ).1).2 τ h).1
  refine ⟨C, k₁, hC, fun τ h τ' h' α α' κ B K hK b1Impl b2Impl e p q => ?_⟩
  have := ((E _ (am α τ h)).2.2.2 _ (am α' τ' h')).1 B K (castMatrix ℝ (α' * κ * α⁻¹)) (by linarith) b1Impl b2Impl (fun x => ?_) p q
  · rw [Int.norm_eq_abs]; exact this
  have a1 := (E τ h).1 α (castMatrix ℝ α⁻¹ *ᵥ x)
  rw [mulVec_mulVec, ← castMatrixIdentity_3, mul_inv_cancel, castMatrixEqOne_3, one_mulVec] at a1
  rw [castMatrixIdentity_3, castMatrixIdentity_3, ← mulVec_mulVec, ← mulVec_mulVec, (E τ' h').1, a1]
  have a2 : aevalIdentity_28 τ' _ ≤ K * aevalIdentity_28 (arithmeticActionImpl κ.1 τ) _ := (e (castMatrix ℝ κ *ᵥ castMatrix ℝ α⁻¹ *ᵥ x)).2
  rw [(E τ h).1] at a2
  exact a2.trans (mul_le_mul_of_nonneg_right (by nlinarith) (aevalIdentityNonneg τ h _))

theorem powBoundInProof_736 (c₀ c₁ c₂ c₄ : ℕ) (C : ℝ) (R₀ : ℕ) (hR₀ : SiegelOptimalBounds.ContainsSpecialLinearImpl R₀) (k₀ : c₀ ≤ R₀) (k₁ : c₁ ≤ R₀) (k₂ : c₂ ≤ R₀)
    (k₄ : c₄ ≤ R₀) (h0 : 0 ≤ C) (hCBound_3 : C ≤ R₀) : ∃ c : ℕ, c ≤ SiegelOptimalBounds.E 1 R₀ ∧ ∀ X Y : ℝ, 2 ≤ X →
    Y = c₂ * ((X + X ^ c₁) ^ c₀ + X * X ^ c₁ + 1) + 4 * (X ^ c₁ + 2 * X + 2) + C → 2 * (Y + Y ^ c₄) ≤ X ^ c := by
  have hB : CoeffWeightedHomogeneousComponent 0 fun i : {X : ℝ // 2 ≤ X} => i.1 := fun i => ⟨i.2, Nat.cast_zero.trans_le (zero_le_two.trans i.2)⟩
  have x := HFCondition.idImpl hB
  have w := x.pow c₁
  have y := (((HFCondition.contDiffAtEqFderiv_2 hB (c₂ : ℝ) c₂).mul (((((x.add hB w).pow c₀).add hB (x.mul w))).add hB (HFCondition.contDiffAtEqFderiv_2 hB 1 1))).add hB
    ((HFCondition.contDiffAtEqFderiv_2 hB 4 4).mul ((w.add hB ((HFCondition.contDiffAtEqFderiv_2 hB 2 2).mul x)).add hB (HFCondition.contDiffAtEqFderiv_2 hB 2 2)))).add hB
    (HFCondition.contDiffAtEqFderiv_2 hB C R₀ ((Real.norm_of_nonneg h0).trans_le hCBound_3))
  have hc := (HFCondition.contDiffAtEqFderiv_2 hB 2 2).mul (y.add hB (y.pow c₄))
  refine ⟨_, ?_, fun X Y hX e =>
    (congrArg (fun Y => 2 * (Y + Y ^ c₄)) e).trans_le ((le_abs_self _).trans (hc ⟨X, hX⟩))⟩
  exact (by
    have b0Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.cardLeMinpoly 0 k₀)
    have b1Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.cardLeMinpoly 0 k₁)
    have b2Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.cardLeMinpoly 0 k₂)
    have b3Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.cardLeMinpoly 0 k₄)
    have b4Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.cardLeMinpoly 0 (le_refl R₀))
    refine SiegelOptimalBounds.up (SiegelOptimalBounds.polynomialIdentity_2 (k := 0) hR₀ ?_)
    repeat' first
      | with_reducible exact b0Impl _
      | with_reducible exact b1Impl _
      | with_reducible exact b2Impl _
      | with_reducible exact b3Impl _
      | with_reducible exact b4Impl _
      | with_reducible apply SiegelOptimalBounds.Le.add
      | with_reducible apply SiegelOptimalBounds.Le.mul
      | with_reducible apply SiegelOptimalBounds.Le.pow
      | with_reducible apply SiegelOptimalBounds.Le.primrecGtFactorial
      | with_reducible apply SiegelOptimalBounds.Le.max
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.primeLogbPrime
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.max
      | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide)
      | (apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mvPolynomialOfNat; norm_num; done))

end OptimalSubvarieties.ThetaGaloisOrbits.N
