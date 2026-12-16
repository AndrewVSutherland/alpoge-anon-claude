module
public import P.PrimeDigitModels.GoodRuleTowers.Below
import P.PrimeDigitModels.GoodRuleTowers.EqvZMod

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant
@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.PrimePowerModules.EqvHjTheory
open _root_.ArithmeticProofFramework
open RadialMetricAction ResidueGeometry
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {n j j' : ℕ}
inductive GeneralPositionImpl (D : PrimeDigitModel W) (E : MixedSampleSpace → ZMod (p ^ n)) : W.M.F → W.M.F → Prop
  | supportMemIdeal {η l : ℝ} (h : ResidueGeometry.IsAdmissibleWindow p η l) (hI : window η l ⊆ windowRange p) (L : GoodRuleTower D η l) {j : ℕ}
      (hj : j ≤ n) : GeneralPositionImpl D E ((L.G j).up n E) (low D n (windowIndicator η l) j E)
  | top : GeneralPositionImpl D E (entropyFiltration W E) (entropyFiltration W E)
structure FamImpl (D : PrimeDigitModel W) (γ : ℝ → ℝ≥0) (X : ∀ j, PrimePowerFiltrationRule W j) : Prop where
  coneAckMembershipNe : IsBoundedWeight p γ
  span : ∀ ⦃n j : ℕ⦄, j ≤ n → ∀ ⦃E : MixedSampleSpace → ZMod (p ^ n)⦄, IsUniformLocal E →
    Span (GeneralPositionImpl D E) ((X j).up n E) (low D n γ j E)
  eqv : ∀ j, Eqv (X j)
  unit : ∀ j (β : (ZMod (p ^ j))ˣ) E, IsUniformLocal E → X j (fun ω => β * E ω) = X j E
  sh : ∀ (n j j' : ℕ) (i : Fin 2), j ≤ n → j' ≤ n → j ≤ j' + i →
    IsDenseHjTheory.LeShift ((p : ZMod (p ^ n)) ^ (i : ℕ)) ((X j).up n) ((X j').up n)
variable {D : PrimeDigitModel W} [W.IsDense] {E : MixedSampleSpace → ZMod (p ^ n)} {γ γ' : ℝ → ℝ≥0}
  {X X' : ∀ j, PrimePowerFiltrationRule W j}
omit [W.IsDense] in
theorem xIdentity_40 (x : PrimePowerFiltrationRule W j) : x.up j = x :=
  funext fun E => congrArg x (funext fun ω => polynomialIdentityEqX (E ω))
theorem matrixEqMul_22 (hp : 7 ≤ p) (hE : IsUniformLocal E) (h : IsBoundedWeight p γ) (hj : j ≤ n) :
    conePairing (entropyFiltration W E) (low D n γ j E) = j * weightMass p γ := by
  have top : entropyFiltration W E = low D n (fun _ => 1) n E := by
    rw [← spanRangeIdentity_2 (D := D) hE, low]
    exact IsDenseHjTheory.spanIdentityMemRangeEq (fun i hi => by unfold lowInProof_3; split_ifs; rfl) E
  rw [top, matrixEqMin_2 hp hE (IsBoundedWeight.const 1) h le_rfl, min_eq_right hj]
  simp [weightInner, weightMass]
private theorem lowEqZero_4 (hE : IsUniformLocal E) : low D n 0 j E = 0 := by
  rw [low, show lowInProof_3 (0 : ℝ → ℝ≥0) j = 0 from funext fun i => by simp [lowInProof_3]]
  exact IsDenseHjTheory.valueEqZero_78 hE
private theorem lowIdentity_8 (hE : IsUniformLocal E) (h : IsBoundedWeight p γ) (c : ℝ≥0) :
    low D n (c • γ) j E = c • low D n γ j E := by
  unfold low
  rw [← IsDenseHjTheory.spanRangeIdentity_10 hE (lowInProof_4 h j)]
  exact congrArg (digitFiltration D n · E) (funext fun i => by by_cases hi : i < j <;> simp [lowInProof_3, hi])
private theorem lowIdentity_11 (hE : IsUniformLocal E) (h : IsBoundedWeight p γ) (h' : IsBoundedWeight p γ') :
    low D n (γ + γ') j E = low D n γ j E ⊞₂ low D n γ' j E := by
  unfold low
  rw [← (spanRangeIdentity (lowInProof_4 h j) (lowInProof_4 h' j) 1 hE).1]
  exact congrArg (digitFiltration D n · E) (funext fun i => by by_cases hi : i < j <;> simp [lowInProof_3, hi])
variable (D) in
theorem exists_span_eq_maximalIdeal_card_eq_ringKrullDim (hp : 7 ≤ p) (hE : IsUniformLocal E) :
    ∃ hyInProof_2, FlatComapBoundMemSpanData (truncEntropySum W n E) hyInProof_2 (IsDenseHjTheory.spanRange_7 D E) (GeneralPositionImpl D E) := by
  obtain ⟨hyInProof_2, topInProof, comapBound⟩ := lamEqFinrankIdentity D hE
  have mass : ∀ {η l : ℝ} (h : ResidueGeometry.IsAdmissibleWindow p η l) (L : GoodRuleTower D η l) {j : ℕ}, j ≤ n →
      conePairing (low D n (windowIndicator η l) j E) (entropyFiltration W E) ≤ conePairing ((L.G j).up n E) (entropyFiltration W E) := by
    intro η l h L j hj
    rw [matrixIdentity, matrixIdentity _ (entropyFiltration W E), matrixEqMul_22 hp hE (indicatorBase_2 _ _) hj, weightMass, h.indicatorBaseIdentity.1,
      ((L.good _).matrixGtIndicatorBase h hj).2.2.2.2.1 E hE]
  refine ⟨hyInProof_2, topInProof, IsDenseHjTheory.spanRange_9 hE, comapBound, fun x y hxy => ?_, fun x y hxy => ?_,
    fun x y x' y' hxy hxy' => ?_⟩
  · cases hxy
    exacts [lowMembership (indicatorBase_2 _ _) _, ⟨_, fun _ => IsBoundedWeight.const 1, (spanRangeIdentity_2 hE).symm⟩]
  · cases hxy with | supportMemIdeal h _ L hj => exact matrixLow_2 h L hj hE | top => exact IsAsymptotic.reflImpl _ _
  · cases hxy with
    | supportMemIdeal h hI L hj =>
      cases hxy' with
      | supportMemIdeal h' hI' L' hj' => rw [matrixEqMin_2 hp hE (indicatorBase_2 _ _) (indicatorBase_2 _ _) hj,
          matrixEqMin_4 h h' hI hI' L L' hj hj' hE]
      | top => exact mass h L hj
    | top =>
      cases hxy' with
      | supportMemIdeal h' hI' L' hj' => rw [matrixIdentity, matrixIdentity (entropyFiltration W E)]; exact mass h' L' hj'
      | top => exact le_rfl

namespace FamImpl
variable (hp : 7 ≤ p) (F : FamImpl D γ X)
include hp F
theorem isOpenMemTarget (hj : j ≤ n) (hE : IsUniformLocal E) : IsAsymptotic (truncEntropySum W n E) ((X j).up n E) (low D n γ j E) :=
  (exists_span_eq_maximalIdeal_card_eq_ringKrullDim D hp hE).choose_spec.genRefl (F.span hj hE)
theorem lowIdentity (F' : FamImpl D γ' X') (hj : j ≤ n) (hj' : j' ≤ n) (hE : IsUniformLocal E) :
    conePairing ((X j).up n E) ((X' j').up n E) = conePairing (low D n γ j E) (low D n γ' j' E) :=
  (exists_span_eq_maximalIdeal_card_eq_ringKrullDim D hp hE).choose_spec.leAntisymmComapBoundEq (F.span hj hE) (F'.span hj' hE)
theorem eNNRealLeMetric (hj : j ≤ n) (hE : IsUniformLocal E) :
    conePairing (entropyFiltration W E) ((X j).up n E) = conePairing (entropyFiltration W E) (low D n γ j E) :=
  (exists_span_eq_maximalIdeal_card_eq_ringKrullDim D hp hE).choose_spec.leAntisymmComapBoundEq (.gen .top) (F.span hj hE)
theorem distIdentity_11 (F' : FamImpl D γ' X') (hj : j ≤ n) (hE : IsUniformLocal E) :
    dist ((X j).up n E) ((X' j).up n E) = dist (low D n γ j E) (low D n γ' j E) := by
  refine (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 ?_
  rw [integrableOnEqIoi, integrableOnEqIoi, ← matrixEqPow, ← matrixEqPow, ← matrixEqPow, ← matrixEqPow, F.lowIdentity hp F hj hj hE,
    F'.lowIdentity hp F' hj hj hE, F.lowIdentity hp F' hj hj hE]
end FamImpl
theorem matrixCondition_20 (hp : 7 ≤ p) (hE : IsUniformLocal E) {δ : ℕ → ℝ → ℝ≥0} (hδ : ∀ i, IsBoundedWeight p (δ i))
    {x : W.M.F} (h : IsAsymptotic (truncEntropySum W n E) x (digitFiltration D n δ E)) : IsPolarToInvariants x := by
  simpa using (IsAsymptotic.zMod_3 hE (by omega) hδ h).1 0
theorem FamImpl.eqvRefl (hp : 7 ≤ p) (F : FamImpl D γ X) (hj : j ≤ n) : IsCenteredEquivariant ((X j).up n) := by
  refine PrimeCharPCondition_3.eqvTop hj ⟨F.eqv j, fun E hE => ?_⟩
  have := F.isOpenMemTarget hp le_rfl hE
  rw [xIdentity_40] at this
  exact matrixCondition_20 hp hE (lowInProof_4 F.coneAckMembershipNe j) this

theorem famIndicatorBase {η l : ℝ} (h : ResidueGeometry.IsAdmissibleWindow p η l) (hI : window η l ⊆ windowRange p) (L : GoodRuleTower D η l) :
    FamImpl D (windowIndicator η l) L.G where
  coneAckMembershipNe := indicatorBase_2 η l
  span _ _ hj _ _ := .gen (.supportMemIdeal h hI L hj)
  eqv j := (L.good j).isCenteredEquivariant.eqv
  unit j := (L.good j).unit
  sh _ _ _ i hj hj' hi := submoduleZMod_61 h L i hj hj' hi
theorem extendCondAevalIff : FamImpl D 0 fun _ _ => 0 where
  coneAckMembershipNe := IsDenseHjTheory.constMeasure
  span _ _ _ _ hE := by rw [lowEqZero_4 hE]; exact .zero
  eqv _ g _ _ := valueEqZero_4 g
  unit _ _ _ _ := rfl
  sh _ _ _ _ _ _ _ _ _ _ := rfl
theorem FamImpl.smul (F : FamImpl D γ X) (c : ℝ≥0) : FamImpl D (c • γ) fun j E => c • X j E where
  coneAckMembershipNe := F.coneAckMembershipNe.smul c
  span _ _ hj _ hE := by rw [lowIdentity_8 hE F.coneAckMembershipNe]; exact (F.span hj hE).smul c
  eqv j g E hE := by rw [smul_comm, F.eqv j g E hE]
  unit j β E hE := by simp only [F.unit j β E hE]
  sh n j j' i hj hj' hi := (F.sh n j j' i hj hj' hi).smul c
theorem addIdentity_73 {κ : ZMod (p ^ n)} {x x' y y' : PrimePowerFiltrationRule W n} (hx : IsCenteredEquivariant x) (hx' : IsCenteredEquivariant x')
    (hxx : ∀ E, IsUniformLocal E → IsPolarToInvariants (x E ⊞₂ x' E)) (hy : Eqv y) (hy' : Eqv y')
    (s : IsDenseHjTheory.LeShift κ x y) (s' : IsDenseHjTheory.LeShift κ x' y') :
    IsDenseHjTheory.LeShift κ (fun E => x E ⊞₂ x' E) fun E => y E ⊞₂ y' E := by
  intro E E' hE
  have swap : ∀ {L : MixedSampleSpace → ZMod (p ^ n)}, IsUniformLocal (pairVariables L E') →
      x L ⊞₂ x' L ⊞₂ (y E' ⊞₂ y' E') = x L ⊞₂ y E' ⊞₂ (x' L ⊞₂ y' E') := fun hL => by
    obtain ⟨u, u', ind⟩ := indepIff.1 hL
    exact ((distIdentity_2 ind (hx.isCentered _ u) (hx'.isCentered _ u) (hxx _ u) (hx.eqv.aevalEqU u) (hx'.eqv.aevalEqU u)
      (hy.aevalEqU u') (hy'.aevalEqU u')).2.2).symm
  rw [swap (IsDenseHjTheory.addGt_4 hE κ), s E E' hE, s' E E' hE, swap hE]
theorem FamImpl.box (hp : 7 ≤ p) (F : FamImpl D γ X) (F' : FamImpl D γ' X') :
    FamImpl D (γ + γ') fun j E => X j E ⊞₂ X' j E where
  coneAckMembershipNe := F.coneAckMembershipNe.add F'.coneAckMembershipNe
  span _ _ hj _ hE := by rw [lowIdentity_11 hE F.coneAckMembershipNe F'.coneAckMembershipNe]; exact (F.span hj hE).box (F'.span hj hE)
  eqv j g E hE := by rw [isometrySmulLipschitzWithEq, F.eqv j g E hE, F'.eqv j g E hE]
  unit j β E hE := by simp only [F.unit j β E hE, F'.unit j β E hE]
  sh n j j' i hj hj' hi := addIdentity_73 (F.eqvRefl hp hj) (F'.eqvRefl hp hj) (fun E hE => by
      have isOpenMemTarget := (exists_span_eq_maximalIdeal_card_eq_ringKrullDim D hp hE).choose_spec.genRefl ((F.span hj hE).box (F'.span hj hE))
      rw [← lowIdentity_11 hE F.coneAckMembershipNe F'.coneAckMembershipNe] at isOpenMemTarget
      exact matrixCondition_20 hp hE (lowInProof_4 (F.coneAckMembershipNe.add F'.coneAckMembershipNe) j) isOpenMemTarget)
    (F.eqvRefl hp hj').eqv (F'.eqvRefl hp hj').eqv (F.sh n j j' i hj hj' hi) (F'.sh n j j' i hj hj' hi)
variable (D) in
theorem matrixPos (hp : 7 ≤ p) (h : IsWindowRangeWeight p γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ γ' X, FamImpl D γ' X ∧ hasSumGtSum p γ γ' < ε := by
  obtain ⟨k, η, l, c, hw, hd⟩ := indicatorBaseGe hp h hε
  have L i := (strictMonoEqUniv (D := D) (hw i).1).some
  have sum : ∀ s : Finset (Fin k), ∃ X, FamImpl D (∑ i ∈ s, c i • windowIndicator (η i) (l i)) X := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨_, extendCondAevalIff⟩
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact ⟨_, ((famIndicatorBase (hw a).1 (hw a).2 (L a)).smul (c a)).box hp ih.choose_spec⟩
  exact ⟨_, _, (sum Finset.univ).choose_spec, hd⟩
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.PrimePowerModules.EqvHjTheory
