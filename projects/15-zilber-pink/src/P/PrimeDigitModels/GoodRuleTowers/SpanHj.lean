module

public import P.PrimeDigitModels.GoodRuleTowers.SpanRange
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Span

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
export _root_.ArithmeticProofFramework.ResidueGeometry (FlatComapBoundMemSpanData matrixIdentity_97 Span spanEqZero_3 iffHEIndepIff valuationIffComap)
export _root_.ArithmeticProofFramework.ResidueGeometry (spanIdentity_3)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.Span
export _root_.ArithmeticProofFramework.ResidueGeometry.Span (spanInProof)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.Span
namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.IsDenseHjTheory
open _root_.ArithmeticProofFramework _root_.ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {D : PrimeDigitModel W} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}

inductive GeneralPositionImpl (T : ∀ l : Λ, SubReadSurjReadData D n η l) (E : MixedSampleSpace → ZMod (p ^ n)) : W.M.F → W.M.F → Prop
  | supportMemIdeal (l : Λ) {j : ℕ} (hj : j ≤ n) : GeneralPositionImpl T E ((T l).G j E) (digitFiltration D n (indicatorBaseLow η l j) E)
  | sumMemSubmodule_2 : GeneralPositionImpl T E (spanRangeIndicatorBase_2 D n η Λ E) (spanRangeIndicatorBase_2 D n η Λ E)
  | top : GeneralPositionImpl T E (entropyFiltration W E) (entropyFiltration W E)
def coneImpl (T : ∀ l : Λ, SubReadSurjReadData D n η l) (E : MixedSampleSpace → ZMod (p ^ n)) : Set W.M.F :=
  {x | ∃ y, Span (GeneralPositionImpl T E) x y}
structure ParDisjointSpanSpanData (p : ℕ) (η : ℝ) (Λ : Finset ℝ) : Prop where
  par : ∀ l ∈ Λ, IsAdmissibleWindow p η l
  disjointSpan : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → hiEnd η l ≤ lo η l'

variable (T : ∀ l : Λ, SubReadSurjReadData D n η l) (E : MixedSampleSpace → ZMod (p ^ n))
theorem submoduleMatrix_51 (l : Λ) {j : ℕ} (hj : j ≤ n) : (T l).G j E ∈ coneImpl T E := ⟨_, .gen (.supportMemIdeal l hj)⟩
theorem coneInProof_10 : entropyFiltration W E ∈ coneImpl T E := ⟨_, .gen .top⟩
theorem spanGtAdd (a : Λ × Fin n → ℝ≥0) : Span (GeneralPositionImpl T E) (spanUniv_10 T a E)
    (boxSum Finset.univ fun q => a q • digitFiltration D n (indicatorBaseLow η q.1 (q.2 + 1)) E) :=
  Span.spanInProof fun q _ => .smul _ (.gen (.supportMemIdeal q.1 q.2.isLt))
theorem addMemIcc (a : Λ × Fin n → ℝ≥0) : spanUniv_10 T a E ∈ coneImpl T E := ⟨_, spanGtAdd T E a⟩
variable [W.IsDense] {E} (hE : IsUniformLocal E)
include hE
omit T in
theorem submoduleMatrixGt_2 : IsFixedByStabilizer E (spanRangeIndicatorBase_2 D n η Λ E) :=
  (spanRange_5 fun _ => indicatorBase_3).eqv.aevalEqU hE
theorem GeneralPositionImpl.aevalEqU {T : ∀ l : Λ, SubReadSurjReadData D n η l} {x y : W.M.F} (h : GeneralPositionImpl T E x y) : IsFixedByStabilizer E x := by
  cases h
  exacts [((T _).eqvReflSubmoduleMatrix _ ‹_›).eqv.aevalEqU hE, submoduleMatrixGt_2 hE, submoduleMatrix_3 hE.1]
theorem matrixNonneg_4 (l : Λ) {j : ℕ} (hj : j ≤ n) {u : W.M.F} (hu : IsFixedByStabilizer E u) :
    0 ≤ conePairing ((T l).G j E) u :=
  matrixNonneg ((T l).eqvReflSubmoduleMatrix j hj) ((T l).diffHj j j le_rfl hj) hE (hu.impMono hE.1)
theorem mulLeMatrix_12 (l : Λ) {j j' : ℕ} (hj : j ≤ j') (hj' : j' ≤ n) :
    j * windowMass η ≤ conePairing ((T l).G j E) ((T l).G j' E) := by
  have hn := hj.trans hj'
  have := powLeMatrix ((T l).eqvReflSubmoduleMatrix j hn) (ϱ := 1) (by simpa using (T l).lamGt_2 j hn) hE.1
    (f := id) hE (((T l).eqvReflSubmoduleMatrix j' hj').eqv.aevalEqU hE)
    (iffHEIndepIff.1 (valuationIffComap.1 ((T l).diffHj j j' hj hj')) E hE)
  simpa [((T l).matrixEqMul_2 j hn E hE).2] using this
variable {T} (h : ParDisjointSpanSpanData p η Λ)
include h
private theorem matrixBound_37 (l : Λ) {j : ℕ} (hj : j ≤ n) {x y : W.M.F} (hx : GeneralPositionImpl T E x y) :
    conePairing (digitFiltration D n (indicatorBaseLow η l j) E) y ≤ conePairing ((T l).G j E) x := by
  have fix := GeneralPositionImpl.aevalEqU hE hx
  have hl := h.par l l.2
  cases hx with
  | @supportMemIdeal l' j' hj' =>
    by_cases e : l = l'
    · subst e
      rcases le_total j j' with hjj | hjj
      · exact (matrixEqMul_23 hE hl hjj hj').trans_le (mulLeMatrix_12 T hE l hjj hj')
      · simpa only [matrixIdentity] using (matrixEqMul_23 hE hl hjj hj).trans_le (mulLeMatrix_12 T hE l hjj hj)
    · exact (matrixEqMin_3 hE h.disjointSpan l.2 l'.2 (e <| Subtype.ext ·) hj j').trans_le
        (matrixNonneg_4 T hE l hj fix)
  | sumMemSubmodule_2 => exact (matrixEqZero_25 hE l.2 hj).trans_le (matrixNonneg_4 T hE l hj fix)
  | top => rw [matrixEqMul_9 hE hl hj, matrixIdentity, ((T l).matrixEqMul_2 j hj E hE).1]
private theorem matrixBound_42 {x y x' y' : W.M.F} (hx : GeneralPositionImpl T E x y) (hx' : GeneralPositionImpl T E x' y') :
    conePairing y y' ≤ conePairing x x' := by
  cases hx with
  | supportMemIdeal l hj => exact matrixBound_37 hE h l hj hx'
  | sumMemSubmodule_2 => cases hx' with
    | supportMemIdeal l hj => simpa only [matrixIdentity] using matrixBound_37 hE h l hj .sumMemSubmodule_2
    | _ => exact le_rfl
  | top => cases hx' with
    | supportMemIdeal l hj => simpa only [matrixIdentity] using matrixBound_37 hE h l hj .top
    | _ => exact le_rfl
variable (T) in
theorem exists_span_eq_maximalIdeal_card_eq_ringKrullDim : ∃ hyInProof_2, FlatComapBoundMemSpanData (truncEntropySum W n E) hyInProof_2 (spanRange_7 D E) (GeneralPositionImpl T E) ∧
    ∀ u : W.M.F, IsRenamingInvariant u → L2Filtration.PairingsCancelOnSteps (truncEntropySum W n E) hyInProof_2 u ∧ conePairing (truncEntropySum W n E) u = 0 := by
  obtain ⟨_, _, ind⟩ := isRatLeSqrt Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.rangeIdentity ind.symm
  obtain ⟨topInProof, ⟨hExpEqBy_5, algebraMapIdentity_13⟩, ⟨hIsOpenEqIsOpenLt, isOpenInProof_35⟩, comapBound, -⟩ := matrixSpanRange (D := D) hE hB
  refine ⟨_, ⟨topInProof, spanRange_9 hE, fun _ ⟨γ, hγ, e⟩ => e ▸ comapBound γ hγ, fun x y hx => ?_,
    fun x y hx => ?_, fun _ _ _ _ => matrixBound_42 hE h⟩,
    fun u hu => (matrixIdentity_97 topInProof ⟨hExpEqBy_5, algebraMapIdentity_13.monoSubsetUnionLeft hE.1⟩ ⟨hIsOpenEqIsOpenLt, isOpenInProof_35.monoSubsetUnionLeft⟩ hu).imp_right And.left⟩ <;>
    cases hx
  exacts [⟨_, fun i => lowInProof_2 _ _ i, rfl⟩, ⟨_, fun _ => indicatorBase_3, rfl⟩,
    ⟨_, fun _ => constIndicatorBase, (spanRangeIdentity_2 hE).symm⟩, (T _).matrixGt_6 _ ‹_› E hE, .reflImpl _ _, .reflImpl _ _]
variable (T) in
theorem coneInProof_14 : SmulBoxMatrixInfixlData (coneImpl T E) :=
  let ⟨_, hG, _⟩ := exists_span_eq_maximalIdeal_card_eq_ringKrullDim T hE h
  hG.spanInProof_5
theorem matrixConditionSubmoduleMatrix {x : W.M.F} (hx : x ∈ coneImpl T E) : IsPolarToInvariants x ∧ IsFixedByStabilizer E x := by
  obtain ⟨y, hy⟩ := hx
  obtain ⟨_, hG, hk⟩ := exists_span_eq_maximalIdeal_card_eq_ringKrullDim T hE h
  obtain ⟨γ, hγ, rfl⟩ := hG.submoduleSystemMembership hy
  refine ⟨?_, hy.isIntegralGtPow_2 (submoduleMatrixIsClosed E).1 fun _ _ => GeneralPositionImpl.aevalEqU hE⟩
  simpa using IsAsymptotic.topInProof_2 hG.topInProof (hG.comapBound _ (hG.submoduleSystemMembership hy)) (hG.genRefl hy)
    ((spanRange_5 hγ).isCentered E hE) hk 0
variable (T)
theorem matrixEqMin_4 (l l' : Λ) {j j' : ℕ} (hj : j ≤ n) (hj' : j' ≤ n) :
    conePairing ((T l).G j E) ((T l').G j' E) = if l = l' then (min j j' : ℕ) * windowMass η else 0 := by
  obtain ⟨_, hG, -⟩ := exists_span_eq_maximalIdeal_card_eq_ringKrullDim T hE h
  have hl := h.par l l.2
  rw [hG.leAntisymmComapBoundEq (.gen (.supportMemIdeal l hj)) (.gen (.supportMemIdeal l' hj'))]
  split_ifs with e
  · subst e
    rcases le_total j j' with hjj | hjj
    · rw [matrixEqMul_23 hE hl hjj hj', min_eq_left hjj]
    · rw [matrixIdentity, matrixEqMul_23 hE hl hjj hj, min_eq_right hjj]
  · exact matrixEqMin_3 hE h.disjointSpan l.2 l'.2 (e <| Subtype.ext ·) hj j'
theorem spanIdentity_56 :
    boxSum Finset.univ (fun l => (T l).G n E) ⊞₂ spanRangeIndicatorBase_2 D n η Λ E = entropyFiltration W E := by
  obtain ⟨_, hG, -⟩ := exists_span_eq_maximalIdeal_card_eq_ringKrullDim T hE h
  have s := (Span.spanInProof (S := GeneralPositionImpl T E) (s := .univ) fun l _ => .gen (.supportMemIdeal l le_rfl)).box (.gen .sumMemSubmodule_2)
  rw [spanIdentity_53 hE h.disjointSpan] at s
  exact hG.xIdentity_23 s (.gen .top)
theorem matrixGtIndicatorBase_2 (a : Λ × Fin n → ℝ≥0) : IsAsymptotic (truncEntropySum W n E) (spanUniv_10 T a E)
    (digitFiltration D n (fun i => ∑ q : Λ × Fin n, if i ≤ (q.2 : ℕ) then a q • windowIndicator η q.1 else 0) E) := by
  obtain ⟨_, hG, -⟩ := exists_span_eq_maximalIdeal_card_eq_ringKrullDim T hE h
  convert hG.genRefl (spanGtAdd T E a) using 1
  rw [spanIdentity fun q _ => (spanRangeIdentity_10 hE (lowInProof_2 q.1 (q.2 + 1)) (a q)).symm,
    spanEqSpanRange (γ := fun q => a q • indicatorBaseLow η q.1 (q.2 + 1)) hE _
      fun q i => (lowInProof_2 _ _ i).smul (a q)]
  congr with i : 1
  simp [Finset.sum_apply, indicatorBaseLow, Nat.lt_add_one_iff, smul_ite]
private theorem wittVectorMemAdd (a : Λ × Fin n → ℝ≥0) (q : Λ × Fin n) :
    a q • (T q.1).G (q.2 + 1) E ∈ coneImpl T E :=
  ⟨_, .smul _ (.gen (.supportMemIdeal q.1 q.2.isLt))⟩
theorem addIdentity_7 (a b : Λ × Fin n → ℝ≥0) :
    spanUniv_10 T (a + b) E = spanUniv_10 T a E ⊞₂ spanUniv_10 T b E := by
  simp only [spanUniv_10, Pi.add_apply, ← addIdentity_5]
  exact (coneInProof_14 T hE h).spanIdentity_5 (fun q _ => wittVectorMemAdd T hE h a q) fun q _ => wittVectorMemAdd T hE h b q
theorem finsuppIdentity_3 {a : Λ × Fin n → ℝ≥0} (q : Λ × Fin n) (ha : ∀ q' ≠ q, a q' = 0) :
    spanUniv_10 T a E = a q • (T q.1).G (q.2 + 1) E :=
  (coneInProof_14 T hE h).spanIdentity_9 (Finset.mem_univ q) (wittVectorMemAdd T hE h a q)
    fun q' _ e => by rw [ha q' e, RadialMetricAction.valueEqZero_3]
theorem matrixIdentity_95 {z : W.M.F} (hz : z ∈ coneImpl T E) (a : Λ × Fin n → ℝ≥0) :
    conePairing z (spanUniv_10 T a E) = ∑ l, ∑ j, a (l, j) * conePairing z ((T l).G (j + 1) E) := by
  simp only [spanUniv_10, (coneInProof_14 T hE h).matrixBound_2 hz fun q _ => wittVectorMemAdd T hE h a q, matrixIdentity_2]
  exact Fintype.sum_prod_type _
private theorem matrixEqMin_12 (l : Λ) (j' : Fin n) (a : Λ × Fin n → ℝ≥0) :
    conePairing (spanUniv_10 T a E) ((T l).G (j' + 1) E) =
      ∑ j : Fin n, (a (l, j) : ℝ) * ((min (j : ℕ) j' + 1 : ℕ) * windowMass η) := by
  rw [matrixIdentity, matrixIdentity_95 T hE h (submoduleMatrix_51 T E l j'.isLt), Finset.sum_eq_single l
    (fun l' _ e => Finset.sum_eq_zero fun j _ => by simp [matrixEqMin_4 T hE h l l' _ j.isLt, Ne.symm e])
    (by simp)]
  simp [matrixEqMin_4 T hE h l l j'.isLt (Fin.isLt _), min_add_add_right, min_comm]
theorem matrixEqMin_6 (a b : Λ × Fin n → ℝ≥0) : conePairing (spanUniv_10 T a E) (spanUniv_10 T b E) =
    ∑ l, ∑ j, ∑ j', (a (l, j) * b (l, j') : ℝ) * (min (j : ℕ) j' + 1) * windowMass η := by
  simp only [matrixIdentity_95 T hE h (addMemIcc T E a), matrixEqMin_12 T hE h, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_comm.trans <|
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by push_cast; ring
theorem matrixEqSum_4 (a : Λ × Fin n → ℝ≥0) :
    conePairing (spanUniv_10 T a E) (entropyFiltration W E) = ∑ l, ∑ j, (a (l, j) : ℝ) * (j + 1) * windowMass η := by
  simp [matrixIdentity _ (entropyFiltration W E), matrixIdentity_95 T hE h (coneInProof_10 T E), ((T _).matrixEqMul_2 _ (Fin.isLt _) E hE).1,
    mul_assoc]
omit hE in
theorem eqvSpanIdentity (a : Λ × Fin n → ℝ≥0) : IsCenteredEquivariant (spanUniv_10 T a) := by
  refine ⟨fun g E' hEImpl => ?_, fun E' hEImpl => (matrixConditionSubmoduleMatrix hEImpl h (addMemIcc T E' a)).1⟩
  simp only [spanUniv_10, spanIdentity_2, smul_comm g, ((T _).eqvReflSubmoduleMatrix _ (Fin.isLt _)).eqv g E' hEImpl]
omit [W.IsDense] hE h
theorem combEqZero (E : MixedSampleSpace → ZMod (p ^ n)) : spanUniv_10 T 0 E = 0 :=
  spanEqZero_3 fun _ _ => RadialMetricAction.valueEqZero_3 _
theorem spanIdentityEq (t : ℝ≥0) (a : Λ × Fin n → ℝ≥0) (E : MixedSampleSpace → ZMod (p ^ n)) :
    spanUniv_10 T (t • a) E = t • spanUniv_10 T a E :=
  (spanIdentity_3 _ _ _).trans (spanIdentity fun q _ => (mul_smul t (a q) _).symm) |>.symm
theorem mulIdentity_97 (a : Λ × Fin n → ℝ≥0) (β : (ZMod (p ^ n))ˣ) (hE : IsUniformLocal E) :
    spanUniv_10 T a (fun ω => β * E ω) = spanUniv_10 T a E :=
  spanIdentity fun q _ => by rw [(T q.1).mulIdentity_30 _ q.2.isLt β E hE]
theorem spanIdentityEqOrNeEq (a : Λ × Fin n → ℝ≥0) {E E' : MixedSampleSpace → ZMod (p ^ n)}
    (e : ∀ l (j : Fin n), a (l, j) ≠ 0 → ∀ ω, (p : ZMod (p ^ n)) ^ ((j : ℕ) + 1) ∣ E ω - E' ω) :
    spanUniv_10 T a E = spanUniv_10 T a E' :=
  spanIdentity fun q _ => by
    by_cases hq : a q = 0
    · simp [hq]
    · rw [(T q.1).zMod_24 _ q.2.isLt E E' (e q.1 q.2 hq)]
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.IsDenseHjTheory
