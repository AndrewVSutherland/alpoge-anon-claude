module

public import P.PrimeDigitModels.DigitModelConstruction.FlatEqv

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
export _root_.ArithmeticProofFramework.ResidueGeometry (zModInfty)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.LevelLift
open _root_.ArithmeticProofFramework _root_.ArithmeticProofFramework.ResidueGeometry _root_.ArithmeticProofFramework.ResidueGeometry.LevelLift

open RadialMetricAction IsCompleteCAT0

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {j : ℕ} {η l : ℝ}

theorem castAddNeNatAdd (h : IsAdmissibleWindow p η l) {a b : ℕ} (ha : a < 7) (hb : b < 7) (hab : a ≠ b) :
    (a : ZMod p) ≠ b := fun e =>
  hab (((ZMod.natCast_eq_natCast_iff a b p).1 e).eq_of_lt_of_lt (ha.trans_le h.seven_le)
    (hb.trans_le h.seven_le))

private theorem distBound_5 (h : IsAdmissibleWindow p η l) {a b : ℕ} (ha : a < 7 := by norm_num)
    (hb : b < 7 := by norm_num) (hab : a ≠ b := by norm_num) : (a : ZMod p) ≠ b :=
  castAddNeNatAdd h ha hb hab

theorem cardIdentity_4 (h : IsAdmissibleWindow p η l) : (onePointZMod_5 p).card = 3 := by
  rw [onePointZMod_5, Finset.card_map]
  exact Finset.card_eq_three.2 ⟨0, 2, 3, by exact_mod_cast distBound_5 h (a := 0) (b := 2),
    by exact_mod_cast distBound_5 h (a := 0) (b := 3), by exact_mod_cast distBound_5 h (a := 2) (b := 3), rfl⟩

theorem zModNotMem (h : IsAdmissibleWindow p η l) : ((6 : ZMod p) : OnePoint (ZMod p)) ∉ onePointZMod_5 p := by
  simp only [onePointZMod_5, Finset.mem_map, Finset.mem_insert, Finset.mem_singleton]
  rintro ⟨x, hx | hx | hx, hLogHeightEqBy⟩ <;> subst hx <;> have := OnePoint.coe_injective hLogHeightEqBy
  · exact (distBound_5 h (a := 0) (b := 6)) (by exact_mod_cast this)
  · exact (distBound_5 h (a := 2) (b := 6)) (by exact_mod_cast this)
  · exact (distBound_5 h (a := 3) (b := 6)) (by exact_mod_cast this)

theorem zModNeZero_6 (h : IsAdmissibleWindow p η l) : (4 : ZMod p) ≠ 0 := by exact_mod_cast distBound_5 h (a := 4) (b := 0)

theorem linearIndependentZMod_2 {a b : ℕ} (h : a ≠ b) :
    LinearIndependent (ZMod p) ![(Finsupp.single a 1 : FpSpace p), Finsupp.single b 1] := by
  refine LinearIndependent.pair_iff.2 fun s t hst => ?_
  have ha := DFunLike.congr_fun hst a
  have hb := DFunLike.congr_fun hst b
  simp [h, h.symm] at ha hb
  exact ⟨ha, hb⟩

def aevalIdentity_8 (p : ℕ) (l : ℝ) : ℝ≥0 := ((onePointZMod_5 p).card : ℝ≥0) * l.toNNReal

omit [Fact p.Prime] in
theorem mulIdentity_359 (h : IsAdmissibleWindow p η l) : (aevalIdentity_4 η l : ℝ) = l * (2 - η / 2) :=
  Real.coe_toNNReal _ (mul_nonneg (by linarith [h.expLeY]) (by linarith [h.eta_lt]))

omit [Fact p.Prime] in
theorem addIdentity_86 (h : IsAdmissibleWindow p η l) : (hiEndNNReal η l : ℝ) = l * (1 + η / 2) :=
  Real.coe_toNNReal _ (mul_nonneg (by linarith [h.expLeY]) (by linarith [h.eta_pos]))

theorem vojtaConjectureEqArithmetic (h : IsAdmissibleWindow p η l) : aevalIdentity_8 p l = hiEndNNReal η l + aevalIdentity_4 η l := by
  apply NNReal.eq
  rw [NNReal.coe_add, mulIdentity_359 h, addIdentity_86 h, aevalIdentity_8, cardIdentity_4 h]
  push_cast
  rw [Real.coe_toNNReal _ (by linarith [h.expLeY])]
  ring

structure PrimeIcoLinearIndependentIndicator (p : ℕ) [Fact p.Prime] (η l : ℝ) (primeInProof_36 primeInProof_37 : ℝ → ℝ≥0) : Prop where
  hp : IsBoundedWeight p primeInProof_36
  hm : IsBoundedWeight p primeInProof_37
  val : ∀ μ ∈ Set.Ico (1 : ℝ) p, primeInProof_37 μ ≤ aevalIdentity_4 η l ∧ primeInProof_36 μ - aevalIdentity_4 η l = windowTent η l μ
  aevalEqAlgebraMap : ∀ (M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)) (B : WeightedProjectiveModel p M) (d d' : FpSpace p),
    LinearIndependent (ZMod p) ![d, d'] → ∀ S : Set ℝ, MeasurableSet S →
      fibZMod p (onePointZMod_5 p) (fun v => B.F (S.indicator fun _ => l.toNNReal) (onePointZMod_9 p d d' v))
          (6 : ZMod p) =
        B.F (S.indicator primeInProof_36) (onePointZMod_9 p d d' (6 : ZMod p)) ⊞₂
          B.F (S.indicator primeInProof_37) (onePointZMod_9 p d d' (2 : ZMod p))

theorem existsIndicator (h : IsAdmissibleWindow p η l) : ∃ primeInProof_36 primeInProof_37, PrimeIcoLinearIndependentIndicator p η l primeInProof_36 primeInProof_37 := by
  obtain ⟨primeInProof_36, primeInProof_37, hp, hm, hvImpl, hc⟩ := icoEqIndicator h
  exact ⟨primeInProof_36, primeInProof_37, hp, hm, fun μ hμ => ⟨(hvImpl μ hμ).1, (hvImpl μ hμ).2.1⟩, hc⟩

theorem indicatorIdentity_5 (S : Set ℝ) (γ : ℝ → ℝ≥0) :
    S.indicator γ * windowIndicator η l = (S ∩ window η l).indicator γ ∧
      S.indicator γ * (1 - windowIndicator η l) = (S \ window η l).indicator γ := by
  constructor <;> funext x <;> by_cases hS : x ∈ S <;> by_cases hW : x ∈ window η l <;>
    simp [windowIndicator, hS, hW]

variable {primeInProof_36 primeInProof_37 : ℝ → ℝ≥0} {S : Set ℝ}

private theorem valueEqZero_427 (h : IsAdmissibleWindow p η l) {μ : ℝ} (hw : μ ∉ window η l) : windowTent η l μ = 0 := by
  by_contra ne
  exact hw ((h.memLowLe μ).2.1 (pos_iff_ne_zero.2 ne))

theorem PrimeIcoLinearIndependentIndicator.aIdentity (hb : PrimeIcoLinearIndependentIndicator p η l primeInProof_36 primeInProof_37) (h : IsAdmissibleWindow p η l) (hA : window η l ⊆ S)
    {i : ℕ} (hi : i < j + 1) {μ : ℝ} (hμ : μ ∈ Set.Ico (1 : ℝ) p) :
    liftDigitWeight η l j (aevalIdentity_8 p l) (S.indicator primeInProof_36) i μ - aevalIdentity_4 η l =
        liftDigitWeight η l j (hiEndNNReal η l) (windowTent η l) i μ ∧
      liftDigitWeight η l j (aevalIdentity_8 p l) (S.indicator primeInProof_37) i μ - aevalIdentity_4 η l =
        liftDigitWeight η l j (hiEndNNReal η l) 0 i μ := by
  obtain ⟨hm, hp⟩ := hb.val μ hμ
  have h3 : aevalIdentity_8 p l - aevalIdentity_4 η l = hiEndNNReal η l := by rw [vojtaConjectureEqArithmetic h, add_tsub_cancel_right]
  simp only [liftDigitWeight, Pi.add_apply]
  by_cases hw : μ ∈ window η l
  · have hS : μ ∈ S := hA hw
    have hm0 : primeInProof_37 μ - aevalIdentity_4 η l = 0 := tsub_eq_zero_of_le hm
    have o : windowIndicator η l μ = 1 := by simp [windowIndicator, hw]
    split_ifs <;> simp_all <;> omega
  · have psImpl := valueEqZero_427 h hw
    have gp : primeInProof_36 μ ≤ aevalIdentity_4 η l := by rw [← tsub_eq_zero_iff_le, hp, psImpl]
    have ind : ∀ γ : ℝ → ℝ≥0, γ μ ≤ aevalIdentity_4 η l → S.indicator γ μ - aevalIdentity_4 η l = 0 := fun γ hγ =>
      tsub_eq_zero_of_le ((Set.indicator_le_self' (fun _ _ => bot_le) μ).trans hγ)
    have o : windowIndicator η l μ = 0 := by simp [windowIndicator, hw]
    split_ifs <;> simp [o, ind _ gp, ind _ hm, psImpl]

theorem PrimeIcoLinearIndependentIndicator.indicatorEqAdd (hb : PrimeIcoLinearIndependentIndicator p η l primeInProof_36 primeInProof_37) (h : IsAdmissibleWindow p η l)
    (hA : window η l ⊆ S) {μ : ℝ} (hμ : μ ∈ Set.Ico (1 : ℝ) p) :
    (S.indicator primeInProof_36 μ * windowTent η l μ : ℝ) = windowTent η l μ * windowTent η l μ + aevalIdentity_4 η l * windowTent η l μ := by
  obtain ⟨-, hp⟩ := hb.val μ hμ
  by_cases hw : μ ∈ window η l
  · have pos : 0 < windowTent η l μ := (h.memLowLe μ).2.2 hw
    have e : primeInProof_36 μ = windowTent η l μ + aevalIdentity_4 η l := by
      rw [← hp]
      exact (tsub_add_cancel_of_le (tsub_pos_iff_lt.1 (hp ▸ pos)).le).symm
    rw [Set.indicator_of_mem (hA hw), e]
    push_cast
    ring
  · simp [valueEqZero_427 h hw]

private theorem exactsConst_2 {γ : ℝ → ℝ≥0} (hγ : IsBoundedWeight p γ) (c : Prop) [Decidable c] :
    IsBoundedWeight p (if c then γ else 0) := by
  split_ifs
  exacts [hγ, IsBoundedWeight.const 0]

variable [W.IsDense] (D : PrimeDigitModel W)

omit [W.IsDense] in
private theorem spanIdentity_32 (D : PrimeDigitModel W) {e e' : MixedSampleSpace → ZMod p} (he : IsUniformLocal (pairVariables e e')) :
    ∃ g : mixedRenamingGroup, ∀ γ, IsBoundedWeight p γ → ∀ v, D.weightedFiltration γ (onePointZMod e e' v) =
      g • (D.B (.refl ℕ)).F γ (onePointZMod_9 p (Finsupp.single 0 1) (Finsupp.single 1 1) v) := by
  have hc : IsUniformLocal (pairVariables (coordVar p 0) (coordVar p 1)) :=
    (coordGt (Fact.out : p.Prime).two_le (Fin.valEmbedding (n := 2))).comp
      (uniqueApplySymmApply (finTwoArrowEquiv (ZMod p)))
  obtain ⟨g, hg⟩ := conj' hc.1 he.1 fun c => (hc.2 c).trans (he.2 c).symm
  obtain rfl : moveVar g (coordVar p 0) = e := funext fun ω => congrArg Prod.fst (congrFun hg ω)
  obtain rfl : moveVar g (coordVar p 1) = e' := funext fun ω => congrArg Prod.snd (congrFun hg ω)
  refine ⟨g, fun γ hγ v => ?_⟩
  have line : linearForm p (.refl ℕ) (onePointZMod_9 p (Finsupp.single 0 1) (Finsupp.single 1 1) v) =
      onePointZMod (coordVar p 0) (coordVar p 1) v := by
    cases v with
    | infty => exact finsuppEqCoord _ 1
    | coe s =>
      simp only [onePointZMod_9, onePointZMod, formEqSym, mulEqMvPolynomial, finsuppEqCoord, ZMod.natCast_zmod_val]; rfl
  have ne : onePointZMod_9 p (Finsupp.single 0 1 : FpSpace p) (Finsupp.single 1 1) v ≠ 0 := by
    cases v with
    | infty => simp [onePointZMod_9]
    | coe s => exact fun h => by simpa [onePointZMod_9] using DFunLike.congr_fun h 0
  rw [D.link _ γ _ hγ ne, line, D.eqv γ hγ g _ (indepIff.1 (zModInfty hc v).1).1]
  cases v <;> rfl

private theorem onePointEqAdd_4 {e e' : MixedSampleSpace → ZMod p} (c : ZMod p) :
    onePointZMod e e' (c : OnePoint (ZMod p)) = fun ω => 1 * e ω + c * e' ω :=
  funext fun ω => by simp [onePointZMod]

theorem PrimeIcoLinearIndependentIndicator.indicatorIdentity (hb : PrimeIcoLinearIndependentIndicator p η l primeInProof_36 primeInProof_37) (hS : MeasurableSet S)
    {e e' : MixedSampleSpace → ZMod p} (he : IsUniformLocal (pairVariables e e')) :
    fibZMod p (onePointZMod_5 p) (fun v => D.weightedFiltration (S.indicator fun _ => l.toNNReal) (onePointZMod e e' v))
        (6 : ZMod p) =
      D.weightedFiltration (S.indicator primeInProof_36) (fun ω => 1 * e ω + 6 * e' ω) ⊞₂
        D.weightedFiltration (S.indicator primeInProof_37) fun ω => 1 * e ω + 2 * e' ω := by
  have hl : IsBoundedWeight p (S.indicator fun _ => l.toNNReal) := (IsBoundedWeight.const _).indicatorInProof hS
  obtain ⟨g, hg⟩ := spanIdentity_32 D he
  have key := hb.aevalEqAlgebraMap W.M (D.B (.refl ℕ)) _ _
    (linearIndependentZMod_2 (p := p) (a := 0) (b := 1) (by norm_num)) S hS
  rw [funext (hg _ hl), ← actSubmoduleGt, key, isometrySmulLipschitzWithEq,
    ← hg _ (hb.hp.indicatorInProof hS), ← hg _ (hb.hm.indicatorInProof hS), onePointEqAdd_4, onePointEqAdd_4]

theorem PrimeIcoLinearIndependentIndicator.indicatorIdentity_2 (hb : PrimeIcoLinearIndependentIndicator p η l primeInProof_36 primeInProof_37) (h : IsAdmissibleWindow p η l)
    (hS : MeasurableSet S) (c : ℝ≥0) {X Y : MixedSampleSpace → ZMod (p ^ (j + 1))} (hE : IsUniformLocal (pairVariables X Y)) :
    c • onePointZMod_13 D η l j X Y ⊞₂
        indicatorIdentityZMod D η l j (S.indicator fun _ => l.toNNReal) (onePointZMod_5 p) X Y (6 : ZMod p) =
      liftDigitFiltration D η l j c (S.indicator primeInProof_36) (natDegreeNeEval_2 1 6 X Y) ⊞₂ liftDigitFiltration D η l j c (S.indicator primeInProof_37) (natDegreeNeEval_2 1 2 X Y) := by
  obtain ⟨hX, hY, -⟩ := indepIff.1 hE
  have matrixInProof_88 : IsUniformLocal (pairVariables (natDegreeNeEval_2 1 2 X Y) Y) := zModInjectiveIffBijective one_ne_zero 2 hE
  have eA : natDegreeNeEval_2 1 6 X Y = natDegreeNeEval_2 4 1 Y (natDegreeNeEval_2 1 2 X Y) := funext fun ω => by
    simp only [natDegreeNeEval_2, Equiv.apply_symm_apply]
    congr 1
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hAB : IsUniformLocal (pairVariables (natDegreeNeEval_2 1 6 X Y) (natDegreeNeEval_2 1 2 X Y)) := eA ▸ zModInjectiveIffBijective (zModNeZero_6 h) 1 (submoduleHA matrixInProof_88)
  obtain ⟨hA, hB, -⟩ := indepIff.1 hAB
  have genMapSumEq : IsBoundedWeight p (1 - windowIndicator η l) := (IsBoundedWeight.const 1).intermediateFieldGt (indicatorBase_2 (p := p) η l).1
  set lo := fun i => if i < j then c • windowIndicator η l else 0 with hlo
  have low : ∀ i, IsBoundedWeight p (lo i) := fun i => exactsConst_2 ((indicatorBase_2 η l).smul c) _
  have hIndicatorBaseIdentity : ∀ i, IsBoundedWeight p (if i < j then windowIndicator η l else 0) := fun i =>
    exactsConst_2 (indicatorBase_2 η l) _
  have hIndicator : c • onePointZMod_13 D η l j X Y =
      digitFiltration D (j + 1) lo (natDegreeNeEval_2 1 6 X Y) ⊞₂ digitFiltration D (j + 1) lo (natDegreeNeEval_2 1 2 X Y) := by
    rw [onePointZMod_13, windowDigitFiltration, spanRangeIdentity_5 j.le_succ (fun _ => indicatorBase_2 η l) hX,
      spanRangeIdentity_5 j.le_succ (fun _ => indicatorBase_2 η l) hY, boxIdentity,
      ← (spanRangeIdentity (D := D) hIndicatorBaseIdentity hIndicatorBaseIdentity c hX).2.1, ← (spanRangeIdentity (D := D) hIndicatorBaseIdentity hIndicatorBaseIdentity c hY).2.1]
    have e : (c • fun i => if i < j then windowIndicator η l else 0) = lo :=
      funext fun i => by by_cases hi : i < j <;> simp [hlo, hi]
    rw [e, eA, spanIdentityMemRangeEq_2 D low low (fun _ _ _ => le_rfl) (submoduleHA matrixInProof_88) (zModNeZero_6 h) 1,
      boxMidIdentityEq (digitFiltration D (j + 1) lo Y),
      spanIdentityMemRangeEq_2 D low low (fun _ _ _ => le_rfl) hE one_ne_zero 2]
  have q0 : ∀ {γ}, IsBoundedWeight p γ → ∀ i, IsBoundedWeight p (if i = 0 then γ * (1 - windowIndicator η l) else 0) :=
    fun hγ _ => exactsConst_2 (hγ.mul genMapSumEq) _
  have qjImpl : ∀ {γ}, IsBoundedWeight p γ → ∀ i, IsBoundedWeight p (if i = j then γ * windowIndicator η l else 0) :=
    fun hγ _ => exactsConst_2 (hγ.mul (indicatorBase_2 η l)) _
  have e : ∀ γ, liftDigitWeight η l j c γ = lo + ((fun i => if i = 0 then γ * (1 - windowIndicator η l) else 0) +
      fun i => if i = j then γ * windowIndicator η l else 0) := fun _ => add_assoc _ _ _
  have hp := hb.hp.indicatorInProof hS
  have hm := hb.hm.indicatorInProof hS
  have d : ∀ (c' : ZMod p) i, i < j + 1 →
      (fun ω => 1 * (digitAt p i ∘ X) ω + c' * (digitAt p i ∘ Y) ω) = digitAt p i ∘ natDegreeNeEval_2 1 c' X Y :=
    fun c' i hi => (zModIdentity_14 1 c' X Y hi).symm
  rw [liftDigitFiltration, liftDigitFiltration, e, e, (addEqMatrix D (δ := _ + _) (δ' := _ + _) low low (fun i => (q0 hp i).add (qjImpl hp i))
      (fun i => (q0 hm i).add (qjImpl hm i)) hAB).1, (addEqMatrix D (q0 hp) (q0 hm) (qjImpl hp) (qjImpl hm) hAB).1,
    indicatorIdentityIdentity_2 D j.succ_pos _ hA, indicatorIdentityIdentity_2 D j.succ_pos _ hB,
    indicatorIdentityIdentity_2 D j.lt_succ_self _ hA, indicatorIdentityIdentity_2 D j.lt_succ_self _ hB, hIndicator, indicatorIdentityZMod,
    (indicatorIdentity_5 S _).1, (indicatorIdentity_5 S _).2,
    hb.indicatorIdentity D (S := S \ window η l) (hS.diff measurableSet_Ioo) (zMod_17 hE j.succ_pos),
    hb.indicatorIdentity D (S := S ∩ window η l) (hS.inter measurableSet_Ioo) (zMod_17 hE j.lt_succ_self),
    d 6 0 j.succ_pos,
    d 2 0 j.succ_pos, d 6 j j.lt_succ_self, d 2 j j.lt_succ_self,
    (indicatorIdentity_5 S primeInProof_36).1, (indicatorIdentity_5 S primeInProof_36).2, (indicatorIdentity_5 S primeInProof_37).1,
    (indicatorIdentity_5 S primeInProof_37).2]

end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.LevelLift
