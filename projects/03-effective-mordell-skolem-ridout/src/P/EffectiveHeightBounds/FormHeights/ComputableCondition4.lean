module
public import P.EffectiveHeightBounds.FormHeights.SuccMaxHa
public import P.EffectiveHeightBounds.FormHeights.ComputableCondition6
public import P.EffectiveHeightBounds.FormHeights.HcoefCastRingHom
public import P.EffectiveHeightBounds.FormHeights.OneLePowExfalso
public import P.EffectiveHeightBounds.FormHeights.CorollariesCondition
public import P.EffectiveHeightBounds.FormHeights.AlgebraMap2
public import P.EffectiveHeightBounds.FormHeights.ComputableConditionCondition
public import P.EffectiveHeightBounds.FormHeights.ComputableCondition
public import P.EffectiveHeightBounds.LinearRecurrences.ConsInfinitePlace
public import P.EffectiveHeightBounds.FormHeights.FinrankCastPos
public import P.EffectiveHeightBounds.FormHeights.NeIffCastNeZero
public import P.EffectiveHeightBounds.FormHeights.UnfoldEqSumBound
public import P.EffectiveHeightBounds.FormHeights.UnfoldLogNonneg
public import P.EffectiveHeightBounds.FormHeights.ArithmeticRoth6
public import P.EffectiveHeightBounds.FormHeights.ExpFinrank
public import P.EffectiveHeightBounds.FormHeights.ConsRoundSucc
public import P.EffectiveHeightBounds.FormHeights.ConsLinearIndependentIff
public import P.EffectiveHeightBounds.FormHeights.ArithmeticRoth9
public import P.EffectiveHeightBounds.FormHeights.PolynomialAevalEqSumRange
public import P.EffectiveHeightBounds.FormHeights.ConsFinrank
public import P.EffectiveHeightBounds.KappaConstants.ISupNonnegUnfold
public import P.EffectiveHeightBounds.FormHeights.SingletonNonemptyCard
public import P.EffectiveHeightBounds.FormHeights.HaveISucc
public import P.EffectiveHeightBounds.FormHeights.ListHeightUnfold
public import P.EffectiveHeightBounds.FormHeights.MulEqZeroAbsurd
public import P.EffectiveHeightBounds.FormHeights.ArithmeticRoth7
public import P.EffectiveHeightBounds.FormHeights.OneLeMahlerMeasureOfNeZeroUnfold
public import P.EffectiveHeightBounds.FormHeights.PolynomialAeval
public import P.EffectiveHeightBounds.FormHeights.UniqueFactorizationMonoid
public import P.EffectiveHeightBounds.FormHeights.ComputableCondition5
public import P.EffectiveHeightBounds.FormHeights.ComputableCondition3
public import P.EffectiveHeightBounds.FormHeights.AlgebraMapComputable
public import P.EffectiveHeightBounds.FormHeights.CardCondition
public import P.EffectiveHeightBounds.FormHeights.AddDivDivLeDivOfNonnegRight
public import P.EffectiveHeightBounds.FormHeights.ArithmeticRoth3
public import P.EffectiveHeightBounds.FormHeights.EvalCoeff
public import P.EffectiveHeightBounds.FormHeights.LeCiSupOfLeCons
public import P.EffectiveHeightBounds.FormHeights.SqrtSqrtNonneg
public import P.EffectiveHeightBounds.FormHeights.FinrankFinrankPos
public import P.EffectiveHeightBounds.FormHeights.MaxMaxLt

@[expose] public section

noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField

theorem computableConditionMax {A : ℕ → ℕ → ℕ → ℕ → ℕ} (hQ : ArithmeticRothCondition_4 A) : ComputableCondition_24 (maxInProof_31 A) :=
  succMaxHa hQ consInfinitePlace finrankCastPos_5 neIffCastNeZero_2
    unfoldEqSumBound unfoldLogNonneg

theorem computableCondition_34 {A : ℕ → ℕ → ℕ → ℕ → ℕ} (hQ : ArithmeticRothCondition_4 A) : ComputableCondition_81 :=
  fun n d t => ⟨_, computableConditionMax hQ n d t⟩

theorem computableCondition_72 (h : ComputableCondition_15) : ComputableComputableCondition_10 := by
  obtain ⟨A, hA, hW⟩ := h
  exact ⟨_, computableCondition_38 A hA, computableConditionMax hW⟩

theorem computableCondition_80 {A : ℕ → ℕ → ℕ → ℕ → ℕ} (hQ : ArithmeticRothCondition_4 A) :
    ComputableCondition_35 (arithmeticRoth_47 A) :=
  computableCondition_26 hQ arithmeticRoth_89 expFinrank consRoundSucc
    consLinearIndependentIff unfoldLogNonneg

theorem computableCondition_78 {A : ℕ → ℕ → ℕ → ℕ → ℕ} (hQ : ArithmeticRothCondition_4 A) : ComputableCondition_85 :=
  fun n d t => ⟨_, computableCondition_80 hQ n d t⟩

theorem computableCondition_57 (h : ComputableCondition_15) : ComputableComputableCondition_11 := by
  obtain ⟨A, hA, hW⟩ := h
  exact ⟨_, computableCondition_64 A hA, computableCondition_80 hW⟩

theorem computableConditionMax_2 {A : ℕ → ℕ → ℕ → ℕ → ℕ} (hQ : ArithmeticRothCondition_4 A) :
    ComputableCondition_37 (arithmeticRoth_48 (maxInProof_31 A)) :=
  hcoefCastRingHom (computableConditionMax hQ) arithmeticRoth_95 polynomialAevalEqSumRange
    oneLeMahlerMeasureOfNeZeroUnfold polynomialAeval_4 consFinrank
    uniqueFactorizationMonoidInProof_4 unfoldLogNonneg

theorem computableCondition_27 {A : ℕ → ℕ → ℕ → ℕ → ℕ} (hQ : ArithmeticRothCondition_4 A) : ComputableCondition_70 :=
  fun k d t => ⟨_, computableConditionMax_2 hQ k d t⟩

theorem computableCondition_77 (h : ComputableCondition_15) : ComputableComputableCondition_14 := by
  obtain ⟨A, hA, hW⟩ := h
  exact ⟨_, computableCondition_29 _ (computableCondition_38 A hA), computableConditionMax_2 hW⟩

theorem computableCondition_136 {A : ℕ → ℕ → ℕ → ℕ} (hS : ComputableCondition_6 A) :
    ManyTermAbcWith (kappa40 A) :=
  computableCondition_5 hS singletonNonemptyCard haveISucc listHeightUnfold
    iSupNonnegUnfold

theorem computableCondition_32 {A : ℕ → ℕ → ℕ → ℕ} (hS : ComputableCondition_6 A)
    (hU : NumberFieldFinitePlaceCondition_21) (h1 : NumberFieldFormHeightCondition_4) : ComputableCondition_23 (arithmeticRoth_46 (kappa40 A)) :=
  inlInrLog_3 (computableCondition_136 hS) hU h1 unfoldLogNonneg
    iSupNonnegUnfold

theorem computableCondition_65 {A : ℕ → ℕ → ℕ → ℕ} (hS : ComputableCondition_6 A)
    (hU : NumberFieldFinitePlaceCondition_21) (h1 : NumberFieldFormHeightCondition_4) : ComputableCondition_32 :=
  fun n d => ⟨_, computableCondition_32 hS hU h1 n d⟩

theorem computableCondition_45 (h : ComputableComputableCondition) (hU : NumberFieldFinitePlaceCondition_21) (h1 : NumberFieldFormHeightCondition_4) :
    ComputableComputableCondition_15 := by
  obtain ⟨A, hA, hW⟩ := h
  exact ⟨_, (computableCondition_59 _ (computableCondition_7 A hA)).1, computableCondition_32 hW hU h1⟩

theorem computableCondition_84 {A : ℕ → ℕ → ℕ → ℕ} (hS : ComputableCondition_6 A)
    (hZImpl : UnivGcdCondition_7) (h2 : UnivGcdCondition_6) : ComputableCondition_20 (arithmeticRoth_49 (kappa40 A)) :=
  oneLePowExfalso (computableCondition_136 hS) hZImpl h2

theorem computableCondition_50 {A : ℕ → ℕ → ℕ → ℕ} (hS : ComputableCondition_6 A)
    (hZImpl : UnivGcdCondition_7) (h2 : UnivGcdCondition_6) : ComputableCondition_31 :=
  fun n => ⟨_, computableCondition_84 hS hZImpl h2 n⟩

theorem computableCondition_25 (h : ComputableComputableCondition) (hZImpl : UnivGcdCondition_7) (h2 : UnivGcdCondition_6) :
    ComputableComputableCondition_9 := by
  obtain ⟨A, hA, hW⟩ := h
  exact ⟨_, (computableCondition_59 _ (computableCondition_7 A hA)).2, computableCondition_84 hW hZImpl h2⟩

theorem corollariesExp_2 {A : ℕ → ℕ → ℕ → ℕ} (hS : ComputableCondition_6 A)
    (hZImpl : UnivGcdCondition_7) (h2 : UnivGcdCondition_6) (n t : ℕ) (hn : 2 ≤ n) :
    Corollaries.UnivGcdCondition_3 (n + 1) ((n.choose 2 : ℝ) + 1 / ((t : ℝ) + 1)) (Real.exp (kappa40 A n 1 t)) :=
  corollariesExp (computableCondition_136 hS) hZImpl h2 n t hn

theorem arithmeticRoth_122 : CorollariesCondition_264 := maxMaxLt

theorem computableConditionAlgebraMap {A : ℕ → ℕ → ℕ → ℕ} (hS : ComputableCondition_6 A) :
    ComputableCondition_10 (algebraMapInProof_16 (kappa40 A) arithmeticRoth_27) :=
  algebraMapInProof_57 (mulEqZeroAbsurd (computableCondition_136 hS)
      cardCondition_49 addDivDivLeDivOfNonnegRight_2) finrankCastPos_3
    evalCoeffInProof consInProof_5 sqrtSqrtNonneg unfoldLogNonneg

theorem computableCondition_66 {A : ℕ → ℕ → ℕ → ℕ} (hS : ComputableCondition_6 A) : ComputableCondition_71 :=
  fun n e d => ⟨_, computableConditionAlgebraMap hS n e d⟩

private theorem powEqRec_2 (x m : ℕ) :
    x ^ m = Nat.rec (motive := fun _ => ℕ) 1 (fun _ acc => acc * x) m := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, ih]

private theorem computableGt_7 {α : Type} [Primcodable α] {f g : α → ℕ} (hf : Computable f)
    (hg : Computable g) : Computable fun a => f a ^ g a := by
  have hstepImpl : Computable fun x : α × ℕ × ℕ => x.2.2 * f x.1 :=
    Primrec.nat_mul.to_comp.comp (Computable.snd.comp Computable.snd) (hf.comp Computable.fst)
  exact (Computable.nat_rec hg (Computable.const 1) hstepImpl.to₂).of_eq fun a => (powEqRec_2 (f a) (g a)).symm

theorem computableInProof_12 : Computable arithmeticRoth_27 := by
  have h6Impl : Computable fun d : ℕ => 6 ^ d := computableGt_7 (Computable.const 6) Computable.id
  have hb : Computable fun d : ℕ => 2 * 6 ^ d + 1 :=
    Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp (Computable.const 2) h6Impl) (Computable.const 1)
  have hp : Computable fun d : ℕ => (2 * 6 ^ d + 1) ^ (d + 1) := computableGt_7 hb Primrec.succ.to_comp
  have hc : Computable arithmeticRoth_76 :=
    (Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp Computable.id hp) (Computable.const 1)).of_eq
      fun d => rfl
  exact (Primrec.nat_mul.to_comp.comp (Primrec.nat_mul.to_comp.comp (Computable.const 2) Computable.id) hc).of_eq
    fun d => rfl

theorem computableConditionComputable (h : ComputableComputableCondition) : ComputableComputableCondition_7 := by
  obtain ⟨A, hA, hW⟩ := h
  exact ⟨_, algebraMapComputable _ arithmeticRoth_27 (computableCondition_7 A hA) computableInProof_12,
    computableConditionAlgebraMap hW⟩

theorem computableCondition_55 {A : ℕ → ℕ → ℕ → ℕ} (hS : ComputableCondition_6 A) :
    ComputableCondition_45 (arithmeticRoth_68 (kappa40 A)) :=
  keyLog (computableCondition_136 hS) finrankFinrankPos_16 unfoldLogNonneg

theorem computableCondition_47 {A : ℕ → ℕ → ℕ → ℕ} (hS : ComputableCondition_6 A) : ComputableCondition_64 :=
  fun n d t hn => ⟨_, computableCondition_55 hS n d t hn⟩

theorem computableCondition_40 (h : ComputableComputableCondition) : ComputableComputableCondition_8 := by
  obtain ⟨A, hA, hW⟩ := h
  exact primrecNatAdd_3 ⟨_, computableCondition_7 A hA, computableCondition_136 hW⟩
    finrankFinrankPos_16 unfoldLogNonneg

end Arithmetic.Roth.Subspace
