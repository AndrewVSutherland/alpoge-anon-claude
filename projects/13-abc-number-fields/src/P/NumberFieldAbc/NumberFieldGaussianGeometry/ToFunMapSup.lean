import P.NumberFieldAbc.NumberFieldGaussianGeometry.NumberFieldBasisFinrankActData
import P.Framework.ArakelovDegreeBounds.FiltrationHeights.SubBound

open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open ArithmeticProofFramework Module

namespace ToRealInvInvNeTopTheory
variable {𝔽 n : Type} [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n] (b : Basis n ℚ 𝔽)
  (M : FiniteMassSubmoduleSystem.{0} ℚ)

def LeftMulMatrixCarrier (_b : Basis n ℚ 𝔽) (M : FiniteMassSubmoduleSystem.{0} ℚ) : Type := n → M.W

instance : AddCommGroup (LeftMulMatrixCarrier b M) := inferInstanceAs (AddCommGroup (n → M.W))
instance : Module ℚ (LeftMulMatrixCarrier b M) := inferInstanceAs (Module ℚ (n → M.W))

def endInProof_14 : 𝔽 →+* Module.End ℚ (LeftMulMatrixCarrier b M) where
  toFun a := arithmeticAction M.W (Algebra.leftMulMatrix b a)
  map_one' := by rw [map_one, arithmeticActionEqLinearMap]; rfl
  map_mul' a c := by rw [map_mul, arithmeticActionIdentity_12]; rfl
  map_zero' := by rw [map_zero, arithmeticActionEqZero_2]; rfl
  map_add' a c := by rw [map_add, arithmeticActionIdentity_26]; rfl

instance : Module 𝔽 (LeftMulMatrixCarrier b M) := Module.compHom _ (endInProof_14 b M)

instance : IsScalarTower ℚ 𝔽 (LeftMulMatrixCarrier b M) :=
  ⟨fun q a w => by
    change (arithmeticAction M.W (Algebra.leftMulMatrix b (q • a))) w =
        q • (arithmeticAction M.W (Algebra.leftMulMatrix b a)) w
    rw [map_smul, arithmeticActionIdentity_22]
    rfl⟩

variable {ι κ : Type}

def matrixInProof_137 (y : ι → LeftMulMatrixCarrier b M) : ι × n → M.W := fun p => y p.1 p.2

def leftMulMatrixInProof (x : ι × n → M.W) : ι → LeftMulMatrixCarrier b M := fun i k => x (i, k)

def toFunMapAdd_9 (ι : Type) : (ι × n → M.W) →ₗ[ℚ] (ι → LeftMulMatrixCarrier b M) where
  toFun := leftMulMatrixInProof b M
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def submoduleInProof_197 (A : Submodule 𝔽 (ι → LeftMulMatrixCarrier b M)) : Submodule ℚ (ι × n → M.W) :=
  (A.restrictScalars ℚ).comap (toFunMapAdd_9 b M ι)

theorem submoduleIff_27 {A : Submodule 𝔽 (ι → LeftMulMatrixCarrier b M)} {x : ι × n → M.W} :
    x ∈ submoduleInProof_197 b M A ↔ leftMulMatrixInProof b M x ∈ A := Iff.rfl

theorem matrixEqArithmeticAction_3 [Fintype ι] (t : Matrix κ ι 𝔽) (y : ι → LeftMulMatrixCarrier b M) :
    matrixInProof_137 b M (arithmeticAction (LeftMulMatrixCarrier b M) t y) = arithmeticAction M.W (funcGtCardIdentity b t) (matrixInProof_137 b M y) := by
  funext p
  calc matrixInProof_137 b M (arithmeticAction (LeftMulMatrixCarrier b M) t y) p
      = Pi.evalAddMonoidHom (fun _ : n => M.W) p.2 (∑ i, t p.1 i • y i : LeftMulMatrixCarrier b M) := rfl
    _ = ∑ i, ∑ l, funcGtCardIdentity b t p (i, l) • matrixInProof_137 b M y (i, l) :=
      (map_sum (Pi.evalAddMonoidHom (fun _ : n => M.W) p.2)
          (fun i => (t p.1 i • y i : LeftMulMatrixCarrier b M))
        Finset.univ).trans rfl
    _ = arithmeticAction M.W (funcGtCardIdentity b t) (matrixInProof_137 b M y) p :=
      (Fintype.sum_prod_type fun q : ι × n => funcGtCardIdentity b t p q • matrixInProof_137 b M y q).symm.trans rfl

theorem submoduleIff_19 {A B : Submodule 𝔽 (ι → LeftMulMatrixCarrier b M)} : submoduleInProof_197 b M A ≤ submoduleInProof_197 b M B ↔
    A ≤ B :=
  ⟨fun h y hy => @h (matrixInProof_137 b M y) hy, fun h _ hx => h hx⟩

theorem botIdentity_14 : submoduleInProof_197 b M (⊥ : Submodule 𝔽 (ι → LeftMulMatrixCarrier b M)) = ⊥ := by
  ext x
  rw [submoduleIff_27, Submodule.mem_bot, Submodule.mem_bot]
  refine ⟨fun h => funext fun p => congrFun (congrFun h p.1) p.2, ?_⟩
  rintro rfl
  rfl

theorem topIdentity_16 : submoduleInProof_197 b M (⊤ : Submodule 𝔽 (ι → LeftMulMatrixCarrier b M)) = ⊤ :=
  eq_top_iff.2 fun _ _ => Submodule.mem_top

theorem submoduleIdentity_33 (A B : Submodule 𝔽 (ι → LeftMulMatrixCarrier b M)) :
    submoduleInProof_197 b M (A ⊓ B) = submoduleInProof_197 b M A ⊓ submoduleInProof_197 b M B := by
  ext x
  exact Iff.rfl

theorem submoduleIdentity_39 (A B : Submodule 𝔽 (ι → LeftMulMatrixCarrier b M)) :
    submoduleInProof_197 b M (A ⊔ B) = submoduleInProof_197 b M A ⊔ submoduleInProof_197 b M B := by
  ext x
  rw [submoduleIff_27, Submodule.mem_sup, Submodule.mem_sup]
  constructor
  · rintro ⟨y, hy, z, hz, e⟩
    exact ⟨matrixInProof_137 b M y, hy, matrixInProof_137 b M z, hz, congrArg (matrixInProof_137 b M) e⟩
  · rintro ⟨u, hu, v, hvImpl, rfl⟩
    exact ⟨leftMulMatrixInProof b M u, hu, leftMulMatrixInProof b M v, hvImpl, rfl⟩

theorem submoduleIdentity_43 [Fintype ι] [Fintype κ] (t : Matrix κ ι 𝔽)
    (A : Submodule 𝔽 (ι → LeftMulMatrixCarrier b M)) :
    submoduleInProof_197 b M (A.map (arithmeticAction (LeftMulMatrixCarrier b M) t)) =
        (submoduleInProof_197 b M A).map (arithmeticAction M.W (funcGtCardIdentity b t)) := by
  ext x
  constructor
  · rintro ⟨y, hy, e⟩
    refine ⟨matrixInProof_137 b M y, hy, ?_⟩
    rw [← matrixEqArithmeticAction_3, e]
    rfl
  · rintro ⟨z, hz, rfl⟩
    exact ⟨leftMulMatrixInProof b M z, hz, congrArg (leftMulMatrixInProof b M) (matrixEqArithmeticAction_3 b M t (leftMulMatrixInProof b M z))⟩

theorem submoduleIdentity_38 [Fintype ι] [Fintype κ] (t : Matrix κ ι 𝔽)
    (B : Submodule 𝔽 (κ → LeftMulMatrixCarrier b M)) :
    submoduleInProof_197 b M (B.comap (arithmeticAction (LeftMulMatrixCarrier b M) t)) =
        (submoduleInProof_197 b M B).comap (arithmeticAction M.W (funcGtCardIdentity b t)) := by
  ext x
  have e := congrArg (leftMulMatrixInProof b M) (matrixEqArithmeticAction_3 b M t (leftMulMatrixInProof b M x))
  exact iff_of_eq (congrArg (· ∈ B) e)

def submoduleInProof_455 [Fintype ι] [DecidableEq ι] (S : Submodule ℚ (ι × n → M.W))
    (hS : ∀ a : 𝔽, S.map (arithmeticAction M.W (funcGtCardIdentity b (a • (1 : Matrix ι ι 𝔽)))) ≤ S) :
    Submodule 𝔽 (ι → LeftMulMatrixCarrier b M) where
  carrier := {y | matrixInProof_137 b M y ∈ S}
  add_mem' hy hz := S.add_mem hy hz
  zero_mem' := S.zero_mem
  smul_mem' a y hy := by
    have h := hS a ⟨_, hy, rfl⟩
    rw [← matrixEqArithmeticAction_3, actIdentity, arithmeticActionEqEval] at h
    exact h

theorem submoduleEqS_3 [Fintype ι] [DecidableEq ι] (S : Submodule ℚ (ι × n → M.W))
    (hS : ∀ a : 𝔽, S.map (arithmeticAction M.W (funcGtCardIdentity b (a • (1 : Matrix ι ι 𝔽)))) ≤ S) :
        submoduleInProof_197 b M (submoduleInProof_455 b M S hS) = S := by
  ext x
  exact Iff.rfl

theorem rangeGt : SubmoduleBotMemInfMemBotMemData 𝔽 (LeftMulMatrixCarrier b M) fun ι => {A | submoduleInProof_197 b M A ∈ M.D (ι × n)} where
  bot_mem ι _ := by
    change submoduleInProof_197 b M ⊥ ∈ M.D (ι × n)
    rw [botIdentity_14]
    exact M.bot_mem _
  inf_mem hA hB := by
    change submoduleInProof_197 b M _ ∈ M.D _
    rw [submoduleIdentity_33]
    exact M.inf_mem hA hB
  sup_mem hA hB := by
    change submoduleInProof_197 b M _ ∈ M.D _
    rw [submoduleIdentity_39]
    exact M.sup_mem hA hB
  map_mem t _ hA := by
    change submoduleInProof_197 b M _ ∈ M.D _
    rw [submoduleIdentity_43]
    exact M.map_mem _ hA
  aMemComap t _ hB := by
    change submoduleInProof_197 b M _ ∈ M.D _
    rw [submoduleIdentity_38]
    exact M.comap_mem _ hB

def submoduleSystem_9 : SubmoduleSystem.{0} 𝔽 := SubmoduleSystem.subringLinearMap (LeftMulMatrixCarrier b M) (fun ι => {A | submoduleInProof_197 b M A ∈ M.D (ι × n)})
    (rangeGt b M)

def subInProof_151 (A : (submoduleSystem_9 b M).Sub ι) : M.Sub (ι × n) := ⟨submoduleInProof_197 b M A.1, A.2⟩

variable [Fintype ι] [Fintype κ]

theorem iffSubmoduleIff_2 {A B : (submoduleSystem_9 b M).Sub ι} : subInProof_151 b M A ≤ subInProof_151 b M B ↔
    A ≤ B :=
  submoduleIff_19 b M

theorem monotoneInProof_47 : Monotone (subInProof_151 b M (ι := ι)) :=
  fun _ _ h => (iffSubmoduleIff_2 b M).2 h

theorem subtypeSubmoduleIdentityEq_7 (A B : (submoduleSystem_9 b M).Sub ι) :
    subInProof_151 b M (A ⊔ B) = subInProof_151 b M A ⊔ subInProof_151 b M B :=
        Subtype.ext (submoduleIdentity_39 b M A.1 B.1)

theorem subtypeSubmoduleIdentityEq_8 (A B : (submoduleSystem_9 b M).Sub ι) :
    subInProof_151 b M (A ⊓ B) = subInProof_151 b M A ⊓ subInProof_151 b M B :=
        Subtype.ext (submoduleIdentity_33 b M A.1 B.1)

theorem submoduleSystemEqBot_4 : subInProof_151 b M (⊥ : (submoduleSystem_9 b M).Sub ι) = ⊥ :=
  Subtype.ext (botIdentity_14 b M)

theorem submoduleSystemEqTop_2 : subInProof_151 b M (⊤ : (submoduleSystem_9 b M).Sub ι) = ⊤ :=
  Subtype.ext (topIdentity_16 b M)

theorem subtypeSubmoduleIdentityEq_6 (t : Matrix κ ι 𝔽) (A : (submoduleSystem_9 b M).Sub ι) :
    subInProof_151 b M (A.map t) = (subInProof_151 b M A).map (funcGtCardIdentity b t) :=
        Subtype.ext (submoduleIdentity_43 b M t A.1)

theorem comapSubmoduleIdentity_73 (t : Matrix κ ι 𝔽) (B : (submoduleSystem_9 b M).Sub κ) :
    subInProof_151 b M (B.comap t) = (subInProof_151 b M B).comap (funcGtCardIdentity b t) :=
        Subtype.ext (submoduleIdentity_38 b M t B.1)

theorem submoduleBound_55 [DecidableEq ι] (A : Submodule 𝔽 (ι → LeftMulMatrixCarrier b M)) (a : 𝔽) :
    (submoduleInProof_197 b M A).map (arithmeticAction M.W (funcGtCardIdentity b (a • (1 : Matrix ι ι 𝔽)))) ≤ submoduleInProof_197 b M A := by
  rw [← submoduleIdentity_43]
  refine (submoduleIff_19 b M).2 ?_
  rintro _ ⟨y, hy, rfl⟩
  rw [actIdentity, arithmeticActionEqEval]
  exact A.smul_mem a hy

theorem matrixBound_203 [DecidableEq ι] (A : (submoduleSystem_9 b M).Sub ι) (a : 𝔽) :
    (subInProof_151 b M A).map (funcGtCardIdentity b (a • (1 : Matrix ι ι 𝔽))) ≤ subInProof_151 b M A :=
  submoduleBound_55 b M A.1 a

theorem sIdentity_52 [DecidableEq ι] (S : M.Sub (ι × n))
    (hS : ∀ a : 𝔽, S.map (funcGtCardIdentity b (a • (1 : Matrix ι ι 𝔽))) ≤ S) : ∃ S', subInProof_151 b M S' = S :=
  ⟨⟨submoduleInProof_455 b M S.1 hS, Eq.mpr (congrArg (· ∈ M.D (ι × n)) (submoduleEqS_3 b M S.1 hS)) S.2⟩,
    Subtype.ext (submoduleEqS_3 b M S.1 hS)⟩

theorem bBound_15 {r : Matrix ι ι ℚ} {A : ℕ → M.Sub ι} {B : M.Sub ι}
    (hA : ∀ k, (A k).map r ≤ A k)
    (hB : Tendsto (fun k => M.rel (A k) B + M.rel B (A k)) atTop (𝓝 0)) : B.map r ≤ B := by
  refine M.strict (le_zero_iff.1 (ge_of_tendsto' hB fun k => (M.relBound_2 _ (A k) B).trans ?_))
  rw [add_comm, ← M.toMeasuredSubmoduleSystem.relIdentity (B.map r), M.rel_map]
  exact add_le_add le_rfl (M.toMeasuredSubmoduleSystem.relBound B fun x hx => hA k ⟨x, hx, rfl⟩)

theorem bIdentity_21 {A : ℕ → (submoduleSystem_9 b M).Sub ι} {B : M.Sub (ι × n)}
    (hB : Tendsto (fun k => M.rel (subInProof_151 b M (A k)) B + M.rel B (subInProof_151 b M (A k))) atTop
        (𝓝 0)) :
    ∃ B', subInProof_151 b M B' = B := by
  classical
  exact sIdentity_52 b M B fun a =>
      bBound_15 M (fun k => matrixBound_203 b M (A k) a) hB
variable (n) in
omit [DecidableEq n] in
theorem cardNeZero_10 : (Fintype.card n : ℝ≥0∞)⁻¹ ≠ 0 :=
  ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)

include b in
omit [DecidableEq n] in
theorem cardDistinct_2 : (Fintype.card n : ℝ≥0∞)⁻¹ ≠ ∞ := by
  have := b.index_nonempty
  exact ENNReal.inv_ne_top.2 (by exact_mod_cast Fintype.card_ne_zero)

variable (n) in
omit [DecidableEq n] in
theorem eNNRealMulISupNe {f : ℕ → ℝ≥0∞} (h : (⨆ k, (Fintype.card n : ℝ≥0∞)⁻¹ * f k) ≠ ∞) :
    (⨆ k, f k) ≠ ∞ := by
  rw [← ENNReal.mul_iSup] at h
  exact fun e => h (by rw [e, ENNReal.mul_top (cardNeZero_10 n)])

def cardRel (A B : (submoduleSystem_9 b M).Sub ι) : ℝ≥0∞ :=
  (Fintype.card n : ℝ≥0∞)⁻¹ * M.rel (subInProof_151 b M A) (subInProof_151 b M B)

omit [Fintype ι] [Fintype κ] in
theorem towGt : SubmoduleSystemRelSubRelMapData_2 (submoduleSystem_9 b M) fun A B => cardRel b M A B where
  relEqZero h := by rw [cardRel, M.rel_eq_zero_of_le ((iffSubmoduleIff_2 b M).2 h), mul_zero]
  hRelIdentity A B := by rw [cardRel, cardRel, subtypeSubmoduleIdentityEq_8, M.rel_inf]
  rel_add h h' := by
    rw [cardRel, cardRel, cardRel,
        M.rel_add ((iffSubmoduleIff_2 b M).2 h) ((iffSubmoduleIff_2 b M).2 h'),
      mul_add]
  rel_map t A B := by rw [cardRel, cardRel, subtypeSubmoduleIdentityEq_7, subtypeSubmoduleIdentityEq_6, comapSubmoduleIdentity_73,
                        M.rel_map]

def submoduleSystemCardRel : MeasuredSubmoduleSystem.{0} 𝔽 := MeasuredSubmoduleSystem.subringLinearMap (submoduleSystem_9 b M) (fun A B => cardRel b M A B)
    (towGt b M)

omit [Fintype ι] [Fintype κ] in
theorem strictMulEqZero : StrictSubRelRelMapData_2 (submoduleSystemCardRel b M) where
  strict h := (iffSubmoduleIff_2 b M).1 (M.strict
      ((mul_eq_zero.1 h).resolve_left (cardNeZero_10 n)))
  complete :=
    { up := fun A mono fin => by
        obtain ⟨B, hB0, hB⟩ := M.complete.up (fun k => subInProof_151 b M (A k))
            ((monotoneInProof_47 b M).comp mono)
          (eNNRealMulISupNe n (f := fun k => M.rel (subInProof_151 b M (A k)) (subInProof_151 b M (A 0))) fin)
        obtain ⟨B', rfl⟩ := bIdentity_21 b M (A := A) (B := B)
            (by simpa only [hB0, zero_add] using hB)
        have lim := ENNReal.Tendsto.const_mul hB (Or.inr (cardDistinct_2 b))
        rw [mul_zero] at lim
        exact ⟨B', fun k => (congrArg _ (hB0 k)).trans (mul_zero _), lim⟩
      down := fun A anti fin => by
        obtain ⟨B, hB0, hB⟩ := M.complete.down (fun k => subInProof_151 b M (A k))
          ((monotoneInProof_47 b M).comp_antitone anti)
          (eNNRealMulISupNe n (f := fun k => M.rel (subInProof_151 b M (A 0)) (subInProof_151 b M (A k))) fin)
        obtain ⟨B', rfl⟩ := bIdentity_21 b M (A := A) (B := B)
            (by simpa only [hB0, add_zero] using hB)
        have lim := ENNReal.Tendsto.const_mul hB (Or.inr (cardDistinct_2 b))
        rw [mul_zero] at lim
        exact ⟨B', fun k => (congrArg _ (hB0 k)).trans (mul_zero _), lim⟩ }
  fin := ENNReal.mul_ne_top (cardDistinct_2 b) (FiniteMassSubmoduleSystem.relDistinct _ _)

def leftMulMatrixInProof_2 : FiniteMassSubmoduleSystem.{0} 𝔽 := FiniteMassSubmoduleSystem.subringLinearMap (submoduleSystemCardRel b M) (strictMulEqZero b M)

omit [Fintype κ] in
theorem cardIdentity_110 (S : (leftMulMatrixInProof_2 b M).Sub ι) :
    FiniteMassSubmoduleSystem.rank (subInProof_151 b M S) = Fintype.card n * FiniteMassSubmoduleSystem.rank S := by
  have := b.index_nonempty
  change _ = _ * ((Fintype.card n : ℝ≥0∞)⁻¹ * M.rel (subInProof_151 b M S) (subInProof_151 b M ⊥)).toReal
  rw [submoduleSystemEqBot_4, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ← mul_assoc,
    mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero), one_mul]
  rfl

def toFunMapSup : BasisBoundedLatticeHomSubActData b M (leftMulMatrixInProof_2 b M) where
  e _ _ :=
    { toFun := subInProof_151 b M
      map_sup' := subtypeSubmoduleIdentityEq_7 b M
      map_inf' := subtypeSubmoduleIdentityEq_8 b M
      map_top' := submoduleSystemEqTop_2 b M
      map_bot' := submoduleSystemEqBot_4 b M }
  logLeNatAbs S := cardIdentity_110 b M S
  map t S := subtypeSubmoduleIdentityEq_6 b M t S
  comap t S := comapSubmoduleIdentity_73 b M t S
  gEqInl S hS := sIdentity_52 b M S hS

end ToRealInvInvNeTopTheory

open ToRealInvInvNeTopTheory in
theorem basisCondition : BasisCondition :=
  fun _ _ _ _ _ _ b M => ⟨leftMulMatrixInProof_2 b M, ⟨toFunMapSup b M⟩⟩

end Arithmetic.AllDegreesForm
