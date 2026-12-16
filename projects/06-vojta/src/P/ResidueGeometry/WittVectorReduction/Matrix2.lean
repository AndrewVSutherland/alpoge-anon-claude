import P.ResidueGeometry.WittVectorReduction.LamConditionCondition
import P.ResidueGeometry.TeichmullerMatrices.RuleEventuallyAll

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData.FramesImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.AllDegreesForm
open ArithmeticProofFramework.PrimePowerModules (SubMatrixLowRelEqCases CondSuccCondition isHomogeneousInProof)

namespace SubmoduleZModCondition_22

variable {p : ℕ} [Fact p.Prime]

theorem distIdentity_101 {L : Type*} [CompleteRankLattice L] (e : ArithmeticProofFramework.PrimePowerModules.subgroupInProof_17 L) (x y : L2Filtration L) :
    dist (e • x) (e • y) = dist x y :=
  L2Filtration.distIdentity_50 _ _ _ (ArithmeticProofFramework.PrimePowerModules.subgroupInProof_17.matrixIdentity_9 e x y)

def matrixInProof_420 {A B : Type} [DecidableEq A] [DecidableEq B] (b : B) (l : A) (d : ℤ) : Matrix Unit (A ⊕ B) ℤ :=
  Matrix.of fun _ x => (Pi.single (Sum.inr b) 1 : A ⊕ B → ℤ) x + d * (Pi.single (Sum.inl l) 1 : A ⊕ B → ℤ) x

theorem matrixEqInr_3 {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] {q : ℕ} (b : B) (l : A) (d : ℤ)
    (Y : A ⊕ B → ZMod q) (u : Unit) :
    ∑ x, ((matrixInProof_420 b l d u x : ℤ) : ZMod q) * Y x = Y (Sum.inr b) + d * Y (Sum.inl l) := by
  simp [matrixInProof_420, add_mul, Finset.sum_add_distrib, Pi.single_apply]

theorem inrGt_11 {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] {q : ℕ} [NeZero q]
    {Y : A ⊕ B → MixedSampleSpace → ZMod q} (hY : IsUniformLocal fun ω α => Y α ω) (b : B) (l : A) (d : ℤ) :
    IsUniformLocal fun ω => Y (Sum.inr b) ω + d * Y (Sum.inl l) ω := by
  let f : (A ⊕ B → ZMod q) →+ ZMod q :=
    { toFun := fun g => g (Sum.inr b) + d * g (Sum.inl l), map_zero' := by simp,
      map_add' := fun _ _ => by simp only [Pi.add_apply]; ring }
  have hf : Function.Surjective f := fun x => ⟨Pi.single (Sum.inr b) x, by simp [f]⟩
  exact hY.comp (ResidueGeometry.cardEqFintypeCardCardSubtype f hf)

theorem zModToFunGt_5 {q : ℕ} [NeZero q] {E : MixedSampleSpace → ZMod q} (hE : IsUniformLocal E) : IsUniformLocal fun ω (_ : Unit) => E ω := by
  let f : ZMod q →+ (Unit → ZMod q) :=
    { toFun := fun x _ => x, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := fun g => ⟨g (), funext fun _ => rfl⟩
  exact hE.comp (ResidueGeometry.cardEqFintypeCardCardSubtype f hf)

theorem matrixGt_28 {C : Type} (w : Matrix Unit C (WittVectorSubfieldCarrier p)) (x : C) (h : (w () x).coeff 0 ≠ 0) : OrthonormalCondition w := by
  refine linearIndependent_unique_iff.2 fun e => h ?_
  exact congrFun e x

theorem inrIdentity_30 {W : ResidueGeometry.ResidueGaussianGeometry p} [NeZero p] {n : ℕ} {ζ : BotStepLinesCases W n} {ξ : SubmoduleZModCarrier W n} {κ : ℝ}
    (rule : BaseSubmoduleZModBotData ζ ξ κ) {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {Y : A ⊕ B → MixedSampleSpace → ZMod (p ^ n)} (hY : IsUniformLocal fun ω α => Y α ω) (b : B) (l : A) (d : ℤ) (a : Unit × Fin n → ℝ≥0) :
    ξ Y ((matrixInProof_420 b l d).map (Int.cast : ℤ → WittVectorSubfieldCarrier p)) a =
      ζ (fun _ : Unit => fun ω => Y (Sum.inr b) ω + d * Y (Sum.inl l) ω) a := by
  have hU := zModToFunGt_5 (inrGt_11 hY b l d)
  have e : (fun (u : Unit) ω => ∑ x, ((matrixInProof_420 b l d u x : ℤ) : ZMod (p ^ n)) * Y x ω) =
      fun _ ω => Y (Sum.inr b) ω + d * Y (Sum.inl l) ω :=
    funext fun u => funext fun ω => matrixEqInr_3 b l d (fun x => Y x ω) u
  have pull := rule.pull Y (matrixInProof_420 b l d) (1 : Matrix Unit Unit (WittVectorSubfieldCarrier p)) a hY
    (by simpa only [matrixEqInr_3] using hU)
    (matrixGt_28 _ () (by simp))
  rw [e, Matrix.one_mul, rule.base _ a hU] at pull
  exact pull.symm

theorem subLeLog_6 {q : ℕ} {U X X' : MixedSampleSpace → ZMod q} (hX : ResidueGeometry.Loc X) (hX' : ResidueGeometry.Loc X') (d : ℤ) :
    ResidueGeometry.H (fun ω => (U ω + d * X ω) - (U ω + d * X' ω)) ≤ ResidueGeometry.H fun ω => X ω - X' ω := by
  have e : (fun ω => (U ω + d * X ω) - (U ω + d * X' ω)) = fun ω => (d : ZMod q) * (X ω - X' ω) :=
    funext fun ω => by ring
  rw [e]
  exact ResidueGeometry.logIdentityCardBoundLe ((hX.evalEqZero hX').rootSharpMordellConjecture fun ω ω' h => congrArg (fun x => x.1 - x.2) h)
    fun ω ω' h => congrArg (fun x => (d : ZMod q) * x) h

theorem singleLeMul_2 {W : ResidueGeometry.ResidueGaussianGeometry p} [NeZero p] {n : ℕ} {ζ : BotStepLinesCases W n} {ξ : SubmoduleZModCarrier W n} {κ κ₁ : ℝ}
    {l : ℝ≥0} (rule : BaseSubmoduleZModBotData ζ ξ κ) (hz : SubmoduleZModSmulOnePointData ζ κ κ₁ l) {A B : Type} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] {Z Z' : A → MixedSampleSpace → ZMod (p ^ n)} {V : B → MixedSampleSpace → ZMod (p ^ n)}
    (hY : IsUniformLocal fun ω α => Sum.elim Z V α ω) (hY' : IsUniformLocal fun ω α => Sum.elim Z' V α ω) (b : B) (k : A) (d : ℤ)
    (j : Fin n) :
    dist (ξ (Sum.elim Z V) ((matrixInProof_420 b k d).map (Int.cast : ℤ → WittVectorSubfieldCarrier p)) (Pi.single ((), j) 1))
        (ξ (Sum.elim Z' V) ((matrixInProof_420 b k d).map (Int.cast : ℤ → WittVectorSubfieldCarrier p)) (Pi.single ((), j) 1)) ≤
      4 * l * √(ResidueGeometry.H fun ω => Z k ω - Z' k ω) := by
  rw [inrIdentity_30 rule hY, inrIdentity_30 rule hY']
  refine (hz.mod _ _ _ (inrGt_11 hY b k d) (inrGt_11 hY' b k d)).trans ?_
  have hZImpl : ResidueGeometry.Loc fun ω => Z k ω := hY.1.rootSharpMordellConjecture fun ω ω' e => congrFun e (Sum.inl k)
  have hZ' : ResidueGeometry.Loc fun ω => Z' k ω := hY'.1.rootSharpMordellConjecture fun ω ω' e => congrFun e (Sum.inl k)
  have hH := subLeLog_6 (U := V b) hZImpl hZ' d
  have hs : ∑ i, (Pi.single ((), j) 1 : Unit × Fin n → ℝ≥0) ((), i) = 1 := by simp [Pi.single_apply]
  simp only [Sum.elim_inr, Sum.elim_inl, hs, NNReal.coe_one, mul_one]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hH) (by positivity)

theorem matrixSubfield_2 {A B : Type} [DecidableEq A] [DecidableEq B] (b : B) (k : A) (c : ℕ) :
    matrixInProof_184 b k c (0 : ResidueGeometry.PrimeFieldClosure p) = (matrixInProof_420 b k 0).map (Int.cast : ℤ → WittVectorSubfieldCarrier p) := by
  ext u x
  rcases x with x | x <;> simp [matrixInProof_184, matrixInProof_420, Pi.single_apply]

theorem inrMatrix {A B : Type} [DecidableEq A] [DecidableEq B] (b : B) (k : A) (c : ℕ)
    (t : (ResidueGeometry.PrimeFieldClosure p)ˣ) :
    matrixInProof_90 (Sum.inr b) t (matrixInProof_184 b k c (t : ResidueGeometry.PrimeFieldClosure p)) = Matrix.of fun u x =>
      WittVector.teichmuller p (t : ResidueGeometry.PrimeFieldClosure p) * (matrixInProof_420 b k ((p : ℤ) ^ c)).map (Int.cast : ℤ → WittVectorSubfieldCarrier p) u x := by
  ext u x
  rcases x with x | x <;> simp [matrixInProof_184, matrixInProof_420, matrixInProof_90, Pi.single_apply] <;> split_ifs <;> simp [mul_comm]

end SubmoduleZModCondition_22

open SubmoduleZModCondition_22 SubfieldMatrixCondition in
theorem ruleHY : SubmoduleZModCondition_22 := by
  intro hNlt p _ _ W n ζ ξ κ _ _ _ _ rule κ₁ l hz A B _ _ _ _ Z Z' V hY hY' hdescInProof b k c t j
  by_cases ht : t = 0
  · subst ht
    rw [matrixSubfield_2]
    exact singleLeMul_2 rule hz hY hY' b k 0 j
  set submoduleInProof_36 : (ResidueGeometry.PrimeFieldClosure p)ˣ := Units.mk0 t ht
  set r := (matrixInProof_420 b k ((p : ℤ) ^ c)).map (Int.cast : ℤ → WittVectorSubfieldCarrier p)
  set a : Unit × Fin n → ℝ≥0 := Pi.single ((), j) 1
  obtain ⟨N, hN, hN'⟩ := hdescInProof b
  have coreInProof_95 : OrthonormalCondition (matrixInProof_184 b k c t) := matrixGt_28 _ (Sum.inr b) (by simp [matrixInProof_184])
  have mulLeAdd : OrthonormalCondition r := matrixGt_28 _ (Sum.inr b) (by simp [r, matrixInProof_420])
  have hu : ∀ _ : Unit, IsUnit (WittVector.teichmuller p t) := fun _ => submoduleInProof_36.isUnit.map (WittVector.teichmuller p)
  have scale : ∀ {Y : A ⊕ B → MixedSampleSpace → ZMod (p ^ n)}, (IsUniformLocal fun ω α => Y α ω) →
      ξ Y (matrixInProof_90 (Sum.inr b) submoduleInProof_36 (matrixInProof_184 b k c t)) a = ξ Y r a := fun hY => by
    rw [show t = (submoduleInProof_36 : ResidueGeometry.PrimeFieldClosure p) from rfl, inrMatrix]
    exact rule.unit _ _ _ _ hY mulLeAdd hu
  set T := fun D => ArithmeticProofFramework.PrimePowerModules.subgroupSub (N.tor p D (adjoinRoot D submoduleInProof_36))
  have tendstoGtEval : ∀ {Y : A ⊕ B → MixedSampleSpace → ZMod (p ^ n)}, (IsUniformLocal fun ω α => Y α ω) →
      MatrixSubfieldCondition ζ ξ Y (Sum.inr b) N →
        ∃ e : ℝ, ∀ᶠ D in atTop, CondSuccCondition (T D • ξ Y (matrixInProof_184 b k c t) a) (ξ Y r a) (e / (p : ℝ) ^ D) :=
    fun hY hN => by
      rw [← scale hY]
      exact hN.2 (matrixInProof_184 b k c t) a submoduleInProof_36 coreInProof_95
  obtain ⟨c₁, h₁⟩ := tendstoGtEval hY hN
  obtain ⟨c₂, h₂⟩ := tendstoGtEval hY' hN'
  have hDistIdentity_18 : ∀ (y y' : W.M.F) (e : ℝ), 0 ≤ e → CondSuccCondition y y' e → dist y y' ≤ e :=
    fun y y' e he h => (hNlt p W.M fun _ => y).2.2 y y' e W.mass he h
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨D, hPowBound_73, hPowBound_75, hValueNonnegIdentity, hComputable_16⟩ := (h₁.and (h₂.and ((powBoundInProof_241 (p := p) c₁ (half_pos hε)).and
    (powBoundInProof_241 (p := p) c₂ (half_pos hε))))).exists
  have d₁ := hDistIdentity_18 _ _ _ (half_pos hε).le (hPowBound_73.mono hValueNonnegIdentity)
  have d₂ := hDistIdentity_18 _ _ _ (half_pos hε).le (hPowBound_75.mono hComputable_16)
  have bound := singleLeMul_2 rule hz hY hY' b k ((p : ℤ) ^ c) j
  rw [← distIdentity_101 (T D)]
  rw [dist_comm] at d₂
  linarith [dist_triangle4 (T D • ξ (Sum.elim Z V) (matrixInProof_184 b k c t) a) (ξ (Sum.elim Z V) r a) (ξ (Sum.elim Z' V) r a)
    (T D • ξ (Sum.elim Z' V) (matrixInProof_184 b k c t) a)]

end Arithmetic.AllDegreesForm.ModFibreTransportBotData.FramesImpl
