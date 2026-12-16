module
public import P.Framework.GaussianModelRealization.TaggedFunctionalRealization.MonoLevel
public import P.Framework.GaussianModelRealization.TaggedFunctionalRealization.Shift

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace ArithmeticProofFramework
universe u
open SubmoduleSystem SubmoduleSystem.Sub GenDirectSumSubmodulesMatrixSubCases

namespace SubmoduleSystem.Sub
variable {R : Type} [CommRing R] {M : SubmoduleSystem.{u} R} {ρ κ κ' : Type} [Fintype ρ] [Fintype κ] [Fintype κ']

theorem matrixIdentity_734 (v : Matrix ρ κ R) (v' : Matrix ρ κ' R) (U : κ → M.Sub Unit)
    (U' : κ' → M.Sub Unit) :
    isUnitGtElim (Matrix.fromCols v v') (Sum.elim U U') = isUnitGtElim v U ⊔ isUnitGtElim v' U' := by
  simp only [isUnitGtElim, ← Finset.univ_disjSum_univ, Finset.sup_disjSum]
  rfl

theorem subGt_17 (v : Matrix ρ κ R) (U U' : κ → M.Sub Unit) :
    isUnitGtElim v (fun i => U i ⊔ U' i) = isUnitGtElim v U ⊔ isUnitGtElim v U' := by
  simp only [isUnitGtElim, columnImage, subDirectSumSubmodules]
  rw [← Finset.sup_sup]
  rfl

theorem productSubmodulesUniqueGt {v : Matrix ρ κ R} (h : ValuationSubringFintyCondition v) (V : M.Sub Unit) : isUnitGtElim v (fun _ => V) =
    V.pow ρ := by
  have e : Sub.pi (fun _ : κ => V) = V.pow (Unit × κ) := aEqB fun x => by
    rw [submoduleSystemIff, aevalMemSubmodule_3, Prod.forall]
    exact ⟨fun hx _ j => hx j, fun hx j => hx () j⟩
  obtain ⟨s, hs⟩ := h
  rw [subIdentity_17, e]
  refine matrixIffEq ⟨fun q j => s q.2 j, fun j j' => ?_⟩ V
  simp [← hs j j', Fintype.sum_prod_type, HMul.hMul, dotProduct]

private theorem supLeMatrixLe (v : Matrix ρ κ R) (V : M.Sub Unit) : isUnitGtElim v (fun _ => V) ≤ V.pow ρ :=
  Finset.sup_le fun i _ => by
    have h := arithmeticActionSumMemLe (M := M) (Matrix.of fun j (_ : Unit) => v j i) V
    rwa [nIdentity] at h

private theorem elimIdentity_100 {α β γ δ : Type} (f : γ → δ) (g : α → γ) (h : β → γ) :
    (fun i => f (Sum.elim g h i)) = Sum.elim (fun i => f (g i)) fun i => f (h i) := by
  funext i
  cases i <;> rfl

private theorem matrixInProof_935 [DecidableEq ρ] : ValuationSubringFintyCondition (1 : Matrix ρ ρ R) :=
  ⟨1, fun j j' => by by_cases h : j = j' <;> simp [h]⟩
end SubmoduleSystem.Sub

namespace PreorderMonotoneMonotoneShiftData
variable {T : Type} [Preorder T] {τ : PreorderMonotoneMonotoneShiftData T}

def ofRealNeTop (τ : PreorderMonotoneMonotoneShiftData T) (ϑ : ℝ) (p : T × ℝ) : T × ℝ := (τ.sh ϑ p.1, p.2 - ϑ)

namespace SubMonoMonotoneShiftData
variable (R : τ.SubMonoMonotoneShiftData) {ρ κ : Type} [Fintype ρ] [Fintype κ]

def idealMvPowerSeries (φ : ℝ) : R.N.toSubmoduleSystem.Sub Unit := R.U (τ.sh (-φ) τ.o)
def subInProof_2 (p : T × ℝ) : R.N.toSubmoduleSystem.Sub Unit := R.U p.1 ⊔ R.idealMvPowerSeries p.2

theorem addIdentity_563 (ϑ sumSubtypeAddSumSubtype : ℝ) (l : T) : R.U (τ.sh sumSubtypeAddSumSubtype (τ.sh ϑ l)) = R.U (τ.sh (ϑ + sumSubtypeAddSumSubtype) l) :=
  le_antisymm (R.mono (τ.addBound_27 ϑ sumSubtypeAddSumSubtype l).1) (R.mono (τ.addBound_27 ϑ sumSubtypeAddSumSubtype l).2)

theorem leAntisymmMonoEq_3 (l : T) : R.U (τ.sh 0 l) = R.U l :=
  le_antisymm (R.mono (τ.lBound l)) (R.mono (τ.lBound_2 0 le_rfl l))

theorem subIdentity_124 (φ ϑ : ℝ) : R.idealMvPowerSeries (φ - ϑ) = R.U (τ.sh ϑ (τ.sh (-φ) τ.o)) := by
  rw [R.addIdentity_563, neg_add_eq_sub, ← neg_sub φ ϑ]; rfl

theorem antitoneInProof_14 : Antitone R.idealMvPowerSeries := fun φ φ' h => by
  rw [← sub_sub_cancel φ' φ, R.subIdentity_124]
  exact R.mono (τ.lBound_2 _ (sub_nonneg.2 h) _)

theorem subIdentity_85 (ϑ : ℝ) (p : T × ℝ) : R.subInProof_2 (τ.ofRealNeTop ϑ p) =
    R.U (τ.sh ϑ p.1) ⊔ R.idealMvPowerSeries (p.2 - ϑ) := rfl

theorem zeroSubNegNegEq (ϑ : ℝ) : R.subInProof_2 (τ.ofRealNeTop ϑ (τ.o, 0)) = R.idealMvPowerSeries (-ϑ) := by
  simp [subInProof_2, ofRealNeTop, idealMvPowerSeries]

theorem negZeroSupIdemEq : R.subInProof_2 (τ.o, 0) = R.idealMvPowerSeries 0 := by
  simp [subInProof_2, idealMvPowerSeries, leAntisymmMonoEq_3]

theorem relEqENNReal_4 {φ φ' : ℝ} (h : φ ≤ φ') (v : Matrix ρ κ ℤ) (l : κ → T) :
    R.N.rel (isUnitGtElim v (fun i => R.U (l i)) ⊔ (R.idealMvPowerSeries φ).pow ρ) ((R.idealMvPowerSeries φ').pow ρ) =
      ENNReal.ofReal (τ.r φ v l + Fintype.card ρ * (φ' - φ)) := by
  classical
  have hvImpl := R.value φ' (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) (Sum.elim l fun _ => τ.sh (-φ) τ.o)
  rwa [τ.matrixEqCard_3 φ φ' h v l, elimIdentity_100, matrixIdentity_734, productSubmodulesUniqueGt matrixInProof_935] at hvImpl

theorem relEqENNReal_35 {φ φ' : ℝ} (h : φ ≤ φ') :
    R.N.rel ((R.idealMvPowerSeries φ).pow ρ) ((R.idealMvPowerSeries φ').pow ρ) = ENNReal.ofReal (Fintype.card ρ * (φ' - φ)) := by
  have h' := R.relEqENNReal_4 h (0 : Matrix ρ Empty ℤ) Empty.elim
  rwa [τ.valueEqZero_86, zero_add, isUnitGtElim, Finset.univ_eq_empty, Finset.sup_empty, bot_sup_eq] at h'

theorem relEqENNReal_38 {φ φ' : ℝ} (h : φ ≤ φ') : R.N.rel (R.idealMvPowerSeries φ) (R.idealMvPowerSeries φ') = ENNReal.ofReal (φ' - φ) := by
  simpa [nIdentity] using R.relEqENNReal_35 (ρ := Unit) h

theorem relDistinct_25 (φ φ' : ℝ) : R.N.rel (R.idealMvPowerSeries φ) (R.idealMvPowerSeries φ') ≠ ∞ := by
  rcases le_total φ φ' with h | h
  · simp [R.relEqENNReal_38 h]
  · simp [R.N.rel_eq_zero_of_le (R.antitoneInProof_14 h)]

theorem relEqENNReal_9 (φ : ℝ) (l : T) :
    R.N.rel (R.U l) (R.idealMvPowerSeries φ) = ENNReal.ofReal (τ.r φ (fun _ _ : Unit => 1) fun _ => l) := by
  have h := R.value φ (fun _ _ : Unit => (1 : ℤ)) fun _ => l
  have ho : ValuationSubringFintyCondition (fun _ _ : Unit => (1 : ℤ)) := ⟨1, fun _ _ => by
    simp [HMul.hMul, dotProduct]
    rfl⟩
  rwa [productSubmodulesUniqueGt ho, nIdentity, nIdentity] at h

theorem relEqENNReal_46 (ϑ φ : ℝ) (v : Matrix ρ κ ℤ) (a : κ → T × ℝ) :
    R.N.rel (isUnitGtElim v fun i => R.subInProof_2 (τ.ofRealNeTop ϑ (a i))) ((R.idealMvPowerSeries (φ - ϑ)).pow ρ) =
      ENNReal.ofReal (τ.r φ (Matrix.fromCols v v)
          (Sum.elim (fun i => (a i).1) fun i => τ.sh (-(a i).2) τ.o)) := by
  have hvImpl := R.value (φ - ϑ) (Matrix.fromCols v v)
    fun i => τ.sh ϑ (Sum.elim (fun i => (a i).1) (fun i => τ.sh (-(a i).2) τ.o) i)
  rw [τ.subIdentity_32, elimIdentity_100 (fun x => R.U (τ.sh ϑ x)), matrixIdentity_734, ← subGt_17] at hvImpl
  simp only [← R.subIdentity_124] at hvImpl
  exact hvImpl

theorem subBound_48 (ϑ : ℝ) (p : T × ℝ) : ∀ᶠ φ in atTop, R.idealMvPowerSeries (φ - ϑ) ≤ R.subInProof_2 (τ.ofRealNeTop ϑ p) :=
  (eventually_ge_atTop p.2).mono fun _ h => le_sup_of_le_right
      (R.antitoneInProof_14 (sub_le_sub_right h ϑ))

private theorem relEqENNReal_50 (ϑ φ : ℝ) {μ ν : Type} [Fintype μ] [Fintype ν]
    (t : Matrix μ (Unit × ν) ℤ)
    (a : ν → T × ℝ) :
        R.N.rel ((Sub.pi fun j => R.subInProof_2 (τ.ofRealNeTop ϑ (a j))).map t) ((R.idealMvPowerSeries (φ - ϑ)).pow μ) =
      ENNReal.ofReal (τ.r φ (Matrix.fromCols (fun j i => t j ((), i)) fun j i => t j ((), i))
        (Sum.elim (fun i => (a i).1) fun i => τ.sh (-(a i).2) τ.o)) :=
  subIdentity_17 (M := R.N.toSubmoduleSystem) (fun j i => t j ((), i)) _ ▸ R.relEqENNReal_46 ϑ φ _ a

theorem atTopNeRel (e : GenDirectSumSubmodulesMatrixSubCases ℤ (T × ℝ) ρ) : ∃ c : ℝ → ℝ≥0∞, ∀ ϑ, ∀ᶠ φ in atTop, c φ ≠ ∞ ∧
    R.N.rel (e.eval (R.subInProof_2 ∘ τ.ofRealNeTop ϑ)) ((R.idealMvPowerSeries (φ - ϑ)).pow ρ) = c φ := by
  obtain ⟨n, m, a, k, p, hkp, he⟩ := e.subEqSubmoduleSystem
  constructor
  intro ϑ
  filter_upwards [eventually_all.2 fun j => R.subBound_48 ϑ (a j)] with φ hφ
  have hV : (R.idealMvPowerSeries (φ - ϑ)).pow (Unit × Fin n) ≤ Sub.pi fun j => R.subInProof_2 (τ.ofRealNeTop ϑ (a j)) :=
    fun x hx => submoduleSystemIff.2 fun j => hφ j (aevalMemSubmodule_3.1 hx ((), j))
  have h := R.N.relIdentity_34 hkp hV
  rw [relEqENNReal_50 R, relEqENNReal_50 R] at h
  rw [he]
  exact ⟨ENNReal.sub_ne_top ENNReal.ofReal_ne_top,
    ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top (h.trans (add_comm _ _)).symm⟩

theorem relIdentity_90 (ϑ sumSubtypeAddSumSubtype : ℝ) (e e' : GenDirectSumSubmodulesMatrixSubCases ℤ (T × ℝ) ρ) :
    R.N.rel (e.eval (R.subInProof_2 ∘ τ.ofRealNeTop ϑ)) (e'.eval (R.subInProof_2 ∘ τ.ofRealNeTop ϑ)) =
      R.N.rel (e.eval (R.subInProof_2 ∘ τ.ofRealNeTop sumSubtypeAddSumSubtype)) (e'.eval (R.subInProof_2 ∘ τ.ofRealNeTop sumSubtypeAddSumSubtype)) := by
  classical
  obtain ⟨c, hc⟩ := R.atTopNeRel e
  obtain ⟨d, hd⟩ := R.atTopNeRel (.elimFromRows 1 e e')
  have key : ∀ s, ∀ᶠ φ in atTop,
      R.N.rel (e.eval (R.subInProof_2 ∘ τ.ofRealNeTop s)) (e'.eval (R.subInProof_2 ∘ τ.ofRealNeTop s)) = c φ - d φ :=
          fun s => by
    filter_upwards [hc s, hd s, GenDirectSumSubmodulesMatrixSubCases.evalBoundInProof_8 (V := fun φ => R.idealMvPowerSeries (φ - s))
      (U := fun _ => R.subInProof_2 ∘ τ.ofRealNeTop s) (fun p => R.subBound_48 s p) (.elimFromRows 1 e e')]
      with φ hc' hd' hle
    simp only [GenDirectSumSubmodulesMatrixSubCases.eval, comapIffValuation_4] at hd' hle
    have h := R.N.rel_add hle inf_le_left
    rw [hc'.2, hd'.2] at h
    rw [← R.N.rel_inf, ENNReal.eq_sub_of_add_eq hd'.1 h.symm]
  obtain ⟨φ, h, h'⟩ := ((key ϑ).and (key sumSubtypeAddSumSubtype)).exists
  rw [h, h']

theorem subZeroEq (p : T × ℝ) : R.subInProof_2 (τ.ofRealNeTop 0 p) = R.subInProof_2 p := by
  rw [R.subIdentity_85, R.leAntisymmMonoEq_3, sub_zero]
  rfl

def isomRelIdentity : SubIsomFinIsomData R.N (T × ℝ) where
  U := R.subInProof_2
  o := (τ.o, 0)
  σ := τ.ofRealNeTop
  isom s _ _ e e' := by
    simpa only [Function.comp_def, R.subZeroEq] using R.relIdentity_90 s 0 e e'
  hAddIdentity_3 s t p := by
    simp only [subInProof_2, ofRealNeTop, R.addIdentity_563, sub_sub, add_comm t s]
  hEqInProof_4 := R.subZeroEq
  fin p := by
    rw [R.negZeroSupIdemEq, subInProof_2]
    refine ⟨ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨?_, R.relDistinct_25 p.2 0⟩)
      (by simpa only [sup_idem] using R.N.relBound_9 (R.U p.1) (R.idealMvPowerSeries 0) (R.idealMvPowerSeries p.2) (R.idealMvPowerSeries 0)),
      ne_top_of_le_ne_top (R.relDistinct_25 0 p.2) (R.N.relBound _ le_sup_right)⟩
    rw [R.relEqENNReal_9]; exact ENNReal.ofReal_ne_top
  chain s hs p := sup_le_sup (R.mono (τ.lBound_2 s hs p.1)) (R.antitoneInProof_14 (sub_le_self _ hs))
  hRelEqENNReal s hs := by
    rw [R.zeroSubNegNegEq, R.negZeroSupIdemEq, R.relEqENNReal_38 (neg_nonpos.2 hs), zero_sub, neg_neg]

theorem atTopGt_6 (p : T × ℝ) : R.N.CondSuccCondition atTop (fun _ => R.subInProof_2 p) fun φ : ℝ => R.idealMvPowerSeries (-φ) := by
  refine MeasuredSubmoduleSystem.CondSuccCondition.tendstoOfTendstoOfTendstoOfLeOfLe
      (f := fun φ => ENNReal.ofReal (τ.r (-φ) (fun _ _ : Unit => 1) fun _ => p.1)) ?_ ?_
  · simpa [Function.comp_def] using (ENNReal.tendsto_ofReal (τ.tendstoGtAtBot p.1)).comp
      tendsto_neg_atTop_atBot
  · filter_upwards [eventually_ge_atTop (-p.2)] with φ h
    have h' := R.N.relBound_9 (R.U p.1) (R.idealMvPowerSeries (-φ)) (R.idealMvPowerSeries p.2) (R.idealMvPowerSeries (-φ))
    rwa [sup_idem, R.N.rel_eq_zero_of_le (R.antitoneInProof_14 (show -φ ≤ p.2 by linarith)), add_zero, R.relEqENNReal_9] at h'

theorem powDvdIdeal : R.isomRelIdentity.finRelDistinct.lamInProof := by
  refine R.isomRelIdentity.powDvdIdeal (fun p => (R.atTopGt_6 p).mono (.of_forall fun _ => le_rfl)
    (.of_forall fun φ => (R.zeroSubNegNegEq φ).ge)) fun p => MeasuredSubmoduleSystem.CondSuccCondition.lamInProof_2 ?_
  filter_upwards [eventually_ge_atTop p.2] with φ h
  exact (R.zeroSubNegNegEq _).trans_le (le_sup_of_le_right ((neg_neg φ).symm ▸ R.antitoneInProof_14 h))

theorem negNegEq (φ : ℝ) (ρ : Type) [Fintype ρ] : R.isomRelIdentity.finRelDistinct.subInProof_45 φ ρ = (R.idealMvPowerSeries φ).pow ρ := by
  rw [SubIsomFinIsomData.negNegEq]
  exact congrArg _ ((R.zeroSubNegNegEq _).trans (by rw [neg_neg]))

theorem integralIdentityEqCard (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → T) :
    R.isomRelIdentity.finRelDistinct.logIndex (isUnitGtElim v (fun i => R.U (l i)) ⊔ (R.idealMvPowerSeries φ).pow ρ) =
        τ.r φ v l - Fintype.card ρ * φ := by
  classical
  have hO : R.subInProof_2 (τ.sh (-φ) τ.o, φ) = R.idealMvPowerSeries φ := sup_idem _
  have hA : isUnitGtElim v (fun i => R.U (l i)) ⊔ (R.idealMvPowerSeries φ).pow ρ ∈ R.isomRelIdentity.finRelDistinct.L ρ := by
    have e := matrixIdentity_734 (M := R.N.toSubmoduleSystem) v (1 : Matrix ρ ρ ℤ) (fun i => R.U (l i) ⊔ R.idealMvPowerSeries φ)
        fun _ => R.idealMvPowerSeries φ
    rw [productSubmodulesUniqueGt matrixInProof_935, subGt_17, sup_assoc, sup_eq_right.2 (supLeMatrixLe v _)]
        at e
    rw [← e]
    exact R.isomRelIdentity.finRelDistinct.submoduleSystemMembership (matrixFromCols v)
      (Sum.rec (fun i => R.isomRelIdentity.gen.1 (l i, φ)) fun _ => hO ▸ R.isomRelIdentity.gen.1 _)
  have hB : (R.idealMvPowerSeries φ).pow ρ ∈ R.isomRelIdentity.finRelDistinct.L ρ := by
    rw [← R.negNegEq]; exact (R.isomRelIdentity.finRelDistinct.shift (-φ) ρ ⟨_, R.isomRelIdentity.finRelDistinct.pow_mem ρ⟩).2
  have integralClosureAdjoin : R.isomRelIdentity.finRelDistinct.logIndex ((R.idealMvPowerSeries φ).pow ρ) = -φ * Fintype.card ρ := by
    rw [← R.negNegEq, LatticeSystem.subInProof_45, LatticeSystem.integralIdentityIdentity_9, LatticeSystem.integralIdentityEqZero, zero_add]
  have h := LatticeSystem.integralIdentityEqRel ⟨_, hA⟩ ⟨_, hB⟩
  dsimp only at h
  erw [R.relEqENNReal_4 le_rfl, R.N.rel_eq_zero_of_le le_sup_right, sub_self, mul_zero, add_zero,
    ENNReal.toReal_ofReal (τ.valueNonneg_86 φ v l), ENNReal.toReal_zero, integralClosureAdjoin] at h
  linear_combination (norm := ring1!) h
end SubMonoMonotoneShiftData
end PreorderMonotoneMonotoneShiftData

end ArithmeticProofFramework
