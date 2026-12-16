module

public import P.PrimeDigitModels.StableGLModPrimePower.ComplAddTsubCancelOfLe

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
export _root_.ArithmeticProofFramework.ResidueGeometry (SubmoduleKeepLocDisjointUnionRight zModZMod spanIdentity_4 conj isRatLeSqrt coneSmul)
export _root_.ArithmeticProofFramework.ResidueGeometry (distLeTendsto eqvInProof_6)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.SmulBoxSpanDisjointUnionRightData
export _root_.ArithmeticProofFramework.ResidueGeometry.SmulBoxSpanDisjointUnionRightData (spanInProof)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.SmulBoxSpanDisjointUnionRightData
namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.IsDenseEqvTheory_2
open _root_.ArithmeticProofFramework _root_.ArithmeticProofFramework.ResidueGeometry

open RadialMetricAction IsCompleteCAT0

section Seq

variable {Γ : Type} [Fintype Γ]

def SubmoduleSubmoduleIndepCondition (E : ℕ → MixedSampleSpace → Γ) : Prop :=
  ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (i : σ ↪ ℕ), IsUniformLocal fun ω α => E (i α) ω

variable {E : ℕ → MixedSampleSpace → Γ} (hE : SubmoduleSubmoduleIndepCondition E)

include hE

theorem SubmoduleSubmoduleIndepCondition.evalEqZero {a b : ℕ} (h : a ≠ b) : IsUniformLocal (pairVariables (E a) (E b)) := by
  have inj : Function.Injective ![a, b] := by
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp_all [eq_comm]
  exact submoduleIndep (hE (Fin 2) ⟨_, inj⟩) (piFinTwoEquiv fun _ => _)

theorem SubmoduleSubmoduleIndepCondition.addGt_11 : ∃ g, SubmoduleKeepLocDisjointUnionRight (E 0) (fun i => E (i + 1)) g := by
  have conj : ∀ i : ℕ, ∃ g : mixedRenamingGroup, moveVar g (E 0) = E 0 ∧ moveVar g (E 1) = E (i + 1) := fun i => by
    obtain ⟨g, hg⟩ := conj' (hE.evalEqZero one_ne_zero).1 (hE.evalEqZero i.succ_ne_zero).1 fun c =>
      ((hE.evalEqZero one_ne_zero).2 c).trans ((hE.evalEqZero i.succ_ne_zero).2 c).symm
    exact ⟨g, congrArg (Prod.snd ∘ ·) hg, congrArg (Prod.fst ∘ ·) hg⟩
  choose g hg using conj
  refine ⟨g, ⟨fun i => (hg i).1, fun i => (hg i).2, fun i => ?_⟩⟩
  refine (indepGt_2 (hE (Fin (i + 2)) Fin.valEmbedding) (Fin.last (i + 1))).mono (fun _ _ e => e)
    fun ω ω' e => Prod.ext ?_ (funext fun l => ?_)
  · exact congrFun e ⟨0, fun h => by simp [Fin.ext_iff] at h⟩
  · exact congrFun e ⟨l.succ.castSucc, fun h => by simp [Fin.ext_iff] at h; omega⟩

end Seq

section ModelValuationSubringCondition

variable {K : Type} [Field K] {W : GaussianGeometry K} {Γ : Type} [Fintype Γ] [AddCommGroup Γ]

omit [AddCommGroup Γ] in
theorem SubmoduleSubmoduleIndepCondition.tendstoGtAtTop_56 {E : ℕ → MixedSampleSpace → Γ} (hE : SubmoduleSubmoduleIndepCondition E) {z : (MixedSampleSpace → Γ) → (MixedSampleSpace → Γ) → W.M.F}
    (hz : ∀ (g : mixedRenamingGroup) L L', IsUniformLocal (ResidueGeometry.pairVariables L L') → g • z L L' = z (moveVar g L) (moveVar g L')) :
    Tendsto (grpOver fun i => z (E 0) (E (i + 1))) atTop (𝓝 (projFixedByStabilizer (E 0) (z (E 0) (E 1)))) := by
  have fx : ∀ {a b : ℕ}, a ≠ b → IsFixedByStabilizer (ResidueGeometry.pairVariables (E a) (E b)) (z (E a) (E b)) :=
    fun {a b} hab g hg => by
      rw [hz g _ _ (hE.evalEqZero hab),
        show moveVar g (E a) = E a from funext fun ω => congrArg Prod.fst (congrFun hg ω),
        show moveVar g (E b) = E b from funext fun ω => congrArg Prod.snd (congrFun hg ω)]
  obtain ⟨g, hg⟩ := hE.addGt_11
  refine ((distLeTendsto hg (fx (a := 0) (b := 1) one_ne_zero.symm)).2).congr fun N => unfoldFderivEqEq fun i _ => ?_
  rw [hz (g i) _ _ (hE.evalEqZero (by decide : (0 : ℕ) ≠ 1)), hg.keep i, hg.move i]

def submoduleEqv (c : ℝ≥0) (y : (MixedSampleSpace → Γ) → W.M.F) (L L' : MixedSampleSpace → Γ) : W.M.F :=
  y L' ⊞₂ c • entropyFiltration W fun ω => L ω + L' ω

theorem submoduleEqvIdentity {y : (MixedSampleSpace → Γ) → W.M.F} (hy : Eqv y) (c : ℝ≥0) (g : mixedRenamingGroup) (L L' : MixedSampleSpace → Γ)
    (h : IsUniformLocal (pairVariables L L')) :
    g • submoduleEqv c y L L' = submoduleEqv c y (moveVar g L) (moveVar g L') := by
  rw [submoduleEqv, submoduleEqv, isometrySmulLipschitzWithEq, hy g L' (indepIff.1 h).2.1, smul_comm,
    locIdentity g (show Loc fun ω => L ω + L' ω from h.1.comp fun p => p.1 + p.2)]
  rfl

theorem SubmoduleSubmoduleIndepCondition.tendstoGtSubmoduleEqv {E : ℕ → MixedSampleSpace → Γ} (hE : SubmoduleSubmoduleIndepCondition E) {y : (MixedSampleSpace → Γ) → W.M.F} (hy : Eqv y)
    (c : ℝ≥0) :
    Tendsto (grpOver fun i => submoduleEqv c y (E 0) (E (i + 1))) atTop (𝓝 (shiftProj W c y (E 0))) := by
  convert hE.tendstoGtAtTop_56 (z := submoduleEqv c y) fun g L L' h => submoduleEqvIdentity hy c g L L' h using 2
  exact addIdentity_17 hy c (hE.evalEqZero zero_ne_one)

end ModelValuationSubringCondition

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {n : ℕ}

theorem zModEqZero_3 : digitAt p 0 (0 : ZMod (p ^ (n + 1))) = 0 := by
  simp [digitAt]

theorem zModEqOne_6 : digitAt p 0 (1 : ZMod (p ^ (n + 1))) = 1 := by
  have : Fact (1 < p ^ (n + 1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero _) (Fact.out : p.Prime).one_lt⟩
  simp [digitAt, ZMod.val_one]

def zMod_137 (D : PrimeDigitModel W) (c : ℝ≥0) (β : ℕ → ℝ → ℝ≥0) (L L' : MixedSampleSpace → ZMod (p ^ n)) : W.M.F :=
  zMod_59 D β (zMod_71 p n ∘ L') ⊞₂ zMod_59 D (fun _ _ => c) fun ω => zMod_71 p n (L ω) + zMod_71 p n (L' ω)

variable [W.IsDense] (D : PrimeDigitModel W) (c : ℝ≥0) {β : ℕ → ℝ → ℝ≥0} (hβ : ∀ i, IsBoundedWeight p (β i))

omit [W.IsDense] in
theorem zModGt {L L' : MixedSampleSpace → ZMod (p ^ n)} (h : IsUniformLocal (pairVariables L L')) :
    IsUniformLocal (pairVariables (zMod_71 p n ∘ L) (zMod_71 p n ∘ L')) := by
  exact h.comp (uniqueApplySymmApply ((zMod_71 p n).prodCongr (zMod_71 p n)))

omit [W.IsDense] in
theorem zModIdentity_105 (β : ℕ → ℝ → ℝ≥0) (L : MixedSampleSpace → ZMod (p ^ n)) :
    zMod_59 D β (zMod_71 p n ∘ L) = digitFiltration D n β L := by
  show digitFiltration D n β ((zMod_71 p n).symm ∘ zMod_71 p n ∘ L) = _
  rw [← Function.comp_assoc, Equiv.symm_comp_self]
  rfl

omit [W.IsDense] in
theorem zModEqSpan_3 (β : ℕ → ℝ → ℝ≥0) (L L' : MixedSampleSpace → ZMod (p ^ n)) : zMod_137 D c β L L' =
    boxSum (Finset.range n) (fun i => D.weightedFiltration (β i) (digitAt p i ∘ L')) ⊞₂
      boxSum (Finset.range n) fun i =>
        D.weightedFiltration (fun _ => c) fun ω => digitAt p i (L ω) + digitAt p i (L' ω) := by
  have e : ∀ (x : ZMod (p ^ n)) (i : Fin n), zMod_71 p n x i = digitAt p i x := fun x i => by
    simpa using (zModIdentity_33 i.2 (zMod_71 p n x)).symm
  rw [zMod_137, zModEqSpan D (E := zMod_71 p n ∘ L') (u := fun i => D.weightedFiltration (β i) (digitAt p i ∘ L')) fun i =>
      congrArg _ (funext fun ω => e _ i),
    zModEqSpan D (u := fun i => D.weightedFiltration (fun _ => c) fun ω => digitAt p i (L ω) + digitAt p i (L' ω))
      fun i => congrArg _ (funext fun ω => by simp [e])]

include hβ

theorem zModIdentity_96 (g : mixedRenamingGroup) (L L' : MixedSampleSpace → ZMod (p ^ n)) (h : IsUniformLocal (pairVariables L L')) :
    g • zMod_137 D c β L L' = zMod_137 D c β (moveVar g L) (moveVar g L') := by
  have u := zModGt h
  rw [zMod_137, zMod_137, isometrySmulLipschitzWithEq]
  congr 1
  · exact (zMod_66 D hβ).eqv g _ (submoduleHASubmodule u)
  · exact (zMod_66 D fun _ => IsBoundedWeight.const c).eqv g _ (submoduleHASubmodule (addGt_2 u))

theorem zModIdentity_100 {ϱ : ℝ≥0} (h0 : ϱ ≠ 0) (hLamBound_3 : ∀ i μ, β i μ ≤ ϱ) {L L' : MixedSampleSpace → ZMod (p ^ n)}
    (h : IsUniformLocal (pairVariables L L')) : projFixedByStabilizer L (zMod_137 D c β L L') = digitFiltration D n ((fun _ _ => c) ⊓ β) L := by
  rw [projMonoEq (Z := L) (Z' := zMod_71 p n ∘ L) (fun _ _ e => (zMod_71 p n).injective e)
    (fun _ _ e => congrArg (zMod_71 p n) e), ← zModIdentity_105]
  exact zModIdentity_44 D hβ (fun _ => IsBoundedWeight.const c) h0 hLamBound_3 (zModGt h)

theorem spanUnivSubmoduleEqv (hp : 3 ≤ p) {x : PrimePowerFiltrationRule W (n + 1)} (hx : Eqv x)
    (isOpenMemTarget : ∀ L, IsUniformLocal L → IsAsymptotic (truncEntropySum W (n + 1) L) (x L) (digitFiltration D (n + 1) β L))
    {L L' : MixedSampleSpace → ZMod (p ^ (n + 1))} (h : IsUniformLocal (pairVariables L L')) :
    IsAsymptotic (spanUniv_4 W (n + 1) ![L, L']) (submoduleEqv c x L L') (zMod_137 D c β L L') := by
  have hL : IsUniformLocal fun ω => L ω + L' ω := submoduleHASubmodule (addGt_2 h)
  have one : ∀ _ : ℕ, IsBoundedWeight p 1 := fun _ => IsBoundedWeight.const 1
  have iooCarrier : digitFiltration D (n + 1) (fun _ _ => c) (fun ω => L ω + L' ω) =
      c • entropyFiltration W (fun ω => L ω + L' ω) := by
    rw [show (fun (_ : ℕ) (_ : ℝ) => c) = c • fun _ : ℕ => (1 : ℝ → ℝ≥0) by funext i μ; simp,
      (spanRangeIdentity one one c hL).2.1, spanRangeIdentity_2 hL]
  have hE2Impl : IsUniformLocal fun ω α => ![L, L'] α ω := by
    convert submoduleIndep h (piFinTwoEquiv fun _ => _).symm using 1
    funext ω α; fin_cases α <;> rfl
  let g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (n + 1))) := !![1, 1; 0, 1]
  have hg : IsUnit g := by simp [g, Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two_of]
  have analyticAtInProof : natDegreeNeEval (g 0) ![L, L'] = fun ω => L ω + L' ω := by funext ω; simp [natDegreeNeEval, g, Fin.sum_univ_two]
  have l1 : natDegreeNeEval (g 1) ![L, L'] = L' := by funext ω; simp [natDegreeNeEval, g, Fin.sum_univ_two]
  have ch := chartImpl (D := D) hE2Impl g hg ![fun _ _ => c, β]
    (Fin.forall_fin_two.2 ⟨fun _ => IsBoundedWeight.const c, hβ⟩)
    ![c • entropyFiltration W fun ω => L ω + L' ω, x L']
    (Fin.forall_fin_two.2
      ⟨by simp only [Matrix.cons_val_zero, analyticAtInProof]; exact (submoduleMatrixIsClosed _).1.smul c _ (submoduleMatrix_3 hL.1),
        by simp only [Matrix.cons_val_one, l1]; exact hx.aevalEqU (submoduleHASubmodule h)⟩)
    (Fin.forall_fin_two.2 ⟨by simp only [Matrix.cons_val_zero, analyticAtInProof, iooCarrier]; simp [IsAsymptotic, asymptoticDist],
      by simp only [Matrix.cons_val_one, l1]; exact isOpenMemTarget L' (submoduleHASubmodule h)⟩) hp
  rw [spanIdentity_6, spanIdentity_6] at ch
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at ch
  rw [submoduleEqv, zModEqSpan_3, boxMidIdentityEq (x L'), boxMidIdentityEq (boxSum _ fun i => D.weightedFiltration (β i) _)]
  convert ch using 3 <;> funext i <;> congr 1 <;> funext ω <;>
    simp [submoduleZMod_14, natDegreeNeEval, g, Fin.sum_univ_two, zModEqOne_6, zModEqZero_3]

omit [W.IsDense] in
theorem zMod_122 {Ξ hyInProof_2 : W.M.F} (topInProof : L2Filtration.IsOpposite Ξ hyInProof_2) {L L' : MixedSampleSpace → ZMod (p ^ n)}
    (h : IsUniformLocal (pairVariables L L'))
    (comapBound : ∀ i < n, ∀ y, IsFixedByStabilizer (pairVariables (digitAt p i ∘ L) (digitAt p i ∘ L')) y → L2Filtration.PairingsCancelOnSteps Ξ hyInProof_2 y) :
    L2Filtration.PairingsCancelOnSteps Ξ hyInProof_2 (zMod_137 D c β L L') := by
  have cone := (coneSmul W.mass topInProof).cone
  have hd : ∀ i < n, IsUniformLocal (pairVariables (digitAt p i ∘ L) (digitAt p i ∘ L')) := fun i hi =>
    indepIff.2 ⟨(submoduleSubmoduleHA h).comp (zModZMod hi), (submoduleHASubmodule h).comp (zModZMod hi),
      (indepInProof_6 h).mono (fun _ _ e => by simp [e]) fun _ _ e => by simp [e]⟩
  rw [zModEqSpan_3 D c β L L']
  refine cone.box _ (SmulBoxSpanDisjointUnionRightData.spanInProof cone fun i hi => ?_) _ (SmulBoxSpanDisjointUnionRightData.spanInProof cone fun i hi => ?_) <;>
    rw [Finset.mem_range] at hi
  · exact comapBound i hi _ (IsFixedByStabilizer.mono (Eqv.aevalEqU (D.eqv _ (hβ i))
      (submoduleHASubmodule (hd i hi)))
      fun _ _ e => congrArg Prod.snd e)
  · exact comapBound i hi _ (IsFixedByStabilizer.mono (Eqv.aevalEqU (D.eqv _ (IsBoundedWeight.const c))
      (submoduleHASubmodule (addGt_2 (hd i hi))))
      fun _ _ e => congrArg (fun z : ZMod p × ZMod p => z.1 + z.2) e)

omit hβ in
include D in
theorem spanUnivEqMatrix_2 {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → MixedSampleSpace → ZMod (p ^ n)}
    (hE : IsUniformLocal fun ω α => E α ω)
    (a : σ) {x y : W.M.F} (hx : IsFixedByStabilizer (E a) x) (hy : IsFixedByStabilizer (E a) y) :
    asymptoticDist (spanUniv_4 W n E) x y = asymptoticDist (truncEntropySum W n (E a)) x y := by
  have hF : IsUniformLocal fun ω (k : σ × Fin n) => (digitAt p k.2 ∘ E k.1) ω :=
    hE.comp (uniqueApplySymmApply ((Equiv.arrowCongr (Equiv.refl σ)
      (Equiv.ofBijective _ (bijectiveGtZMod n))).trans (Equiv.curry _ _ _).symm))
  obtain ⟨𝒦, flat, mem, topInProof_2, -⟩ := D.flat hF
  have valuationIdentity_2 := (iffCardSubmoduleIndep.1 hE).1
  have xiImpl : ∀ α, truncEntropySum W n (E α) ∈ 𝒦 := fun α => (smulBox flat).spanInProof fun i hi => by
    have hi := Finset.mem_range.1 hi
    rw [← spanRangeIdentity_2 (D := D) ((valuationIdentity_2 α).comp (polynomialIdentityZMod hi.le))]
    exact (smulBox flat).spanInProof fun k hk => by
      have hk := Finset.mem_range.1 hk
      rw [show digitAt p k ∘ lowDigits p i ∘ E α = digitAt p k ∘ E α from funext fun ω => zModIdentity_7 hk hi.le _]
      exact mem _ (α, ⟨k, hk.trans hi⟩) (IsBoundedWeight.const 1)
  have fix : ∀ α, IsFixedByStabilizer (E α) (truncEntropySum W n (E α)) := fun α => (eqvMatrix n).aevalEqU (valuationIdentity_2 α)
  rw [spanUniv_4, ← Finset.insert_erase (Finset.mem_univ a),
    spanIdentity_4 flat (Finset.notMem_erase a _) fun α _ => xiImpl α]
  refine iInfCongrConeEq (indepGt_2 hE a).symm (topInProof_2 _ ((smulBox flat).spanInProof fun α _ => xiImpl α)).1
    ((submoduleMatrixIsClosed _).1.spanInProof fun β hβ =>
      (fix β).mono fun _ _ e => congrFun e ⟨β, Finset.ne_of_mem_erase hβ⟩) (fix a) hx hy

theorem logHeightLeFinrank_3 (hp : 3 ≤ p) {ϱ : ℝ≥0} (h0 : ϱ ≠ 0) (hLamBound_3 : ∀ i μ, β i μ ≤ ϱ) {x : PrimePowerFiltrationRule W (n + 1)}
    (hx : Eqv x)
    (isOpenMemTarget : ∀ L, IsUniformLocal L → IsAsymptotic (truncEntropySum W (n + 1) L) (x L) (digitFiltration D (n + 1) β L))
    {E : ℕ → MixedSampleSpace → ZMod (p ^ (n + 1))} (hE : SubmoduleSubmoduleIndepCondition E) :
    radius (shiftProj W c x (E 0)) ^ 2 +
      asymptoticDist (truncEntropySum W (n + 1) (E 0)) (shiftProj W c x (E 0))
          (digitFiltration D (n + 1) ((fun _ _ => c) ⊓ β) (E 0)) ^ 2 ≤
        radius (digitFiltration D (n + 1) ((fun _ _ => c) ⊓ β) (E 0)) ^ 2 := by
  have u0 : IsUniformLocal (E 0) := submoduleSubmoduleHA (hE.evalEqZero zero_ne_one)
  have hy' := hE.tendstoGtAtTop_56 (z := zMod_137 D c β) fun g L L' h => zModIdentity_96 D c hβ g L L' h
  rw [zModIdentity_100 D c hβ h0 hLamBound_3 (hE.evalEqZero zero_ne_one)] at hy'
  refine powBoundInProof_89 (hE.tendstoGtSubmoduleEqv hx c) hy' fun N => ?_
  have hU := hE (Fin (N + 2)) Fin.valEmbedding
  obtain ⟨Z, -, ind⟩ := isRatLeSqrt Unit hU.1
  obtain ⟨B, hB, -⟩ := hU.rangeIdentity ind.symm
  obtain ⟨hyInProof_2, topInProof, -, -, -, comapBound⟩ :=
    existsSpanUnivMatrixCondition_2 (W := W) (n := n + 1) (E := fun α : Fin (N + 2) => E α) hU hB
  refine ⟨_, hyInProof_2, topInProof, fun i hi => ⟨?_, ?_⟩, ?_⟩
  · exact zMod_122 D c hβ topInProof (hE.evalEqZero (by omega : 0 ≠ i + 1)) fun j hj y hy => comapBound j hj y
      (hy.mono fun _ _ e => Prod.ext (congrFun e ⟨0, by omega⟩) (congrFun e ⟨i + 1, by omega⟩))
  · have hp2 := hE.evalEqZero (by omega : 0 ≠ i + 1)
    have finrankEqProd := spanUnivSubmoduleEqv D c hβ hp hx isOpenMemTarget hp2
    let emb : Fin 2 ↪ Fin (N + 2) := ⟨![⟨0, by omega⟩, ⟨i + 1, by omega⟩], by
      intro a b h; fin_cases a <;> fin_cases b <;> simp_all [Fin.ext_iff]⟩
    have fx : ∀ {z : _ → _ → W.M.F},
        (∀ g : mixedRenamingGroup, g • z (E 0) (E (i + 1)) = z (moveVar g (E 0)) (moveVar g (E (i + 1)))) →
          IsFixedByStabilizer (fun ω β => E (emb β) ω) (z (E 0) (E (i + 1))) := fun hz g hg => by
      rw [hz g, show moveVar g (E 0) = E 0 from funext fun ω => congrFun (congrFun hg ω) 0,
        show moveVar g (E (i + 1)) = E (i + 1) from funext fun ω => congrFun (congrFun hg ω) 1]
    refine (spanUnivIff (E := fun α : Fin (N + 2) => E α) hU emb (fx fun g => submoduleEqvIdentity hx c g _ _ hp2)
      (fx fun g => zModIdentity_96 D c hβ g _ _ hp2)).2 ?_
    convert finrankEqProd using 2
    funext β
    fin_cases β <;> rfl
  · exact (spanUnivEqMatrix_2 D hU ⟨0, by omega⟩ ((eqvInProof_6 hx c).aevalEqU u0)
      ((spanRange_5 fun i => (IsBoundedWeight.const c).min (hβ i).1).eqv.aevalEqU u0)).ge

end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.IsDenseEqvTheory_2
