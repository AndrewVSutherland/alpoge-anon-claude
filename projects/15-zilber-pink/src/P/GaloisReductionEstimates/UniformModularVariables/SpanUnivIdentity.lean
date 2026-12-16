module
public import P.GaloisPrimeEstimates.ModulusChanges.SpanUniv
public import P.GaloisReductionEstimates.EquivariantFamilies.SpanIdentity
import P.GaloisReductionEstimates.EquivariantFamilies.SubmoduleMatrix
import P.GaloisPrimeEstimates.ResidueMeasureConditions.SumLeSumOfSubsetOfNonnegDist
import P.GaloisReductionEstimates.UniformModularVariables.RecGt
import P.GaloisPrimeEstimates.ResidueVariableSplitting.SubmoduleElimZMod
import P.Framework.PrimePowerFiltrations.EquivariantRules.DistMeasureIdentity
import P.GaloisReductionEstimates.LiftingModels.EqvPiFinTwoEquiv
import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition
import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid
import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal

namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.ProdUniqueHunivTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory RadialMetricAction ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ZeroFreeHalfPlane

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : SubmoduleMaskElimMaskData L)

theorem zeroMembership {Γ : Type} (Z : MixedSampleSpace → Γ) : IsFixedByStabilizer Z (0 : h.W.M.F) ∧ IsPolarToInvariants (0 : h.W.M.F) :=
  (submoduleMatrix_19 h Z).zero

theorem matrixEqPow (x : h.W.M.F) : conePairing x x = radius x ^ 2 := by
  unfold conePairing
  rw [dist_self]
  ring

theorem matrixEqZero_37 (x : h.W.M.F) : conePairing x 0 = 0 := by
  unfold conePairing radius
  rw [dist_self]
  ring

theorem distIdentity_118 {Γ₁ Γ₂ : Type} {Z₁ : MixedSampleSpace → Γ₁} {Z₂ : MixedSampleSpace → Γ₂} (hi : Indep Z₁ Z₂) {a a' b b' : h.W.M.F}
    (ha : IsFixedByStabilizer Z₁ a ∧ IsPolarToInvariants a) (ha' : IsFixedByStabilizer Z₁ a' ∧ IsPolarToInvariants a') (hb : IsFixedByStabilizer Z₂ b ∧ IsPolarToInvariants b) (hb' : IsFixedByStabilizer Z₂ b' ∧ IsPolarToInvariants b') :
    dist (a ⊞₂ b) (a' ⊞₂ b') ^ 2 = dist a a' ^ 2 + dist b b' ^ 2 ∧
      (a ⊞₂ b) ⊞₂ (a' ⊞₂ b') = (a ⊞₂ a') ⊞₂ (b ⊞₂ b') := by
  have hP : MutuallyIndependent fun _ : Unit => pairVariables Z₁ Z₂ := by
    refine ⟨fun _ => Loc.evalEqZero hi.1 hi.2.1, fun c => ?_⟩
    rw [Fintype.prod_unique]
    congr 1
    funext ω
    exact propext ⟨fun hω => hω default, fun hω u => by cases u; exact hω⟩
  have hS := recGt_3 hP (fun _ => hi)
  have huniv : (Finset.univ : Finset (Unit ⊕ Unit)) = {Sum.inl (), Sum.inr ()} := by
    ext x
    cases x <;> simp
  have hNeInProof : (Sum.inl () : Unit ⊕ Unit) ≠ Sum.inr () := Sum.inl_ne_inr
  have key := distIdentity_18 h hS (x := Sum.elim (fun _ => a) (fun _ => b))
    (x' := Sum.elim (fun _ => a') (fun _ => b')) (fun k => by cases k; exacts [ha, hb])
    (fun k => by cases k; exacts [ha', hb'])
  rw [huniv] at key
  simp only [LevelLift.spanIdentity_14 hNeInProof, Finset.sum_pair hNeInProof, Sum.elim_inl, Sum.elim_inr] at key
  exact key

theorem matrixIdentity_182 {Γ₁ Γ₂ : Type} {Z₁ : MixedSampleSpace → Γ₁} {Z₂ : MixedSampleSpace → Γ₂} (hi : Indep Z₁ Z₂) {a a' b b' : h.W.M.F}
    (ha : IsFixedByStabilizer Z₁ a ∧ IsPolarToInvariants a) (ha' : IsFixedByStabilizer Z₁ a' ∧ IsPolarToInvariants a') (hb : IsFixedByStabilizer Z₂ b ∧ IsPolarToInvariants b) (hb' : IsFixedByStabilizer Z₂ b' ∧ IsPolarToInvariants b') :
    conePairing (a ⊞₂ b) (a' ⊞₂ b') = conePairing a a' + conePairing b b' := by
  have h1 := (distIdentity_118 h hi ha ha' hb hb').1
  have h2 := (distIdentity_118 h hi ha (zeroMembership h Z₁) hb (zeroMembership h Z₂)).1
  have h3 := (distIdentity_118 h hi ha' (zeroMembership h Z₁) hb' (zeroMembership h Z₂)).1
  simp only [boxEqTop] at h2 h3
  simp only [conePairing, radius]
  rw [h1, h2, h3]
  ring

theorem matrixIdentity_781 {κ : Type} [Fintype κ] {Γ : κ → Type} {submoduleExpIdentity_31 : ∀ k, MixedSampleSpace → Γ k} (hX : MutuallyIndependent submoduleExpIdentity_31)
    (a b : κ → h.W.M.F) (ha : ∀ k, IsFixedByStabilizer (submoduleExpIdentity_31 k) (a k) ∧ IsPolarToInvariants (a k)) (hb : ∀ k, IsFixedByStabilizer (submoduleExpIdentity_31 k) (b k) ∧ IsPolarToInvariants (b k)) :
    conePairing (boxSum Finset.univ a) (boxSum Finset.univ b) = ∑ k, conePairing (a k) (b k) := by
  have hz : boxSum Finset.univ (fun _ : κ => (0 : h.W.M.F)) = 0 := by
    unfold boxSum
    induction (Finset.univ : Finset κ).toList with
    | nil => rfl
    | cons _ _ ih => simp only [List.map_cons, List.foldr_cons, ih, boxEqTop]
  have h0 : ∀ k, IsFixedByStabilizer (submoduleExpIdentity_31 k) (0 : h.W.M.F) ∧ IsPolarToInvariants (0 : h.W.M.F) := fun k => zeroMembership h (submoduleExpIdentity_31 k)
  have h1 := distIdentity_25 h hX a b ha hb
  have h2 := distIdentity_25 h hX a (fun _ => 0) ha h0
  have h3 := distIdentity_25 h hX b (fun _ => 0) hb h0
  rw [hz] at h2 h3
  simp only [conePairing, radius]
  rw [h1, h2, h3, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib]

end ZeroFreeHalfPlane.Field.QuantitativeImpl.ProdUniqueHunivTheory

namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory RadialMetricAction ZeroFreeHalfPlane.Field ZeroFreeHalfPlane

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : PairMemDomUpperData L)

variable {sc : UltrafilterTendstoAtTopRepData} {κ : Type} [Fintype κ] [DecidableEq κ] {M : κ → ℕ} [∀ k, NeZero (M k)]
  {a : κ → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (J : ∀ k, w.MulSemiringActionCarrier sc (M k) (a k)) {Θ : κ → Type} [∀ k, Fintype (Θ k)]
  [∀ k, DecidableEq (Θ k)] (X : ∀ k, MixedSampleSpace → expIdentity w.D (M k)) (V : ∀ k, MixedSampleSpace → Θ k) {Δ : Type} (Z : MixedSampleSpace → Δ)
  (S : w.W.M.F)

theorem PairMemDomUpperData.submoduleMatrixGtSpanUniv_2 (hX : ∀ k, IsUniformLocal (X k)) :
    (∀ k, IsFixedByStabilizer (X k) (w.pderivIdentity (J k) (X k)) ∧ IsPolarToInvariants (w.pderivIdentity (J k) (X k))) ∧
      IsFixedByStabilizer (fun o k => X k o) (w.spanUniv_8 J X) ∧ IsPolarToInvariants (w.spanUniv_8 J X) := by
  have hk : ∀ k, IsFixedByStabilizer (X k) (w.pderivIdentity (J k) (X k)) ∧ IsPolarToInvariants (w.pderivIdentity (J k) (X k)) := fun k =>
    (submoduleMatrix_19 w.toSubmoduleMaskElimMaskData (X k)).spanInProof fun τ' _ =>
      ⟨(PairMemDomUpperData.NeZeroSubmoduleZModDigitsData.eqvRefl w (J k τ').toNeZeroSubmoduleZModDigitsData).eqv.aevalEqU (hX k),
        (PairMemDomUpperData.NeZeroSubmoduleZModDigitsData.eqvRefl w (J k τ').toNeZeroSubmoduleZModDigitsData).isCentered _ (hX k)⟩
  exact ⟨hk, (submoduleMatrix_19 w.toSubmoduleMaskElimMaskData (fun o k => X k o)).spanInProof fun k _ =>
    ⟨(hk k).1.mono fun ω ω' hω => congrFun hω k, (hk k).2⟩⟩

theorem PairMemDomUpperData.submoduleMatrixGt_7 (indepInProof_41 : IsUniformLocal fun o k => (X k o, V k o)) :
    (IsFixedByStabilizer (fun o k => (X k o, V k o)) (w.spanUniv_8 J X) ∧ IsPolarToInvariants (w.spanUniv_8 J X)) ∧
      (IsFixedByStabilizer (fun o k => (X k o, V k o)) (entropyFiltration w.W fun o k => V k o) ∧ IsPolarToInvariants (entropyFiltration w.W fun o k => V k o)) ∧
      Indep (fun o k => X k o) (fun o k => V k o) ∧
      (IsFixedByStabilizer (fun o k => X k o) (w.spanUniv_8 J X) ∧ IsPolarToInvariants (w.spanUniv_8 J X)) ∧
      (IsFixedByStabilizer (fun o k => V k o) (entropyFiltration w.W fun o k => V k o) ∧ IsPolarToInvariants (entropyFiltration w.W fun o k => V k o)) ∧
      Loc (fun o k => V k o) := by
  obtain ⟨hU, hE⟩ := iffCardSubmoduleIndep.mp indepInProof_41
  have hBoundedDegreeIdentity : ∀ k, IsUniformLocal (X k) := fun k => ExportDependsOnTheory.submoduleSubmoduleHA (E := X k) (E' := V k) (hU k)
  have hy := (w.submoduleMatrixGtSpanUniv_2 J X hBoundedDegreeIdentity).2
  have eqvInProof_52 : IsDeterminedBy (fun o k => X k o) (fun o k => (X k o, V k o)) := fun ω ω' hω =>
    funext fun k => congrArg Prod.fst (congrFun hω k)
  have hAlgebraMapMemA : IsDeterminedBy (fun o k => V k o) (fun o k => (X k o, V k o)) := fun ω ω' hω =>
    funext fun k => congrArg Prod.snd (congrFun hω k)
  have hBoundaryEqCanonicalHeights : Loc (fun o k => V k o) := Loc.rootSharpMordellConjecture indepInProof_41.1 hAlgebraMapMemA
  have hFV : IsFixedByStabilizer (fun o k => V k o) (entropyFiltration w.W fun o k => V k o) ∧ IsPolarToInvariants (entropyFiltration w.W fun o k => V k o) :=
    ⟨submoduleMatrix_3 hBoundaryEqCanonicalHeights, matrixCondition hBoundaryEqCanonicalHeights⟩
  have hind : Indep (fun o k => X k o) (fun o k => V k o) :=
    indepGt_8 hE (A := X) (B := V) (fun k ω ω' hω => congrArg Prod.fst hω)
      (fun k ω ω' hω => congrArg Prod.snd hω) (fun k => IsUniformLocal.pEqZero (E := X k) (E' := V k) (hU k))
  exact ⟨⟨hy.1.mono eqvInProof_52, hy.2⟩, ⟨hFV.1.mono hAlgebraMapMemA, hFV.2⟩, hind, hy, hFV, hBoundaryEqCanonicalHeights⟩

theorem PairMemDomUpperData.spanUnivIdentity_11 (indepInProof_41 : IsUniformLocal fun o k => (X k o, V k o)) (hZImpl : Indep (fun o k => (X k o, V k o)) Z)
    (hS : IsPolarToInvariants S ∧ IsFixedByStabilizer Z S) :
    (w.spanUniv_8 J X ⊞₂ entropyFiltration w.W (fun o k => V k o)) ⊞₂ S = (w.spanUniv_8 J X ⊞₂ S) ⊞₂ entropyFiltration w.W (fun o k => V k o) := by
  obtain ⟨hyA, hIndep_15, -⟩ := w.submoduleMatrixGt_7 J X V indepInProof_41
  have key := (ProdUniqueHunivTheory.distIdentity_118 w.toSubmoduleMaskElimMaskData hZImpl hyA hIndep_15 ⟨hS.2, hS.1⟩ (ProdUniqueHunivTheory.zeroMembership w.toSubmoduleMaskElimMaskData Z)).2
  simp only [boxEqTop] at key
  exact key.symm

theorem PairMemDomUpperData.matrixLeLog_2 (indepInProof_41 : IsUniformLocal fun o k => (X k o, V k o)) (hZImpl : Indep (fun o k => (X k o, V k o)) Z)
    (hS : IsPolarToInvariants S ∧ IsFixedByStabilizer Z S) (N₀ : ℕ) {θ : ℝ}
    (hθ : ∀ k, conePairing (w.pderivIdentity (J k) (X k)) (entropyFiltration w.W (fun o => expIdentity_2 (w.linearIndependentMemSubmodule 1) N₀ (w.submoduleInProof_5 1 (X k) o))) ≤ θ) :
    conePairing ((w.spanUniv_8 J X ⊞₂ S) ⊞₂ entropyFiltration w.W (fun o k => V k o))
             (entropyFiltration w.W (fun o k => (expIdentity_2 (w.linearIndependentMemSubmodule 1) N₀ (w.submoduleInProof_5 1 (X k) o), V k o))) ≤
      ∑ k, Real.log (Fintype.card (Θ k)) + Fintype.card κ * θ := by
  rw [← w.spanUnivIdentity_11 J X V Z S indepInProof_41 hZImpl hS]
  obtain ⟨hU, hE⟩ := iffCardSubmoduleIndep.mp indepInProof_41
  have hBoundedDegreeIdentity : ∀ k, IsUniformLocal (X k) := fun k => ExportDependsOnTheory.submoduleSubmoduleHA (E := X k) (E' := V k) (hU k)
  have hIk : ∀ k, Indep (X k) (V k) := fun k => IsUniformLocal.pEqZero (E := X k) (E' := V k) (hU k)
  have hPderivIdentityIdentity := (w.submoduleMatrixGtSpanUniv_2 J X hBoundedDegreeIdentity).1
  obtain ⟨hyA, hIndep_15, -⟩ := w.submoduleMatrixGt_7 J X V indepInProof_41
  have hiv : ∀ k, IsDeterminedBy (fun o => expIdentity_2 (w.linearIndependentMemSubmodule 1) N₀ (w.submoduleInProof_5 1 (X k) o)) (X k) := fun k ω ω' hω => by
    simp only [PairMemDomUpperData.submoduleInProof_5, hω]
  have hMulEqMulComm : ∀ k, IsDeterminedBy (pairVariables (fun o => expIdentity_2 (w.linearIndependentMemSubmodule 1) N₀ (w.submoduleInProof_5 1 (X k) o)) (V k))
      (fun o => (X k o, V k o)) := fun k ω ω' hω => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.mp hω
    exact Prod.ext (hiv k ω ω' h1) h2
  have hzInProof : ∀ k, IsDeterminedBy (V k) (fun o => (X k o, V k o)) := fun k ω ω' hω => congrArg Prod.snd hω
  have hXE : ∀ k, IsDeterminedBy (X k) (fun o => (X k o, V k o)) := fun k ω ω' hω => congrArg Prod.fst hω
  have hLE : ∀ k, Loc (fun o => (X k o, V k o)) := fun k => (hU k).1
  have hBoundaryEqCanonicalHeights : ∀ k, Loc (V k) := fun k => Loc.rootSharpMordellConjecture (hLE k) (hzInProof k)
  have toConeInProof : ∀ k, Loc (pairVariables (fun o => expIdentity_2 (w.linearIndependentMemSubmodule 1) N₀ (w.submoduleInProof_5 1 (X k) o)) (V k)) := fun k =>
    Loc.rootSharpMordellConjecture (hLE k) (hMulEqMulComm k)
  have hlocMon : ∀ k, Loc (fun o => expIdentity_2 (w.linearIndependentMemSubmodule 1) N₀ (w.submoduleInProof_5 1 (X k) o)) := fun k => Loc.rootSharpMordellConjecture (hBoundedDegreeIdentity k).1 (hiv k)
  have hLinearIndependentEqBy_5 : MutuallyIndependent V := univFilter_20 hE hzInProof
  have hExpIdentityIdentity_3 : MutuallyIndependent fun k => pairVariables (fun o => expIdentity_2 (w.linearIndependentMemSubmodule 1) N₀ (w.submoduleInProof_5 1 (X k) o)) (V k) :=
    univFilter_20 hE hMulEqMulComm
  have hFV : entropyFiltration w.W (fun o k => V k o) = boxSum Finset.univ fun k => entropyFiltration w.W (V k) :=
    (spanIdentity_11 w.toSubmoduleMaskElimMaskData hLinearIndependentEqBy_5 hBoundaryEqCanonicalHeights).symm
  have hF' : entropyFiltration w.W (fun o k => (expIdentity_2 (w.linearIndependentMemSubmodule 1) N₀ (w.submoduleInProof_5 1 (X k) o), V k o)) =
      boxSum Finset.univ fun k => entropyFiltration w.W (pairVariables (fun o => expIdentity_2 (w.linearIndependentMemSubmodule 1) N₀ (w.submoduleInProof_5 1 (X k) o)) (V k)) :=
    (spanIdentity_11 w.toSubmoduleMaskElimMaskData hExpIdentityIdentity_3 toConeInProof).symm
  have hAlgebraMapBound_7 : ∀ k, IsFixedByStabilizer (fun o => (X k o, V k o)) (w.pderivIdentity (J k) (X k)) ∧ IsPolarToInvariants (w.pderivIdentity (J k) (X k)) := fun k =>
    ⟨(hPderivIdentityIdentity k).1.mono (hXE k), (hPderivIdentityIdentity k).2⟩
  have hdescInProof_2 : ∀ k, IsFixedByStabilizer (fun o => (X k o, V k o)) (entropyFiltration w.W (V k)) ∧ IsPolarToInvariants (entropyFiltration w.W (V k)) := fun k =>
    ⟨(submoduleMatrix_3 (hBoundaryEqCanonicalHeights k)).mono (hzInProof k), matrixCondition (hBoundaryEqCanonicalHeights k)⟩
  have hP : w.spanUniv_8 J X ⊞₂ entropyFiltration w.W (fun o k => V k o) =
      boxSum Finset.univ fun k => w.pderivIdentity (J k) (X k) ⊞₂ entropyFiltration w.W (V k) := by
    rw [hFV]
    exact spanIdentity_54 w.toSubmoduleMaskElimMaskData hE _ _ hAlgebraMapBound_7 hdescInProof_2
  have hPc : IsFixedByStabilizer (fun o k => (X k o, V k o)) (w.spanUniv_8 J X ⊞₂ entropyFiltration w.W (fun o k => V k o)) ∧
      IsPolarToInvariants (w.spanUniv_8 J X ⊞₂ entropyFiltration w.W (fun o k => V k o)) :=
    (submoduleMatrix_19 w.toSubmoduleMaskElimMaskData _).box _ hyA _ hIndep_15
  have hLocIdentity_5 : Loc (fun o k => (expIdentity_2 (w.linearIndependentMemSubmodule 1) N₀ (w.submoduleInProof_5 1 (X k) o), V k o)) :=
    Loc.rootSharpMordellConjecture indepInProof_41.1 fun ω ω' hω => funext fun k => hMulEqMulComm k ω ω' (congrFun hω k)
  have hBoundedDegreeEqBy : IsFixedByStabilizer (fun o k => (X k o, V k o)) (entropyFiltration w.W (fun o k => (expIdentity_2 (w.linearIndependentMemSubmodule 1) N₀ (w.submoduleInProof_5 1 (X k) o), V k o))) ∧
      IsPolarToInvariants (entropyFiltration w.W (fun o k => (expIdentity_2 (w.linearIndependentMemSubmodule 1) N₀ (w.submoduleInProof_5 1 (X k) o), V k o))) :=
    ⟨(submoduleMatrix_3 hLocIdentity_5).mono fun ω ω' hω => funext fun k => hMulEqMulComm k ω ω' (congrFun hω k), matrixCondition hLocIdentity_5⟩
  have e1 := ProdUniqueHunivTheory.matrixIdentity_182 w.toSubmoduleMaskElimMaskData hZImpl hPc hBoundedDegreeEqBy ⟨hS.2, hS.1⟩ (ProdUniqueHunivTheory.zeroMembership w.toSubmoduleMaskElimMaskData Z)
  rw [boxEqTop, ProdUniqueHunivTheory.matrixEqZero_37, add_zero] at e1
  rw [e1, hP, hF']
  have hCoeffEqPolynomial : ∀ k, IsFixedByStabilizer (fun o => (X k o, V k o))
      (entropyFiltration w.W (pairVariables (fun o => expIdentity_2 (w.linearIndependentMemSubmodule 1) N₀ (w.submoduleInProof_5 1 (X k) o)) (V k))) ∧
      IsPolarToInvariants (entropyFiltration w.W (pairVariables (fun o => expIdentity_2 (w.linearIndependentMemSubmodule 1) N₀ (w.submoduleInProof_5 1 (X k) o)) (V k))) := fun k =>
    ⟨(submoduleMatrix_3 (toConeInProof k)).mono (hMulEqMulComm k), matrixCondition (toConeInProof k)⟩
  rw [ProdUniqueHunivTheory.matrixIdentity_781 w.toSubmoduleMaskElimMaskData hE _ _ (fun k => (submoduleMatrix_19 w.toSubmoduleMaskElimMaskData _).box _ (hAlgebraMapBound_7 k) _ (hdescInProof_2 k))
    hCoeffEqPolynomial]
  have hk : ∀ k, conePairing (w.pderivIdentity (J k) (X k) ⊞₂ entropyFiltration w.W (V k))
      (entropyFiltration w.W (pairVariables (fun o => expIdentity_2 (w.linearIndependentMemSubmodule 1) N₀ (w.submoduleInProof_5 1 (X k) o)) (V k))) ≤
      θ + Real.log (Fintype.card (Θ k)) := by
    intro k
    have hMV : Indep (fun o => expIdentity_2 (w.linearIndependentMemSubmodule 1) N₀ (w.submoduleInProof_5 1 (X k) o)) (V k) :=
      (hIk k).mono (hiv k) fun _ _ h => h
    rw [(entropyFiltration_pair_and_orthogonal_of_indep (W := w.W) hMV).1]
    rw [ProdUniqueHunivTheory.matrixIdentity_182 w.toSubmoduleMaskElimMaskData (hIk k) (hPderivIdentityIdentity k) ⟨submoduleMatrix_3 (hlocMon k) |>.mono (hiv k), matrixCondition (hlocMon k)⟩
      ⟨submoduleMatrix_3 (hBoundaryEqCanonicalHeights k), matrixCondition (hBoundaryEqCanonicalHeights k)⟩ ⟨submoduleMatrix_3 (hBoundaryEqCanonicalHeights k), matrixCondition (hBoundaryEqCanonicalHeights k)⟩]
    rw [ProdUniqueHunivTheory.matrixEqPow, radius_sq_entropyFiltration_eq_entropy (hBoundaryEqCanonicalHeights k)]
    exact add_le_add (hθ k) (ZeroFreeHalfPlane.logBound_3 (hBoundaryEqCanonicalHeights k))
  refine (Finset.sum_le_sum fun k _ => hk k).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

theorem PairMemDomUpperData.spanUnivIdentity_5 (indepInProof_41 : IsUniformLocal fun o k => (X k o, V k o)) (hZImpl : Indep (fun o k => (X k o, V k o)) Z)
    (hS : IsPolarToInvariants S ∧ IsFixedByStabilizer Z S) :
    radius ((w.spanUniv_8 J X ⊞₂ S) ⊞₂ entropyFiltration w.W (fun o k => V k o)) ^ 2 =
      radius (w.spanUniv_8 J X) ^ 2 + radius S ^ 2 + H (fun o k => V k o) := by
  rw [← w.spanUnivIdentity_11 J X V Z S indepInProof_41 hZImpl hS]
  obtain ⟨hyA, hIndep_15, hind, distInProof_15, hIndep_16, hBoundaryEqCanonicalHeights⟩ := w.submoduleMatrixGt_7 J X V indepInProof_41
  have hPc : IsFixedByStabilizer (fun o k => (X k o, V k o)) (w.spanUniv_8 J X ⊞₂ entropyFiltration w.W (fun o k => V k o)) ∧
      IsPolarToInvariants (w.spanUniv_8 J X ⊞₂ entropyFiltration w.W (fun o k => V k o)) :=
    (submoduleMatrix_19 w.toSubmoduleMaskElimMaskData _).box _ hyA _ hIndep_15
  have e1 := ProdUniqueHunivTheory.matrixIdentity_182 w.toSubmoduleMaskElimMaskData hZImpl hPc hPc ⟨hS.2, hS.1⟩ ⟨hS.2, hS.1⟩
  have e2 := ProdUniqueHunivTheory.matrixIdentity_182 w.toSubmoduleMaskElimMaskData hind distInProof_15 distInProof_15 hIndep_16 hIndep_16
  simp only [ProdUniqueHunivTheory.matrixEqPow] at e1 e2
  rw [e1, e2, radius_sq_entropyFiltration_eq_entropy hBoundaryEqCanonicalHeights]
  ring

theorem PairMemDomUpperData.spanUnivIdentity_4 (indepInProof_41 : IsUniformLocal fun o k => (X k o, V k o)) (hZImpl : Indep (fun o k => (X k o, V k o)) Z)
    (hS : IsPolarToInvariants S ∧ IsFixedByStabilizer Z S) :
    (w.spanUniv_8 J X ⊞₂ entropyFiltration w.W (fun o k => V k o)) ⊞₂ S = (w.spanUniv_8 J X ⊞₂ S) ⊞₂ entropyFiltration w.W (fun o k => V k o) :=
  w.spanUnivIdentity_11 J X V Z S indepInProof_41 hZImpl hS

end ZeroFreeHalfPlane.Field.QuantitativeImpl

