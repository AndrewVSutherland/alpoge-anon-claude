module
public import P.LogMeasureWeights.LatticeResidueCounting.SqrtCard
public import P.LogMeasureWeights.LatticeResidueCounting.Submodule
public import P.LogMeasureWeights.LatticeResidueCounting.ToNNRealHH
public import P.ResidueConePoints.ProfileSpans.ValuePos
public import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.AppRangeCondition

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

namespace MulInvOfUnitValCoeUnitCoprimeTheory

open Classical in
theorem univIdentity_29 {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p]
    [PerfectRing K p] {k : ℕ} (κ : K) (hκ : κ ≠ 0) (c : Fin k → K) (hc : Function.Injective c)
    (z : Fin k → M.F) :
    frobeniusLimit p (Finset.univ.image fun j => ((κ * c j : K) : OnePoint K))
        (fun v => if h : ∃ j, ((κ * c j : K) : OnePoint K) = v then z h.choose else 0) ((0 : K) : OnePoint K) =
      frobeniusLimit p (Finset.univ.image fun j => ((c j : K) : OnePoint K))
        (fun v => if h : ∃ j, ((c j : K) : OnePoint K) = v then z h.choose else 0) ((0 : K) : OnePoint K) := by
  let γ : GL (Fin 2) K :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero !![κ, 0; 0, 1] (by simp [Matrix.det_fin_two, hκ])
  have measurableInProof_42 : (γ : Matrix (Fin 2) (Fin 2) K) = !![κ, 0; 0, 1] := rfl
  have hγ : ∀ y : K, γ • (y : OnePoint K) = ((κ * y : K) : OnePoint K) := by
    intro y
    rw [OnePoint.smul_some_eq_ite, measurableInProof_42]
    simp
  have key := imageIdentity (p := p) (N := Finset.univ.image fun j => ((c j : K) : OnePoint K))
    (z := fun v => if h : ∃ j, ((c j : K) : OnePoint K) = v then z h.choose else 0)
    (s := ((0 : K) : OnePoint K)) γ
  rw [← key, hγ, mul_zero]
  have hN : (Finset.univ.image fun j => ((c j : K) : OnePoint K)).image (γ • ·) =
      Finset.univ.image fun j => ((κ * c j : K) : OnePoint K) := by
    rw [Finset.image_image]
    congr 1
    funext j
    exact hγ (c j)
  rw [hN]
  apply rangeConditionOnePointEq
  intro v hvImpl
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hvImpl
  have hinv : γ⁻¹ • ((κ * c j : K) : OnePoint K) = ((c j : K) : OnePoint K) := by
    rw [← hγ, inv_smul_smul]
  simp only [hinv]
  have h1 : ∃ j', ((κ * c j' : K) : OnePoint K) = ((κ * c j : K) : OnePoint K) := ⟨j, rfl⟩
  have h2 : ∃ j', ((c j' : K) : OnePoint K) = ((c j : K) : OnePoint K) := ⟨j, rfl⟩
  rw [dif_pos h1, dif_pos h2]
  have e1 : h1.choose = j := by
    have := h1.choose_spec
    rw [OnePoint.coe_eq_coe] at this
    exact hc (mul_left_cancel₀ hκ this)
  have e2 : h2.choose = j := by
    have := h2.choose_spec
    rw [OnePoint.coe_eq_coe] at this
    exact hc this
  rw [e1, e2]

end MulInvOfUnitValCoeUnitCoprimeTheory

namespace PairMemDomUpperData.IdealPrimesAlgebraMapAbsNormEqData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : PairMemDomUpperData L} {ω : TotalDegreeRegularCondition} {Y : ℕ} {ζ : ℝ}
  (T : w.IdealPrimesAlgebraMapAbsNormEqData ω Y ζ)
variable {H' k : ℕ} {G : Subgroup mixedRenamingGroup} [Fintype G]

theorem derivationEqCore {P : Nat.Primes} (h7 : 7 ≤ (P : ℕ)) {n : ℕ} (hIn : w.subalgebraInProof ω) (hP : P ∈ ω.S) (hn : 1 ≤ n)
    {a c : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) (hc : MeasurableCondition n c) {E : Fin 2 → MixedSampleSpace → ZMod ((P : ℕ) ^ n)}
    (hE : IsUniformLocal (pairVariables (E 0) (E 1))) :
    w.derivationInProof.lNeCard P n ![a, c] E =
      (w.core P).evalEqZero_2 (spanRange (w.sys P h7) n a (E 0)) ⊞₂ (w.core P).evalEqZero_2 (spanRange (w.sys P h7) n c (T.submoduleZMod_23 P n (E 1))) := by
  have hu : IsUnit (ZMod.castHom (pow_dvd_pow (P : ℕ) (Nat.le_succ n)) (ZMod ((P : ℕ) ^ n))
      (T.zilberPinkHeightsIdentity P n * (T.prodMemF P n)⁻¹)) := by
    apply IsUnit.map
    refine (T.isUnitEqZMod hIn hP hn).1.mul ?_
    have h := T.isUnitInProof_25 (n := n) hIn hP
    exact isUnit_iff_exists_inv.2 ⟨T.prodMemF P n, by rw [mul_comm]; exact ZMod.mul_inv_of_unit _ h⟩
  obtain ⟨u, hu'⟩ := hu
  have h2 : T.submoduleZMod_23 P n (E 1) = fun o => (u : ZMod ((P : ℕ) ^ n)) * E 1 o := by
    funext o
    simp only [ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData.IdealPrimesAlgebraMapAbsNormEqData.submoduleZMod_23, hu']
  rw [h2, ZeroFreeHalfPlane.Cone.spanRangeIdentity_8 (w.sys P h7) hc u (IsUniformLocal.snd hE)]
  simp only [ZeroFreeHalfPlane.PairMemDomUpperData.lNeCard, LevelLift.spanIdentity_6, ZeroFreeHalfPlane.PairMemDomUpperData.coneImpl, dif_pos h7, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons]
  first | done | rfl

theorem toNNRealValuationCondition (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] {P : Nat.Primes} (h7 : 7 ≤ (P : ℕ))
    {n : ℕ} (hIn : w.subalgebraInProof ω) (hP : P ∈ ω.S) (hn : 1 ≤ n) {om : ℕ → ℝ → ℝ≥0} (hom : MeasurableCondition n om)
    {E : Fin 2 → MixedSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : IsUniformLocal (pairVariables (E 0) (E 1))) {t e : ℝ} (hY : 2 ≤ Y) (hN : 2 ≤ N')
    (hD : 0 < Fintype.card w.D) (hk : k ≤ H') (hθ : 0 < (1 / 2 + e.toNNReal : ℝ≥0))
    (hθ₁ : (1 / 2 + e.toNNReal : ℝ≥0) ≤ 1)
    (logMax_18 : ∀ b : Bool × (w.D → Fin H'), NumberField.house ((T.existsIdealMvPolynomial (w.subfieldInProof_6 β b) : 𝓞 L) : L) ≤ (Y : ℝ) ^ 2)
    (flagInProof : ∀ b : Bool × (w.D → Fin H'), T.existsIdealMvPolynomial (w.subfieldInProof_6 β b) ≠ 0) (x : Fin k → (Bool × (w.D → Fin H')) × G)
    (hgood : (T.sqrtCard (G := G) β N' t (1 / 2 + e.toNNReal) hY hN hD hk hθ hθ₁ logMax_18 flagInProof x).ValuationCondition P) :
    (T.sqrtCard (G := G) β N' t (1 / 2 + e.toNNReal) hY hN hD hk hθ hθ₁ logMax_18 flagInProof x).logSqrt P (w.A.res P)
        (w.derivationInProof.lNeCard P n ![om, om] E) =
      (w.core P).evalEqZero_2 (((k : ℝ) * t).toNNReal⁻¹ •
        (submoduleUniv (P : ℕ) (GeneralPositionImpl.onePointSubfield_3 (P : ℕ) (T.idealInProof P n ∘ w.subfieldInProof_6 β) G)
          (GeneralPositionImpl.toNNRealInProof_8 (w.sys P h7) n om (E 0) (T.submoduleZMod_23 P n (E 1)) t e (w.cardInProof_6 Y N') G (T.subringInProof β N' ∘ w.subfieldInProof_6 β))
          (T.injectiveSubfield β hk x)).ringHomBound ((0 : PrimeFieldClosure (P : ℕ)) : OnePoint (PrimeFieldClosure (P : ℕ)))) := by
  set D := T.sqrtCard (G := G) β N' t (1 / 2 + e.toNNReal) hY hN hD hk hθ hθ₁ logMax_18 flagInProof x with denInProof_12
  set x' := T.injectiveSubfield β hk x with hx'
  have errInProof_14 : P ∈ w.submoduleAddSubmonoid := hIn hP
  set c : Fin k → ℤ := fun j => T.idealInProof P n (w.subfieldInProof_6 β (x' j).1) with hc
  set onePoint_39 : AlgebraicClosureZMod P := (((T.zilberPinkHeightsIdentity P n).val : ℕ) : AlgebraicClosureZMod P) with hAlgebraMapIdentity_47
  have hgzImpl : ∀ j, D.existsIsUnitFactorial j = !![1, -T.existsIdealMvPolynomial (w.subfieldInProof_6 β (x' j).1); 0, 1] := fun j => rfl
  have elimNode : ∀ j, D.existsIdealMvPolynomial P j = ((onePoint_39 * ((c j : ℤ) : AlgebraicClosureZMod P) : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P)) := by
    intro j
    simp [LamMatrixDetEqToNNRealData.existsIdealMvPolynomial, hgzImpl, PairMemDomUpperData.lamInProof_18, errInProof_14, T.idealIdentity_12 hIn hP hn, hAlgebraMapIdentity_47, hc]
  have hValueNonneg_22 : onePoint_39 ≠ 0 := by
    obtain ⟨u, hu⟩ := (T.isUnitEqZMod hIn hP hn).1
    have hcop := ZMod.val_coe_unit_coprime u
    rw [hu] at hcop
    intro h0
    rw [hAlgebraMapIdentity_47, CharP.cast_eq_zero_iff (AlgebraicClosureZMod P) (P : ℕ)] at h0
    have hcP : Nat.Coprime (T.zilberPinkHeightsIdentity P n).val (P : ℕ) :=
      Nat.Coprime.coprime_dvd_right (dvd_pow_self _ (Nat.succ_ne_zero n)) hcop
    exact P.2.ne_one (Nat.Coprime.eq_one_of_dvd hcP.symm h0)
  have hinj : Function.Injective fun j => ((c j : ℤ) : AlgebraicClosure (ZMod (P : ℕ))) := by
    intro a b hab
    apply hgood.1
    rw [elimNode a, elimNode b]
    exact congrArg (fun y : AlgebraicClosureZMod P => ((onePoint_39 * y : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P))) hab
  have hAevalIdentity_7 : ∀ j, GeneralPositionImpl.onePointSubfield_3 (P : ℕ) (T.idealInProof P n ∘ w.subfieldInProof_6 β) G (x' j) =
      (((c j : ℤ) : PrimeFieldClosure (P : ℕ)) : OnePoint (PrimeFieldClosure (P : ℕ))) := by
    intro j
    simp [GeneralPositionImpl.onePointSubfield_3, onePointEmbedding, hc]
  have hu := T.derivationEqCore h7 hIn hP hn hom hom hE
  have hToNNRealEqNNReal : (0 : ℝ) < ((1 / 2 + e.toNNReal : ℝ≥0) : ℝ) := NNReal.coe_pos.2 hθ
  have hResIdentity_6 : ∀ j, (w.A.res P).F (D.finiteIndexInProof_2 j) =
      (1 / 2 + e.toNNReal) • (((x' j).2 : mixedRenamingGroup) • negCoordinateFiltration (w.A.res P) (w.cardInProof_6 Y N')) := by
    intro j
    show (w.A.res P).F (((PartitionPath.negativeStep ⊤ (w.cardInProof_6 Y N')).dilate ((1 / 2 + e.toNNReal : ℝ≥0) : ℝ)).move
      ((x' j).2 : mixedRenamingGroup).1) = _
    obtain ⟨I, hI⟩ := submoduleCondition (w.cardInProof_6 Y N')
    have hps : ((PartitionPath.negativeStep ⊤ (w.cardInProof_6 Y N')).dilate ((1 / 2 + e.toNNReal : ℝ≥0) : ℝ)).IsFinitelySupportedFiltration := ⟨I, hI.evalIff hToNNRealEqNNReal⟩
    rw [← GaussianGeometry.moveIdentity _ _ hps, GaussianGeometry.scale _ _ _ hθ.ne' ⟨I, hI⟩, GaussianGeometry.subgroupEquivNatAbsEq,
      GaussianGeometry.arithmeticActionLeftMulMatrix]
    rfl
  have hkerImpl : ∀ l, Setoid.ker (T.subringInProof β N' l) = Setoid.ker (T.IntermediateFieldFiniteDimensional_2 β N' l) := by
    intro l
    exact Setoid.ext fun a b => by rw [Setoid.ker_def, Setoid.ker_def]; exact (haveICountable L).injective.eq_iff
  have logHeightInProof_10 : ∀ l, (w.core P).evalEqZero_2 (entropyFiltration (w.core P).W' (T.subringInProof β N' l)) =
      (w.A.res P).F (PartitionPath.F (Setoid.ker (T.IntermediateFieldFiniteDimensional_2 β N' l))) := by
    intro l
    have h := Core.rangeStepEq (w.core P) (T.locInProof_30 β (N' := N') l)
    unfold entropyFiltration at h ⊢
    rw [hkerImpl]
    exact h
  have hpj : ∀ j, D.filterLocal j = PartitionPath.F (Setoid.ker (T.IntermediateFieldFiniteDimensional_2 β N' (w.subfieldInProof_6 β (x' j).1))) := fun j => rfl
  have hlab : (fun j => t.toNNReal • ((w.derivationInProof.lNeCard P n ![om, om] E ⊞₂ (w.A.res P).F (D.filterLocal j)) ⊞₂
      (w.A.res P).F (D.finiteIndexInProof_2 j))) = fun j => (w.core P).evalEqZero_2
        (GeneralPositionImpl.toNNRealInProof_8 (w.sys P h7) n om (E 0) (T.submoduleZMod_23 P n (E 1)) t e (w.cardInProof_6 Y N') G (T.subringInProof β N' ∘ w.subfieldInProof_6 β)
          (x' j)) := by
    funext j
    rw [hResIdentity_6 j, hu, hpj j, ← logHeightInProof_10]
    simp only [GeneralPositionImpl.toNNRealInProof_8, spanRange_8, Core.isometryDistEqEq, Core.coneIdentityMatrixEq, Core.submoduleLocEq, submoduleIdentity_10, Function.comp]
    rfl
  have hOnePointIdentity_6 : D.existsIdealMvPolynomial P = fun j => ((onePoint_39 * ((c j : ℤ) : AlgebraicClosureZMod P) : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P)) := funext elimNode
  unfold LamMatrixDetEqToNNRealData.logSqrt submoduleUniv
  rw [submoduleIdentity_2, Core.isometryDistEqEq]
  congr 1
  rw [hOnePointIdentity_6]
  refine (MulInvOfUnitValCoeUnitCoprimeTheory.univIdentity_29 (P : ℕ) onePoint_39 hValueNonneg_22 (fun j => ((c j : ℤ) : AlgebraicClosureZMod P)) hinj
    (fun j => t.toNNReal • ((w.derivationInProof.lNeCard P n ![om, om] E ⊞₂ (w.A.res P).F (D.filterLocal j)) ⊞₂
      (w.A.res P).F (D.finiteIndexInProof_2 j)))).trans ?_
  refine (ZeroFreeHalfPlane.univIdentity_20 (P : ℕ) (fun j => (((c j : ℤ) : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P))) c (fun j => rfl)
    (fun j => t.toNNReal • ((w.derivationInProof.lNeCard P n ![om, om] E ⊞₂ (w.A.res P).F (D.filterLocal j)) ⊞₂
      (w.A.res P).F (D.finiteIndexInProof_2 j)))).trans ?_
  refine Eq.trans ?_ (congrArg (w.core P).evalEqZero_2 (ZeroFreeHalfPlane.univIdentity_20 (P : ℕ)
    (fun j => GeneralPositionImpl.onePointSubfield_3 (P : ℕ) (T.idealInProof P n ∘ w.subfieldInProof_6 β) G (x' j)) c hAevalIdentity_7 fun j =>
      GeneralPositionImpl.toNNRealInProof_8 (w.sys P h7) n om (E 0) (T.submoduleZMod_23 P n (E 1)) t e (w.cardInProof_6 Y N') G (T.subringInProof β N' ∘ w.subfieldInProof_6 β)
        (x' j))).symm
  rw [appIncGt (w.core P) c hinj]
  exact congrArg (fun z => hZImpl (P : ℕ) c z 0) hlab

end PairMemDomUpperData.IdealPrimesAlgebraMapAbsNormEqData

end ZeroFreeHalfPlane.Field.QuantitativeImpl
