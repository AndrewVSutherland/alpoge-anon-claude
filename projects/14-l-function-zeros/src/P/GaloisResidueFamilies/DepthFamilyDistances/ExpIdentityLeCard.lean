module

public import P.GaloisResidueFamilies.DepthFamilyDistances.ZModLePow
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.PowLeMatrix
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.BasisOneLeCardLeHouseData

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.EquivFunApplyEquivFunSymmApplyTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem posOfNeZeroNeZeroEq_5 {m q : ℕ} [NeZero m] {v₁ v₂ : ZMod m} {θ₁ θ₂ : Fin (q / m)}
    (h : ((v₁.val + m * (θ₁ : ℕ) : ℕ) : ZMod q) = ((v₂.val + m * (θ₂ : ℕ) : ℕ) : ZMod q)) :
    v₁ = v₂ ∧ θ₁ = θ₂ := by
  have hm0 : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hlt : ∀ (v : ZMod m) (θ : Fin (q / m)), v.val + m * (θ : ℕ) < q := fun v θ => by
    have hvImpl := ZMod.val_lt v
    have hθ : (θ : ℕ) + 1 ≤ q / m := θ.2
    calc v.val + m * (θ : ℕ) < m + m * (θ : ℕ) := by omega
      _ = m * ((θ : ℕ) + 1) := by ring
      _ ≤ m * (q / m) := Nat.mul_le_mul_left _ hθ
      _ ≤ q := Nat.mul_div_le q m
  have h2 := congrArg ZMod.val h
  rw [ZMod.val_cast_of_lt (hlt _ _), ZMod.val_cast_of_lt (hlt _ _)] at h2
  have hv1 := ZMod.val_lt v₁
  have hv2Impl := ZMod.val_lt v₂
  have e1 : v₁.val = v₂.val := by
    have h3 := congrArg (· % m) h2
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv1, Nat.mod_eq_of_lt hv2Impl] at h3
    exact h3
  refine ⟨ZMod.val_injective _ e1, Fin.ext ?_⟩
  have h4 : m * (θ₁ : ℕ) = m * (θ₂ : ℕ) := by omega
  exact Nat.eq_of_mul_eq_mul_left hm0 h4

theorem reprIdentity_32 {D O : Type} [Fintype D] [DecidableEq D] [CommRing O] (b : Module.Basis D ℤ O)
    (c : D → ℤ) (j : D) : b.repr (∑ i, c i • b i) j = c j := by
  rw [← b.equivFun_symm_apply, ← b.equivFun_apply, LinearEquiv.apply_symm_apply]

open Classical in
theorem expIdentityLeCard_10 (w : PairMemDomUpperData L) {P : Nat.Primes} (hP : P ∈ w.submoduleAddSubmonoid) {n q : ℕ} [NeZero q]
    [NeZero ((P : ℕ) ^ n)] {X : MixedSampleSpace → expIdentity w.D q} (hX : IsUniformLocal X) (hm : (P : ℕ) ^ n ≤ q) :
    ∃ (Θ : Type) (_ : Fintype Θ) (_ : DecidableEq Θ) (E : Unit × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ n))
      (Q : MixedSampleSpace → Θ) (dec : (Unit × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) × Θ → expIdentity w.D q),
      Function.Injective dec ∧ IsUniformLocal (pairVariables (fun o i => E i o) Q) ∧
        w.ScCondition P n ((Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q) E (fun _ => w.submoduleInProof_5 1 X) ∧
        eventProbability (fun o => X o ≠ dec ((fun i => E i o), Q o)) ≤
          (Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q := by
  set m := (P : ℕ) ^ n with hMEqAdd
  let submoduleExpIdentity_32 : Unit → MixedSampleSpace → expIdentity w.D q := fun _ => X
  have hXLeExp : IsUniformLocal fun o (α : Unit) => submoduleExpIdentity_32 α o :=
    ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.submoduleIndep hX (Equiv.funUnique Unit (expIdentity w.D q)).symm
  obtain ⟨F, Q', hAevalEqDerivation, -, hUnivGtGood⟩ := indepLeCard (m := m) (fun _ : Unit => w.linearIndependentMemSubmodule 1) (q := fun _ => q) hXLeExp
    (Z := fun _ : MixedSampleSpace => ()) (ArithmeticProofFramework.ResidueGeometry.AbsSubLeExpectEqSumDivCardTheory.locGtC ()) (ArithmeticProofFramework.ResidueGeometry.AbsSubLeExpectEqSumDivCardTheory.indepGt hXLeExp.1)
    (fun _ => hm)
  let mvPolynomialInProof_19 : (L ≃ₐ[ℚ] L) → 𝓞 L →+* ZMod m := fun τ' =>
    (w.primesZMod P hP n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')
  have hb : Function.Bijective (euclideanSpaceSpace (w.linearIndependentMemSubmodule 1) mvPolynomialInProof_19) := w.bijectiveGtMulSemiringAction hP n
  let SubmoduleSpanCondition_3 := Equiv.ofBijective _ hb
  have hinv : ∀ x, SubmoduleSpanCondition_3.symm (euclideanSpaceSpace (w.linearIndependentMemSubmodule 1) mvPolynomialInProof_19 x) = x := fun x => SubmoduleSpanCondition_3.symm_apply_apply x
  let G : (Unit → expIdentity w.D m × (w.D → Fin (q / m))) ≃
      ((Unit × (L ≃ₐ[ℚ] L) → ZMod m) × (w.D → Fin (q / m))) :=
    { toFun := fun f => (fun i => euclideanSpaceSpace (w.linearIndependentMemSubmodule 1) mvPolynomialInProof_19 (f ()).1 i.2, (f ()).2)
      invFun := fun g _ => (SubmoduleSpanCondition_3.symm fun τ => g.1 ((), τ), g.2)
      left_inv := fun f => by
        funext u
        cases u
        simp only [hinv]
      right_inv := fun g => by
        refine Prod.ext ?_ rfl
        funext i
        obtain ⟨u, τ⟩ := i
        cases u
        exact congrFun (SubmoduleSpanCondition_3.apply_symm_apply fun τ => g.1 ((), τ)) τ }
  have pairInProof_27 : IsUniformLocal (pairVariables (fun o (i : Unit × (L ≃ₐ[ℚ] L)) => euclideanSpaceSpace (w.linearIndependentMemSubmodule 1) mvPolynomialInProof_19 (F () o) i.2)
      fun o => Q' () o) :=
    ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.submoduleIndep hAevalEqDerivation G
  have hgood : ∀ o, lieLeNorm (w.linearIndependentMemSubmodule 1) (X o) = lieLeNorm (w.linearIndependentMemSubmodule 1) (F () o) +
      (m : ℤ) • ∑ j, ((Q' () o j : ℕ) : ℤ) • w.linearIndependentMemSubmodule 1 j →
      ∀ j, (((X o j).val : ℕ) : ℤ) = (((F () o j).val : ℕ) : ℤ) + (m : ℤ) * ((Q' () o j : ℕ) : ℤ) := by
    intro o ho j
    have h1 := congrArg (fun x => (w.linearIndependentMemSubmodule 1).repr x j) ho
    simp only [map_add, map_zsmul, Finsupp.add_apply, Finsupp.smul_apply, reprIdentity, reprIdentity_32,
      smul_eq_mul] at h1
    exact h1
  have hrd : ∀ a, w.fractionRingAlgebraMap P n a = w.primesZMod P hP n a := fun a => by
    unfold PairMemDomUpperData.fractionRingAlgebraMap
    split_ifs
    rfl
  refine ⟨w.D → Fin (q / m), inferInstance, inferInstance,
    fun i o => euclideanSpaceSpace (w.linearIndependentMemSubmodule 1) mvPolynomialInProof_19 (F () o) i.2, fun o => Q' () o,
    fun p j => (((SubmoduleSpanCondition_3.symm fun τ => p.1 ((), τ)) j).val + m * ((p.2 j : Fin (q / m)) : ℕ) : ℕ),
    ?_, ?_, ⟨?_, fun α τ' => ?_⟩, ?_⟩
  · intro p₁ p₂ h12
    have hj : ∀ j, (SubmoduleSpanCondition_3.symm fun τ => p₁.1 ((), τ)) j = (SubmoduleSpanCondition_3.symm fun τ => p₂.1 ((), τ)) j ∧ p₁.2 j = p₂.2 j :=
      fun j => posOfNeZeroNeZeroEq_5 (congrFun h12 j)
    have h1 : (SubmoduleSpanCondition_3.symm fun τ => p₁.1 ((), τ)) = SubmoduleSpanCondition_3.symm fun τ => p₂.1 ((), τ) := funext fun j => (hj j).1
    have h1Impl := SubmoduleSpanCondition_3.symm.injective h1
    refine Prod.ext (funext fun i => ?_) (funext fun j => (hj j).2)
    obtain ⟨u, τ⟩ := i
    cases u
    exact congrFun h1Impl τ
  · convert pairInProof_27 using 1
  · convert ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.submoduleSubmoduleHA pairInProof_27 using 1
  · have hsub : ∀ o, euclideanSpaceSpace (w.linearIndependentMemSubmodule 1) mvPolynomialInProof_19 (F () o) τ' ≠ w.fractionRingAlgebraMap P n (τ' • w.submoduleInProof_5 1 X o) →
        lieLeNorm (w.linearIndependentMemSubmodule 1) (X o) ≠ lieLeNorm (w.linearIndependentMemSubmodule 1) (F () o) + (m : ℤ) • ∑ j, ((Q' () o j : ℕ) : ℤ) • w.linearIndependentMemSubmodule 1 j := by
      intro o ho heq
      apply ho
      rw [hrd]
      show _ = (w.primesZMod P hP n) (τ' • lieLeNorm (w.linearIndependentMemSubmodule 1) (X o))
      rw [heq]
      change _ = mvPolynomialInProof_19 τ' (lieLeNorm (w.linearIndependentMemSubmodule 1) (F () o) + (m : ℤ) • ∑ j, ((Q' () o j : ℕ) : ℤ) • w.linearIndependentMemSubmodule 1 j)
      rw [map_add, map_zsmul, zsmul_eq_mul]
      simp only [Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero]
      rw [zModIdentity_17]
      simp only [euclideanSpaceSpace, ZMod.natCast_zmod_val]
    exact (measureReal_mono fun o ho => hsub o ho).trans (hUnivGtGood ())
  · have hsub : ∀ o, X o ≠ (fun j => ((((SubmoduleSpanCondition_3.symm fun τ => euclideanSpaceSpace (w.linearIndependentMemSubmodule 1) mvPolynomialInProof_19 (F () o) τ) j).val +
        m * ((Q' () o j : Fin (q / m)) : ℕ) : ℕ) : ZMod q)) →
        lieLeNorm (w.linearIndependentMemSubmodule 1) (X o) ≠ lieLeNorm (w.linearIndependentMemSubmodule 1) (F () o) + (m : ℤ) • ∑ j, ((Q' () o j : ℕ) : ℤ) • w.linearIndependentMemSubmodule 1 j := by
      intro o ho heq
      apply ho
      funext j
      have h1 := hgood o heq j
      have h2 : (X o j).val = (F () o j).val + m * (Q' () o j : ℕ) := by exact_mod_cast h1
      rw [show (SubmoduleSpanCondition_3.symm fun τ => euclideanSpaceSpace (w.linearIndependentMemSubmodule 1) mvPolynomialInProof_19 (F () o) τ) = F () o from hinv _, ← h2,
        ZMod.natCast_zmod_val]
    exact (measureReal_mono fun o ho => hsub o ho).trans (hUnivGtGood ())

end ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.EquivFunApplyEquivFunSymmApplyTheory
