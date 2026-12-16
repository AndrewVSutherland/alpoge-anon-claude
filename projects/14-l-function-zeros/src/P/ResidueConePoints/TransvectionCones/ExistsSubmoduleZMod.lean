module

public import P.ResidueConePoints.TransvectionCones.FinRangeReverse
public import P.GaloisPrimeEstimates.ModulusChanges.SpanUniv
public import P.ResidueConePoints.PrimewiseSpans.SrcCompatAevalIffTgtData
public import P.ResidueConePoints.TransvectionCones.AddBound
public import P.ResidueConePoints.TransvectionCones.DistLePow
public import P.ResidueConePoints.TransvectionCones.AppIncGt
public import P.ResidueConePoints.TransvectionCones.UnfoldFinRangeEq

@[expose] public section

open scoped NNReal BigOperators NumberField

noncomputable section

namespace ArtinLSeries.GaloisConjugateShifts

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem existsSubmoduleZMod_7 (w : PairMemDomUpperData L) {P : Nat.Primes} (hP : P ∈ w.submoduleAddSubmonoid) (h7 : 7 ≤ (P : ℕ)) {n r : ℕ} [NeZero ((P : ℕ) ^ n)]
    {ν Θ : Type} [Fintype ν] [DecidableEq ν] [Fintype Θ] {S : ℝ} (hS : 100 ≤ S) {q₁ : ℕ} [NeZero q₁]
    (hq₁ : ((P : ℕ) : ℝ) ^ n * S ^ 80 ≤ q₁)
    (hcard : (Fintype.card ((Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S)
    (X : Fin (r + 1) × ν → MixedSampleSpace → expIdentity w.D q₁) {T : MixedSampleSpace → Θ} (hU : IsUniformLocal (pairVariables (fun o x => X x o) T))
    (hH : H (pairVariables (fun o x => X x o) T) ≤ S ^ 2) (B : Fin (r + 1) → FamElimInrDepNilData)
    (hB : ∀ l, (B l).Is (pairVariables T fun o (x : {x : Fin (r + 1) × ν // x.1 < l}) => X x o))
    (hoff : ∀ l, (B l).LocSetoidCondition fun o (x : {x : Fin (r + 1) × ν // l ≤ x.1}) => X x o) :
    ∃ (F : (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ n))
      (Q : Fin (r + 1) × ν → MixedSampleSpace → w.D → Fin (q₁ / (P : ℕ) ^ n)),
      w.ScCondition P n ((Fintype.card w.D : ℝ) * ((P : ℕ) ^ n : ℕ) / q₁) F (fun x => w.submoduleInProof_5 1 (X x)) ∧
      IsUniformLocal (pairVariables (pairVariables (fun o i => F i o) fun o x => Q x o) T) ∧
      ∀ (A : (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0), (∀ i, MeasurableCondition n (A i)) →
      ∀ ϱ : ℝ≥0, (ϱ : ℝ) ≤ S → (∀ i, ∀ μ ∈ ArithmeticProofFramework.PrimePowerModules.windowRange (P : ℕ), A i 0 μ ≤ ϱ) →
      ∀ (u : (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → (ZMod ((P : ℕ) ^ n))ˣ)
        (φ : (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → Θ → ((Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) →
          (Fin (r + 1) × ν → w.D → Fin (q₁ / (P : ℕ) ^ n)) → ZMod ((P : ℕ) ^ n)),
        (∀ i t (Y Y' : (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n))
          (R R' : Fin (r + 1) × ν → w.D → Fin (q₁ / (P : ℕ) ^ n)),
          (∀ j, j.1.1 < i.1.1 → Y j = Y' j) → (∀ x, x.1 < i.1.1 → R x = R' x) → φ i t Y R = φ i t Y' R') →
        dist (finRangeReverse (w.A.res P) B ϱ (w.derivationInProof.lNeCard P n A fun i o =>
            (u i : ZMod ((P : ℕ) ^ n)) * F i o + φ i (T o) (fun j => F j o) fun x => Q x o))
          (w.derivationInProof.lNeCard P n A F) ≤ 6 * (r + 1) * S ^ (-13 : ℝ) := by
  classical
  haveI := (w.core P).dense
  set m : ℕ := (P : ℕ) ^ n with hm
  have hPowEqOneLePow_33 : (1 : ℝ) ≤ S ^ 80 := one_le_pow₀ (by linarith)
  have hmqImpl : m ≤ q₁ := by
    have h : (m : ℝ) ≤ q₁ := by
      calc (m : ℝ) = ((P : ℕ) : ℝ) ^ n := by simp [hm]
        _ ≤ ((P : ℕ) : ℝ) ^ n * S ^ 80 := le_mul_of_one_le_right (by positivity) hPowEqOneLePow_33
        _ ≤ q₁ := hq₁
    exact_mod_cast h
  obtain ⟨F₀, Q, hAevalEqDerivation, hX⟩ := addBound_273 (ι := Fin (r + 1) × ν) (D := w.D) (m := m) hmqImpl hU
  let mvPolynomialInProof_19 : (L ≃ₐ[ℚ] L) → 𝓞 L →+* ZMod m := fun τ' =>
    (w.primesZMod P hP n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')
  have hb : Function.Bijective (euclideanSpaceSpace (w.linearIndependentMemSubmodule 1) mvPolynomialInProof_19) := w.bijectiveGtMulSemiringAction hP n
  let realInProof_84 : expIdentity w.D m ≃ ((L ≃ₐ[ℚ] L) → ZMod m) := Equiv.ofBijective _ hb
  refine ⟨fun i o => realInProof_84 (F₀ i.1 o) i.2, Q, ⟨?_, ?_⟩, ?_, ?_⟩
  · convert expIdentityZModGt (w.linearIndependentMemSubmodule 1) mvPolynomialInProof_19 hb hAevalEqDerivation.computableGt.computableGt using 1 <;> first | rfl | exact Subsingleton.elim _ _ | skip
  · intro α τ'
    have hrd : ∀ a, w.fractionRingAlgebraMap P n a = w.primesZMod P hP n a := fun a => by rw [PairMemDomUpperData.fractionRingAlgebraMap, dif_pos hP]; rfl
    have hsub : ∀ o, realInProof_84 (F₀ α o) τ' ≠ w.fractionRingAlgebraMap P n (τ' • w.submoduleInProof_5 1 (X α) o) →
        ∃ j : w.D, (((X α o j).val : ℕ) : ℤ) ≠ (((F₀ α o j).val : ℕ) : ℤ) + (m : ℤ) * ((Q α o j : ℕ) : ℤ) := by
      intro o ho
      by_contra hc
      push_neg at hc
      apply ho
      have hYSubsetMulAction : F₀ α o = fun j => ((((X α o j).val : ℕ) : ℤ) : ZMod m) := by
        funext j
        have h := congrArg (fun z : ℤ => (z : ZMod m)) (hc j)
        simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero,
          ZMod.natCast_zmod_val] at h
        rw [Int.cast_natCast]
        exact h.symm
      show euclideanSpaceSpace (w.linearIndependentMemSubmodule 1) mvPolynomialInProof_19 (F₀ α o) τ' = _
      rw [hYSubsetMulAction, hrd]
      simp only [euclideanSpaceSpace, mvPolynomialInProof_19, PairMemDomUpperData.submoduleInProof_5, ZeroFreeHalfPlane.Field.lieLeNorm, RingHom.comp_apply, MulSemiringAction.toRingHom_apply,
        Finset.smul_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_comm τ' (((X α o j).val : ℤ)), map_zsmul, zsmul_eq_mul]
    calc eventProbability (fun o => realInProof_84 (F₀ α o) τ' ≠ w.fractionRingAlgebraMap P n (τ' • w.submoduleInProof_5 1 (X α) o))
        ≤ eventProbability (fun o => ∃ j : w.D, (((X α o j).val : ℕ) : ℤ) ≠
            (((F₀ α o j).val : ℕ) : ℤ) + (m : ℤ) * ((Q α o j : ℕ) : ℤ)) :=
          MeasureTheory.measureReal_mono (fun o ho => hsub o ho)
      _ ≤ ∑ j : w.D, eventProbability (fun o => (((X α o j).val : ℕ) : ℤ) ≠
            (((F₀ α o j).val : ℕ) : ℤ) + (m : ℤ) * ((Q α o j : ℕ) : ℤ)) := ToRingHomApplyMeasureRealBiUnionTheory.sumBound_4 _
      _ ≤ ∑ _j : w.D, (m : ℝ) / q₁ := Finset.sum_le_sum fun j _ => hX α j
      _ = (Fintype.card w.D : ℝ) * ((P : ℕ) ^ n : ℕ) / q₁ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc]
  · let iooCarrier : (Fin (r + 1) × ν → expIdentity w.D m) ≃ ((Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → ZMod m) :=
      (Equiv.piCongrRight fun _ => realInProof_84).trans (Equiv.curry _ _ _).symm
    have h := ExportDependsOnTheory.submoduleIndep hAevalEqDerivation ((iooCarrier.prodCongr (Equiv.refl _)).prodCongr (Equiv.refl _))
    convert h using 1 <;> first | exact Subsingleton.elim _ _ | (funext o; rfl) | rfl
  · intro A hA ϱ realInProof_91 hLamBound_3 u φ hφ
    have mkRep : ∀ E : MixedSampleSpace → (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → ZMod m,
        w.derivationInProof.lNeCard P n A (fun i o => E o i) = (w.derivationInProof.core P).evalEqZero_2 (ZeroFreeHalfPlane.Cone.lNeCard (w.derivationInProof.sys P h7) n A E) := by
      intro E
      simp only [ZeroFreeHalfPlane.PairMemDomUpperData.lNeCard, ZeroFreeHalfPlane.Cone.lNeCard, ZeroFreeHalfPlane.spanIdentity_10]
      congr 1
      funext i
      simp only [ZeroFreeHalfPlane.PairMemDomUpperData.coneImpl, dif_pos h7]
    have hL : ∀ l : Fin (r + 1), Loc (pairVariables T fun o (x : {x : Fin (r + 1) × ν // x.1 < l}) => X x o) :=
      fun l => hU.1.comp (fun z : (Fin (r + 1) × ν → expIdentity w.D q₁) × Θ =>
        (z.2, fun x : {x : Fin (r + 1) × ν // x.1 < l} => z.1 x.1))
    have e1 := mkRep fun o i =>
      (u i : ZMod m) * realInProof_84 (F₀ i.1 o) i.2 + φ i (T o) (fun j => realInProof_84 (F₀ j.1 o) j.2) fun x => Q x o
    have e2 := mkRep fun o i => realInProof_84 (F₀ i.1 o) i.2
    simp only [] at e1 e2 ⊢
    rw [e1, e2]
    erw [← FoldlFinRangeTheory.unfoldFinRangeEq (w.derivationInProof.core P) B hB hL, (w.derivationInProof.core P).isometryInProof.dist_eq]
    exact distLePow_25 (w.derivationInProof.sys P h7) hS hq₁ hcard X hU hH B hB hoff F₀ Q hAevalEqDerivation hX realInProof_84 A hA ϱ realInProof_91 hLamBound_3 u φ hφ

end ArtinLSeries.GaloisConjugateShifts
