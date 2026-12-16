module

public import P.ResidueConePoints.TransvectionCones.SubmoduleZMod
public import P.GaloisReductionEstimates.RationalPointHeights.SubmoduleZMod
public import P.GaloisPrimeEstimates.PrimeFamilies.LamMatrix
public import P.GaloisPrimeEstimates.PrimeDigitElements.ToFunInr
public import P.ResidueConePoints.TransvectionCones.AlgebraicIndependentAlgebraic

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ArtinLSeries.GaloisConjugateShifts.BijectiveChooseEqZeroOfLtTheory.SubmoduleCondition_2

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.GaloisConjugateShifts ArtinLSeries.GaloisConjugateShifts.BijectiveChooseEqZeroOfLtTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem zModGtSubmoduleCondition {w : PairMemDomUpperData L} {ω : TotalDegreeRegularCondition} {S G : ℝ} (hreg : w.UltrafilterFilterAtTopUniformOnData ω S G) {n r : ℕ} {κ : Type}
    [Fintype κ] [DecidableEq κ] {q₂ q₃ m : ℕ} [NeZero q₂] [NeZero q₃] [NeZero m] (hValueNonneg_42 : q₃ = q₂ * m)
    (hbig : ContainsSpecialLinearImpl ω S n q₂) (hm : (4 : ℝ) ^ r * S ^ 30 ≤ m)
    (finiteIndexInProof_34 : MatrixPosCardBitsData ω S n fun _ : κ × Fin (r + 1) × w.D => q₃) (v : ℤ) (hvImpl : 1 ≤ v ∧ v ≤ 3)
    (Z : κ × Fin (r + 1) → MixedSampleSpace → expIdentity w.D q₂) (U : κ × Fin (r + 1) → MixedSampleSpace → expIdentity w.D m)
    (hZU : IsUniformLocal (pairVariables (fun o ν => Z ν o) fun o ν => U ν o)) {P : Nat.Primes} (hP : P ∈ ω.S) :
    ∃ (F₀ : κ × Fin (r + 1) → MixedSampleSpace → w.D → ZMod ((P : ℕ) ^ n))
      (Q : κ × Fin (r + 1) → MixedSampleSpace → w.D → Fin (q₂ / (P : ℕ) ^ n))
      (ψ : κ × Fin (r + 1) × w.D → (κ × Fin (r + 1) → expIdentity w.D m) → ZMod ((P : ℕ) ^ n)),
      IsUniformLocal (pairVariables (pairVariables (fun o x => F₀ x o) fun o x => Q x o) fun o ν => U ν o) ∧
      (∀ x j, eventProbability (fun o => (((Z x o j).val : ℕ) : ℤ) ≠
        (((F₀ x o j).val : ℕ) : ℤ) + (((P : ℕ) ^ n : ℕ) : ℤ) * ((Q x o j : ℕ) : ℤ)) ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q₂) ∧
      ZeroFreeHalfPlane.SubmoduleCondition_2 (rankLeMinpoly S) (fun (ν : κ × Fin (r + 1) × w.D) o =>
          ProjectiveLineCones.aevalIdentity_6 (v : ZMod ((P : ℕ) ^ n)) (fun l => F₀ (ν.1, l) o ν.2.2) ν.2.1 + ψ ν fun x => U x o)
        (fun ν => ArithmeticProofFramework.ResidueGeometry.lieLeNorm (submoduleZMod_71 w q₂ m q₃ v Z U ν)) := by
  classical
  subst hValueNonneg_42
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hSumMemRange : (P : ℕ) ^ n ≤ q₂ := by
    have h := hbig P hP
    have h1 : (1 : ℝ) ≤ S ^ 80 := one_le_pow₀ hS1
    have h0 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ n := by positivity
    have h2 : (((P : ℕ) ^ n : ℕ) : ℝ) ≤ q₂ := by push_cast; nlinarith
    exact_mod_cast h2
  let e₁ : ((κ × Fin (r + 1) → expIdentity w.D q₂) × (κ × Fin (r + 1) → expIdentity w.D m)) ≃
      ((κ × Fin (r + 1) × w.D → ZMod q₂) × (κ × Fin (r + 1) → expIdentity w.D m)) :=
    { toFun := fun p => (fun ν => p.1 (ν.1, ν.2.1) ν.2.2, p.2)
      invFun := fun p => (fun x j => p.1 (x.1, x.2, j), p.2)
      left_inv := fun p => rfl
      right_inv := fun p => rfl }
  have evalInProof_31 : IsUniformLocal (pairVariables (fun o (ν : κ × Fin (r + 1) × w.D) => Z (ν.1, ν.2.1) o ν.2.2) fun o ν => U ν o) :=
    ExportDependsOnTheory.submoduleIndep hZU e₁
  obtain ⟨hX, hUuImpl, hI⟩ := indepIff.1 evalInProof_31
  obtain ⟨E₀, Q₀, hGt_9, hind, hpr⟩ := expIdentityLePow (q := fun _ : κ × Fin (r + 1) × w.D => q₂)
    (X := fun ν o => Z (ν.1, ν.2.1) o ν.2.2) hX hUuImpl.1 hI (m := (P : ℕ) ^ n) (fun _ => hSumMemRange)
  have hAddEqBy_183 : IsUniformLocal (pairVariables (fun o (ν : κ × Fin (r + 1) × w.D) => (E₀ ν o, Q₀ ν o)) fun o ν => U ν o) := by
    refine indepIff.2 ⟨hGt_9, hUuImpl, hind.mono (fun o o' h => ?_) (fun _ _ h => h)⟩
    have h1 := congrArg (fun t => t.2.1) h
    have h2 := congrArg (fun t => t.2.2) h
    funext ν
    exact Prod.ext (congrFun h1 ν) (congrFun h2 ν)
  let g : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ := ProjectiveLineCones.matrixInProof_53 r v
  have hgU : IsUnit (g.map (Int.cast : ℤ → ZMod (q₂ * m))) := by
    rw [DetOfIsUpperTriangularChooseEqZeroTheory.matrixIdentity_796]
    exact DetOfIsUpperTriangularChooseEqZeroTheory.isUnitMatrix_11 r _
  let G : MixedSampleSpace → κ × Fin (r + 1) × w.D → ZMod q₂ × ZMod m := fun o ν =>
    (Z (ν.1, ν.2.1) o ν.2.2, U (ν.1, ν.2.1) o ν.2.2)
  let hDLeG : ((κ × Fin (r + 1) → expIdentity w.D q₂) × (κ × Fin (r + 1) → expIdentity w.D m)) ≃
      (κ × Fin (r + 1) × w.D → ZMod q₂ × ZMod m) :=
    { toFun := fun p ν => (p.1 (ν.1, ν.2.1) ν.2.2, p.2 (ν.1, ν.2.1) ν.2.2)
      invFun := fun f => (fun (x : κ × Fin (r + 1)) (j : w.D) => (f (x.1, x.2, j)).1,
        fun (x : κ × Fin (r + 1)) (j : w.D) => (f (x.1, x.2, j)).2)
      left_inv := fun p => rfl
      right_inv := fun f => rfl }
  have hG : IsUniformLocal G := ExportDependsOnTheory.submoduleIndep hZU hDLeG
  let W : κ → w.D → MixedSampleSpace → Fin (r + 1) → ZMod (q₂ * m) := fun b ι o l =>
    MeasureRealBiUnionFinsetLeValNatTheory.algebraicIndependentAlgebraic q₂ m (Z (b, l) o ι, U (b, l) o ι)
  have hW : ∀ b ι, IsUniformLocal (W b ι) := by
    intro b ι
    have h1 : IsUniformLocal (fun o (l : Fin (r + 1)) => G o (b, l, ι)) :=
      ZeroFreeHalfPlane.Field.BasisPrimesNeZeroData.ValMkPiSplitAtTheory.elimInProof_2.posGt hG (f := fun l => (b, l, ι))
        (fun l l' h => by simpa using h)
    exact ExportDependsOnTheory.submoduleIndep h1
      (Equiv.piCongrRight fun _ => Equiv.ofBijective _ (MeasureRealBiUnionFinsetLeValNatTheory.bijectiveInProof_5 q₂ m))
  have hc : ∀ (b : κ) (ι : w.D), ∃ c : (Fin (r + 1) → ZMod m) → Fin (r + 1) → ℤ,
      eventProbability (fun o => mulVecCast (q₂ * m) g (W b ι o) ≠ c (submoduleZMod_39 q₂ m (W b ι o))) ≤
        4 * Fintype.card (Fin (r + 1)) * ((r + 1) * 4 ^ r) / m :=
    fun b ι => qLeCard q₂ m g hgU _ (DetOfIsUpperTriangularChooseEqZeroTheory.matrixLePow_32 r hvImpl) (hW b ι)
  choose c zMod_291 using hc
  let ψ : κ × Fin (r + 1) × w.D → (κ × Fin (r + 1) → expIdentity w.D m) → ZMod ((P : ℕ) ^ n) := fun ν u =>
    ((∑ l, g ν.2.1 l * ((q₂ : ℤ) * ((u (ν.1, l) ν.2.2).val : ℤ)) -
      ((q₂ * m : ℕ) : ℤ) * c ν.1 ν.2.2 (fun l => u (ν.1, l) ν.2.2) ν.2.1 : ℤ) : ZMod ((P : ℕ) ^ n))
  have hAddGt_4 : IsUniformLocal (pairVariables (pairVariables (fun o (x : κ × Fin (r + 1)) (j : w.D) => E₀ (x.1, x.2, j) o)
      fun o (x : κ × Fin (r + 1)) (j : w.D) => Q₀ (x.1, x.2, j) o) fun o ν => U ν o) := by
    let e₃ : ((κ × Fin (r + 1) × w.D → ZMod ((P : ℕ) ^ n) × Fin (q₂ / (P : ℕ) ^ n)) ×
        (κ × Fin (r + 1) → expIdentity w.D m)) ≃
        (((κ × Fin (r + 1) → w.D → ZMod ((P : ℕ) ^ n)) × (κ × Fin (r + 1) → w.D → Fin (q₂ / (P : ℕ) ^ n))) ×
          (κ × Fin (r + 1) → expIdentity w.D m)) :=
      { toFun := fun p => ((fun x j => (p.1 (x.1, x.2, j)).1, fun x j => (p.1 (x.1, x.2, j)).2), p.2)
        invFun := fun p => (fun ν => (p.1.1 (ν.1, ν.2.1) ν.2.2, p.1.2 (ν.1, ν.2.1) ν.2.2), p.2)
        left_inv := fun p => rfl
        right_inv := fun p => rfl }
    exact ExportDependsOnTheory.submoduleIndep hAddEqBy_183 e₃
  refine ⟨fun x o j => E₀ (x.1, x.2, j) o, fun x o j => Q₀ (x.1, x.2, j) o, ψ, hAddGt_4, fun x j => hpr (x.1, x.2, j), ?_, ?_⟩
  ·
    have hSupportSupLeMul : IsUniformLocal (pairVariables (fun o (ν : κ × Fin (r + 1) × w.D) => E₀ ν o) fun o ν => U ν o) := by
      obtain ⟨hCarrierBIdentity, hHUIdentity_2, hI'⟩ := indepIff.1 hAddEqBy_183
      have h2 : IsUniformLocal (pairVariables (fun o (ν : κ × Fin (r + 1) × w.D) => E₀ ν o) fun o (ν : κ × Fin (r + 1) × w.D) => Q₀ ν o) :=
        ExportDependsOnTheory.submoduleIndep hCarrierBIdentity (Equiv.arrowProdEquivProdArrow _ _ _)
      exact indepIff.2 ⟨(indepIff.1 h2).1, hHUIdentity_2, hI'.mono
        (fun o o' h => by funext ν; exact congrArg Prod.fst (congrFun h ν)) (fun _ _ h => h)⟩
    let T : (κ × Fin (r + 1) → expIdentity w.D m) → (κ × Fin (r + 1) × w.D → ZMod ((P : ℕ) ^ n)) →
        (κ × Fin (r + 1) × w.D → ZMod ((P : ℕ) ^ n)) :=
      fun u f ν => ProjectiveLineCones.aevalIdentity_6 (v : ZMod ((P : ℕ) ^ n)) (fun l => f (ν.1, l, ν.2.2)) ν.2.1 + ψ ν u
    have hT : ∀ u, Function.Bijective (T u) := by
      intro u
      refine Finite.injective_iff_bijective.1 ?_
      intro f f' h
      funext ν
      have h2 : (fun l => f (ν.1, l, ν.2.2)) = fun l => f' (ν.1, l, ν.2.2) := by
        apply (DetOfIsUpperTriangularChooseEqZeroTheory.bijectiveAevalIdentity r (v : ZMod ((P : ℕ) ^ n))).1
        funext i
        have := congrFun h (ν.1, i, ν.2.2)
        simpa [T] using this
      exact congrFun h2 ν.2.1
    obtain ⟨hPowIdentityIndepIff, -, powIdentity_9⟩ := indepIff.1 hSupportSupLeMul
    exact (Indep.mvPolynomialDvdAeval hPowIdentityIndepIff powIdentity_9 fun u => Equiv.ofBijective (T u) (hT u)).1
  · rintro ⟨b, i, ι⟩
    have hptImpl : ∀ o, (∀ l, ((Z (b, l) o ι).val : ℤ) =
          ((E₀ (b, l, ι) o).val : ℤ) + (((P : ℕ) ^ n : ℕ) : ℤ) * ((Q₀ (b, l, ι) o : ℕ) : ℤ)) →
        mulVecCast (q₂ * m) g (W b ι o) = c b ι (submoduleZMod_39 q₂ m (W b ι o)) →
        ProjectiveLineCones.aevalIdentity_6 (v : ZMod ((P : ℕ) ^ n)) (fun l => E₀ (b, l, ι) o) i + ψ (b, i, ι) (fun x => U x o) =
          submoduleInProof_2 ((P : ℕ) ^ n) (ArithmeticProofFramework.ResidueGeometry.lieLeNorm (submoduleZMod_71 w q₂ m (q₂ * m) v Z U (b, i, ι))) o := by
      intro o hz hcar
      have hAddBound_17 : submoduleZMod_39 q₂ m (W b ι o) = fun l => U (b, l) o ι := by
        funext l
        exact MeasureRealBiUnionFinsetLeValNatTheory.zModIdentity_176 q₂ m _
      rw [hAddBound_17] at hcar
      have hX : submoduleZMod_71 w q₂ m (q₂ * m) v Z U (b, i, ι) o =
          ((g.map (Int.cast : ℤ → ZMod (q₂ * m))).mulVec (W b ι o)) i := by
        rw [DetOfIsUpperTriangularChooseEqZeroTheory.matrixIdentity_796]
        rfl
      have hlift := congrFun (zModEqMulVec_2 (q₂ * m) g (W b ι o)) i
      have hvalImpl : ArithmeticProofFramework.ResidueGeometry.lieLeNorm (submoduleZMod_71 w q₂ m (q₂ * m) v Z U (b, i, ι)) o =
          (g.mulVec (artinLSeries_25 (W b ι o)) - ((q₂ * m : ℕ) : ℤ) • mulVecCast (q₂ * m) g (W b ι o)) i := by
        rw [← hlift]
        simp only [ArithmeticProofFramework.ResidueGeometry.lieLeNorm, artinLSeries_25, hX]
      have hAlgebraMapCoeff : ∀ l, ((W b ι o l).val : ℤ) = ((Z (b, l) o ι).val : ℤ) + (q₂ : ℤ) * ((U (b, l) o ι).val : ℤ) := by
        intro l
        simp only [W]
        rw [MeasureRealBiUnionFinsetLeValNatTheory.addIdentity_297]
        push_cast
        ring
      simp only [submoduleInProof_2, hvalImpl, hcar, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, artinLSeries_25, hAlgebraMapCoeff]
      have key := MeasureRealBiUnionFinsetLeValNatTheory.zModIdentity_187 (N := (P : ℕ) ^ n) (fun l => g i l) (fun l => ((Z (b, l) o ι).val : ℤ))
        (fun l => ((E₀ (b, l, ι) o).val : ℤ)) (fun l => ((U (b, l) o ι).val : ℤ))
        (fun l => ((Q₀ (b, l, ι) o : ℕ) : ℤ)) (fun l => E₀ (b, l, ι) o) (fun l => by simp) (fun l => hz l) (q₂ : ℤ)
        (((q₂ * m : ℕ) : ℤ) * c b ι (fun l => U (b, l) o ι) i)
      beta_reduce at key
      rw [key]
      congr 1
      show ((ProjectiveLineCones.matrixInProof_53 r (v : ZMod ((P : ℕ) ^ n))).mulVec fun l => E₀ (b, l, ι) o) i = _
      rw [← DetOfIsUpperTriangularChooseEqZeroTheory.matrixIdentity_796]
      simp [Matrix.mulVec, dotProduct, g]
    have hsub : ∀ o, ProjectiveLineCones.aevalIdentity_6 (v : ZMod ((P : ℕ) ^ n)) (fun l => E₀ (b, l, ι) o) i + ψ (b, i, ι) (fun x => U x o) ≠
          submoduleInProof_2 ((P : ℕ) ^ n) (ArithmeticProofFramework.ResidueGeometry.lieLeNorm (submoduleZMod_71 w q₂ m (q₂ * m) v Z U (b, i, ι))) o →
        (∃ l, ((Z (b, l) o ι).val : ℤ) ≠
          ((E₀ (b, l, ι) o).val : ℤ) + (((P : ℕ) ^ n : ℕ) : ℤ) * ((Q₀ (b, l, ι) o : ℕ) : ℤ)) ∨
        mulVecCast (q₂ * m) g (W b ι o) ≠ c b ι (submoduleZMod_39 q₂ m (W b ι o)) := by
      intro o h
      by_contra hc
      push Not at hc
      exact h (hptImpl o hc.1 hc.2)
    have h1 : (eventProbability fun o => ∃ l, ((Z (b, l) o ι).val : ℤ) ≠
          ((E₀ (b, l, ι) o).val : ℤ) + (((P : ℕ) ^ n : ℕ) : ℤ) * ((Q₀ (b, l, ι) o : ℕ) : ℤ)) ≤
        ∑ _l : Fin (r + 1), (((P : ℕ) ^ n : ℕ) : ℝ) / q₂ :=
      le_trans (MeasureRealBiUnionFinsetLeValNatTheory.sumBound_32 (fun l o => ((Z (b, l) o ι).val : ℤ) ≠
          ((E₀ (b, l, ι) o).val : ℤ) + (((P : ℕ) ^ n : ℕ) : ℤ) * ((Q₀ (b, l, ι) o : ℕ) : ℤ)))
        (Finset.sum_le_sum fun l _ => hpr (b, l, ι))
    have h2 := zMod_291 b ι
    refine le_trans (MeasureRealBiUnionFinsetLeValNatTheory.unfoldMeasureRealMonoLe_2 hsub) (le_trans (MeasureRealBiUnionFinsetLeValNatTheory.addBound_71 _ _) ?_)
    refine le_trans (add_le_add h1 h2) ?_
    have hr : (r : ℝ) + 1 ≤ S := by
      have hf := (finiteIndexInProof_34 (b, i, ι)).1
      have hltInProof_2 : (4 : ℝ) ^ r ≤ ((q₂ * m : ℕ) : ℝ) := by
        have hq1Impl : (1 : ℝ) ≤ q₂ := by exact_mod_cast NeZero.one_le
        have hPowBound_74 : (1 : ℝ) ≤ S ^ 30 := one_le_pow₀ hS1
        have h4 : (0 : ℝ) < 4 ^ r := by positivity
        push_cast
        nlinarith
      have differentiableOnEqExp : (r : ℝ) * Real.log 4 ≤ S := by
        rw [← Real.log_pow]
        exact le_trans (Real.log_le_log (by positivity) hltInProof_2) hf
      have hltInProof : (1.38 : ℝ) ≤ Real.log 4 := by
        have := Real.log_two_gt_d9
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        push_cast
        linarith
      have hr0 : (0 : ℝ) ≤ r := by positivity
      nlinarith
    have hq0Impl : (0 : ℝ) < q₂ := by exact_mod_cast NeZero.pos q₂
    have hm0 : (0 : ℝ) < m := by exact_mod_cast NeZero.pos m
    have hS0 : (0 : ℝ) < S := by linarith
    have ha : (((P : ℕ) ^ n : ℕ) : ℝ) / q₂ ≤ S⁻¹ ^ 80 := by
      rw [div_le_iff₀ hq0Impl, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
      have := hbig P hP
      push_cast
      linarith
    have hb : (4 : ℝ) ^ r / m ≤ S⁻¹ ^ 30 := by
      rw [div_le_iff₀ hm0, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
      linarith
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    have ht0Impl : 0 < S⁻¹ := inv_pos.2 hS0
    have ht1Impl : S⁻¹ ≤ 1 / 100 := by
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) hS
    have hSt : S * S⁻¹ = 1 := mul_inv_cancel₀ hS0.ne'
    have e1 : ((r : ℝ) + 1) * ((((P : ℕ) : ℝ) ^ n) / q₂) ≤ S⁻¹ ^ 79 := by
      have ha' : (((P : ℕ) : ℝ) ^ n) / q₂ ≤ S⁻¹ ^ 80 := by exact_mod_cast ha
      calc ((r : ℝ) + 1) * ((((P : ℕ) : ℝ) ^ n) / q₂) ≤ S * S⁻¹ ^ 80 := by
            apply mul_le_mul hr ha' (by positivity) hS0.le
        _ = S⁻¹ ^ 79 := by rw [pow_succ, ← mul_assoc, mul_comm S, mul_assoc, hSt, mul_one]
    have e2 : 4 * ((r : ℝ) + 1) * (((r : ℝ) + 1) * 4 ^ r) / m ≤ 4 * S⁻¹ ^ 28 := by
      have hrrImpl : ((r : ℝ) + 1) ^ 2 ≤ S ^ 2 := by
        have : (0 : ℝ) ≤ (r : ℝ) + 1 := by positivity
        nlinarith
      calc 4 * ((r : ℝ) + 1) * (((r : ℝ) + 1) * 4 ^ r) / m = 4 * ((r : ℝ) + 1) ^ 2 * (4 ^ r / m) := by ring
        _ ≤ 4 * S ^ 2 * S⁻¹ ^ 30 := by
            apply mul_le_mul (by linarith) hb (by positivity) (by positivity)
        _ = 4 * S⁻¹ ^ 28 := by
            rw [show S⁻¹ ^ 30 = S⁻¹ ^ 2 * S⁻¹ ^ 28 by ring, ← mul_assoc, mul_assoc 4, ← mul_pow, hSt, one_pow,
              mul_one]
    have e3Impl : S⁻¹ ^ 79 + 4 * S⁻¹ ^ 28 ≤ S⁻¹ ^ 20 := by
      have hMulLeMulOfNonnegLeftIdentity_5 : S⁻¹ ^ 59 ≤ 1 := pow_le_one₀ ht0Impl.le (by linarith)
      have memComplSingletonIff : 0 ≤ S⁻¹ ^ 20 := by positivity
      calc S⁻¹ ^ 79 + 4 * S⁻¹ ^ 28 = S⁻¹ ^ 20 * (S⁻¹ ^ 59 + 4 * S⁻¹ ^ 8) := by ring
        _ ≤ S⁻¹ ^ 20 * 1 := by
            apply mul_le_mul_of_nonneg_left _ memComplSingletonIff
            have hPowEqPowLeOfLeOne_4 : S⁻¹ ^ 59 ≤ S⁻¹ := pow_le_of_le_one ht0Impl.le (by linarith) (by norm_num)
            have hPowEqOnePow : S⁻¹ ^ 8 ≤ S⁻¹ := pow_le_of_le_one ht0Impl.le (by linarith) (by norm_num)
            linarith
        _ = S⁻¹ ^ 20 := mul_one _
    have e4 : ZeroFreeHalfPlane.rankLeMinpoly S = S⁻¹ ^ 20 := rfl
    rw [e4]
    linarith

end ArtinLSeries.GaloisConjugateShifts.BijectiveChooseEqZeroOfLtTheory.SubmoduleCondition_2
