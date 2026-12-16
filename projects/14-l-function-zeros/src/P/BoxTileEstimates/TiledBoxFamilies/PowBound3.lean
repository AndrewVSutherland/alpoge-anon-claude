module
public import P.BoxTileEstimates.TiledBoxFamilies.PrimePrimeLogPosTilesData
public import P.GaloisPrimeEstimates.TruncatedTowers.MulBound2
public import P.GaloisPrimeEstimates.ScaleParameters.RangeIoi
public import P.Framework.PrimePowerFiltrations.EquivariantRules.LocLeAdd
public import P.Framework.PrimePowerFiltrations.EquivariantRules.DisjointBound
public import P.GaloisPrimeEstimates.ResidueCoordinates.EvalEqZero

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.ValLtCardEquivTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.BoxShearEstimates ArtinLSeries.BoxTileEstimates

theorem zModLeMul {Pl rInProof_4 σ : Type} [Fintype σ] [DecidableEq σ] (e : InjectiveElimCondition Pl rInProof_4 σ)
    {N Q Q₂ : σ → ℕ} [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] [∀ α, NeZero (Q₂ α)] (u : ℤ) {t : ℝ}
    (ht : 0 ≤ t) (hN : ∀ α, (N α : ℝ) ≤ t * Q α) (hQ : ∀ α, (Q α : ℝ) ≤ t * Q₂ α)
    (hMatrixBound : ∀ π, |(u : ℝ)| * Q (e.lo π) ≤ t * Q (e.up π))
    {B' : MixedSampleSpace → Box Q} {Z : MixedSampleSpace → Box N} {D : MixedSampleSpace → Box Q₂} (hU : IsUniformLocal fun o => (B' o, Z o, D o)) (α : σ) :
    eventProbability (fun o => lieLeNorm (mvPolynomialPolynomial_2 (fun o => e.mvPolynomialDvdAeval u (D o) α) (lieLeNorm fun o => e.mvPolynomialDvdAeval u (zMod_2 (B' o) (Z o)) α)) o ≠
      lieLeNorm (fun o => e.mvPolynomialDvdAeval u (zMod_2 (D o + fun β => ((B' o β).val : ZMod (Q₂ β))) (Z o)) α) o) ≤ 4 * t := by
  classical
  have hByIdentity_480 : ∀ π, ¬ e.LimitsPullbackCondition (e.lo π) := by
    rintro π ⟨π', h⟩
    have := e.injective h
    simp at this
  by_cases hα : e.LimitsPullbackCondition α
  · obtain ⟨π, rfl⟩ := hα
    have hab : e.up π ≠ e.lo π := by
      intro h
      have := e.injective h
      simp at this
    let g : Box Q × Box N × Box Q₂ →+ ZMod (Q₂ (e.lo π)) × ZMod (Q (e.up π)) × ZMod (Q (e.lo π)) ×
        ZMod (N (e.lo π)) × ZMod (N (e.up π)) :=
      { toFun := fun p => (p.2.2 (e.lo π), p.1 (e.up π), p.1 (e.lo π), p.2.1 (e.lo π), p.2.1 (e.up π))
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hg : Function.Surjective g := by
      rintro ⟨d, a, b, y, z⟩
      refine ⟨(Pi.single (e.up π) a + Pi.single (e.lo π) b, Pi.single (e.lo π) y + Pi.single (e.up π) z,
        Pi.single (e.lo π) d), ?_⟩
      simp [g, hab, hab.symm]
    have hAddGt : IsUniformLocal (pairVariables (fun o => D o (e.lo π)) (pairVariables (fun o => B' o (e.up π))
        (pairVariables (fun o => B' o (e.lo π)) (pairVariables (fun o => Z o (e.lo π)) (fun o => Z o (e.up π)))))) :=
      hU.comp (cardEqFintypeCardCardSubtype g hg)
    obtain ⟨hd, h1, isIntegralInProof_188⟩ := indepIff.1 hAddGt
    obtain ⟨ha, h2, haI⟩ := indepIff.1 h1
    obtain ⟨hb, h3, hbIImpl⟩ := indepIff.1 h2
    set submoduleZMod_152 : MixedSampleSpace → ZMod (Q (e.lo π)) := fun o =>
      B' o (e.lo π) + (((Z o (e.lo π)).val : ℕ) : ZMod (Q (e.lo π))) with hPowEqBy_8
    set V : MixedSampleSpace → ℤ := fun o => ((Z o (e.up π)).val : ℤ) + u * ((submoduleZMod_152 o).val : ℤ) with hV
    have hExpEqCeilLtAddOne_2 : (0 : ℝ) < Q (e.up π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have hPosOfNeZeroIdentity : (0 : ℝ) < Q (e.lo π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have hExpEqCastPow : (0 : ℝ) < Q₂ (e.lo π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have pb : eventProbability (fun o => (((B' o (e.lo π) + ((((Z o (e.lo π)).val : ℤ)) : ZMod (Q (e.lo π)))).val : ℤ) ≠
        ((B' o (e.lo π)).val : ℤ) + ((Z o (e.lo π)).val : ℤ))) ≤ t := by
      refine (AbsSubLeExpectEqSumDivCardTheory.submoduleZModLePow hb (hbIImpl.mono (fun _ _ h => h) ?_) (b := N (e.lo π)) ?_).trans ?_
      · intro o o' h
        simp only [pairVariables, Prod.mk.injEq] at h
        simp [h.1]
      · intro o
        have := ZMod.val_lt (Z o (e.lo π))
        rw [abs_of_nonneg (by positivity)]
        exact_mod_cast this.le
      · rw [div_le_iff₀ hPosOfNeZeroIdentity]; linarith [hN (e.lo π)]
    have pa : eventProbability (fun o => (((D o (e.lo π) + ((((submoduleZMod_152 o).val : ℤ)) : ZMod (Q₂ (e.lo π)))).val : ℤ) ≠
        ((D o (e.lo π)).val : ℤ) + ((submoduleZMod_152 o).val : ℤ))) ≤ t := by
      refine (AbsSubLeExpectEqSumDivCardTheory.submoduleZModLePow hd (isIntegralInProof_188.mono (fun _ _ h => h) ?_) (b := Q (e.lo π)) ?_).trans ?_
      · intro o o' h
        simp only [pairVariables, Prod.mk.injEq] at h
        simp [hPowEqBy_8, h.2.1, h.2.2.1]
      · intro o
        have := ZMod.val_lt (submoduleZMod_152 o)
        rw [abs_of_nonneg (by positivity)]
        exact_mod_cast this.le
      · rw [div_le_iff₀ hExpEqCastPow]; linarith [hQ (e.lo π)]
    have pc : eventProbability (fun o => (((B' o (e.up π) + ((V o : ℤ) : ZMod (Q (e.up π)))).val : ℤ) ≠
        ((B' o (e.up π)).val : ℤ) + V o)) ≤ 2 * t := by
      refine (AbsSubLeExpectEqSumDivCardTheory.submoduleZModLePow ha (haI.mono (fun _ _ h => h) ?_) (b := N (e.up π) + |(u : ℝ)| * Q (e.lo π)) ?_).trans ?_
      · intro o o' h
        simp only [pairVariables, Prod.mk.injEq] at h
        simp [hV, hPowEqBy_8, h.1, h.2.1, h.2.2]
      · intro o
        have hz := ZMod.val_lt (Z o (e.up π))
        have hx := ZMod.val_lt (submoduleZMod_152 o)
        have hz' : ((Z o (e.up π)).val : ℝ) ≤ N (e.up π) := by exact_mod_cast hz.le
        have hx' : ((submoduleZMod_152 o).val : ℝ) ≤ Q (e.lo π) := by exact_mod_cast hx.le
        simp only [hV]
        push_cast
        calc |((Z o (e.up π)).val : ℝ) + (u : ℝ) * ((submoduleZMod_152 o).val : ℝ)|
            ≤ |((Z o (e.up π)).val : ℝ)| + |(u : ℝ) * ((submoduleZMod_152 o).val : ℝ)| := abs_add_le _ _
          _ ≤ N (e.up π) + |(u : ℝ)| * Q (e.lo π) := by
            rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((Z o (e.up π)).val : ℝ)),
              abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((submoduleZMod_152 o).val : ℝ))]
            exact add_le_add hz' (mul_le_mul_of_nonneg_left hx' (abs_nonneg _))
      · rw [div_le_iff₀ hExpEqCeilLtAddOne_2]; linarith [hN (e.up π), hMatrixBound π]
    refine le_trans (AbsSubLeExpectEqSumDivCardTheory.measureRealMonoSubmoduleLe (B := fun o =>
      ((((D o (e.lo π) + ((((submoduleZMod_152 o).val : ℤ)) : ZMod (Q₂ (e.lo π)))).val : ℤ) ≠
        ((D o (e.lo π)).val : ℤ) + ((submoduleZMod_152 o).val : ℤ)) ∨
      (((B' o (e.lo π) + ((((Z o (e.lo π)).val : ℤ)) : ZMod (Q (e.lo π)))).val : ℤ) ≠
        ((B' o (e.lo π)).val : ℤ) + ((Z o (e.lo π)).val : ℤ))) ∨
      (((B' o (e.up π) + ((V o : ℤ) : ZMod (Q (e.up π)))).val : ℤ) ≠ ((B' o (e.up π)).val : ℤ) + V o)) ?_) ?_
    · intro o hNeInProof
      by_contra hcon
      simp only [not_or, not_not] at hcon
      obtain ⟨⟨singleIdentity, evalIdentity⟩, polynomialEqMvPolynomial⟩ := hcon
      apply hNeInProof
      have hX1 : e.mvPolynomialDvdAeval u (zMod_2 (B' o) (Z o)) (e.up π) =
          B' o (e.up π) + ((V o : ℤ) : ZMod (Q (e.up π))) := by
        rw [InjectiveElimCondition.zModIdentity_23]
        simp only [zMod_2, hV, hPowEqBy_8]
        push_cast
        ring
      have hZModEqAdd : (((e.mvPolynomialDvdAeval u (zMod_2 (B' o) (Z o)) (e.up π)).val : ℤ)) = ((B' o (e.up π)).val : ℤ) + V o := by
        rw [hX1]; exact polynomialEqMvPolynomial
      have hAddIdentity_342 : ((submoduleZMod_152 o).val : ℤ) = ((B' o (e.lo π)).val : ℤ) + ((Z o (e.lo π)).val : ℤ) := by
        have := evalIdentity
        simp only [Int.cast_natCast] at this
        exact this
      have hLogEqBy_2 : (zMod_2 (D o + fun β => ((B' o β).val : ZMod (Q₂ β))) (Z o)) (e.lo π) =
          D o (e.lo π) + ((((submoduleZMod_152 o).val : ℤ)) : ZMod (Q₂ (e.lo π))) := by
        simp only [zMod_2, Pi.add_apply]
        rw [hAddIdentity_342]
        push_cast
        ring
      have hR : e.mvPolynomialDvdAeval u (zMod_2 (D o + fun β => ((B' o β).val : ZMod (Q₂ β))) (Z o)) (e.up π) =
          e.mvPolynomialDvdAeval u (D o) (e.up π) + ((((B' o (e.up π)).val : ℤ) + V o : ℤ) : ZMod (Q₂ (e.up π))) := by
        rw [InjectiveElimCondition.zModIdentity_23, InjectiveElimCondition.zModIdentity_23, hLogEqBy_2, singleIdentity]
        simp only [zMod_2, Pi.add_apply, hV]
        push_cast
        ring
      simp only [lieLeNorm, mvPolynomialPolynomial_2]
      rw [hZModEqAdd, hR]
    · refine (ZeroFreeHalfPlane.DivModUniqueSetOfOrTheory.addBound_10 _ _).trans ?_
      refine (add_le_add (ZeroFreeHalfPlane.DivModUniqueSetOfOrTheory.addBound_10 _ _) pc).trans ?_
      linarith
  · have hX1 : ∀ o, e.mvPolynomialDvdAeval u (zMod_2 (B' o) (Z o)) α =
        B' o α + ((((Z o α).val : ℤ)) : ZMod (Q α)) := by
      intro o
      rw [e.boxSurjectiveEq u _ α hα]
      simp [zMod_2]
    have hDs : ∀ o, e.mvPolynomialDvdAeval u (D o) α = D o α := fun o => e.boxSurjectiveEq u _ α hα
    have hX2 : ∀ o, e.mvPolynomialDvdAeval u (zMod_2 (D o + fun β => ((B' o β).val : ZMod (Q₂ β))) (Z o)) α =
        D o α + ((B' o α).val : ZMod (Q₂ α)) + ((Z o α).val : ZMod (Q₂ α)) := by
      intro o
      rw [e.boxSurjectiveEq u _ α hα]
      rfl
    let g : Box Q × Box N × Box Q₂ →+ ZMod (Q α) × ZMod (N α) :=
      { toFun := fun p => (p.1 α, p.2.1 α)
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hg : Function.Surjective g := by
      rintro ⟨a, z⟩
      exact ⟨(Pi.single α a, Pi.single α z, 0), by simp [g]⟩
    have hAddGt : IsUniformLocal (pairVariables (fun o => B' o α) (fun o => Z o α)) := hU.comp (cardEqFintypeCardCardSubtype g hg)
    obtain ⟨hb, -, hbIImpl⟩ := indepIff.1 hAddGt
    have hValueEqZero_29 : (0 : ℝ) < Q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have pb : eventProbability (fun o => (((B' o α + ((((Z o α).val : ℤ)) : ZMod (Q α))).val : ℤ) ≠
        ((B' o α).val : ℤ) + ((Z o α).val : ℤ))) ≤ t := by
      refine (AbsSubLeExpectEqSumDivCardTheory.submoduleZModLePow hb (hbIImpl.mono (fun _ _ h => h) (fun o o' h => by simp [h])) (b := N α) ?_).trans ?_
      · intro o
        have := ZMod.val_lt (Z o α)
        rw [abs_of_nonneg (by positivity)]
        exact_mod_cast this.le
      · rw [div_le_iff₀ hValueEqZero_29]; linarith [hN α]
    refine le_trans (AbsSubLeExpectEqSumDivCardTheory.measureRealMonoSubmoduleLe ?_) (pb.trans (by linarith))
    intro o hNeInProof
    by_contra hcon
    apply hNeInProof
    have hvImpl := hcon
    simp only [lieLeNorm, mvPolynomialPolynomial_2]
    rw [hX1, hvImpl, hDs, hX2]
    congr 1
    push_cast
    ring_nf


theorem powBoundInProof_692 {T T₃ M e₂ τ : ℝ} (c c₂ c' : ℕ) (hc : 8 * c₂ + 40 ≤ c) (hc' : 8 * c₂ + 40 ≤ c')
    (hT : 100 ≤ T) (hValueNonneg_163 : 0 ≤ T₃) (hT₃ : T₃ ≤ 2 * T) (hM : M ≤ T) (he0 : 0 ≤ e₂)
    (he : e₂ ≤ (T ^ c')⁻¹) (inlInProof_57 : 0 ≤ τ) (hτ : τ ≤ (T ^ c)⁻¹) :
    √M * (50 * e₂ + 4 * binEntropyBound ((T ^ c)⁻¹ + τ) T₃) +
      M * (20 * e₂ + 20 * binEntropyBound (2 * (4 * (T ^ c)⁻¹) + 2 * τ) T₃) ≤ (T ^ c₂)⁻¹ := by
  have coefficientNormInProof : (1:ℝ) ≤ T := by linarith
  have hT0Impl : (0:ℝ) < T := by linarith
  have hfnImpl : ∀ a b : ℝ, 0 ≤ binEntropyBound a b := fun a b => Real.sqrt_nonneg _
  set P : ℝ := T ^ (c₂ + 3) with hP
  have hP1 : 1 ≤ P := one_le_pow₀ coefficientNormInProof
  have hP0 : 0 < P := by linarith
  set s : ℝ := P⁻¹ with hs
  have hs0 : 0 < s := inv_pos.2 hP0
  have hs1 : s ≤ 1 := inv_le_one_of_one_le₀ hP1
  set y : ℝ := (T ^ c)⁻¹ with hy
  have hy0 : 0 ≤ y := by positivity
  have isPreconnectedInProof_12 : P ^ 4 * T ^ 28 ≤ T ^ c := by
    rw [hP, ← pow_mul, ← pow_add]
    exact pow_le_pow_right₀ coefficientNormInProof (by omega)
  have hPowLeT_6 : (405:ℝ) ≤ T ^ 28 := by
    calc (405:ℝ) ≤ 100 ^ 28 := by norm_num
      _ ≤ T ^ 28 := pow_le_pow_left₀ (by norm_num) hT 28
  have hPowEqPowLePowLeft_19 : 40 * T ^ 2 ≤ T ^ c := by
    have h3 : 40 * T ^ 2 ≤ T ^ 3 := by nlinarith [pow_pos hT0Impl 2]
    exact h3.trans (pow_le_pow_right₀ coefficientNormInProof (by omega))
  have hyP : 10 * y ≤ 2 * (s / 3) ^ 4 := by
    have h1 : y ≤ (P ^ 4 * T ^ 28)⁻¹ := inv_anti₀ (by positivity) isPreconnectedInProof_12
    have h2 : 10 * (P ^ 4 * T ^ 28)⁻¹ ≤ 2 * (s / 3) ^ 4 := by
      have ha : 0 < (P ^ 4)⁻¹ := by positivity
      have hb : (T ^ 28)⁻¹ ≤ 1 / 405 := by rw [one_div]; exact inv_anti₀ (by norm_num) hPowLeT_6
      have e1 : (P ^ 4 * T ^ 28)⁻¹ = (P ^ 4)⁻¹ * (T ^ 28)⁻¹ := mul_inv _ _
      have e2 : (s / 3) ^ 4 = (P ^ 4)⁻¹ / 81 := by rw [hs, div_pow, inv_pow]; norm_num
      rw [e1, e2]
      nlinarith
    linarith
  have hyT : 10 * y * T₃ ^ 2 ≤ 1 := by
    have h1 : y ≤ (40 * T ^ 2)⁻¹ := inv_anti₀ (by positivity) hPowEqPowLePowLeft_19
    have h2 : T₃ ^ 2 ≤ 4 * T ^ 2 := by nlinarith
    have h3 : y * (40 * T ^ 2) ≤ 1 := by
      calc y * (40 * T ^ 2) ≤ (40 * T ^ 2)⁻¹ * (40 * T ^ 2) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = 1 := inv_mul_cancel₀ (by positivity)
    nlinarith
  have key : ∀ x : ℝ, 0 ≤ x → x ≤ 10 * y → binEntropyBound x T₃ ≤ s := by
    intro x hx0 hx
    have h4 : x ≤ 2 * (s / 3) ^ 4 := hx.trans hyP
    have hxh : x ≤ 1 / 2 := by
      have : (s / 3) ^ 4 ≤ (1 / 3) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
      norm_num at this
      linarith
    have hxTImpl : x * T₃ ≤ √x := by
      have hx2 : x * T₃ ^ 2 ≤ 1 :=
        (mul_le_mul_of_nonneg_right hx (sq_nonneg T₃)).trans hyT
      have hsq : √x * T₃ ≤ 1 := by
        have e : √x * T₃ = √(x * T₃ ^ 2) := by rw [Real.sqrt_mul hx0, Real.sqrt_sq hValueNonneg_163]
        rw [e]
        calc √(x * T₃ ^ 2) ≤ √1 := Real.sqrt_le_sqrt hx2
          _ = 1 := Real.sqrt_one
      calc x * T₃ = √x * (√x * T₃) := by rw [← mul_assoc, Real.mul_self_sqrt hx0]
        _ ≤ √x * 1 := mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _)
        _ = √x := mul_one _
    have := ZeroFreeHalfPlane.mulBoundInProof_9 hx0 (by positivity : 0 ≤ s / 3) hxh h4 hxTImpl
    linarith
  have hf1 := key (y + τ) (by positivity) (by linarith)
  have hf2 := key (2 * (4 * y) + 2 * τ) (by positivity) (by linarith)
  have uniformPoints : e₂ ≤ s := he.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ coefficientNormInProof (by omega)))
  have hOneLeSM : √M ≤ T := by
    calc √M ≤ √T := Real.sqrt_le_sqrt hM
      _ ≤ √(T ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = T := Real.sqrt_sq hT0Impl.le
  have hA : 0 ≤ 50 * e₂ + 4 * binEntropyBound (y + τ) T₃ := by have := hfnImpl (y + τ) T₃; positivity
  have hB : 0 ≤ 20 * e₂ + 20 * binEntropyBound (2 * (4 * y) + 2 * τ) T₃ := by
    have := hfnImpl (2 * (4 * y) + 2 * τ) T₃; positivity
  have hP' : P = T ^ c₂ * T ^ 3 := by rw [hP, pow_add]
  have coefficientNormMvPolynomial : 94 * T ≤ T ^ 3 := by nlinarith [pow_pos hT0Impl 2]
  have hc0 : 0 < (T ^ c₂)⁻¹ := by positivity
  have hfin : 94 * (T * s) ≤ (T ^ c₂)⁻¹ := by
    rw [hs, hP', mul_inv]
    have h1 : 94 * (T * (T ^ 3)⁻¹) ≤ 1 := by
      rw [← mul_assoc, ← div_eq_mul_inv, div_le_one (by positivity)]; exact coefficientNormMvPolynomial
    calc 94 * (T * ((T ^ c₂)⁻¹ * (T ^ 3)⁻¹)) = (T ^ c₂)⁻¹ * (94 * (T * (T ^ 3)⁻¹)) := by ring
      _ ≤ (T ^ c₂)⁻¹ * 1 := mul_le_mul_of_nonneg_left h1 hc0.le
      _ = (T ^ c₂)⁻¹ := mul_one _
  calc √M * (50 * e₂ + 4 * binEntropyBound (y + τ) T₃) + M * (20 * e₂ + 20 * binEntropyBound (2 * (4 * y) + 2 * τ) T₃)
      ≤ T * (50 * s + 4 * s) + T * (20 * s + 20 * s) :=
        add_le_add (mul_le_mul hOneLeSM (by linarith) hA hT0Impl.le) (mul_le_mul hM (by linarith) hB hT0Impl.le)
    _ = 94 * (T * s) := by ring
    _ ≤ (T ^ c₂)⁻¹ := hfin


end ArtinLSeries.ValLtCardEquivTheory
