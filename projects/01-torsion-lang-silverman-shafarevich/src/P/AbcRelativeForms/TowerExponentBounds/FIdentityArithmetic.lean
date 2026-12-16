import P.AbcRelativeForms.TowerExponentBounds.ArithmeticRelativeFormCondition
import P.AbcRelativeForms.PlaceDeformations.AbsoluteValue
import P.AbcRelativeForms.TaylorHenselLifting.ApplyIntCastLeOneMapNeg

noncomputable section
namespace Arithmetic.RelativeForm
open Polynomial NumberField Arithmetic.One

namespace ArithmeticRelativeFormCondition_10

theorem powerSeriesEqMvPolynomial_2 {k : Type} [Field k] [CharZero k] {d : ℕ} (γ : Fin d → PowerSeries k)
    (f : MvPolynomial (Fin d) ℚ) :
    PowerSeries.constantCoeff (MvPolynomial.aeval γ f) =
      MvPolynomial.aeval (fun l => PowerSeries.constantCoeff (γ l)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p n hp => simp [hp]

theorem powerSeriesEqMvPolynomial_3 {k : Type} [Field k] [CharZero k] {d : ℕ} (γ : Fin d → PowerSeries k)
    (f : MvPolynomial (Fin d) ℚ) :
    PowerSeries.coeff 1 (MvPolynomial.aeval γ f) =
      ∑ l, MvPolynomial.aeval (fun l => PowerSeries.constantCoeff (γ l)) (MvPolynomial.pderiv l f) *
        PowerSeries.coeff 1 (γ l) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
    simp [PowerSeries.coeff_one]
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p n hp =>
    rw [map_mul, PowerSeries.coeff_mul]
    simp only [Finset.Nat.antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.map_singleton,
      Finset.sum_cons, Finset.sum_singleton, PowerSeries.coeff_zero_eq_constantCoeff_apply, powerSeriesEqMvPolynomial_2]
    simp [hp, Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_apply, mul_comm]
    simp only [mul_add, Finset.sum_add_distrib, apply_ite (MvPolynomial.aeval _), map_zero, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum]
    ring_nf

theorem sEqPowerSeries (hS : MvPolynomialFactorialCondition) {k L : Type} [Field k] [NumberField k] [Field L] [CharZero L] [Algebra k L]
    {d : ℕ} {t u : Fin d → k} {γ : Fin d → PowerSeries k} (hγ : PowerSeriesCoeffCondition t u γ) {s : PowerSeries L}
    (hs : s ∈ rangeCoeffSymbols (fun l => PowerSeries.map (algebraMap k L) (γ l))) :
    ∃ f ∈ rangeCoeffSymbols (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
      (PowerSeries.coeff 0 s = 0 → s = 0) ∧ PowerSeries.coeff 0 s = algebraMap k L (MvPolynomial.aeval t f) ∧
        powerSeriesCoeff s = algebraMap k L (valuationIdentity_9 t u f) := by
  have h₁ := hS.1 _ _ (PowerSeries.map (algebraMap k L)).toRatAlgHom d γ
  have h₂ := hS.1 (MvPolynomial (Fin d) ℚ) (PowerSeries k) (MvPolynomial.aeval γ) d MvPolynomial.X
  have hX : ⇑(MvPolynomial.aeval γ) ∘ (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ) = γ :=
    funext fun l => MvPolynomial.aeval_X γ l
  rw [hX] at h₂
  have hγ' : ((PowerSeries.map (algebraMap k L)).toRatAlgHom ∘ γ) =
      fun l => PowerSeries.map (algebraMap k L) (γ l) := rfl
  rw [← hγ', h₁] at hs
  obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.1 hs
  have hs₁ := hs₀
  rw [h₂] at hs₁
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hs₁
  have hc : (fun l => PowerSeries.constantCoeff (γ l)) = t :=
    funext fun l => by simpa using (hγ.1 l).1
  have hu : ∀ l, PowerSeries.coeff 1 (γ l) = u l := fun l => (hγ.1 l).2
  have h0Impl : PowerSeries.coeff 0 (MvPolynomial.aeval γ f) = MvPolynomial.aeval t f := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, powerSeriesEqMvPolynomial_2, hc]
  have h1Impl : PowerSeries.coeff 1 (MvPolynomial.aeval γ f) =
      ∑ l, MvPolynomial.aeval t (MvPolynomial.pderiv l f) * u l := by
    rw [powerSeriesEqMvPolynomial_3, hc]
    simp only [hu]
  have hm : ∀ n, PowerSeries.coeff n ((PowerSeries.map (algebraMap k L)).toRatAlgHom (MvPolynomial.aeval γ f)) =
      algebraMap k L (PowerSeries.coeff n (MvPolynomial.aeval γ f)) := fun n => PowerSeries.coeff_map _ _ _
  refine ⟨f, hf, fun h0 => ?_, ?_, ?_⟩
  · rw [hm, h0Impl, map_eq_zero_iff _ (algebraMap k L).injective] at h0
    rw [hγ.2 _ hs₀ (h0Impl.trans h0), map_zero]
  · rw [hm, h0Impl]
  · rw [powerSeriesCoeff, hm, hm, h0Impl, h1Impl, valuationIdentity_9, map_div₀]

theorem monicEqEval {R : Type} [CommRing R] [IsDomain R] {d : ℕ} (a : Fin d → R) :
    (∏ i, (X - C (a i))).Monic ∧ (∏ i, (X - C (a i))).natDegree = d ∧
      ∀ i, (∏ j, (X - C (a j))).eval (a i) = 0 := by
  refine ⟨monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (a i), ?_, fun i => ?_⟩
  · rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C (a i)]
    simp
  · rw [eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

theorem prodIdentity_25 {R : Type} [CommRing R] {d : ℕ} (a : Fin d → R) :
    (-1) ^ d * (∏ i, (X - C (a i))).comp (1 - X) = ∏ i, (X - C (1 - a i)) := by
  rw [prod_comp]
  have : ((-1) ^ d : R[X]) = ∏ _i : Fin d, (-1) := by simp
  rw [this, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [sub_comp, X_comp, C_comp, map_sub, map_one]
  ring

theorem algebraMapDistinct (hE : Arithmetic.Variants.Toolkit.SymbolBound.NumberFieldAbsoluteValueCondition_3) {F : Type} [Field F] [NumberField F]
    (w : AbsoluteValue F ℝ) (hw : IsNonarchimedean w ∨ ∃ τ : F →+* ℂ, ∀ z, w z = ‖τ z‖) :
    ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L) (ι : F →+* L) (w' : AbsoluteValue L ℝ),
      (∀ z, w' (ι z) = w z) ∧ (IsNonarchimedean w' ∨ ∀ n : ℕ, w (n : F) = n) := by
  rcases hw with hw | ⟨τ, hτ⟩
  · obtain ⟨L, i₁, i₂, i₃, ι, w', hw', h⟩ := hE F w hw
    exact ⟨L, i₁, i₂, i₃, ι, w', h, Or.inl hw'⟩
  · refine ⟨ℂ, inferInstance, inferInstance, inferInstance, τ, NormedField.toAbsoluteValue ℂ, fun z => ?_,
      Or.inr fun n => ?_⟩
    · rw [NormedField.toAbsoluteValue_apply, hτ]
    · rw [hτ, map_natCast]
      simp

theorem normLeEval (hS : MvPolynomialFactorialCondition) (hA : NumberFieldCharZeroCondition_3) (hR : CharZeroIsAlgClosedCondition_19) (hT : CharZeroIsAlgClosedCondition_18)
    (hC : CharZeroIsAlgClosedCondition_57) {k F : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]
    (w : AbsoluteValue F ℝ) {d : ℕ} (x₀ : F) (u : Fin d → k) (γ : Fin d → PowerSeries k)
    (hd : Module.finrank k F = d) (hx0 : x₀ ≠ 0) (hx1 : x₀ ≠ 1) (lmulCharpoly_4 : PowerSeriesCoeffCondition (lmulCharpoly k d x₀) u γ)
    {L : Type} [Field L] [CharZero L] [IsAlgClosed L] (ι : F →+* L) (w' : AbsoluteValue L ℝ)
    (fIdentity : ∀ z, w' (ι z) = w z) (hna : IsNonarchimedean w' ∨ ∀ n : ℕ, w (n : F) = n)
    (differentiableOnEqExp : ∀ f ∈ rangeCoeffSymbols (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
      w (algebraMap k F (valuationIdentity_9 (lmulCharpoly k d x₀) u f)) ≤ 1) :
    w (valuationIdentity_5 x₀ u) ≤ (4 * d * 4 ^ d * max 1 (w (d.factorial : F))⁻¹) ^ d * min (w x₀) (w (1 - x₀)) ∧
    ∀ q : ℕ, q.Prime → d < q → w q < 1 → w (valuationIdentity_5 x₀ u) ≤ min (w x₀) (w (1 - x₀)) ∧
      ∀ (N : ℝ) (ρ : k), 1 < N → w (algebraMap k F ρ) ≤ 1 →
        (∀ f ∈ rangeCoeffSymbols (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
          MvPolynomial.aeval (lmulCharpoly k d x₀) f ≠ 0 →
          ∃ e : ℤ, w (algebraMap k F (MvPolynomial.aeval (lmulCharpoly k d x₀) f)) = N ^ (-e) ∧
            w (algebraMap k F (valuationIdentity_9 (lmulCharpoly k d x₀) u f - ρ * e)) < 1) →
        w x₀ = 1 → w (valuationIdentity_5 x₀ u) < 1 := by
  let : Algebra k L := (ι.comp (algebraMap k F)).toAlgebra
  have hk : ∀ z : k, w' (algebraMap k L z) = w (algebraMap k F z) := fun z => fIdentity _
  let hMap_305 : F →ₐ[k] L := { ι with commutes' := fun _ => rfl }
  have hcard : Fintype.card (F →ₐ[k] L) = d := (AlgHom.card k F L).trans hd
  obtain ⟨η, hη, hPowerSeriesIdentity_3⟩ := hA k F L d x₀ (Fintype.equivFinOfCardEq hcard).symm u γ hd lmulCharpoly_4
  set i₀ := Fintype.equivFinOfCardEq hcard hMap_305
  have hσ : ∀ z, (Fintype.equivFinOfCardEq hcard).symm i₀ z = ι z := fun z => by simp [i₀, hMap_305]
  have hValueNonneg_21 : PowerSeries.coeff 0 (η i₀) = ι x₀ := by rw [(hPowerSeriesIdentity_3 i₀).1, hσ]
  have hOneBound_22 : PowerSeries.coeff 1 (η i₀) = ι (valuationIdentity_5 x₀ u) := by rw [(hPowerSeriesIdentity_3 i₀).2, hσ]
  have hsym : ∀ s ∈ rangeCoeffSymbols (fun l => PowerSeries.map (algebraMap k L) (γ l)),
      (PowerSeries.coeff 0 s = 0 → s = 0) ∧ w' (powerSeriesCoeff s) ≤ 1 := by
    intro s hs
    obtain ⟨f, hf, h0, -, hj⟩ := sEqPowerSeries hS lmulCharpoly_4 hs
    exact ⟨h0, by rw [hj, hk]; exact differentiableOnEqExp f hf⟩
  obtain ⟨hm₁, hn₁, he₁⟩ := monicEqEval η
  obtain ⟨hm₂, hn₂, he₂⟩ := monicEqEval fun i => 1 - η i
  rw [← hη] at hm₁ hn₁ he₁
  rw [← prodIdentity_25, ← hη] at hm₂ hn₂ he₂
  have hMemAppendLeftIdentity := fun s hs => hsym s (List.mem_append_left _ hs)
  have hMemAppendRightIdentity := fun s hs => hsym s (List.mem_append_right _ hs)
  have hy0 : PowerSeries.coeff 0 (1 - η i₀) = ι (1 - x₀) := by
    have h : PowerSeries.constantCoeff (η i₀) = ι x₀ := by simpa using hValueNonneg_21
    simp [h]
  have hy1 : PowerSeries.coeff 1 (1 - η i₀) = -ι (valuationIdentity_5 x₀ u) := by simp [hOneBound_22, PowerSeries.coeff_one]
  have hx : η i₀ ≠ 0 := fun h => hx0 (ι.injective (by rw [← hValueNonneg_21, h, map_zero, map_zero]))
  have hy : 1 - η i₀ ≠ 0 := fun h => sub_ne_zero.2 hx1.symm (ι.injective (by rw [← hy0, h, map_zero, map_zero]))
  have hj₁ : w' (powerSeriesCoeff (η i₀)) = w (valuationIdentity_5 x₀ u) / w x₀ := by rw [powerSeriesCoeff, hValueNonneg_21, hOneBound_22, map_div₀, fIdentity, fIdentity]
  have hj₂ : w' (powerSeriesCoeff (1 - η i₀)) = w (valuationIdentity_5 x₀ u) / w (1 - x₀) := by
    rw [powerSeriesCoeff, hy0, hy1, map_div₀, AbsoluteValue.map_neg, fIdentity, fIdentity]
  have hw0 : 0 < w x₀ := w.pos hx0
  have hw1 : 0 < w (1 - x₀) := w.pos (sub_ne_zero.2 hx1.symm)
  have hfac : w' (d.factorial : L) = w (d.factorial : F) := by rw [← map_natCast ι, fIdentity]
  refine ⟨?_, fun q hq hDLtQ hwq => ?_⟩
  · have h₁ := (hR L w' d d _ (η i₀) le_rfl hm₁ hn₁ (he₁ i₀) hx hMemAppendLeftIdentity).1
    have h₂ := (hR L w' d d _ (1 - η i₀) le_rfl hm₂ hn₂ (he₂ i₀) hy hMemAppendRightIdentity).1
    rw [hj₁, hfac, div_le_iff₀ hw0] at h₁
    rw [hj₂, hfac, div_le_iff₀ hw1] at h₂
    exact (le_min h₁ h₂).trans_eq (mul_min_of_nonneg _ _ (by positivity)).symm
  have hMapNatCastIdentity_3 : w' (q : L) < 1 := by rw [← map_natCast ι, fIdentity]; exact hwq
  have hAbvIdentity : IsNonarchimedean w' := by
    refine hna.resolve_right fun h => ?_
    have h1 : (1 : ℝ) < q := by exact_mod_cast hq.one_lt
    rw [h q] at hwq
    linarith
  have hfac1 : w' (d.factorial : L) = 1 :=
    applyIntCastLeOneMapNeg L w' q d.factorial hq hAbvIdentity hMapNatCastIdentity_3 fun h => absurd (hq.dvd_factorial.1 h) (not_le.2 hDLtQ)
  have t₁ := hT L w' d d _ (η i₀) le_rfl hm₁ hn₁ (he₁ i₀) hAbvIdentity hfac1 hMemAppendLeftIdentity
  have t₂ := hT L w' d d _ (1 - η i₀) le_rfl hm₂ hn₂ (he₂ i₀) hAbvIdentity hfac1 hMemAppendRightIdentity
  rw [hj₁, div_le_one hw0] at t₁
  rw [hj₂, div_le_one hw1] at t₂
  refine ⟨le_min t₁ t₂, fun N ρ hN hρ hcong hMulNeZeroIffIdentity => ?_⟩
  have hLamBound_4 : w' (algebraMap k L ρ) ≤ 1 := by rw [hk]; exact hρ
  have hc : ∀ s ∈ rangeCoeff_2 d (arithmeticOne_3 fun l => PowerSeries.map (algebraMap k L) (γ l)), s ≠ 0 →
      ∃ e : ℤ, w' (PowerSeries.coeff 0 s) = N ^ (-e) ∧ w' (powerSeriesCoeff s - algebraMap k L ρ * e) < 1 := by
    intro s hs hs0
    obtain ⟨f, hf, h0, hc0, hj⟩ := sEqPowerSeries hS lmulCharpoly_4 (List.mem_append_left _ hs)
    have hvImpl : MvPolynomial.aeval (lmulCharpoly k d x₀) f ≠ 0 := fun hvImpl => hs0 (h0 (by rw [hc0, hvImpl, map_zero]))
    obtain ⟨e, he0, he1⟩ := hcong f hf hvImpl
    refine ⟨e, by rw [hc0, hk]; exact he0, ?_⟩
    rw [hj, ← map_intCast (algebraMap k L), ← map_mul, ← map_sub, hk]
    exact he1
  obtain ⟨e, -, he0, he1⟩ := hC L w' d d q N (algebraMap k L ρ) _ (η i₀) le_rfl hm₁ hn₁ (he₁ i₀) hx hMemAppendLeftIdentity hq hDLtQ
    hAbvIdentity hMapNatCastIdentity_3 hN hLamBound_4 hc
  rw [hValueNonneg_21, fIdentity, hMulNeZeroIffIdentity] at he0
  have he : e = 0 := by
    have h := congrArg Real.log he0
    rw [Real.log_one, Real.log_rpow (by linarith)] at h
    have hGLeLamIdentity : Real.log N ≠ 0 := (Real.log_pos hN).ne'
    have : (e : ℝ) = 0 := by
      rcases mul_eq_zero.1 h.symm with h' | h'
      · exact neg_eq_zero.1 h'
      · exact absurd h' hGLeLamIdentity
    exact_mod_cast this
  rw [he, Rat.cast_zero, mul_zero, sub_zero, hj₁, hMulNeZeroIffIdentity, div_one] at he1
  exact he1

end ArithmeticRelativeFormCondition_10

theorem fIdentityArithmetic : ArithmeticRelativeFormCondition_10 := by
  intro hS hA hR hT hC k F _ _ _ _ _ w d x₀ u γ hd hx0 hx1 lmulCharpoly_4 hw 𝒮 differentiableOnEqExp
  obtain ⟨L, _, _, _, ι, w', fIdentity, hna⟩ :=
    ArithmeticRelativeFormCondition_10.algebraMapDistinct Arithmetic.Variants.Toolkit.SymbolBound.isNontrivialInProof w hw
  exact ArithmeticRelativeFormCondition_10.normLeEval hS hA hR hT hC w x₀ u γ hd hx0 hx1 lmulCharpoly_4 ι w' fIdentity hna differentiableOnEqExp

end Arithmetic.RelativeForm
