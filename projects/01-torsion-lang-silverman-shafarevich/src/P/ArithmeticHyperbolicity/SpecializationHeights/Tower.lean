import P.ArithmeticHyperbolicity.SpecializationHeights.ArithmeticCondition
import P.ArithmeticHyperbolicity.SpecializationHeights.Shift
import P.ArithmeticHyperbolicity.SpecializationHeights.PowerSeriesIdentity

noncomputable section

open Polynomial Arithmetic.V

namespace Arithmetic.BombieriLang.OfPowerSeriesInjectivePowerSeriesTheory

theorem powerSeriesEqAeval_4 {K : Type} [Field K] (f : (PowerSeries K)[X]) (hf : f.Monic) (a₀ : K)
    (h₀ : (f.map PowerSeries.constantCoeff).eval a₀ = 0)
    (h₁ : (f.map PowerSeries.constantCoeff).derivative.eval a₀ ≠ 0) :
    ∃ a : PowerSeries K, f.IsRoot a ∧ PowerSeries.constantCoeff a = a₀ := by
  have key : ∀ g : (PowerSeries K)[X],
      PowerSeries.constantCoeff (g.eval (PowerSeries.C a₀)) = (g.map PowerSeries.constantCoeff).eval a₀ := by
    intro g
    rw [eval_map, ← PowerSeries.constantCoeff_C a₀, eval₂_hom, PowerSeries.constantCoeff_C]
  obtain ⟨a, ha, hmem⟩ := HenselianRing.is_henselian (I := Ideal.span {PowerSeries.X}) f hf
    (PowerSeries.C a₀) (by
      rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, key, h₀]) (by
      apply IsUnit.map
      rw [PowerSeries.isUnit_iff_constantCoeff, key, ← derivative_map]
      exact h₁.isUnit)
  refine ⟨a, ha, ?_⟩
  rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, map_sub, PowerSeries.constantCoeff_C, sub_eq_zero] at hmem
  exact hmem

theorem pointEq {K E : Type} [Field K] [Field E] (z : PointImpl K E) {y : K} (h : y ∈ z.A) :
    z.val y = z.φ ⟨y, h⟩ := by
  simp [PointImpl.val, h]

theorem evalEqAeval_50 {K E : Type} [Field K] [Field E] [CharZero E] {k : ℕ} (z : PointImpl K E)
    (ψ : MvPolynomial (Fin k) ℚ →+* K) (t₀ : Fin k → ℚ)
    (hψ : ∀ p, ψ p ∈ z.A ∧ z.val (ψ p) = ((MvPolynomial.eval t₀ p : ℚ) : E))
    (Q : (MvPolynomial (Fin k) ℚ)[X]) {ρ : K} (hρ : ρ ∈ z.A) :
    (Q.map ψ).eval ρ ∈ z.A ∧ z.val ((Q.map ψ).eval ρ) = aeval (z.val ρ) (Q.map (MvPolynomial.eval t₀)) := by
  let hBallEqNorm : MvPolynomial (Fin k) ℚ →+* z.A := ψ.codRestrict z.A fun p => (hψ p).1
  have hφ : z.φ.comp hBallEqNorm = (algebraMap ℚ E).comp (MvPolynomial.eval t₀) := by
    refine RingHom.ext fun p => ?_
    have := (hψ p).2
    rw [pointEq z (hψ _).1] at this
    rw [RingHom.comp_apply, RingHom.comp_apply, eq_ratCast (algebraMap ℚ E)]
    exact this
  have e1 : (Q.map ψ).eval ρ = ((Q.map hBallEqNorm).eval ⟨ρ, hρ⟩ : z.A) := by
    rw [eval_map, eval_map, ← Subring.coe_subtype, hom_eval₂]
    rfl
  refine ⟨e1 ▸ SetLike.coe_mem _, ?_⟩
  rw [e1, pointEq z (SetLike.coe_mem _), pointEq z hρ, aeval_def, eval₂_map, eval_map, Subtype.coe_eta,
    hom_eval₂, hφ]

def formallySmoothIsLocalRing {k : ℕ} (a : ℚ) : MvPolynomial (Fin (k + 1)) ℚ →+* MvPolynomial (Fin k) ℚ :=
  MvPolynomial.eval₂Hom MvPolynomial.C (Fin.cons (MvPolynomial.C a) MvPolynomial.X)

private theorem powerSeriesIdentity_55 {K : Type} [Field K] [CharZero K] {k : ℕ}
    (ψ : MvPolynomial (Fin k) ℚ →+* K) (a : ℚ) :
    PowerSeries.constantCoeff.comp (shift ψ a) = ψ.comp (formallySmoothIsLocalRing a) := by
  refine MvPolynomial.ringHom_ext (fun q => ?_) (fun i => ?_)
  · simp only [RingHom.comp_apply, shiftEqPowerSeries, PowerSeries.constantCoeff_C, formallySmoothIsLocalRing, MvPolynomial.eval₂Hom_C]
    exact eq_ratCast (algebraMap ℚ K) q ▸ (eq_ratCast (ψ.comp MvPolynomial.C) q).symm
  · refine Fin.cases ?_ (fun j => ?_) i
    · simp only [RingHom.comp_apply, shiftEqPowerSeries_3, map_add, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X,
        add_zero, formallySmoothIsLocalRing, MvPolynomial.eval₂Hom_X', Fin.cons_zero]
      exact eq_ratCast (algebraMap ℚ K) _ ▸ (eq_ratCast (ψ.comp MvPolynomial.C) _).symm
    · simp [formallySmoothIsLocalRing]

private theorem mvPolynomialIdentity_587 {k : ℕ} (t₀ : Fin (k + 1) → ℚ) :
    (MvPolynomial.eval (t₀ ∘ Fin.succ)).comp (formallySmoothIsLocalRing (t₀ 0)) = MvPolynomial.eval t₀ := by
  refine MvPolynomial.ringHom_ext (fun q => ?_) (fun i => ?_)
  · simp [formallySmoothIsLocalRing]
  · refine Fin.cases ?_ (fun j => ?_) i
    · simp [formallySmoothIsLocalRing]
    · simp [formallySmoothIsLocalRing]

theorem towerImpl (E : Type) [Field E] [CharZero E] : ∀ (k : ℕ) (t₀ : Fin k → ℚ),
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (z : PointImpl K E) (ψ : MvPolynomial (Fin k) ℚ →+* K),
      ArithmeticCondition_4 z ∧ Function.Injective ψ ∧ (∀ p, ψ p ∈ z.A ∧ z.val (ψ p) = ((MvPolynomial.eval t₀ p : ℚ) : E)) ∧
      ∀ (Q : (MvPolynomial (Fin k) ℚ)[X]) (realInProof_3 : E), Q.Monic → aeval realInProof_3 (Q.map (MvPolynomial.eval t₀)) = 0 →
        aeval realInProof_3 (Q.map (MvPolynomial.eval t₀)).derivative ≠ 0 →
          ∃ ρ ∈ z.A, (Q.map ψ).IsRoot ρ ∧ z.val ρ = realInProof_3
  | 0, t₀ => by
    let z : PointImpl E E := ⟨⊤, (⊤ : Subring E).subtype⟩
    have hvImpl : ∀ y, z.val y = y := fun y => by simp [PointImpl.val, z]
    refine ⟨E, inferInstance, inferInstance, z, (algebraMap ℚ E).comp (MvPolynomial.eval t₀),
      fun a => Or.inl (Subring.mem_top a), ?_, fun p => ⟨Subring.mem_top _, by simp [hvImpl, eq_ratCast]⟩, ?_⟩
    · intro p q h
      have h' : MvPolynomial.eval t₀ p = MvPolynomial.eval t₀ q := (algebraMap ℚ E).injective h
      rw [MvPolynomial.eq_C_of_isEmpty p, MvPolynomial.eq_C_of_isEmpty q] at h' ⊢
      simp only [MvPolynomial.eval_C] at h'
      rw [h']
    · intro Q realInProof_3 _ h₀ _
      refine ⟨realInProof_3, Subring.mem_top _, ?_, hvImpl realInProof_3⟩
      rw [IsRoot, ← map_map, eval_map, ← aeval_def, h₀]
  | k + 1, t₀ => by
    obtain ⟨K, _, _, z, ψ, hz, injectiveInProof_268, hψ, normIdentity_9⟩ := towerImpl E k (t₀ ∘ Fin.succ)
    obtain ⟨z', hz', hlift⟩ := powerSeriesIdentity_39 z hz
    have hcs := powerSeriesIdentity_55 ψ (t₀ 0)
    have logHeightLeFinrank := mvPolynomialIdentity_587 t₀
    have hcc : ∀ p, PowerSeries.constantCoeff (shift ψ (t₀ 0) p) = ψ (formallySmoothIsLocalRing (t₀ 0) p) :=
      fun p => congrArg (fun f : MvPolynomial (Fin (k + 1)) ℚ →+* K => f p) hcs
    have hMvPolynomialIdentity_3 : ∀ p, MvPolynomial.eval (t₀ ∘ Fin.succ) (formallySmoothIsLocalRing (t₀ 0) p) = MvPolynomial.eval t₀ p :=
      fun p => congrArg (fun f : MvPolynomial (Fin (k + 1)) ℚ →+* ℚ => f p) logHeightLeFinrank
    have : CharZero (LaurentSeries K) :=
      charZero_of_injective_algebraMap (algebraMap K (LaurentSeries K)).injective
    refine ⟨LaurentSeries K, inferInstance, this, z', (HahnSeries.ofPowerSeries ℤ K).comp (shift ψ (t₀ 0)), hz',
      (HahnSeries.ofPowerSeries_injective).comp (injectiveShift ψ injectiveInProof_268 _), fun p => ?_, ?_⟩
    · have hm : PowerSeries.constantCoeff (shift ψ (t₀ 0) p) ∈ z.A := (hcc p).symm ▸ (hψ _).1
      refine ⟨(hlift _ hm).1, ?_⟩
      rw [RingHom.comp_apply, (hlift _ hm).2, hcc, (hψ _).2, hMvPolynomialIdentity_3]
    · intro Q realInProof_3 hQ h₀ h₁
      have hmapImpl : (Q.map (formallySmoothIsLocalRing (t₀ 0))).map (MvPolynomial.eval (t₀ ∘ Fin.succ)) = Q.map (MvPolynomial.eval t₀) := by
        rw [map_map, logHeightLeFinrank]
      obtain ⟨ρ', hNormIdentityReal_2, hLamBound_4, hNormIdentityReal⟩ := normIdentity_9 (Q.map (formallySmoothIsLocalRing (t₀ 0))) realInProof_3 (hQ.map _) (by rwa [hmapImpl]) (by rwa [hmapImpl])
      have hf : (Q.map (shift ψ (t₀ 0))).map PowerSeries.constantCoeff = (Q.map (formallySmoothIsLocalRing (t₀ 0))).map ψ := by
        rw [map_map, map_map, hcs]
      have hd := evalEqAeval_50 z ψ (t₀ ∘ Fin.succ) hψ (Q.map (formallySmoothIsLocalRing (t₀ 0))).derivative hNormIdentityReal_2
      simp only [← derivative_map] at hd
      rw [hNormIdentityReal, hmapImpl] at hd
      obtain ⟨a, ha, ha0⟩ := powerSeriesEqAeval_4 (Q.map (shift ψ (t₀ 0))) (hQ.map _) ρ'
        (by rw [hf]; exact hLamBound_4) (by
          rw [hf]
          intro h0
          rw [h0] at hd
          exact h₁ (hd.2.symm.trans (by rw [pointEq z (Subring.zero_mem _)]; exact map_zero z.φ)))
      have hm : PowerSeries.constantCoeff a ∈ z.A := ha0 ▸ hNormIdentityReal_2
      refine ⟨(a : LaurentSeries K), (hlift a hm).1, ?_, by rw [(hlift a hm).2, ha0, hNormIdentityReal]⟩
      rw [IsRoot, ← map_map, eval_map, eval₂_hom]
      rw [IsRoot] at ha
      rw [ha, map_zero]

end Arithmetic.BombieriLang.OfPowerSeriesInjectivePowerSeriesTheory
