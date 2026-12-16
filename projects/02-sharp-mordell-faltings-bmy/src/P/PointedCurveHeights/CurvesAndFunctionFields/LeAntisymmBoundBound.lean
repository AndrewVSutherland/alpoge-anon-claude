import P.PointedCurveHeights.CurvesAndFunctionFields.DimensionSections

noncomputable section

namespace Arithmetic.SmoothCurve

open MilnorWood

namespace leAntisymmBound

open Module IntermediateField

theorem bound (hE : ModelTranscendentalCondition) {M : ModelInProof} (Γ : ModelValuationSubringFieldAdjoinData M) (ψ : M.K) (Z : ValuationSubringSubfieldDerivation Γ ψ)
    (hψ : Transcendental M.F ψ) (m : ℕ) (f : Γ.V) (hf : f.1 ∈ submoduleInProof_58 M.F ψ m) :
    Γ.ρ f ∈ finrankIffProjectiveVarieties M.AlgebraicClosureMvPolynomialCarrier (fun Q => Γ.ρ (Z.t Q)) m := by
  refine Submodule.subset_span ?_
  intro Q hQ
  obtain ⟨hg, heq⟩ := Z.germ Q hQ
  have h1 := ((hE M Γ Q (Z.A Q) ψ hg hψ).2 _ heq).2.1 m f.1 f.2 hf
  have h2 : Γ.ρ (Z.t Q ^ m * f) ∈ (Q : Set Γ.L) := by
    rw [← hg.image]
    exact ⟨_, by simpa using h1, rfl⟩
  simpa [map_mul, map_pow] using h2

theorem le (hD : DegSubSummableDegData) {M : ModelInProof} (Γ : ModelValuationSubringFieldAdjoinData M) (ψ : M.K) (Z : ValuationSubringSubfieldDerivation Γ ψ)
    (hψ : Transcendental M.F ψ) :
    ∑ Q ∈ Z.S, finrankEqA M.AlgebraicClosureMvPolynomialCarrier Q (Γ.ρ (Z.t Q)) ≤ finrank M.F⟮ψ⟯ M.K := by
  have hoverImpl : ∀ Q ∈ Z.S, Over M.AlgebraicClosureMvPolynomialCarrier Q := Z.divisor.1
  have h := hD M Z.S (fun _ => Γ) (fun Q => Q.1) (fun Q => Z.A Q.1) ψ
    (fun Q => (Z.germ Q.1 (hoverImpl Q.1 Q.2)).1) ?_ hψ (fun Q => Z.t Q.1)
    (fun Q => (Z.germ Q.1 (hoverImpl Q.1 Q.2)).2)
  · rwa [Finset.sum_coe_sort Z.S (fun Q => finrankEqA M.AlgebraicClosureMvPolynomialCarrier Q (Γ.ρ (Z.t Q)))] at h
  · intro Q Q' h
    apply Subtype.ext
    have hQ := (Z.germ Q.1 (hoverImpl Q.1 Q.2)).1.image
    have hQ' := (Z.germ Q'.1 (hoverImpl Q'.1 Q'.2)).1.image
    have h' : Z.A Q.1 = Z.A Q'.1 := h
    rw [h'] at hQ
    exact SetLike.coe_injective (hQ.symm.trans hQ')

theorem oneLeFinrank (germInProof_19 : DegreeMvPolynomialCondition) (iSupConstZero : EvenLatticeCondition) (hG : ValuationSubringFiniteDimensional) (hP : TranscendentalFiniteDimensional_2)
    (leMaxRight : FilterCondition) (hE : ModelTranscendentalCondition) (germInProof_18 : ModelSubmoduleCondition_2) {M : ModelInProof} (Γ : ModelValuationSubringFieldAdjoinData M) (ψ : M.K)
    (Z : ValuationSubringSubfieldDerivation Γ ψ) (hψ : Transcendental M.F ψ) :
    finrank M.F⟮ψ⟯ M.K ≤ ∑ Q ∈ Z.S, finrankEqA M.AlgebraicClosureMvPolynomialCarrier Q (Γ.ρ (Z.t Q)) := by
  have honeImpl : TranscendentalFiniteDimensional M.F M.K := M.function.1
  have hfin : FiniteDimensional M.F⟮ψ⟯ M.K := (iSupConstZero M.F M.K honeImpl).1 ψ hψ
  obtain ⟨c, hc⟩ := germInProof_19.slope M.F M.K ψ hψ hfin
  obtain ⟨c', hc'⟩ := hG M.AlgebraicClosureMvPolynomialCarrier Γ.L (leMaxRight M Γ).2.1
  have key : ∀ m : ℕ, (m * finrank M.F⟮ψ⟯ M.K : ℤ) - c ≤
      c' + m * ∑ Q ∈ Z.S, finrankEqA M.AlgebraicClosureMvPolynomialCarrier Q (Γ.ρ (Z.t Q)) := by
    intro m
    have hfd : FiniteDimensional M.F (submoduleInProof_58 M.F ψ m) := (hP M.F M.K honeImpl ψ m hψ).1
    obtain ⟨E', hResidue_7, hResidue_6⟩ := germInProof_18 M Γ (submoduleInProof_58 M.F ψ m) hfd
    obtain ⟨hHcDivisor, hsle⟩ := hc' (fun Q => Γ.ρ (Z.t Q)) Z.S m Z.divisor
    have hle : E' ≤ finrankIffProjectiveVarieties M.AlgebraicClosureMvPolynomialCarrier (fun Q => Γ.ρ (Z.t Q)) m := by
      intro y hy
      have hy' : y ∈ (E' : Set Γ.L) := hy
      rw [hResidue_7] at hy'
      obtain ⟨f, hf, rfl⟩ := hy'
      exact bound hE Γ ψ Z hψ m f hf
    have h1 := Submodule.finrank_mono hle
    have h3 : (finrank M.F (submoduleInProof_58 M.F ψ m) : ℤ) ≤
        c' + m * ∑ Q ∈ Z.S, finrankEqA M.AlgebraicClosureMvPolynomialCarrier Q (Γ.ρ (Z.t Q)) := by
      exact_mod_cast hResidue_6 ▸ h1.trans hsle
    have h2 := (abs_le.mp (hc m)).1
    linarith
  by_contra hlt
  rw [not_le] at hlt
  set d := ∑ Q ∈ Z.S, finrankEqA M.AlgebraicClosureMvPolynomialCarrier Q (Γ.ρ (Z.t Q))
  set n := finrank M.F⟮ψ⟯ M.K
  have hm := key (c.toNat + c' + 1)
  have hc0 : c ≤ (c.toNat : ℤ) := Int.self_le_toNat c
  have hmul : ((c.toNat + c' + 1 : ℕ) : ℤ) * (d + 1) ≤ (c.toNat + c' + 1 : ℕ) * n := by
    exact_mod_cast Nat.mul_le_mul_left _ hlt
  push_cast at hm hmul
  nlinarith

end leAntisymmBound

theorem leAntisymmBound : FilterConditionModelCondition_2 := by
  intro germInProof_19 iSupConstZero hG hP leMaxRight hE hD germInProof_18 M Γ ψ Z hψ
  exact ⟨le_antisymm (leAntisymmBound.le hD Γ ψ Z hψ)
      (leAntisymmBound.oneLeFinrank germInProof_19 iSupConstZero hG hP leMaxRight hE germInProof_18 Γ ψ Z hψ),
    fun m f hf => leAntisymmBound.bound hE Γ ψ Z hψ m f hf⟩

end Arithmetic.SmoothCurve
