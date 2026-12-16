module
public import P.FaltingsHeightBounds.CyclotomicThetaRelations.ArithmeticAbelianHeightsCondition10

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial MeasureTheory

private theorem evalIdentity_147 {ι : Type} {d : ℕ} (f : Fin d → MvPolynomial ι ℂ) (x : ι → ℂ)
    (R : MvPolynomial (Fin d) ℂ) : eval x (aeval f R) = eval (fun j => eval x (f j)) R := by
  induction R using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp => simp only [map_mul, aeval_X, eval_X, hp]

private theorem coordInProof_11 {ι : Type} [Fintype ι] {d : ℕ} {P : Ideal (MvPolynomial ι ℂ)}
    {coord : Fin d → MvPolynomial ι ℂ} (hc : MvPolynomialAevalCondition_30 P coord) (s : Fin d → ℂ) :
    (zeroLocusEval P coord s).Finite := by
  classical
  choose E rEPred_3 hE using hc.2
  refine Set.Finite.subset (Set.Finite.pi (t := fun i => {y : ℂ | y ∈
    ((E i).map (MvPolynomial.eval s)).roots}) fun i => Multiset.finite_toSet _) ?_
  intro x hx i _
  have hxs : (fun j => eval x (coord j)) = s := funext hx.2
  have h0 := hE i x hx.1
  rw [hxs, mvPolynomialInProof_21] at h0
  exact (Polynomial.mem_roots ((rEPred_3 i).map _).ne_zero).2 h0

private theorem injOnGtEval {ι : Type} [Fintype ι] {S : Set (ι → ℂ)} (hS : S.Finite) :
    ∃ b : ι → ℂ, Set.InjOn (fun x => eval x (∑ i, C (b i) * X i)) S := by
  classical
  have : (ae (volume : Measure (ι → ℂ))).NeBot := ae_neBot.2 fun h =>
    isOpen_univ.measure_ne_zero (volume : Measure (ι → ℂ)) Set.univ_nonempty (by simp [h])
  have mvPolynomialInProof_1019 : ∀ v : ι → ℂ, v ≠ 0 → ∀ᵐ b : ι → ℂ, ∑ i, b i * v i ≠ 0 := by
    intro v hvImpl
    let L : (ι → ℂ) →ₗ[ℂ] ℂ :=
      { toFun := fun b => ∑ i, b i * v i
        map_add' := fun b c => by simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun c b => by simp [Finset.mul_sum, mul_assoc] }
    have hL : (LinearMap.ker L).restrictScalars ℝ ≠ ⊤ := by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hvImpl
      intro htop
      have hmem : (Pi.single i 1 : ι → ℂ) ∈ (LinearMap.ker L).restrictScalars ℝ := htop ▸ trivial
      have : L (Pi.single i 1) = 0 := hmem
      simp [L, Pi.single_apply] at this
      exact hi this
    rw [ae_iff]
    have h0 := Measure.addHaar_submodule (volume : Measure (ι → ℂ)) _ hL
    convert h0 using 2
    ext b
    simp [L]
  have hallImpl : ∀ᵐ b : ι → ℂ, ∀ q ∈ S ×ˢ S, q.1 ≠ q.2 → ∑ i, b i * (q.1 i - q.2 i) ≠ 0 := by
    rw [Filter.eventually_all_finite (hS.prod hS)]
    intro q _
    by_cases hq : q.1 = q.2
    · exact Filter.Eventually.of_forall fun _ h => (h hq).elim
    · filter_upwards [mvPolynomialInProof_1019 (q.1 - q.2) (sub_ne_zero.2 hq)] with b hb _
      simpa using hb
  obtain ⟨b, hb⟩ := hallImpl.exists
  refine ⟨b, fun x hx y hy hxy => by_contra fun hNeInProof => hb (x, y) ⟨hx, hy⟩ hNeInProof ?_⟩
  simp only [map_sum, map_mul, eval_C, eval_X] at hxy
  simp only [mul_sub, Finset.sum_sub_distrib, hxy, sub_self]

private theorem volumeMeasure_3 (ι : Type) [Fintype ι] (d : ℕ) :
    (ae (volume : Measure (Fin d → ι → ℂ))).NeBot :=
  ae_neBot.2 fun h => by
    have h1 := congrArg (fun μ : Measure (Fin d → ι → ℂ) => μ Set.univ) h
    simp only [Measure.coe_zero, Pi.zero_apply] at h1
    rw [volume_pi, Measure.pi_univ] at h1
    exact (Finset.prod_ne_zero_iff.2 fun i _ =>
      isOpen_univ.measure_ne_zero (volume : Measure (ι → ℂ)) Set.univ_nonempty) h1

public theorem hcovNhds : ArithmeticAbelianHeightsCondition_216 := by
  intro hcovInProof_2 hA hB hC hD hE hF hG ι _ P hP h p hp hEvalDistinct E _ _ _ Φ V w₀ hV hw₀ hΦ hinj hMvPolynomialEqFinrankBound hInlIdentity_29
    hcov
  have hcov' : ∀ U ∈ nhds w₀, ∃ O ∈ nhds (Φ w₀), zeroLocus ℂ P ∩ O ⊆ Φ '' U := by
    rw [hMvPolynomialEqFinrankBound]; exact hcov
  have hRenameIdentity_2 : h ∉ P := fun hm => hEvalDistinct ((mem_zeroLocus_iff.1 hp) h hm)
  obtain ⟨d, germInProof_17, hMemUnionLeftGt⟩ := hcovInProof_2 ι P hP h hRenameIdentity_2
  have hrank := hC ι P h d germInProof_17 hP hMemUnionLeftGt E Φ V w₀ hV hw₀ hΦ hinj hInlIdentity_29 hcov'
  have hdisc : aeval germInProof_17.coord germInProof_17.metricStrictBound ∉ P := hMemUnionLeftGt.2.2.2.1 _ hMemUnionLeftGt.2.2.1
  have hg : h * aeval germInProof_17.coord germInProof_17.metricStrictBound ∉ P := fun hm =>
    (hP.mem_or_mem hm).elim hRenameIdentity_2 hdisc
  have := volumeMeasure_3 ι d
  obtain ⟨a, ha1Impl, ha2Impl, ha3Impl, ha4⟩ := ((hD ι P h d germInProof_17 hP hMemUnionLeftGt).and
    ((hE ι P h d germInProof_17 hP hMemUnionLeftGt _ p hg).and ((hF ι P h d germInProof_17 hP hMemUnionLeftGt p).and
      (hG ι P d E Φ V w₀ hV hw₀ hΦ hinj hInlIdentity_29 hcov' hrank)))).exists
  rw [hMvPolynomialEqFinrankBound] at ha4
  have hgood : ∀ x ∈ zeroLocusEval P (mvPolynomialInProof_135 a) (fun j => eval p (mvPolynomialInProof_135 a j)),
      NhdsInjOnCondition P (mvPolynomialInProof_135 a) x ∧ eval x h ≠ 0 := by
    intro x hx
    by_cases hxp : x = p
    · subst hxp
      exact ⟨ha4, hEvalDistinct⟩
    · have hgx : eval x (h * aeval germInProof_17.coord germInProof_17.metricStrictBound) ≠ 0 := fun h0 => hxp (ha2Impl x hx h0)
      rw [map_mul] at hgx
      obtain ⟨hx1, hx2⟩ := mul_ne_zero_iff.1 hgx
      refine ⟨ha3Impl x hx hxp ?_, hx1⟩
      rwa [evalIdentity_147] at hx2
  obtain ⟨b, hb⟩ := injOnGtEval (coordInProof_11 ha1Impl
    (fun j => eval p (mvPolynomialInProof_135 a j)))
  obtain ⟨𝒢, -, -, h𝒢, hMvPolynomial_49⟩ := hA ι P hP h d (mvPolynomialInProof_135 a) _ p ha1Impl hp
    (fun x hx => (hgood x hx).2) hb (hB ι P d (mvPolynomialInProof_135 a) p ha1Impl hp fun x hx => (hgood x hx).1)
  exact ⟨d, 𝒢, h𝒢, hMvPolynomial_49⟩

end Arithmetic.AbelianHeights
