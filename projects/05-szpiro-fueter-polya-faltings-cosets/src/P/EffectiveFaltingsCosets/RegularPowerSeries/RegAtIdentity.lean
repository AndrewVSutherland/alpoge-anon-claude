module
public import P.EffectiveFaltingsCosets.RegularPowerSeries.EvalGt

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent
open NumberField Height Module MvPolynomial

private def regAt_10 {ι T F : Type} [Field F] (x : ι → F) (w : ι → MvPowerSeries T F) (i : ι) :
    subalgebraMvPowerSeries x w :=
  ⟨w i, regAt i⟩

private theorem aevalIdentity_705 {ι T F : Type} [Field F] {x : ι → F}
    {w : ι → MvPowerSeries T F} (P : MvPolynomial ι F) :
    ((aeval (regAt_10 x w) P : subalgebraMvPowerSeries x w) : MvPowerSeries T F) = aeval w P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p n h => simp [h, regAt_10]

private theorem aevalIdentity_118 {σ R B : Type} [Fintype σ] [CommRing R] [CommRing B]
    [Algebra R B] (φ : MvPolynomial σ R →ₐ[R] B) (d : Derivation R B B) (P : MvPolynomial σ R) :
    d (φ P) = ∑ l, φ (MvPolynomial.pderiv l P) * d (φ (X l)) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, Derivation.map_algebraMap]
    simp
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p n h =>
    have hX : ∑ l, φ p * φ (MvPolynomial.pderiv l (X n)) * d (φ (X l)) = φ p * d (φ (X n)) := by
      rw [Finset.sum_eq_single n]
      · simp
      · intro l _ hl
        simp [MvPolynomial.pderiv_X_of_ne (Ne.symm hl)]
      · simp
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, add_mul, Finset.sum_add_distrib,
      hX]
    rw [h, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring

theorem regAtIdentity {ι F L : Type} [Fintype ι] [Field F] [Field L]
    [Algebra F L] {T : Finset ι} {mvPolynomialInProof_19 : ι → MvPolynomial ι ℤ} {x : ι → F}
    (hx : Arithmetic.V.EffectiveForm.AevalPderivCondition T mvPolynomialInProof_19 x) {w : ι → MvPowerSeries T F}
    (hw0 : ∀ i, MvPowerSeries.constantCoeff (w i) = x i)
    (hwTImpl : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (mvPolynomialInProof_19 i) = 0)
    (ψ : subalgebraMvPowerSeries x w →ₐ[F] L) (D : Derivation F L L) (f : subalgebraMvPowerSeries x w) :
    D (ψ f) = ∑ t : T, D (ψ ⟨w t, regAt (t : ι)⟩) *
      ψ ⟨MvPowerSeries.pderiv t (f : MvPowerSeries T F),
        (regAtIff.mp f.2).evalGt_2 hx hw0 hwTImpl hw t⟩ := by
  classical
  let b : ι → subalgebraMvPowerSeries x w := regAt_10 x w
  have hb : ∀ P : MvPolynomial ι F,
      ((aeval b P : subalgebraMvPowerSeries x w) : MvPowerSeries T F) = aeval w P :=
    aevalIdentity_705
  let pd : T → subalgebraMvPowerSeries x w → subalgebraMvPowerSeries x w := fun t g =>
    ⟨MvPowerSeries.pderiv t (g : MvPowerSeries T F),
      (regAtIff.mp g.2).evalGt_2 hx hw0 hwTImpl hw t⟩
  have hpd : ∀ t g, ((pd t g : subalgebraMvPowerSeries x w) : MvPowerSeries T F) =
      MvPowerSeries.pderiv t (g : MvPowerSeries T F) := fun _ _ => rfl
  let δ : subalgebraMvPowerSeries x w → L := fun g => ∑ t : T, D (ψ (b t)) * ψ (pd t g)
  change D (ψ f) = δ f
  have hMvPolynomial_33 : ∀ P : MvPolynomial ι F,
      D (ψ (aeval b P)) = ∑ l, ψ (aeval b (MvPolynomial.pderiv l P)) * D (ψ (b l)) := by
    intro P
    simpa using aevalIdentity_118 (ψ.comp (aeval b)) D P
  have hMvPolynomial_22 : ∀ t (P : MvPolynomial ι F),
      pd t (aeval b P) = ∑ l, aeval b (MvPolynomial.pderiv l P) * pd t (b l) := by
    intro t P
    apply Subtype.ext
    rw [hpd, hb, aevalIdentity_118 (aeval w) (MvPowerSeries.pderiv t) P]
    push_cast [hb, hpd]
    simp [b, regAt_10]
  let mvPolynomialAlgebraMap_19 : ι → MvPolynomial ι F := fun i => MvPolynomial.map (algebraMap ℤ F) (mvPolynomialInProof_19 i)
  have hρ : ∀ i ∉ T, aeval b (mvPolynomialAlgebraMap_19 i) = 0 := by
    intro i hi
    apply Subtype.ext
    rw [hb, ZeroMemClass.coe_zero]
    exact (MvPolynomial.aeval_map_algebraMap F w (mvPolynomialInProof_19 i)).trans (hw i hi)
  have logHeightLeFinrank : ∀ q : MvPolynomial ι ℤ,
      eval x (MvPolynomial.map (algebraMap ℤ F) q) = aeval x q := by
    intro q
    rw [eval_map, aeval_def]
  have hc : ∀ P : MvPolynomial ι F, MvPowerSeries.constantCoeff (aeval w P) = eval x P := by
    intro P
    simpa using
      mvPowerSeriesEqEval (x := x) hw0 (f := aeval w P) (G := P) (H := 1)
        (by simp)
  have hNeInProof : ∀ g : subalgebraMvPowerSeries x w,
      MvPowerSeries.constantCoeff (g : MvPowerSeries T F) ≠ 0 → ψ g ≠ 0 := by
    intro g hg h0
    have hi : RegAt x w (g : MvPowerSeries T F)⁻¹ := RegAt.fderivIdentity hw0 g.2 hg
    have h1 : g * ⟨_, hi⟩ = 1 := Subtype.ext (MvPowerSeries.mul_inv_cancel _ hg)
    have h2 := congrArg ψ h1
    rw [map_mul, h0, zero_mul, map_one] at h2
    exact zero_ne_one h2
  have hSubtypeIdentity_24 : ∀ t, pd t 0 = 0 := fun t => Subtype.ext (by simp [hpd])
  have hMvPowerSeries_10 : ∀ t s : T, pd t (b s) = if s = t then 1 else 0 := by
    intro t s
    apply Subtype.ext
    rw [hpd]
    simp only [b, regAt_10]
    rw [hwTImpl s, map_add, Derivation.map_algebraMap, zero_add]
    split_ifs with h
    · subst h
      simp [MvPowerSeries.pderiv_X_self]
    · simp [MvPowerSeries.pderiv_X_of_ne h]
  have hMatrixGt_7 : (Matrix.of fun i l : ι => if i ∈ T then (if i = l then (1 : F) else 0) else
      eval x (MvPolynomial.pderiv l (mvPolynomialAlgebraMap_19 i))).det ≠ 0 := by
    intro h
    obtain ⟨v, hvImpl, hZInProof⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
    apply hvImpl
    refine hx.2 v (fun l hl => ?_) (fun i hi => ?_)
    · simpa [Matrix.mulVec, dotProduct, hl] using congrFun hZInProof l
    · have := congrFun hZInProof i
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, hi, ite_false, Pi.zero_apply, mvPolynomialAlgebraMap_19,
        MvPolynomial.pderiv_map, logHeightLeFinrank] at this
      rw [← this]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hMvPowerSeries_8 : ∀ l, D (ψ (b l)) = δ (b l) := by
    let v : ι → L := fun l => D (ψ (b l)) - δ (b l)
    suffices hvImpl : v = 0 from fun l => sub_eq_zero.mp (congrFun hvImpl l)
    let M : Matrix ι ι (subalgebraMvPowerSeries x w) := Matrix.of fun i l =>
      if i ∈ T then (if i = l then 1 else 0) else aeval b (MvPolynomial.pderiv l (mvPolynomialAlgebraMap_19 i))
    have hM : MvPowerSeries.constantCoeff ((M.det : subalgebraMvPowerSeries x w) : MvPowerSeries T F)
        ≠ 0 := by
      have e := RingHom.map_det
        (MvPowerSeries.constantCoeff.comp (subalgebraMvPowerSeries x w).val.toRingHom) M
      rw [RingHom.comp_apply] at e
      convert hMatrixGt_7 using 2
      rw [show ((M.det : subalgebraMvPowerSeries x w) : MvPowerSeries T F) =
        (subalgebraMvPowerSeries x w).val.toRingHom M.det from rfl, e]
      congr 1
      ext i l
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, M, RingHom.comp_apply]
      split_ifs
      · simp
      · simp
      · exact (congrArg MvPowerSeries.constantCoeff (hb _)).trans (hc _)
    have hdetImpl : (M.map ψ).det ≠ 0 := by
      rw [show M.map ψ = (ψ : subalgebraMvPowerSeries x w →+* L).mapMatrix M from rfl,
        ← RingHom.map_det]
      exact hNeInProof _ hM
    by_contra hvImpl
    apply hdetImpl
    refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hvImpl, ?_⟩
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply, M, Pi.zero_apply]
    by_cases hi : i ∈ T
    · simp only [hi, ite_true, apply_ite ψ, map_one, map_zero, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ]
      simp only [v, δ, sub_eq_zero]
      obtain ⟨s, rfl⟩ : ∃ s : T, (s : ι) = i := ⟨⟨i, hi⟩, rfl⟩
      rw [Finset.sum_eq_single s]
      · simp [hMvPowerSeries_10]
      · intro t _ ht
        simp [hMvPowerSeries_10, Ne.symm ht]
      · simp
    · simp only [hi, ite_false]
      have e1 : ∑ l, ψ (aeval b (MvPolynomial.pderiv l (mvPolynomialAlgebraMap_19 i))) * D (ψ (b l)) = 0 := by
        rw [← hMvPolynomial_33, hρ i hi, map_zero, map_zero]
      have e2 : ∀ t, ∑ l, ψ (aeval b (MvPolynomial.pderiv l (mvPolynomialAlgebraMap_19 i))) * ψ (pd t (b l)) = 0 := by
        intro t
        have := congrArg ψ (hMvPolynomial_22 t (mvPolynomialAlgebraMap_19 i))
        rw [hρ i hi, hSubtypeIdentity_24, map_zero, map_sum] at this
        simpa [map_mul] using this.symm
      calc ∑ l, ψ (aeval b (MvPolynomial.pderiv l (mvPolynomialAlgebraMap_19 i))) * v l
          = ∑ l, ψ (aeval b (MvPolynomial.pderiv l (mvPolynomialAlgebraMap_19 i))) * D (ψ (b l)) -
              ∑ t : T, D (ψ (b t)) *
                ∑ l, ψ (aeval b (MvPolynomial.pderiv l (mvPolynomialAlgebraMap_19 i))) * ψ (pd t (b l)) := by
            simp only [v, δ, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
            congr 1
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        _ = 0 := by simp [e1, e2]
  have hAevalIdentity_217 : ∀ P : MvPolynomial ι F, D (ψ (aeval b P)) = δ (aeval b P) := by
    intro P
    rw [hMvPolynomial_33]
    change _ = ∑ t : T, D (ψ (b t)) * ψ (pd t (aeval b P))
    simp only [hMvPolynomial_22, map_sum, map_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hMvPowerSeries_8 l]
    simp only [δ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hMulEqAdd_20 : ∀ g h : subalgebraMvPowerSeries x w, δ (g * h) = ψ g * δ h + ψ h * δ g := by
    intro g h
    have hMulEqSubtype_2 : ∀ t, pd t (g * h) = g * pd t h + h * pd t g := fun t => Subtype.ext (by
      simp only [hpd, Subalgebra.coe_add, Subalgebra.coe_mul, Derivation.leibniz, smul_eq_mul])
    simp only [δ, hMulEqSubtype_2, map_add, map_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
  obtain ⟨G, H, hH, hMvPowerSeries_15⟩ := regAtIff.mp f.2
  have hS : f * aeval b H = aeval b G :=
    Subtype.ext (by rw [Subalgebra.coe_mul, hb, hb]; exact hMvPowerSeries_15)
  have h1 := congrArg (fun g => D (ψ g)) hS
  have h2 := congrArg δ hS
  simp only [map_mul, Derivation.leibniz, smul_eq_mul, hAevalIdentity_217] at h1
  rw [hMulEqAdd_20, ← hAevalIdentity_217] at h2
  have key : ψ (aeval b H) * D (ψ f) = ψ (aeval b H) * δ f := by
    linear_combination h1 - h2 + ψ f * hAevalIdentity_217 H
  exact mul_left_cancel₀ (hNeInProof _ (by rw [hb, hc]; exact hH)) key

end Corollaries.GeneratedCotangent
