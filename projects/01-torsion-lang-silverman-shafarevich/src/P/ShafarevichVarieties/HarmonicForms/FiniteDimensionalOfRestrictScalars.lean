import P.ShafarevichVarieties.HarmonicForms.ContDiffAtPull
import P.ShafarevichVarieties.HarmonicForms.TransitionMap

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties.Hodge
open Module Complex
open scoped ComplexConjugate

theorem submonoidInProof.toFunMapAdd_21 {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] {n : ℕ}
    [FiniteDimensional ℂ (E n →L[ℝ] ℂ)] (addBound_2 : ∀ q : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ, ∃ Q : V →L⋆[ℂ] V →L[ℂ] ℂ, ∀ u v, Q u v = q v u)
    {e : (E n →L[ℝ] ℂ) →ₗ[ℂ] End ℂ V} {c : Dual ℂ (E n →L[ℝ] ℂ) →ₗ[ℂ] End ℂ V} {o : V} (p : submonoidInProof.submoduleInProof_22 e c o) : Nonempty (NormedAddCommGroupNormedSpaceCond n V) := by
  obtain ⟨κ, hκ⟩ : ∃ κ : (E n →L[ℝ] ℂ) →ₗ⋆[ℂ] (E n →L[ℝ] ℂ), ∀ ξ, κ ξ = cjImpl ξ :=
    ⟨{ toFun := cjImpl
       map_add' := fun x y => ContinuousLinearMap.ext fun z => map_add (starRingEnd ℂ) (x z) (y z)
       map_smul' := fun a x => ContinuousLinearMap.ext fun z => map_mul (starRingEnd ℂ) a (x z) }, fun _ => rfl⟩
  have submatrixEqMul : ∀ ξ y, κ ξ y = conj (ξ y) := fun ξ y => by
    rw [hκ]
    rfl
  have kkImpl : ∀ ξ, κ (κ ξ) = ξ := fun ξ => ContinuousLinearMap.ext fun y => by rw [submatrixEqMul, submatrixEqMul, conj_conj]
  have toSubmoduleInProof : ∀ (j : Fin n) (y : E n), totalDegreeEqElim j y = y j := fun _ _ => rfl
  obtain ⟨ev, logHeightLeFinrank⟩ : ∃ ev : E n → Dual ℂ (E n →L[ℝ] ℂ), ∀ X ξ, ev X ξ = ξ X :=
    ⟨fun X => { toFun := fun ξ => ξ X, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }, fun _ _ => rfl⟩
  obtain ⟨α, hα⟩ : ∃ α : Fin n → Dual ℂ (E n →L[ℝ] ℂ), ∀ j ξ, α j ξ = 1 / 2 * (ξ (Pi.single j 1) - I * ξ (Pi.single j I)) :=
    ⟨fun j => (1 / 2 : ℂ) • (ev (Pi.single j 1) - I • ev (Pi.single j I)), fun j ξ => by
      rw [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.smul_apply, logHeightLeFinrank, logHeightLeFinrank, smul_eq_mul, smul_eq_mul]⟩
  obtain ⟨β, hβ⟩ : ∃ β : Fin n → Dual ℂ (E n →L[ℝ] ℂ), ∀ j ξ, β j ξ = 1 / 2 * (ξ (Pi.single j 1) + I * ξ (Pi.single j I)) :=
    ⟨fun j => (1 / 2 : ℂ) • (ev (Pi.single j 1) + I • ev (Pi.single j I)), fun j ξ => by
      rw [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.smul_apply, logHeightLeFinrank, logHeightLeFinrank, smul_eq_mul, smul_eq_mul]⟩
  have h1 : ∀ j k, α j (totalDegreeEqElim k) = if k = j then 1 else 0 := fun j k => by
    rw [hα, toSubmoduleInProof, toSubmoduleInProof, Pi.single_apply, Pi.single_apply]
    split_ifs
    · rw [I_mul_I]
      ring
    · ring
  have h2 : ∀ j k, β j (κ (totalDegreeEqElim k)) = if k = j then 1 else 0 := fun j k => by
    rw [hβ, submatrixEqMul, submatrixEqMul, toSubmoduleInProof, toSubmoduleInProof, Pi.single_apply, Pi.single_apply]
    split_ifs
    · rw [map_one, conj_I, mul_neg, I_mul_I]
      ring
    · rw [map_zero]
      ring
  have h3 : ∀ j k, β j (totalDegreeEqElim k) = 0 := fun j k => by
    rw [hβ, toSubmoduleInProof, toSubmoduleInProof, Pi.single_apply, Pi.single_apply]
    split_ifs
    · rw [I_mul_I]
      ring
    · ring
  have dec : ∀ ξ : E n →L[ℝ] ℂ, ξ = ∑ j, (α j ξ • totalDegreeEqElim j + β j ξ • κ (totalDegreeEqElim j)) := fun ξ => ContinuousLinearMap.ext fun y => by
    rw [submonoidInProof.split ξ y, ContinuousLinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, hα, hβ, submatrixEqMul, toSubmoduleInProof, smul_eq_mul, smul_eq_mul]
  obtain ⟨q, q1Impl, q2Impl, q3Impl, q4Impl⟩ := p.fieldIdentity κ kkImpl totalDegreeEqElim α β h1 h2 h3 dec
  obtain ⟨Q, hQ⟩ := addBound_2 q
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : End ℂ V →ₐ[ℂ] (V →L[ℂ] V), ∀ X u, Ψ X u = X u := ⟨(End.toContinuousLinearMap V).toAlgHom, fun _ _ => rfl⟩
  obtain ⟨e', he⟩ : ∃ e' : (E n →L[ℝ] ℂ) →L[ℂ] V →L[ℂ] V, ∀ ξ, e' ξ = Ψ (e ξ) :=
    ⟨LinearMap.toContinuousLinearMap (Ψ.toLinearMap ∘ₗ e), fun _ => rfl⟩
  have evalIdentity_24 : ∀ X Y, ev (X + Y) = ev X + ev Y := fun X Y => LinearMap.ext fun ξ => by rw [LinearMap.add_apply, logHeightLeFinrank, logHeightLeFinrank, logHeightLeFinrank, map_add]
  have evalEqCoeff : ∀ (r : ℝ) X, ev (r • X) = (r : ℂ) • ev X := fun r X => LinearMap.ext fun ξ => by
    rw [LinearMap.smul_apply, logHeightLeFinrank, logHeightLeFinrank, map_smul, real_smul, smul_eq_mul]
  have smImpl : ∀ (r : ℝ) (Y : V →L[ℂ] V), (r : ℂ) • Y = r • Y := fun r Y => ContinuousLinearMap.ext fun u => Complex.coe_smul r (Y u)
  obtain ⟨i', hi⟩ : ∃ i' : E n →L[ℝ] V →L[ℂ] V, ∀ X, i' X = Ψ (c (ev X)) :=
    ⟨LinearMap.toContinuousLinearMap
      { toFun := fun X => Ψ (c (ev X))
        map_add' := fun X Y => by rw [evalIdentity_24, map_add, map_add]
        map_smul' := fun r X => by rw [evalEqCoeff, map_smul, map_smul, smImpl, RingHom.id_apply] }, fun _ => rfl⟩
  have g : ∀ A : E n →L[ℝ] E n, ∃ F : End ℂ V, F o = o ∧ ∀ ξ u, F (e ξ u) = e (ξ ∘L A) (F u) := fun A =>
    p.univ V (e ∘ₗ { toFun := fun ξ => ξ ∘L A, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }) (fun ξ => p.eeImpl (ξ ∘L A)) o
  choose Γ g1 g2 using g
  have evalEqSuccAbove : (List.ofFn fun j => e' (totalDegreeEqElim j)).prod o = ((List.ofFn totalDegreeEqElim).map e).prod o := by
    rw [← hΨ, map_list_prod, List.map_ofFn, List.map_ofFn]
    exact congrArg (fun f : Fin n → V →L[ℂ] V => (List.ofFn f).prod o) (funext fun j => he (totalDegreeEqElim j))
  refine ⟨⟨e', i', o, fun A => Ψ (Γ A), Q, fun ξ ζ => ?_, fun X Y => ?_, fun ξ X => ?_, fun X => ?_, fun S a b => ?_, fun A => ?_,
    fun A ξ => ?_, fun ξ u v => ?_, fun X u v => ?_, fun u v => ?_, ?_⟩⟩
  · rw [he, he, ← map_mul Ψ, ← map_mul Ψ, ← map_add Ψ, submonoidInProof.swap p.eeImpl, map_zero]
  · rw [hi, hi, ← map_mul Ψ, ← map_mul Ψ, ← map_add Ψ, submonoidInProof.swap p.cc, map_zero]
  · have k : e ξ * c (ev X) + c (ev X) * e ξ = ξ X • 1 := LinearMap.ext fun u => by
      rw [LinearMap.add_apply, End.mul_apply, End.mul_apply, p.polynomialEqMvPolynomial, logHeightLeFinrank, add_sub_cancel]
      rfl
    rw [he, hi, ← map_mul Ψ, ← map_mul Ψ, ← map_add Ψ, k, map_smul, map_one]
  · rw [hi, hΨ, p.co]
  · exact p.cyc S a fun ξ u m => by
      have := b ξ u m
      rwa [he, hΨ] at this
  · rw [hΨ, g1]
  · have k : Γ A * e ξ = e (ξ ∘L A) * Γ A := LinearMap.ext (g2 A ξ)
    rw [he, he, ← map_mul Ψ, ← map_mul Ψ, k]
  · rw [hQ, hQ, he, he, hΨ, hΨ, q1Impl, ← hκ, kkImpl]
  · rw [hQ, hQ, hi, hΨ, hΨ, q2Impl (ev X) (ev X) fun ξ => by rw [logHeightLeFinrank, logHeightLeFinrank, submatrixEqMul, conj_conj]]
  · rw [hQ, hQ, q3Impl]
  · rw [hQ, evalEqSuccAbove, q4Impl]

theorem finiteDimensionalOfRestrictScalars_4 : ContDiffAtCondition_3 := fun n => by
  have : FiniteDimensional ℂ (E n →L[ℝ] ℂ) := Module.Finite.of_restrictScalars_finite ℝ ℂ _
  obtain ⟨m, e, c, o, p⟩ := submonoidInProof.cardIdentity (E n →L[ℝ] ℂ)
  exact ⟨m, submonoidInProof.toFunMapAdd_21 submonoidInProof.mvPolynomialEqSubtype p⟩

end ProjectiveVarieties.Hodge
