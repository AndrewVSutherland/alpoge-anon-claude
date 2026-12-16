import P.ShafarevichVarieties.HarmonicForms.ContDiffAtPull
import P.ShafarevichVarieties.HarmonicForms.PolynomialIdentity

set_option autoImplicit false

noncomputable section

open Complex
open scoped ContDiff

namespace ProjectiveVarieties.Hodge
namespace idealMvPowerSeries_3
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : NormedAddCommGroupNormedSpaceCond n V)

theorem adjoinEqTop {P : V → Prop} (h0 : P G.degreeEqMonomial) (z : P 0) (ad : ∀ u v, P u → P v → P (u + v)) (smImpl : ∀ (c : ℂ) u, P u → P (c • u))
    (he : ∀ ξ u, P u → P (G.e ξ u)) (u : V) : P u :=
  (G.cyc ⟨⟨⟨{u | P u}, fun {a b} => ad a b⟩, z⟩, fun c {a} => smImpl c a⟩ h0 he).ge Submodule.mem_top

theorem oneLeFinrank (A : E n →L[ℝ] E n) (ξ : E n →L[ℝ] ℂ) (u : V) : G.Γ A (G.e ξ u) = G.e (ξ ∘L A) (G.Γ A u) :=
  DFunLike.congr_fun (G.hMulIdentity_3 A ξ) u

theorem subIdentity_4 (ξ : E n →L[ℝ] ℂ) (X : E n) (u : V) : G.i X (G.e ξ u) = ξ X • u - G.e ξ (G.i X u) :=
  eq_sub_of_add_eq' (DFunLike.congr_fun (G.condInr ξ X) u)

theorem eeImpl (ξ ζ : E n →L[ℝ] ℂ) (u : V) : G.e ξ (G.e ζ u) = -G.e ζ (G.e ξ u) :=
  eq_neg_of_add_eq_zero_left (DFunLike.congr_fun (G.eeImpl ξ ζ) u)

theorem ext {S T : V →L[ℂ] V} (h0 : S G.degreeEqMonomial = T G.degreeEqMonomial) (he : ∀ ξ u, S u = T u → S (G.e ξ u) = T (G.e ξ u)) : S = T :=
  ContinuousLinearMap.ext (adjoinEqTop G (P := fun u => S u = T u) h0 ((map_zero S).trans (map_zero T).symm)
    (fun u v (a : S u = T u) (b : S v = T v) => show S (u + v) = T (u + v) by rw [map_add, map_add, a, b])
    (fun c u (a : S u = T u) => show S (c • u) = T (c • u) by rw [map_smul, map_smul, a]) he)

theorem cardEqA (A : E n →L[ℝ] E n) (X : E n) : G.Γ A * G.i (A X) = G.i X * G.Γ A := by
  refine ext G ?_ fun ξ u h => ?_
  · rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, G.hEqInProof_13, G.hValueEqZero_10, G.hValueEqZero_10, map_zero]
  · simp only [ContinuousLinearMap.mul_apply] at h ⊢
    rw [subIdentity_4, map_sub, map_smul, oneLeFinrank, oneLeFinrank, subIdentity_4, h]
    rfl

def derivMemW {m : ℕ} (ξ : Fin m → E n →L[ℝ] ℂ) : V := (List.ofFn fun j => G.e (ξ j)).prod G.degreeEqMonomial

theorem ofFnZeroEq (ξ : Fin 0 → E n →L[ℝ] ℂ) : derivMemW G ξ = G.degreeEqMonomial := by
  rw [derivMemW, List.ofFn_zero]
  rfl

theorem succIdentity_28 {m : ℕ} (ξ : Fin (m + 1) → E n →L[ℝ] ℂ) : derivMemW G ξ = G.e (ξ 0) (derivMemW G fun j => ξ j.succ) := by
  rw [derivMemW, List.ofFn_succ]
  rfl

theorem nilConsEq_3 (A : E n →L[ℝ] E n) (m : ℕ) : ∀ ξ : Fin m → E n →L[ℝ] ℂ, G.Γ A (derivMemW G ξ) = derivMemW G fun j => ξ j ∘L A := by
  induction m with
  | zero => exact fun ξ => by rw [ofFnZeroEq, ofFnZeroEq, G.hEqInProof_13]
  | succ m ih => exact fun ξ => by rw [succIdentity_28, succIdentity_28, oneLeFinrank, ih]

theorem detIdentity_51 {m : ℕ} (ξ ζ : Fin m → E n →L[ℝ] ℂ) (C : Matrix (Fin m) (Fin m) ℂ) (h : ∀ j, ζ j = ∑ k, C j k • ξ k) :
    derivMemW G ζ = C.det • derivMemW G ξ := by
  rw [show ζ = _ from funext h]
  exact DFunLike.congr_fun (evalEqCoeff_2 G.e.toLinearMap (fun x => (smul_eq_zero_iff_right (two_ne_zero (α := ℂ))).1
    ((two_smul ℂ _).trans (G.eeImpl x x))) ξ C) G.degreeEqMonomial

theorem submoduleSpanInProof_35 (u : V) : u ∈ Submodule.span ℂ {v | ∃ (m : ℕ) (ξ : Fin m → E n →L[ℝ] ℂ), v = derivMemW G ξ} := by
  refine (G.cyc (Submodule.span ℂ {v | ∃ (m : ℕ) (ξ : Fin m → E n →L[ℝ] ℂ), v = derivMemW G ξ})
    (Submodule.subset_span ⟨0, 0, (ofFnZeroEq G _).symm⟩) fun ζ v hvImpl => ?_).ge Submodule.mem_top
  have le : Submodule.span ℂ {v | ∃ (m : ℕ) (ξ : Fin m → E n →L[ℝ] ℂ), v = derivMemW G ξ} ≤
      (Submodule.span ℂ {v | ∃ (m : ℕ) (ξ : Fin m → E n →L[ℝ] ℂ), v = derivMemW G ξ}).comap (G.e ζ).toLinearMap :=
    Submodule.span_le.2 (by
      rintro _ ⟨m, ξ, rfl⟩
      exact Submodule.subset_span ⟨m + 1, Fin.cons ζ ξ, (succIdentity_28 G (Fin.cons ζ ξ)).symm⟩)
  exact le hvImpl

theorem degreeEqMonomial (A : E n →L[ℝ] E n) (v : V) : G.q G.degreeEqMonomial (G.Γ A v) = (A.det : ℝ) * G.q G.degreeEqMonomial v := by
  obtain ⟨m, X, η, h1, h2, h3⟩ := evalIdentity_3 (E n)
  have num : ∀ (r : ℕ) (ξ : Fin r → E n →L[ℝ] ℂ), ∑ k, G.e (η k) (G.i (X k) (derivMemW G ξ)) = (r : ℂ) • derivMemW G ξ := fun r => by
    induction r with
    | zero => exact fun ξ => by simp [ofFnZeroEq, G.hValueEqZero_10]
    | succ r ih =>
      intro ξ
      have a : ∀ u, ∑ k, ξ 0 (X k) • G.e (η k) u = G.e (ξ 0) u := fun u => by
        conv_rhs => rw [h2 (ξ 0)]
        simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply]
      rw [succIdentity_28]
      simp only [subIdentity_4, map_sub, map_smul, fun k => eeImpl G (η k) (ξ 0), sub_neg_eq_add, Finset.sum_add_distrib]
      rw [a, ← map_sum, ih, map_smul, Nat.cast_succ, add_smul, one_smul, add_comm]
  have low : ∀ (r : ℕ) (ξ : Fin r → E n →L[ℝ] ℂ), r ≠ m → G.q G.degreeEqMonomial (derivMemW G ξ) = 0 := fun r ξ ne => by
    have a := congrArg (G.q G.degreeEqMonomial) (num r ξ)
    have b : ∀ k u, G.q G.degreeEqMonomial (G.e (η k) (G.i (X k) u)) = G.q G.degreeEqMonomial u := fun k u => by
      have c := G.submoduleMatrix_20 (X k) G.degreeEqMonomial (G.e (η k) u)
      rw [G.hValueEqZero_10, map_zero, ContinuousLinearMap.zero_apply, subIdentity_4, h1, one_smul, map_sub] at c
      exact (sub_eq_zero.1 c.symm).symm
    simp only [map_sum, b, map_smul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, smul_eq_mul] at a
    exact (mul_eq_mul_right_iff.1 a).resolve_left fun e => ne (Nat.cast_injective e).symm
  refine LinearMap.eqOn_span (f := (G.q G.degreeEqMonomial).toLinearMap ∘ₗ (G.Γ A).toLinearMap)
    (g := ((A.det : ℝ) : ℂ) • (G.q G.degreeEqMonomial).toLinearMap) ?_ (submoduleSpanInProof_35 G v)
  rintro _ ⟨r, ξ, rfl⟩
  change G.q G.degreeEqMonomial (G.Γ A (derivMemW G ξ)) = (A.det : ℝ) * G.q G.degreeEqMonomial (derivMemW G ξ)
  rw [nilConsEq_3]
  by_cases e : r = m
  · subst e
    rw [detIdentity_51 G η _ (Matrix.of fun j k => ξ j (A (X k))) fun j => h2 _, detIdentity_51 G η ξ (Matrix.of fun j k => ξ j (X k)) fun j => h2 _,
      h3, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_assoc]
  · rw [low r _ e, low r _ e, mul_zero]

theorem evalEqZero (A : E n →L[ℝ] E n) (u : V) : ∀ v, G.q (G.Γ A u) (G.Γ A v) = (A.det : ℝ) * G.q u v := by
  refine adjoinEqTop G (P := fun u => ∀ v, G.q (G.Γ A u) (G.Γ A v) = (A.det : ℝ) * G.q u v) (fun v => ?_) (fun v => ?_)
    (fun u u' a b v => ?_) (fun c u a v => ?_) (fun ξ u a v => ?_) u
  · rw [G.hEqInProof_13, degreeEqMonomial]
  · simp
  · simp only [map_add, ContinuousLinearMap.add_apply, a v, b v, mul_add]
  · rw [map_smul, map_smulₛₗ, map_smulₛₗ, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, a, smul_eq_mul,
      smul_eq_mul, mul_left_comm]
  · rw [oneLeFinrank, G.ofRealIdentity_5, G.ofRealIdentity_5, ← a, oneLeFinrank]
    rfl

end idealMvPowerSeries_3

open idealMvPowerSeries_3 in
theorem detIdentityContinuousLinearMapMap : DetPullCondition → ContinuousLinearMapContDiffCondition := by
  intro instNoIndexOfNat n V _ _ _ G
  refine ⟨ext G (G.hEqInProof_13 _) fun ξ u h => ?_, fun A B => ext G ?_ fun ξ u h => ?_, algebraMapLocalization _ fun u => ?_, cardEqA G, evalEqZero G,
    fun A hA => ⟨(nilConsEq_3 G A n totalDegreeEqElim).trans (detIdentity_51 G totalDegreeEqElim _ _ fun j => ContinuousLinearMap.ext fun w => ?_), ((instNoIndexOfNat n).1 A hA).1,
      fun w => ?_, fun B g _ => (((instNoIndexOfNat n).1 A hA).2.2.2.2.2 g).1 B⟩⟩
  · rw [oneLeFinrank, h]
    rfl
  · rw [ContinuousLinearMap.mul_apply, G.hEqInProof_13, G.hEqInProof_13, G.hEqInProof_13]
  · simp only [ContinuousLinearMap.mul_apply] at h ⊢
    rw [oneLeFinrank, oneLeFinrank, oneLeFinrank, h]
    rfl
  · refine adjoinEqTop G (P := fun u => ContDiff ℝ ∞ fun A => G.Γ A u) ?_ ?_ (fun u v a b => ?_) (fun c u a => ?_) (fun ξ u a => ?_) u
    · simp only [G.hEqInProof_13]
      exact contDiff_const
    · simp only [map_zero]
      exact contDiff_const
    · simp only [map_add]
      exact a.add b
    · simp only [map_smul]
      exact a.const_smul c
    · simp only [oneLeFinrank]
      exact polynomialIdentity_2 G.e ξ _ a
  · rw [ContinuousLinearMap.comp_apply, ((instNoIndexOfNat n).1 A hA).2.1, ContinuousLinearMap.sum_apply]
    rfl
  · rw [NormedAddCommGroupNormedSpaceCond.lieLeNorm, NormedAddCommGroupNormedSpaceCond.lieLeNorm, ← hA, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, cardEqA, cardEqA]

end ProjectiveVarieties.Hodge
