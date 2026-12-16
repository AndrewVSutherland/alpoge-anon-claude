module
public import P.EffectiveFaltingsCosets.GeneratedCotangentCharts.Chart
public import P.EffectiveFaltingsCosets.GeneratedCotangentCharts.MvPolynomialIdentity
import P.EffectiveFaltingsCosets.GeneratedCotangentCharts.MvPolynomialIdentity2
import P.EffectiveFaltingsCosets.GeneratedCotangentCharts.FgTopIffEssFiniteType

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent
open NumberField Height Module MvPolynomial

namespace IsAlgClosedCharZeroCondition_2
variable {k : Type} [Field k] [NumberField k] {r : ℕ} {ι : Type}
  {ρ : ι → MvPolynomial (Fin (r + 1)) k} (Z : IsAlgClosedCharZeroCondition_2 k r)

private theorem arithmeticGt_8 (hρ : ∀ i, aeval Z.ξ (ρ i) = 0) (δ : Derivation ℚ Z.K Z.K) :
    Arithmetic.AmpleCotangent.Tangent ρ Z.ξ (fun l => δ (Z.ξ l)) := by
  refine ⟨Z.valueNeZero_65, fun i => ⟨hρ i, ?_⟩⟩
  rw [← mvPolynomialIdentity_9, hρ i, map_zero]

private theorem arithmeticAmpleCotangent {deg : ι → ℕ} (hdegImpl : ∀ i, (ρ i).IsHomogeneous (deg i))
    (hρ : ∀ i, aeval Z.ξ (ρ i) = 0) : Arithmetic.AmpleCotangent.Tangent ρ Z.ξ Z.ξ := by
  refine ⟨Z.valueNeZero_65, fun i => ⟨hρ i, ?_⟩⟩
  have h := congrArg (aeval Z.ξ) (hdegImpl i).sum_X_mul_pderiv
  simpa only [map_sum, map_mul, aeval_X, map_nsmul, hρ i, nsmul_zero] using h

private theorem dEqZero (δ : Derivation ℚ Z.K Z.K) (h : ∀ l, δ (Z.ξ l) = 0) : δ = 0 :=
  dEqZero_6 Z.ξ Z.adjoin δ h

private theorem aevalIdentity_584 {deg : ι → ℕ} (hdegImpl : ∀ i, (ρ i).IsHomogeneous (deg i))
    (ω : MvPolynomialHomogeneousIsData_2 ρ) (hρ : ∀ i, aeval Z.ξ (ρ i) = 0) (a : Fin ω.g) {b : Fin (r + 1)}
    (hb : Z.ξ b ≠ 0) (δ : Derivation ℚ Z.K Z.K) :
    Z.natDegreeIdentity ω a δ = ∑ l, aeval Z.ξ (ω.c a b l) / Z.ξ b ^ ω.M * δ (Z.ξ l / Z.ξ b) := by
  have hg := ω.glue Z.K Z.ξ _ (Z.arithmeticGt_8 hρ δ) a b Z.o
  rw [Z.one, one_pow, one_mul] at hg
  have hs := (ω.cardNeOne Z.K Z.ξ Z.ξ (Z.arithmeticAmpleCotangent hdegImpl hρ)).mpr ⟨1, by simp⟩ a b
  have htermImpl : ∀ l, aeval Z.ξ (ω.c a b l) / Z.ξ b ^ ω.M * δ (Z.ξ l / Z.ξ b) =
      aeval Z.ξ (ω.c a b l) * δ (Z.ξ l) / Z.ξ b ^ (ω.M + 1) -
        aeval Z.ξ (ω.c a b l) * Z.ξ l * (δ (Z.ξ b) / Z.ξ b ^ (ω.M + 2)) := by
    intro l
    rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  rw [Finset.sum_congr rfl fun l _ => htermImpl l, Finset.sum_sub_distrib, ← Finset.sum_div,
    ← Finset.sum_mul, hs, zero_mul, sub_zero, hg, mul_div_cancel_left₀ _ (pow_ne_zero _ hb)]
  rfl

end IsAlgClosedCharZeroCondition_2

theorem degAeval : NumberFieldMvPolynomialCondition_121 := by
  intro k _ _ r ι ρ deg hdegImpl ω Z hρ
  refine ⟨?_, ?_, ?_⟩
  · intro a b hb
    have hmem : ∀ l, aeval Z.ξ (ω.c a b l) / Z.ξ b ^ ω.M ∈ Z.chartImpl b := by
      intro l
      have h : aeval Z.ξ (ω.c a b l) / Z.ξ b ^ ω.M =
          aeval (fun l => Z.ξ l / Z.ξ b) (ω.c a b l) := by
        rw [div_eq_iff (pow_ne_zero _ hb), mul_comm,
          ← (ω.homogeneous a b l).mvPolynomialIdentity_19]
        rw [show (fun i => Z.ξ b * (Z.ξ i / Z.ξ b)) = Z.ξ from funext fun i => by field_simp]
      rw [h, IsAlgClosedCharZeroCondition_2.chartImpl, Algebra.adjoin_range_eq_range_aeval]
      exact ⟨_, rfl⟩
    have hu : ∀ l, Z.ξ l / Z.ξ b ∈ Z.chartImpl b := fun l => Algebra.subset_adjoin ⟨l, rfl⟩
    have h : (fun i => Z.natDegreeIdentity ω a (Z.D i)) =
        ∑ l, (⟨_, hmem l⟩ : Z.chartImpl b) • Z.evalLeUniv (Z.ξ l / Z.ξ b) := by
      funext i
      rw [Z.aevalIdentity_584 hdegImpl ω hρ a hb]
      simp [IsAlgClosedCharZeroCondition_2.evalLeUniv, Finset.sum_apply, Subalgebra.smul_def]
    rw [h]
    exact Submodule.sum_mem _ fun l _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, hu l, rfl⟩)
  · by_contra hNeInProof
    obtain ⟨f, rEqZero, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hNeInProof)
    set v : Fin Z.n → Z.K := fun i => f fun j => if i = j then 1 else 0
    have hf : ∀ w, f w = ∑ i, v i * w i := by
      intro w
      rw [LinearMap.pi_apply_eq_sum_univ f w]
      exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_comm]
    have hδ : ∀ u, (∑ i, v i • Z.D i) u = ∑ i, v i * Z.D i u := by
      intro u
      simp
    have hform : ∀ a, Z.natDegreeIdentity ω a (∑ i, v i • Z.D i) = 0 := by
      intro a
      have h : Z.natDegreeIdentity ω a (∑ i, v i • Z.D i) = f (fun i => Z.natDegreeIdentity ω a (Z.D i)) := by
        rw [hf]
        simp only [IsAlgClosedCharZeroCondition_2.natDegreeIdentity, hδ, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring
      rw [h]
      exact LinearMap.mem_ker.mp (hle (Submodule.subset_span ⟨a, rfl⟩))
    have hT := Z.arithmeticGt_8 hρ (∑ i, v i • Z.D i)
    have hallImpl : ∀ a b, ∑ l, aeval Z.ξ (ω.c a b l) * (∑ i, v i • Z.D i) (Z.ξ l) = 0 := by
      intro a b
      have hg := ω.glue Z.K Z.ξ _ hT a b Z.o
      rw [Z.one, one_pow, one_mul] at hg
      rw [hg]
      exact mul_eq_zero_of_right _ (hform a)
    obtain ⟨t, ht⟩ := (ω.cardNeOne Z.K Z.ξ _ hT).mp hallImpl
    have ht0Impl : t = 0 := by
      have h := congrFun ht Z.o
      simp only [Z.one, Derivation.map_one_eq_zero, Pi.smul_apply, smul_eq_mul, mul_one] at h
      exact h.symm
    have hValueNonneg : ∑ i, v i • Z.D i = 0 :=
      Z.dEqZero _ fun l => by simpa [ht0Impl] using congrFun ht l
    have hv0Impl : ∀ i, v i = 0 := Fintype.linearIndependent_iff.mp Z.D.linearIndependent v hValueNonneg
    exact rEqZero (LinearMap.ext fun w => by simp [hf, hv0Impl])
  · intro hclImpl a δ δ'
    have hc := hclImpl Z.K Z.ξ (fun l => δ (Z.ξ l)) (fun l => δ' (Z.ξ l)) (Z.arithmeticGt_8 hρ δ)
      (Z.arithmeticGt_8 hρ δ') a Z.o Z.one (by simp [Z.one]) (by simp [Z.one])
    rw [Finset.sum_comm] at hc
    have hHfDim : ∀ l, δ' (Z.ξ l) * ∑ j, δ (Z.ξ j) * aeval Z.ξ (pderiv j (ω.c a Z.o l)) -
        δ (Z.ξ l) * ∑ j, δ' (Z.ξ j) * aeval Z.ξ (pderiv j (ω.c a Z.o l)) =
        ∑ j, aeval Z.ξ (pderiv j (ω.c a Z.o l)) *
          (δ (Z.ξ j) * δ' (Z.ξ l) - δ (Z.ξ l) * δ' (Z.ξ j)) := by
      intro l
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [← sub_eq_zero, ← hc]
    simp only [IsAlgClosedCharZeroCondition_2.natDegreeIdentity, map_sum, Derivation.leibniz, smul_eq_mul, mvPolynomialIdentity_9,
      Derivation.commutator_apply, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ => by linear_combination hHfDim l

end Corollaries.GeneratedCotangent
