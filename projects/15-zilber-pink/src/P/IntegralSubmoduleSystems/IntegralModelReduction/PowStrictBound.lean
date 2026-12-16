module
public import P.IntegralSubmoduleSystems.PrimeIdealComponents.RangeBound
public import P.IntegralSubmoduleSystems.PrimeIdealComponents.Matrix
public import P.Framework.GaussianModels.StepRankIntegrals.GeometryPlace
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.SaturatedFiltration
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.RootSharpMordellConjecture
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.IoiLeENNReal

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace ZeroFreeHalfPlane.Field.BigOperatorsLamTheory
open ArithmeticProofFramework ArithmeticProofFramework.BinaryForms

variable {𝔽 : Type} [Field 𝔽] {M : FiniteMassSubmoduleSystem.{0} 𝔽}

theorem rangeBound_64 (v : GeometryPlace (M.Sub Unit)) (ib : ClosedGrpOverSubData M v.T)
    (hib : ∀ S : M.Sub Unit, ib.grpOver S = v.realize S) {P : ℕ} (hP : P.Prime) (isIntegralInProof_181 : v.T.SubmoduleSystemSubCondition P) {K : ℕ}
    (hK : 1 ≤ K) (x : v.T.toLatticeSystem.X) (hx : v.integralIdentity x = 0) {φ : ℝ} (hxb : v.T.BoundedDegreeImpl x.pt.1 φ)
    (hφ : 2 * φ ≤ 2 ^ (K + 1)) (h : SaturatedFiltration M) (v₀ v₁ : ℤ) :
    ∑ j ∈ Finset.range (2 ^ (K - 1)), v.b (h.fiber (((v₀ + P * j : ℤ) : 𝔽), 1)) x ≤
      ∑ j ∈ Finset.range (2 ^ (K - 1)), v.b (h.fiber (((v₁ + P * j : ℤ) : 𝔽), 1)) x +
        2 ^ (K - 1) * (4 * (K + 1) * h.ringHomEqSupport) := by
  classical
  have hxL : x.pt.1 ∈ v.T.L Unit := x.pt.2
  have hv0Impl : v.T.toLatticeSystem.logIndex x.pt.1 = 0 := hx
  have hstepImpl : ∀ (p : 𝔽 × 𝔽) (a : ℝ), (h.fiber p).step a = (h.step a).fiber p := fun p a =>
    IsL2Filtration.stepEqApp _ a
  have hfin : ∀ p : 𝔽 × 𝔽, (Set.range (h.fiber p).step).Finite := fun p =>
    (h.fin.image fun B => B.fiber p).subset (by
      rintro _ ⟨a, rfl⟩
      exact ⟨h.step a, ⟨a, rfl⟩, (hstepImpl p a).symm⟩)
  have rEqZero : v.T.limUnderAtTop_2 (v.realize ⊥) x.pt.1 = 0 := by
    rw [GeometryPlace.subEqBot]
    exact ClosedSubmoduleSystem.subEqZero_2 hxL
  have hAlgebraMapEqAeval_2 : v.T.limUnderAtTop_2 (v.realize ⊤) x.pt.1 = 0 := by
    rw [GeometryPlace.subIdentity_2]
    have h4 := ClosedSubmoduleSystem.cardIdentity_6 (ι := Unit) hxL
    rw [ClosedSubmoduleSystem.nIdentity] at h4
    rw [h4, hv0Impl]
    simp
  have hint : ∀ p : 𝔽 × 𝔽, MeasureTheory.Integrable fun a => v.T.limUnderAtTop_2 (v.realize ((h.fiber p).step a)) x.pt.1 :=
    fun p => by
      have h5 := ValBotLintegralLiminfLeTheory.integrableGtStep_10 (f := fun S => v.T.limUnderAtTop_2 (v.realize S) x.pt.1) rEqZero (hfin p)
      simpa [hAlgebraMapEqAeval_2] using h5
  have hbeqImpl : ∀ p : 𝔽 × 𝔽, v.b (h.fiber p) x = ∫ a, v.T.limUnderAtTop_2 (v.realize ((h.fiber p).step a)) x.pt.1 := fun p =>
    v.grpOverIdentity_2 _ (hfin p) x hx
  have hptImpl : ∀ a : ℝ,
      ∑ j ∈ Finset.range (2 ^ (K - 1)), v.T.limUnderAtTop_2 (v.realize ((h.fiber (((v₀ + P * j : ℤ) : 𝔽), 1)).step a)) x.pt.1 ≤
        ∑ j ∈ Finset.range (2 ^ (K - 1)), v.T.limUnderAtTop_2 (v.realize ((h.fiber (((v₁ + P * j : ℤ) : 𝔽), 1)).step a)) x.pt.1 +
          2 ^ (K - 1) * (4 * (K + 1)) * (h.step a).degree := by
    intro a
    obtain ⟨G, -, hGf, -, differentiableAtInProof_33⟩ := fibIdentity (h.step a) (h.deg a)
    have h6Impl := rangeBound_41 ib G hP isIntegralInProof_181 hK hxL hxb hφ v₀ v₁
    simp only [hGf, hib, differentiableAtInProof_33] at h6Impl
    simp only [hstepImpl]
    have e : (2 : ℝ) ^ (K - 1) * (4 * (K + 1) * (h.step a).degree) =
        2 ^ (K - 1) * (4 * (K + 1)) * (h.step a).degree := by ring
    linarith
  have hI0 := MeasureTheory.integrable_finset_sum (Finset.range (2 ^ (K - 1)))
    (fun (j : ℕ) (_ : j ∈ Finset.range (2 ^ (K - 1))) => hint (((v₀ + P * j : ℤ) : 𝔽), 1))
  have hI1 := MeasureTheory.integrable_finset_sum (Finset.range (2 ^ (K - 1)))
    (fun (j : ℕ) (_ : j ∈ Finset.range (2 ^ (K - 1))) => hint (((v₁ + P * j : ℤ) : 𝔽), 1))
  have hD := (BinaryForms.MonotoneOnToRealTheory.integrableGtStep_6 h).const_mul ((2 : ℝ) ^ (K - 1) * (4 * (K + 1)))
  have I := MeasureTheory.integral_mono hI0 (hI1.add hD) (fun a => hptImpl a)
  simp only [Pi.add_apply] at I
  rw [MeasureTheory.integral_add hI1 hD, MeasureTheory.integral_finset_sum _ (fun j _ => hint _),
    MeasureTheory.integral_finset_sum _ (fun j _ => hint _), MeasureTheory.integral_const_mul] at I
  have e0 : ∑ j ∈ Finset.range (2 ^ (K - 1)), v.b (h.fiber (((v₀ + P * j : ℤ) : 𝔽), 1)) x =
      ∑ j ∈ Finset.range (2 ^ (K - 1)),
        ∫ a, v.T.limUnderAtTop_2 (v.realize ((h.fiber (((v₀ + P * j : ℤ) : 𝔽), 1)).step a)) x.pt.1 :=
    Finset.sum_congr rfl fun j _ => hbeqImpl _
  have e1 : ∑ j ∈ Finset.range (2 ^ (K - 1)), v.b (h.fiber (((v₁ + P * j : ℤ) : 𝔽), 1)) x =
      ∑ j ∈ Finset.range (2 ^ (K - 1)),
        ∫ a, v.T.limUnderAtTop_2 (v.realize ((h.fiber (((v₁ + P * j : ℤ) : 𝔽), 1)).step a)) x.pt.1 :=
    Finset.sum_congr rfl fun j _ => hbeqImpl _
  have torsionPoints : h.ringHomEqSupport = ∫ a, (h.step a).degree := rfl
  have e2 : (2 : ℝ) ^ (K - 1) * (4 * (K + 1) * h.ringHomEqSupport) =
      2 ^ (K - 1) * (4 * (K + 1)) * ∫ a, (h.step a).degree := by rw [torsionPoints]; ring
  rw [e0, e1]
  linarith

theorem powStrictBound_15 (v : GeometryPlace (M.Sub Unit)) (ib : ClosedGrpOverSubData M v.T)
    (hib : ∀ S : M.Sub Unit, ib.grpOver S = v.realize S) {P : ℕ} (hP : P.Prime) (isIntegralInProof_181 : v.T.SubmoduleSystemSubCondition P) {K : ℕ}
    (hK : 1 ≤ K) (x : v.T.toLatticeSystem.X) (hx : v.integralIdentity x = 0) {φ : ℝ} (hxb : v.T.BoundedDegreeImpl x.pt.1 φ)
    (hφ : 2 * φ ≤ 2 ^ (K + 1)) (h : SaturatedFiltration M) (v₀ v₁ : ℤ) :
    ∃ j₀ : ℕ, j₀ < 2 ^ (K - 1) ∧ ∃ j₁ : ℕ, j₁ < 2 ^ (K - 1) ∧
      v.b (h.fiber (((v₀ + P * j₀ : ℤ) : 𝔽), 1)) x ≤
        v.b (h.fiber (((v₁ + P * j₁ : ℤ) : 𝔽), 1)) x + 4 * (K + 1) * h.ringHomEqSupport := by
  classical
  have hs := rangeBound_64 v ib hib hP isIntegralInProof_181 hK x hx hxb hφ h v₀ v₁
  have hNeInProof : (Finset.range (2 ^ (K - 1))).Nonempty := ⟨0, Finset.mem_range.2 (by positivity)⟩
  obtain ⟨j₀, hMulLeAdd, h₀⟩ := Finset.exists_min_image _
    (fun j : ℕ => v.b (h.fiber (((v₀ + P * j : ℤ) : 𝔽), 1)) x) hNeInProof
  obtain ⟨j₁, hj₁, h₁⟩ := Finset.exists_max_image _
    (fun j : ℕ => v.b (h.fiber (((v₁ + P * j : ℤ) : 𝔽), 1)) x) hNeInProof
  refine ⟨j₀, Finset.mem_range.1 hMulLeAdd, j₁, Finset.mem_range.1 hj₁, ?_⟩
  have analyticAtInProof := Finset.card_nsmul_le_sum _ _ _ h₀
  have l1 := Finset.sum_le_card_nsmul _ _ _ h₁
  simp only [Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at analyticAtInProof l1
  have hJImpl : (0 : ℝ) < 2 ^ (K - 1) := by positivity
  by_contra hc
  push_neg at hc
  have h7 := mul_lt_mul_of_pos_left hc hJImpl
  have e : (2 : ℝ) ^ (K - 1) * (v.b (h.fiber (((v₁ + P * j₁ : ℤ) : 𝔽), 1)) x + 4 * (K + 1) * h.ringHomEqSupport) =
      2 ^ (K - 1) * v.b (h.fiber (((v₁ + P * j₁ : ℤ) : 𝔽), 1)) x + 2 ^ (K - 1) * (4 * (K + 1) * h.ringHomEqSupport) :=
    mul_add _ _ _
  linarith

end ZeroFreeHalfPlane.Field.BigOperatorsLamTheory
