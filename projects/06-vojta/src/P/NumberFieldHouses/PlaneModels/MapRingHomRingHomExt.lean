import P.NumberFieldHouses.PlaneModels.TermNatDegreeC
import P.NumberFieldHouses.PlaneModels.AevalToRingHom

noncomputable section
namespace Arithmetic.IntegralPoints.NumberFieldAlgebraicNumbersCondition_6
open NumberField Polynomial IntermediateField Module PlaneModel D

def mvPolynomialInProof_327 {R : Type} [CommRing R] : R[X][X] →+* MvPolynomial (Fin 2) R :=
  eval₂RingHom (eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)) (MvPolynomial.X 1)

theorem polynomialEqP {R : Type} [CommRing R] (p : R[X][X]) : polynomialInProof_6 (mvPolynomialInProof_327 p) = p := by
  have h : (MvPolynomial.eval₂Hom ((C : R[X] →+* R[X][X]).comp C) ![C X, X]).comp mvPolynomialInProof_327 = RingHom.id _ := by
    refine ringHom_ext' (ringHom_ext (fun a ↦ ?_) ?_) ?_ <;> simp [mvPolynomialInProof_327]
  exact DFunLike.congr_fun h p

variable {K : Type} [Field K] [NumberField K]

theorem mvPolynomialEqEval_16 {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers Ω] (f : 𝓞 K →+* AlgebraicNumbers) (g : (𝓞 K)[X][X]) (Q : Fin 2 → Ω) :
    MvPolynomial.aeval Q (mvPolynomialInProof_327 (g.map (mapRingHom f))) = g.eval₂ (eval₂RingHom ((algebraMap AlgebraicNumbers Ω).comp f) (Q 0)) (Q 1) := by
  have h : (MvPolynomial.aeval Q).toRingHom.comp (mvPolynomialInProof_327.comp (mapRingHom (mapRingHom f))) =
      eval₂RingHom (eval₂RingHom ((algebraMap AlgebraicNumbers Ω).comp f) (Q 0)) (Q 1) := by
    refine ringHom_ext' (ringHom_ext (fun a ↦ ?_) ?_) ?_ <;> simp [mvPolynomialInProof_327]
  exact DFunLike.congr_fun h g

def zMod_26 (κ : ℕ) (A : AlgebraicNumbers) (hA : A ≠ 0) : MvPolynomial (Fin 2) AlgebraicNumbers ≃ₐ[AlgebraicNumbers] MvPolynomial (Fin 2) AlgebraicNumbers :=
  have hIntegrableGtMul_2 : (MvPolynomial.C A * MvPolynomial.C A⁻¹ : MvPolynomial (Fin 2) AlgebraicNumbers) = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hA, map_one]
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval ![MvPolynomial.X 0 + (κ : MvPolynomial (Fin 2) AlgebraicNumbers) * MvPolynomial.C A⁻¹ * MvPolynomial.X 1,
      MvPolynomial.C A⁻¹ * MvPolynomial.X 1])
    (MvPolynomial.aeval ![MvPolynomial.X 0 - (κ : MvPolynomial (Fin 2) AlgebraicNumbers) * MvPolynomial.X 1,
      MvPolynomial.C A * MvPolynomial.X 1])
    (MvPolynomial.algHom_ext fun j ↦ by
      fin_cases j
      · simp
        ring
      · simp
        linear_combination (MvPolynomial.X 1 : MvPolynomial (Fin 2) AlgebraicNumbers) * hIntegrableGtMul_2)
    (MvPolynomial.algHom_ext fun j ↦ by
      fin_cases j
      · simp
        linear_combination ((κ : MvPolynomial (Fin 2) AlgebraicNumbers) * MvPolynomial.X 1) * hIntegrableGtMul_2
      · simp
        linear_combination (MvPolynomial.X 1 : MvPolynomial (Fin 2) AlgebraicNumbers) * hIntegrableGtMul_2)

theorem irreducibleMvPolynomial_2 (f : 𝓞 K →+* AlgebraicNumbers) (G₀ : MvPolynomial (Fin 2) (𝓞 K)) (N κ : ℕ) (hN : 1 ≤ N)
    (hG : G₀.totalDegree ≤ N) (hA : f ((supportMonomial_22 G₀ N).eval (κ : 𝓞 K)) ≠ 0)
    (hirr : Irreducible (MvPolynomial.map f G₀)) :
    Irreducible (mvPolynomialInProof_327 ((mvPolynomialDvdAeval G₀ N ((supportMonomial_22 G₀ N).eval (κ : 𝓞 K)) κ).map (mapRingHom f))) := by
  set A := f ((supportMonomial_22 G₀ N).eval (κ : 𝓞 K)) with hAEqAdd
  have heq : mvPolynomialInProof_327 ((mvPolynomialDvdAeval G₀ N ((supportMonomial_22 G₀ N).eval (κ : 𝓞 K)) κ).map (mapRingHom f)) =
      MvPolynomial.C (A ^ (N - 1)) * zMod_26 κ A hA (MvPolynomial.map f G₀) := by
    refine MvPolynomial.funext fun P ↦ ?_
    have h1 : MvPolynomial.eval P (mvPolynomialInProof_327 ((mvPolynomialDvdAeval G₀ N ((supportMonomial_22 G₀ N).eval (κ : 𝓞 K)) κ).map (mapRingHom f))) =
        (mvPolynomialDvdAeval G₀ N ((supportMonomial_22 G₀ N).eval (κ : 𝓞 K)) κ).eval₂ (eval₂RingHom f (P 0)) (P 1) :=
      mvPolynomialEqEval_16 (Ω := AlgebraicNumbers) f (mvPolynomialDvdAeval G₀ N ((supportMonomial_22 G₀ N).eval (κ : 𝓞 K)) κ) P
    rw [h1, map_mul, MvPolynomial.eval_C]
    have h2 := supportMonomialIdentity_8 f G₀ N (κ : 𝓞 K) hN hG (P 0) (A⁻¹ * P 1)
    rw [← hAEqAdd, mul_inv_cancel_left₀ hA] at h2
    have h3 : MvPolynomial.eval P (zMod_26 κ A hA (MvPolynomial.map f G₀)) =
        MvPolynomial.eval₂ f ![P 0 + f (κ : 𝓞 K) * (A⁻¹ * P 1), A⁻¹ * P 1] G₀ := by
      have h4 : (MvPolynomial.eval P).comp (zMod_26 κ A hA : MvPolynomial (Fin 2) AlgebraicNumbers →ₐ[AlgebraicNumbers] _).toRingHom =
          MvPolynomial.eval ![P 0 + f (κ : 𝓞 K) * (A⁻¹ * P 1), A⁻¹ * P 1] := by
        refine MvPolynomial.ringHom_ext (fun r ↦ ?_) (fun j ↦ ?_)
        · simp [zMod_26]
        · fin_cases j
          · simp [zMod_26]
            ring
          · simp [zMod_26]
      have h5 := DFunLike.congr_fun h4 (MvPolynomial.map f G₀)
      simp only [RingHom.coe_comp, Function.comp_apply] at h5
      rw [MvPolynomial.eval_map] at h5
      exact h5
    rw [h3]
    have hNN : A ^ N = A * A ^ (N - 1) := by rw [← pow_succ']; congr 1; omega
    rw [hNN, mul_assoc] at h2
    exact mul_left_cancel₀ hA h2
  rw [heq]
  refine (irreducible_isUnit_mul ((isUnit_iff_ne_zero.mpr (pow_ne_zero _ hA)).map MvPolynomial.C)).mpr ?_
  exact (MulEquiv.irreducible_iff (zMod_26 κ A hA)).mpr hirr

theorem transcendentalAlgebraicNumbers {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers Ω] (f : 𝓞 K →+* AlgebraicNumbers) (g : (𝓞 K)[X][X])
    (hmonImpl : g.Monic) (x y : Ω) (A : AlgebraicNumbers) (hA : A ≠ 0) (κ : ℕ) (hx : Transcendental AlgebraicNumbers x)
    (hvalImpl : g.eval₂ (eval₂RingHom ((algebraMap AlgebraicNumbers Ω).comp f) (x - κ * y)) (algebraMap AlgebraicNumbers Ω A * y) = 0) :
    Transcendental AlgebraicNumbers (x - κ * y) := by
  intro halg
  have hint : IsIntegral AlgebraicNumbers (x - κ * y) := halg.isIntegral
  haveI := IntermediateField.isAlgebraic_adjoin_simple hint
  have hbot := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic AlgebraicNumbers⟮x - κ * y⟯
  have hmem : x - κ * y ∈ (⊥ : IntermediateField AlgebraicNumbers Ω) := hbot ▸ IntermediateField.mem_adjoin_simple_self AlgebraicNumbers _
  obtain ⟨b, hb⟩ := IntermediateField.mem_bot.mp hmem
  have hcomp : ((algebraMap AlgebraicNumbers Ω).comp (evalRingHom b)).comp (mapRingHom f) =
      eval₂RingHom ((algebraMap AlgebraicNumbers Ω).comp f) (x - κ * y) := by
    refine ringHom_ext (fun r ↦ ?_) ?_ <;> simp [← hb]
  have hq : ((g.map (mapRingHom f)).map (evalRingHom b)).Monic := (hmonImpl.map _).map _
  have hqz : aeval (algebraMap AlgebraicNumbers Ω A * y) ((g.map (mapRingHom f)).map (evalRingHom b)) = 0 := by
    rw [aeval_def, eval₂_map, eval₂_map, hcomp]
    exact hvalImpl
  have h1 : IsAlgebraic AlgebraicNumbers (algebraMap AlgebraicNumbers Ω A * y) := ⟨_, hq.ne_zero, hqz⟩
  have hy : IsIntegral AlgebraicNumbers y := by
    have h := (isIntegral_algebraMap (R := AlgebraicNumbers) (A := Ω) (x := A⁻¹)).mul h1.isIntegral
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hA, map_one, one_mul] at h
  apply hx
  have hxe : x = algebraMap AlgebraicNumbers Ω b + algebraMap AlgebraicNumbers Ω (κ : AlgebraicNumbers) * y := by rw [hb, map_natCast]; ring
  rw [hxe]
  exact (isIntegral_algebraMap.add (isIntegral_algebraMap.mul hy)).isAlgebraic

theorem algebraicNumbersEqTop_2 {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers Ω] (x y : Ω) (A : AlgebraicNumbers) (hA : A ≠ 0) (κ : ℕ)
    (hgen : AlgebraicNumbers⟮x, y⟯ = ⊤) : AlgebraicNumbers⟮x - κ * y, algebraMap AlgebraicNumbers Ω A * y⟯ = ⊤ := by
  set L := AlgebraicNumbers⟮x - κ * y, algebraMap AlgebraicNumbers Ω A * y⟯
  have ht : x - κ * y ∈ L := subset_adjoin _ _ (by simp)
  have hay : algebraMap AlgebraicNumbers Ω A * y ∈ L := subset_adjoin _ _ (by simp)
  have hyL : y ∈ L := by
    have h := mul_mem (IntermediateField.algebraMap_mem L A⁻¹) hay
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hA, map_one, one_mul] at h
  have hxL : x ∈ L := by
    have h := add_mem ht (mul_mem (IntermediateField.natCast_mem L κ) hyL)
    rwa [sub_add_cancel] at h
  rw [eq_top_iff, ← hgen, adjoin_le_iff, Set.insert_subset_iff, Set.singleton_subset_iff]
  exact ⟨hxL, hyL⟩

end Arithmetic.IntegralPoints.NumberFieldAlgebraicNumbersCondition_6
