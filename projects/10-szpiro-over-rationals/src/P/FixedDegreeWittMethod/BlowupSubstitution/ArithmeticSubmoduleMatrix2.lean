module
public import P.AbcRelativeForms.MinimalPolynomialModels.EmptyConj

@[expose] public section

noncomputable section
namespace Arithmetic.WittVectorMethod.NumberFieldSide
open Arithmetic.WittVectorMethod.Core MvPolynomial IntermediateField

namespace FuncCoordsTheory

def factorialInProof_105 (b : ℕ) : ℕ := b.factorial * (3 * (b * (b.factorial * 2)))

def factorialInProof_100 (b : ℕ) : ℕ :=
  2 * (b + (factorialInProof_105 b + (factorialInProof_105 b + (b * 2 + (b * b + (1 + (factorialInProof_105 b + 1) ^ b * 3))))))

def arithmeticAbelianHeights_37 (G : ℕ → ℕ) (b : ℕ) : ℕ := b + G b

theorem cardLeFactorial_3 {d b : ℕ} (h : d ≤ b) : Fintype.card (PermEquivPermData d) ≤ factorialInProof_105 b := by
  have inj : Function.Injective fun a : PermEquivPermData d => (a.perm, a.coord, a.start, a.algebraMapIdentity_17, a.shift) := by
    rintro ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ e
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := e
    rfl
  refine (Fintype.card_le_of_injective _ inj).trans ?_
  simp only [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin, Fintype.card_bool, factorialInProof_105]
  have hf := Nat.factorial_le h
  gcongr

theorem cardLeFactorial_2 {d s b : ℕ} (hd : d ≤ b) (hs : s ≤ b) (S : Finset (Frame d s)) :
    Fintype.card (ArithmeticSubmoduleMatrixCarrier_2 d s S) ≤ factorialInProof_100 b := by
  have hc := cardLeFactorial_3 hd
  have hS : Fintype.card S ≤ (factorialInProof_105 b + 1) ^ b := by
    rw [Fintype.card_coe]
    refine (Finset.card_le_univ S).trans ?_
    rw [Fintype.card_fun, Fintype.card_option, Fintype.card_fin]
    exact (Nat.pow_le_pow_left (Nat.succ_le_succ hc) s).trans (Nat.pow_le_pow_right (Nat.succ_pos _) hs)
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_bool, Fintype.card_unit, factorialInProof_100]
  gcongr

theorem familyInProof (hH : MaxDerivationCondition) {X a b s : ℕ} {K : intermediateFieldInProof_17 s} {f : K} (hX : 2 ≤ X) (h : ArithmeticSubmoduleMatrixCondition X a f)
    (hab : a ≤ b) : ArithmeticSubmoduleMatrixCondition X b f := by
  obtain ⟨y, z, hy, hz, subIsSymm, sz, hz0Impl, e⟩ := h
  exact ⟨y, z, hy, hz, (hH s X a b y y hX).1 subIsSymm hab, (hH s X a b z z hX).1 sz hab, hz0Impl, e⟩

theorem aevalIdentity_564 {R S ι : Type} [CommRing R] [CommRing S] [Algebra ℤ R] [Algebra ℤ S] (f : R →+* S) (v : ι → R)
    (P : MvPolynomial ι ℤ) : f (aeval v P) = aeval (fun i => f (v i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [aeval_C, aeval_C, eq_intCast (algebraMap ℤ R), eq_intCast (algebraMap ℤ S), map_intCast]
  | add P Q hP hQ => rw [map_add, map_add, map_add, hP, hQ]
  | mul_X P i hP => rw [map_mul, map_mul, map_mul, hP, aeval_X, aeval_X]

theorem factorialEqOne_10 {X b s d : ℕ} {t : Fin s → ℚ} {c : Fin d → ℂ} (𝔽 : MinpolyNatDegreeDerivationMinpoly X b s d t c) :
    𝔽.castZeroMapZeroEq ^ d.factorial = 1 := by
  apply Subtype.ext
  have e := congrArg (fun y : integralClosureIntermediateField s => (y : algebraicClosureIntegralClosure s)) 𝔽.hζ.2.1
  simpa [MinpolyNatDegreeDerivationMinpoly.castZeroMapZeroEq] using e

theorem aevalIdentity_772 {X b s d : ℕ} {t : Fin s → ℚ} {c : Fin d → ℂ} (𝔽 : MinpolyNatDegreeDerivationMinpoly X b s d t c)
    (j : Fin s) : ∃ P : MvPolynomial (Fin d) ℤ, aeval 𝔽.conj P = algebraMapMvPolynomial (intermediateFieldInProof_38 𝔽.Θ) j := by
  obtain ⟨P, hP⟩ := 𝔽.coords j
  refine ⟨P, (algebraMap (intermediateFieldInProof_38 𝔽.Θ) (algebraicClosureIntegralClosure s)).injective ?_⟩
  have hc : (fun i => algebraMap (intermediateFieldInProof_38 𝔽.Θ) (algebraicClosureIntegralClosure s) (𝔽.conj i)) =
      fun i => (𝔽.y i : algebraicClosureIntegralClosure s) / 𝔽.g₀ := by
    funext i
    rw [MinpolyNatDegreeDerivationMinpoly.conj, map_div₀, map_intCast]
    rfl
  rw [aevalIdentity_564, hc, hP, algebraMapMvPolynomial, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  rfl

end FuncCoordsTheory
open FuncCoordsTheory

def arithmeticSubmoduleMatrix_27 (G : ℕ → ℕ) (b : ℕ) : ℕ :=
  arithmeticAbelianHeights_37 G (arithmeticAbelianHeights_37 G (arithmeticAbelianHeights_37 G (arithmeticAbelianHeights_37 G (arithmeticAbelianHeights_37 G b))) + factorialInProof_100 b) + (G b + b).factorial

theorem equivFinOfCardEqAlgHom_2 {G G' : ℕ → ℕ} (hH : MaxDerivationCondition) (hS : MvPolynomialMaxCondition) (hF : NumberFieldLmulCharpolyCondition G)
    (hD : IntermediateFieldFiniteDimensional_7) (hT : MinpolyNatDegreeCondition G) (hR : CardMinpolyCondition G) (hV : ConjCondition G) (hA : IntermediateFieldFrameCondition G) (hM : IntermediateFieldFrameCondition_2)
    (hP : NumberFieldAbelianVarietyCondition_2) (hQ : IntermediateFieldFrameCondition_3) (hG : ∀ b, arithmeticSubmoduleMatrix_27 G b ≤ G' b) : NumberFieldLmulCharpolyCondition_3 G' := by
  intro X b s r d F _ _ x₀ S₀ hd hsr h0 h1 hX hdb hs
  have hsbImpl : s ≤ b := by omega
  have σ : Fin d ≃ (F →ₐ[ℚ] ℂ) := (Fintype.equivFinOfCardEq ((AlgHom.card ℚ F ℂ).trans hd)).symm
  obtain ⟨𝔽⟩ := hF X b s r d F x₀ S₀ σ hd hsr (by omega) hX hdb
  haveI : FiniteDimensional (fractionRingAlgebraicClosure s) (intermediateFieldInProof_38 𝔽.Θ) :=
    adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
  obtain ⟨𝒟⟩ := hD s (intermediateFieldInProof_38 𝔽.Θ)
  have hn := hG b
  rw [arithmeticSubmoduleMatrix_27] at hn
  generalize e₁ : arithmeticAbelianHeights_37 G b = b₁ at hn
  generalize e₂ : arithmeticAbelianHeights_37 G b₁ = b₂ at hn
  generalize e₃ : arithmeticAbelianHeights_37 G b₂ = b₃ at hn
  generalize e₄ : arithmeticAbelianHeights_37 G b₃ + factorialInProof_100 b = b₄ at hn
  rw [arithmeticAbelianHeights_37] at e₁ e₂ e₃ e₄ hn
  have house : ∀ n, G b ≤ n → DerivationMvPolynomialCondition X n 𝔽.Θ := fun n h => (hH s X (G b) n 𝔽.Θ 𝔽.Θ hX).1 𝔽.hΘ.1 h
  have values := hV X (G b) b₁ s d _ _ 𝔽 hX (by omega) (by omega) (by omega)
  obtain ⟨S, root, par, pos, P, oneLeExpExp, hdetImpl, edgeInProof_7, hfull⟩ := hT X b₂ s (PermEquivPermData d) 𝔽.Θ 𝒟
    (equivReflElim 𝔽.castZeroMapZeroEq 𝔽.conj) hX hs (by omega) (house _ (by omega)) (𝔽.hΘ.2.trans (by omega))
    fun a => familyInProof hH hX (values a).1 (by omega)
  let 𝒯 : RootParPosEmptyData 𝒟 (equivReflElim 𝔽.castZeroMapZeroEq 𝔽.conj) X (G b₂) S := ⟨root, par, pos, P, oneLeExpExp, hdetImpl, edgeInProof_7, hfull⟩
  have family := hA X (G b) (G b₂) b₃ s d _ _ 𝔽 𝒟 S 𝒯 hX (by omega) (by omega) (by omega) (by omega)
    fun i => ⟨fun e => h0 ((σ i).toRingHom.injective (e.trans (map_zero _).symm)),
      fun e => h1 ((σ i).toRingHom.injective (e.trans (map_one _).symm))⟩
  obtain ⟨R⟩ := hR X b₄ s (ArithmeticSubmoduleMatrixCarrier_2 d s S) 𝔽.Θ 𝒯.finsuppMembership hX (by omega)
    ((cardLeFactorial_2 hdb hsbImpl S).trans (by omega)) (house _ (by omega)) (𝔽.hΘ.2.trans (by omega))
    fun φ => familyInProof hH hX (family φ).2 (by omega)
  by_cases hδ : aeval S₀.imLmEqReLm R.δ = 0
  · exact .inl ⟨R.δ, R.ne.1, (hS _ X (G b₄) (G' b) R.δ R.δ hX).1 R.small.2.1 (by omega), hδ⟩
  obtain ⟨𝓜, small, theoremProved, presImpl⟩ := hM X (G b₂) (G b₄) (G' b) s d 𝔽.Θ 𝒟 𝔽.castZeroMapZeroEq 𝔽.conj S 𝒯 R hX (by omega)
    (by omega) fun φ => (family φ).1
  have hfac : (G b + d).factorial ≤ (G b + b).factorial := Nat.factorial_le (by omega)
  obtain ⟨L, _, _, _, σ', ϑ, Γ, point, func, mem, hconj, hprim⟩ := hP X (G b) (G b₄) (G' b) s d F x₀ σ S₀.imLmEqReLm 𝔽 S
    𝒯.finsuppMembership R 𝓜 hd (by omega) presImpl theoremProved hδ (fun _ => rfl) rfl
  obtain ⟨g, A, gen, minor, frames⟩ := hQ X (G b₂) s d (intermediateFieldInProof_38 𝔽.Θ) 𝒟 𝔽.castZeroMapZeroEq 𝔽.conj S 𝒯 L Γ
    (𝓜.val Empty.elim S₀.imLmEqReLm ϑ) func (fun φ => ⟨(family φ).1, mem φ⟩) (factorialEqOne_10 𝔽) hprim (aevalIdentity_772 𝔽)
  rw [show (fun i => 𝓜.val Empty.elim S₀.imLmEqReLm ϑ (inrInl_18 i)) = fun i => σ' i x₀ from funext hconj] at gen frames
  refine .inr ⟨L, inferInstance, inferInstance, inferInstance, σ', _, ϑ, g, A, S, 𝓜, small, point, gen, minor,
    fun H hNeInProof => ?_⟩
  obtain ⟨β, π, hfr, hph⟩ := frames H hNeInProof
  refine ⟨β, π, fun a => ?_, ?_⟩
  · rw [congrFun (congrFun presImpl.index.1 β) a]
    exact hfr a
  · rw [congrFun presImpl.index.2 β]
    exact hph

theorem familyInProof_2 : AllDegreesFormCondition_2 := fun G _ hH hS hF hD hT hR hV hA hM hP hQ =>
  ⟨arithmeticSubmoduleMatrix_27 G, fun _ _ hG => equivFinOfCardEqAlgHom_2 hH hS hF hD hT hR hV hA hM hP hQ hG⟩

end Arithmetic.WittVectorMethod.NumberFieldSide
