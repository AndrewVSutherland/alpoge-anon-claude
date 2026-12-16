import P.FunctionFieldValuations.ProperModelCharts.DescendProjectiveData

noncomputable section
namespace Arithmetic.FunctionFieldValuations.BivariateMapMapRingHomEvalEvalTheory
open AlgebraicFunctionFields.V Polynomial TensorProduct SmoothCurve
open scoped Classical

variable {E E' M M' : Type} [Field E] [Field E'] [Field M] [Field M'] [Algebra E M] [Algebra E' M']
  (e : E ≃+* E') (e' : M ≃+* M') (h : ∀ a, e' (algebraMap E M a) = algebraMap E' M' (e a))

theorem comapIffValuation_14 (O : ValuationSubring M') (y : M) :
    (O.comap e'.toRingHom).valuation y < 1 ↔ O.valuation (e' y) < 1 := by
  rw [← ValuationSubring.mem_nonunits_iff, ← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or,
    ValuationSubring.mem_nonunits_iff_or]
  simp

theorem aevalEqC (O : ValuationSubring M') (y : M) (hy : O.valuation (e' y) = 1) :
    (O.comap e'.toRingHom).valuation y = 1 :=
  le_antisymm (((O.comap e'.toRingHom).valuation_le_one_iff y).2 ((O.valuation_le_one_iff (e' y)).1 hy.le))
    (not_lt.1 fun a => ((comapIffValuation_14 e' O y).1 a).ne hy)

include h

theorem algebraMapIdentity_311 (a : E') : e'.symm (algebraMap E' M' a) = algebraMap E M (e.symm a) := by
  rw [e'.symm_apply_eq, h, e.apply_symm_apply]

theorem evalEqMonomial {s : Set M} {t : Set M'} (hs : ∀ y ∈ s, e' y ∈ t) {y : M} (hy : y ∈ gen (⊤ : Subring E) s) :
    e' y ∈ gen (⊤ : Subring E') t :=
  (genBound (C := (gen (⊤ : Subring E') t).comap e'.toRingHom)).2
    ⟨fun a _ => show e' _ ∈ gen ⊤ t from h a ▸ algebraMapMemGen (Subring.mem_top _), fun y a => genMembership (hs y a)⟩ hy

theorem subringMembership_89 {φ y : M} (hy : y ∈ subringInProof_23 (⊤ : Subring E) φ) : e' y ∈ subringInProof_23 (⊤ : Subring E') (e' φ) :=
  IsIntegral.map_of_comp_eq (R := gen (⊤ : Subring E) {φ}) (T := gen (⊤ : Subring E') {e' φ})
    (e'.toRingHom.restrict _ _ fun _ a => evalEqMonomial e e' h (by simp) a) e'.toRingHom rfl hy

def valuationSubringInProof_61 (P : valuationSubringInProof E M) : valuationSubringInProof E' M' := ⟨P.1.comap e'.symm.toRingHom, P.2.1.comp e'.symm.surjective, fun a a0 =>
  (congrArg P.1 (algebraMapIdentity_311 e e' h a)).trans (P.2.2 _ (by simpa using a0))⟩

theorem valuationSubringIdentity_20 (P : valuationSubringInProof E M) (y : M) : (valuationSubringInProof_61 e e' h P).1 (e' y) = P.1 y := congrArg P.1 (e'.symm_apply_apply y)

variable {K L : Type} [Field K] [Field L] [Algebra K L] {m : ℕ} {Δ : BaseRedAlgebraMapOnFunData K L m} {R : Subring K} {Q : Fin m → valuationSubringInProof K L}

theorem injectiveIdentity_2 {P : Set (ValuationSubring M)} {P' : Set (ValuationSubring M')} (Φ : ModelValuationSubringFieldAdjoinData Δ R Q E P)
    (hP : ∀ O, O ∈ P' ↔ O.comap e'.toRingHom ∈ P) : Nonempty (ModelValuationSubringFieldAdjoinData Δ R Q E' P') := by
  have hφ : ∀ b : Bool, e' (if b then Φ.x⁻¹ else Φ.x) = if b then (e' Φ.x)⁻¹ else e' Φ.x := fun b => by
    cases b <;> simp
  refine ⟨⟨e.toRingHom.comp Φ.ψ, fun b => e'.toRingHom.comp (Φ.χ b), e' Φ.x, fun a => Φ.tr ?_, fun b a => ?_,
    fun y y' n a => ?_, fun b => ?_, fun b => ?_, fun b c hc u a O hu ha hO hx hvImpl => ?_⟩⟩
  · exact (isAlgebraic_ringHom_iff_of_comp_eq e e'.toRingHom e'.injective (RingHom.ext fun a => (h a).symm)).1 a
  · simp [Φ.const, h]
  · simp [Φ.overlap y y' n a]
  · ext y
    obtain ⟨y, rfl⟩ := e'.surjective y
    rw [← hφ]
    refine ⟨fun a => subringMembership_89 e e' h ?_, fun a => evalEqMonomial e e' h (s := Set.range (Φ.χ b)) (by simp) ?_⟩
    · rw [← Φ.range]
      simpa using evalEqMonomial e.symm e'.symm (algebraMapIdentity_311 e e' h) (t := Set.range (Φ.χ b))
        (by rintro _ ⟨z, rfl⟩; exact ⟨z, (e'.symm_apply_apply _).symm⟩) a
    · rw [Φ.range]
      simpa using subringMembership_89 e.symm e'.symm (algebraMapIdentity_311 e e' h) a
  · intro Λ hΛ
    let := Φ.ψ.toAlgebra
    let := (e.toRingHom.comp Φ.ψ).toAlgebra
    let τ := Algebra.TensorProduct.congr (R := R) (S := R) ({ e with commutes' := fun _ => rfl } : E ≃ₐ[R] E')
      (AlgEquiv.refl (R := R) (A₁ := Δ.ring R b))
    have := Φ.inj b ((e'.symm.toRingHom.comp Λ).comp τ.toRingEquiv.toRingHom) fun a y => by
      change e'.symm (Λ (e a ⊗ₜ y)) = _
      rw [hΛ, map_mul, algebraMapIdentity_311 e e' h]; simp
    exact Function.Injective.of_comp_right (Function.Injective.of_comp (f := e'.symm) this) τ.surjective
  · rw [hP, ← Φ.marks b c hc u a _ hu ha (fun a => show e' _ ∈ O from h a ▸ hO _) (show e' _ ∈ O from hφ b ▸ hx)
      (aevalEqC e' O _ hvImpl), comapIffValuation_14]
    rfl

end Arithmetic.FunctionFieldValuations.BivariateMapMapRingHomEvalEvalTheory
