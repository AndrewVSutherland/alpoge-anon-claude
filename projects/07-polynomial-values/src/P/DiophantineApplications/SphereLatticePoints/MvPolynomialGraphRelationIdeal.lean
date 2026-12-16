module
public import P.DiophantineApplications.SphereLatticePoints.GraphRelationIdeal

@[expose] public section

noncomputable section
namespace Arithmetic.IntegerPointCounting.TopIntSmulSubData
open MvPolynomial

namespace IdealMvPolynomialCondition_47

variable {m k : ℕ}

def mvPolynomialInProof_880 (P : Fin k → MvPolynomial (Fin m) ℚ) :
    MvPolynomial (Fin (m + k)) ℚ →ₐ[ℚ] MvPolynomial (Fin m) ℚ :=
  aeval (Fin.append X P)

theorem mvPolynomialEqF_3 (P : Fin k → MvPolynomial (Fin m) ℚ) (f : MvPolynomial (Fin m) ℚ) :
    mvPolynomialInProof_880 P (rename (Fin.castAdd k) f) = f := by
  simp [mvPolynomialInProof_880, aeval_rename, Function.comp_def, Fin.append_left, aeval_X_left_apply]

theorem surjectiveMvPolynomial_3 (P : Fin k → MvPolynomial (Fin m) ℚ) :
    Function.Surjective (mvPolynomialInProof_880 P) :=
  fun f => ⟨rename (Fin.castAdd k) f, mvPolynomialEqF_3 P f⟩

theorem renameMemIdeal_3 (P : Fin k → MvPolynomial (Fin m) ℚ) (f : MvPolynomial (Fin (m + k)) ℚ) :
    f - rename (Fin.castAdd k) (mvPolynomialInProof_880 P f) ∈
      Ideal.span (Set.range fun i => X (Fin.natAdd m i) - rename (Fin.castAdd k) (P i)) := by
  set J := Ideal.span (Set.range fun i => X (Fin.natAdd m i) - rename (Fin.castAdd k) (P i))
  have h : (Ideal.Quotient.mkₐ ℚ J).comp ((rename (Fin.castAdd k)).comp (mvPolynomialInProof_880 P)) =
      Ideal.Quotient.mkₐ ℚ J := by
    apply MvPolynomial.algHom_ext
    intro j
    refine Fin.addCases (fun j => ?_) (fun i => ?_) j
    · simp [mvPolynomialInProof_880, Fin.append_left]
    · simp only [AlgHom.comp_apply, mvPolynomialInProof_880, aeval_X, Fin.append_right, Ideal.Quotient.mkₐ_eq_mk]
      symm
      rw [Ideal.Quotient.eq]
      exact Ideal.subset_span ⟨i, rfl⟩
  have := congrArg (fun φ => φ f) h
  simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at this
  have := Ideal.Quotient.eq.mp this.symm
  exact this

theorem graphRelationIdealEqComap (I : Ideal (MvPolynomial (Fin m) ℚ)) (P : Fin k → MvPolynomial (Fin m) ℚ) :
    graphRelationIdeal I P = I.comap (mvPolynomialInProof_880 P) := by
  apply le_antisymm
  · refine sup_le ?_ ?_
    · rw [Ideal.map_le_iff_le_comap]
      intro f hf
      simpa [Ideal.mem_comap, mvPolynomialEqF_3] using hf
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      simp [mvPolynomialInProof_880, aeval_rename, Function.comp_def, Fin.append_left, Fin.append_right, aeval_X_left_apply]
  · intro f hf
    have hsplit : f = (f - rename (Fin.castAdd k) (mvPolynomialInProof_880 P f)) + rename (Fin.castAdd k) (mvPolynomialInProof_880 P f) := by
      ring
    rw [hsplit]
    exact Ideal.add_mem _ (Ideal.mem_sup_right (renameMemIdeal_3 P f))
      (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hf))

def mvPolynomialGraphRelationIdeal (I : Ideal (MvPolynomial (Fin m) ℚ)) (P : Fin k → MvPolynomial (Fin m) ℚ) :
    (MvPolynomial (Fin (m + k)) ℚ ⧸ graphRelationIdeal I P) ≃+* (MvPolynomial (Fin m) ℚ ⧸ I) :=
  (Ideal.quotEquivOfEq (by
    rw [← RingHom.comap_ker, Ideal.mk_ker, graphRelationIdealEqComap]; rfl :
      graphRelationIdeal I P = RingHom.ker ((Ideal.Quotient.mk I).comp
        (mvPolynomialInProof_880 P : MvPolynomial (Fin (m + k)) ℚ →+* MvPolynomial (Fin m) ℚ)))).trans
    (RingHom.quotientKerEquivOfSurjective
      (Ideal.Quotient.mk_surjective.comp (surjectiveMvPolynomial_3 P)))

end IdealMvPolynomialCondition_47

open IdealMvPolynomialCondition_47 in
theorem ringKrullDimEqOfRingEquiv : IdealMvPolynomialCondition_47 := by
  intro m k I P
  refine ⟨?_, ringKrullDim_eq_of_ringEquiv (mvPolynomialGraphRelationIdeal I P)⟩
  rw [graphRelationIdealEqComap]
  constructor
  · intro h
    have hs : Function.Surjective
        (mvPolynomialInProof_880 P : MvPolynomial (Fin (m + k)) ℚ →+* MvPolynomial (Fin m) ℚ) := surjectiveMvPolynomial_3 P
    have hk : RingHom.ker (mvPolynomialInProof_880 P : MvPolynomial (Fin (m + k)) ℚ →+* MvPolynomial (Fin m) ℚ) ≤
        I.comap (mvPolynomialInProof_880 P) := fun x hx => by
      have hx' : mvPolynomialInProof_880 P x = 0 := hx
      simp [Ideal.mem_comap, hx']
    have := Ideal.map_isPrime_of_surjective hs hk
    have e : Ideal.map (mvPolynomialInProof_880 P : MvPolynomial (Fin (m + k)) ℚ →+* MvPolynomial (Fin m) ℚ)
        (I.comap (mvPolynomialInProof_880 P)) = I := Ideal.map_comap_of_surjective _ hs I
    rwa [e] at this
  · intro h
    exact Ideal.comap_isPrime (mvPolynomialInProof_880 P) I

end Arithmetic.IntegerPointCounting.TopIntSmulSubData
