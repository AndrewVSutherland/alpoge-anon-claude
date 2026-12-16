module
public import P.SmallPlaneModels.ChartEquations.SizeLeJump
public import P.SmallPlaneModels.AdmissibleFamilies.ValueNeZero
import all P.SmallPlaneModels.AdmissibleFamilies.ValueNeZero

@[expose] public section

noncomputable section

open NumberField Polynomial
open Arithmetic.V.EffectiveForm
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

private theorem resultantNeZero_10 {R : Type} [CommRing R] {k K : Type} [Field k] [Field K]
    [Algebra k K] (φ : R →+* k) {x y : K} {n : ℕ} {E : R[X][Y]} (hE : CoeffNatDegreeCondition n E)
    (hxy : TranscendentalTranscendentalMonic x y (E.map (mapRingHom φ))) (Q : R[X][Y])
    (hQ : aevalAeval x y (Q.map (mapRingHom φ)) ≠ 0) :
    (resultant E Q n Q.natDegree).map φ ≠ 0 := by
  have := hxy.instFiniteDimensionalFractionRing
  have hnorm := hxy.aevalEqNorm (Q.map (mapRingHom φ)) natDegree_map_le
  rw [(hE.map _).natDegreeEqDegree, resultant_map_map, coe_mapRingHom] at hnorm
  intro h0
  rw [h0, map_zero, eq_comm, Algebra.norm_eq_zero_iff] at hnorm
  exact hQ hnorm

theorem ProjectiveVarietiesCondition_2.valueNeZero_78 {R : Type} [CommRing R] (ν : ProjectiveVarietiesCondition_2 R) {G : ℕ → ℕ} (hG : ValuationCondition G) {i b n m : ℕ}
    (hn : 0 < n) (hm : 0 < m) {E Q : R[X][Y]} (hE : CoeffNatDegreeCondition n E) {π : R[X]} (hπ : CoeffNatDegreeCondition m π) {c ρ ρ' : R}
    (hρ : ρ * ρ' = 1) (hn' : n ≤ G^[i] b) (hm' : m ≤ G^[i] b) (hEImpl : ν.finsuppEqAdd.size E ≤ G^[i] b)
    (hQ : ν.finsuppEqAdd.size Q ≤ G^[i] b) (hπ' : ν.starRingEndEqPadicAlgCl.size π ≤ G^[i] b) (hc : ν.size c ≤ G^[i] b)
    (hSizeLePow : ν.size ρ ≤ G^[i] b) (hSizeLePow_2 : ν.size ρ' ≤ G^[i] b) :
    ∃ (U : R[X][Y]) (D : R[X]), ν.finsuppEqAdd.size U ≤ G^[i + 50] b ∧ ν.starRingEndEqPadicAlgCl.size D ≤ G^[i + 50] b ∧
      E ∣ U * Q - C (D.comp (C ρ' * (π - C c))) ∧
      ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (φ : R →+* k) (x y : K),
        TranscendentalTranscendentalMonic x y (E.map (mapRingHom φ)) → aevalAeval x y (Q.map (mapRingHom φ)) ≠ 0 → D.map φ ≠ 0 := by
  have hNatDegreeLeN_2 : Q.natDegree ≤ G^[i] b := ν.starRingEndEqPadicAlgCl.minpolyBound hG hQ
  obtain ⟨u, v, -, -, huv, -, hvImpl⟩ :=
    ν.starRingEndEqPadicAlgCl.degreeEqResultant hG hEImpl hQ hn' hNatDegreeLeN_2 hE.2 le_rfl (Or.inl hn.ne')
  set r := resultant E Q n Q.natDegree
  have hr : ν.starRingEndEqPadicAlgCl.size r ≤ G^[i + 5] b := ν.starRingEndEqPadicAlgCl.sizeLePow_17 hG hEImpl hQ hn' hNatDegreeLeN_2
  set subringInProof_522 : R[X][X] := π.map C - C (C ρ * X + C c)
  have hNatDegreeIdentity_50 : subringInProof_522.natDegree ≤ m :=
    (natDegree_sub_le_of_le (natDegree_map_le.trans hπ.2) (natDegree_C _).le).trans (max_le le_rfl (Nat.zero_le _))
  have hlinImpl : ν.starRingEndEqPadicAlgCl.size (C ρ * X + C c) ≤ G^[i + 3] b :=
    ν.starRingEndEqPadicAlgCl.add_memInProof hG (ν.starRingEndEqPadicAlgCl.mulLeMax hG (hG.up (ν.sizeLePow_2 hG hSizeLePow) (by omega)) (ν.sizeLePow_4 hG))
      (hG.up (ν.sizeLePow_2 hG hc) (by omega))
  have hSizeIdentity_24 : ν.finsuppEqAdd.size subringInProof_522 ≤ G^[i + 5] b :=
    hG.up (ν.finsuppEqAdd.coordLeWithZero hG (hG.up (ν.sizeLePow_21 hG hπ') (by omega)) (ν.starRingEndEqPadicAlgCl.sizeLePow_2 hG hlinImpl)) (by omega)
  have hFinrankEqIsIntegralClosure : ν.finsuppEqAdd.size (r.map C) ≤ G^[i + 5] b := ν.sizeLePow_21 hG hr
  have hrd : r.natDegree ≤ G^[i + 5] b := ν.minpolyBound hG hr
  have hDvdIdentity : m ≤ G^[i + 5] b := hG.up hm' (by omega)
  obtain ⟨a', b', -, -, hab, -, hb'⟩ :=
    ν.starRingEndEqPadicAlgCl.degreeEqResultant hG hSizeIdentity_24 hFinrankEqIsIntegralClosure hDvdIdentity hrd hNatDegreeIdentity_50 natDegree_map_le (Or.inl hm.ne')
  have hD : ν.starRingEndEqPadicAlgCl.size (resultant subringInProof_522 (r.map C) m r.natDegree) ≤ G^[i + 10] b :=
    ν.starRingEndEqPadicAlgCl.sizeLePow_17 hG hSizeIdentity_24 hFinrankEqIsIntegralClosure hDvdIdentity hrd
  set w : R[X] := C ρ' * (π - C c)
  have hw : ν.starRingEndEqPadicAlgCl.size w ≤ G^[i + 2] b :=
    ν.starRingEndEqPadicAlgCl.mulLeMax hG (hG.up (ν.sizeLePow_2 hG hSizeLePow_2) (by omega)) (ν.starRingEndEqPadicAlgCl.coordLeWithZero hG hπ' (ν.sizeLePow_2 hG hc))
  set ψ : R[X][X] →+* R[X] := eval₂RingHom (compRingHom w) X
  have hBallMembership_8 : ν.starRingEndEqPadicAlgCl.size (ψ b') ≤ G^[i + 24] b := by
    have he : ψ b' = (b'.map (compRingHom w)).eval X := by
      rw [eval_map]
      rfl
    have hdegImpl : (b'.map (compRingHom w)).natDegree ≤ G^[i + 19] b :=
      natDegree_map_le.trans (hG.up (ν.starRingEndEqPadicAlgCl.minpolyBound hG hb') (by omega))
    have hcoefImpl : ∀ j, ν.starRingEndEqPadicAlgCl.size ((b'.map (compRingHom w)).coeff j) ≤ G^[i + 19] b := by
      intro j
      rw [coeff_map, coe_compRingHom_apply]
      exact ν.sizeLePow_5 hG (ν.starRingEndEqPadicAlgCl.aevalIdentityLeMax hG hb' j) (hG.up hw (by omega))
    rw [he]
    exact ν.starRingEndEqPadicAlgCl.evalLeRange_2 hG (ν.starRingEndEqPadicAlgCl.sizeLePow_11 hG hdegImpl hcoefImpl) (ν.sizeLePow_4 hG)
  have hMvPolynomialEqAlgebraMap : ∀ s : R[X], ψ (s.map C) = s := fun s => by
    have : (compRingHom w).comp C = C := RingHom.ext fun a => by simp
    simp only [ψ, coe_eval₂RingHom, eval₂_map, this, eval₂_C_X]
  have finsuppSingle_54 : ∀ s : R[X], ψ (C s) = s.comp w := fun s => by
    simp [ψ]
  have hMapNeZeroIffDistinct_2 : ψ subringInProof_522 = 0 := by
    have hLamBound_4 : C ρ * C ρ' = (1 : R[X]) := by rw [← C_mul, hρ, C_1]
    simp only [subringInProof_522, map_sub, hMvPolynomialEqAlgebraMap, finsuppSingle_54, add_comp, mul_comp, C_comp, X_comp, w]
    linear_combination (-(π - C c)) * hLamBound_4
  have hcomp : (resultant subringInProof_522 (r.map C) m r.natDegree).comp w = r * ψ b' := by
    have := congrArg ψ hab
    rw [map_add, map_mul, map_mul, hMapNeZeroIffDistinct_2, zero_mul, zero_add, hMvPolynomialEqAlgebraMap, finsuppSingle_54] at this
    exact this.symm
  refine ⟨C (ψ b') * v, resultant subringInProof_522 (r.map C) m r.natDegree,
    hG.up (ν.finsuppEqAdd.mulLeMax hG (i := i + 24) (ν.starRingEndEqPadicAlgCl.sizeLePow_2 hG hBallMembership_8) (hG.up hvImpl (by omega))) (by omega),
    hG.up hD (by omega), ⟨-(C (ψ b') * u), ?_⟩, ?_⟩
  · rw [hcomp, C_mul]
    linear_combination (C (ψ b')) * huv
  · intro k K _ _ _ φ x y hxy hAevalGtElim
    have hr0 : r.map φ ≠ 0 := resultantNeZero_10 φ hE hxy Q hAevalGtElim
    have hc0 : φ ρ ≠ 0 := left_ne_zero_of_mul_eq_one (by rw [← map_mul, hρ, map_one])
    have e : (resultant subringInProof_522 (r.map C) m r.natDegree).map φ =
        resultant ((π.map φ).map C - C (C (φ ρ) * X + C (φ c))) ((r.map φ).map C) m r.natDegree := by
      rw [← coe_mapRingHom, ← resultant_map_map]
      congr 1
      · simp [subringInProof_522, Polynomial.map_map, mapRingHom_comp_C]
      · simp [Polynomial.map_map, mapRingHom_comp_C]
    rw [e]
    exact subringInProof_31.resultantNeZero_6 hm (hπ.map _) hr0 natDegree_map_le hc0

theorem subringInProof_31.coeffConditionLeNatDegree {Ω : Type} {F : Ω → Type} [∀ o, Field (F o)]
    [∀ o, NumberField (F o)] {H : Ω → ℝ} (D : (subringInProof_31 F H)[X]) (hD : ∀ o, D.map (subringInProof_31.valueImpl o) ≠ 0) :
    ∃ l : (subringInProof_31 F H)[X], CoeffCondition_11 D.natDegree l D ∧ l.natDegree ≤ D.natDegree := by
  set s : Ω → ℕ := fun o => D.natDegree - (D.map (valueImpl o)).natDegree
  obtain ⟨l, hl', hl⟩ := aevalEqPolynomial_3
    (fun o => X ^ s o * (C (D.map (valueImpl o)).leadingCoeff⁻¹ * (1 : (subringInProof_31 F H)[X]).map (valueImpl o)))
    (D.natDegree + (1 : (subringInProof_31 F H)[X]).natDegree)
    (fun o => (valueLeNatDegree 1 o (s o) _).trans (Nat.add_le_add_right (Nat.sub_le _ _) _)) (valueMembership 1 D s)
  refine ⟨l, valueGt.unfoldPolynomial fun o => ?_, by simpa using hl'⟩
  unfold CoeffCondition_11
  rw [hl, Polynomial.map_one, mul_one, mul_assoc]
  exact (natDegreeLeadingCoeff_2 (hD o) natDegree_map_le).1

end Arithmetic.CurveReduction
