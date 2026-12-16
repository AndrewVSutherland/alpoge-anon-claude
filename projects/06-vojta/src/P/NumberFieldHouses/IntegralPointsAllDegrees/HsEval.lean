import P.NumberFieldHouses.IntegralPointsAllDegrees.FlatIrreducible
import P.NumberFieldHouses.EffectiveCurveHeights.NormIdentity
import P.NumberFieldHouses.EffectiveCurveHeights.MvPolynomialFractionRing
import P.NumberFieldHouses.IdealNormBounds.EvalIdentity
import P.NumberFieldHouses.IntegralPointsAllDegrees.SupportHouse

noncomputable section
namespace Arithmetic.IntegralPoints
open NumberField Polynomial IntermediateField Module
open PlaneModel (AlgebraicNumbers MvPolynomialPolynomialConstBallData)
open D (subringInProof_4 SubfieldWittVectorCondition aevalNeZero mvPolynomialAeval_8 vandermondeGtDet)

namespace NumberFieldAlgebraicNumbersCondition_5
variable {K : Type} [Field K] {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers Ω]

theorem evalIdentity_134 (C : MvPolynomialPolynomialConstBallData Ω) (i : K →+* AlgebraicNumbers) (s : Ω) (P : K[X][X]) :
    C.d (P.eval₂ (eval₂RingHom ((algebraMap AlgebraicNumbers Ω).comp i) C.t) s) =
      (vandermondeGtDet P).eval₂ (eval₂RingHom ((algebraMap AlgebraicNumbers Ω).comp i) C.t) s +
        (derivative P).eval₂ (eval₂RingHom ((algebraMap AlgebraicNumbers Ω).comp i) C.t) s * C.d s := by
  set ψ := eval₂RingHom ((algebraMap AlgebraicNumbers Ω).comp i) C.t with hψ
  have hρ : ∀ f : K[X], ψ f = aeval C.t (f.map i) := fun f => by rw [aeval_def, eval₂_map]; rfl
  have e1 : P.eval₂ ψ s = ∑ j ∈ P.support, ψ (P.coeff j) * s ^ j := eval₂_eq_sum
  have e2 : (vandermondeGtDet P).eval₂ ψ s = ∑ j ∈ P.support, ψ (derivative (P.coeff j)) * s ^ j := by
    simp only [vandermondeGtDet, Polynomial.sum_def, eval₂_finsetSum, eval₂_monomial]
  have e3Impl : (derivative P).eval₂ ψ s = ∑ j ∈ P.support, ψ (P.coeff j) * j * s ^ (j - 1) := by
    rw [derivative_apply, Polynomial.sum_def, eval₂_finsetSum]
    simp only [eval₂_mul, eval₂_C, eval₂_X_pow, map_mul, map_natCast, eval₂_natCast]
  rw [e1, e2, e3Impl, map_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Derivation.leibniz, Derivation.leibniz_pow, hρ (P.coeff j), Derivation.map_aeval, C.hOneIdentity_4, derivative_map, ← hρ,
    ← hρ]
  simp only [smul_eq_mul, nsmul_eq_mul]
  ring

theorem injOnSupportLe [NumberField K] {F : subringInProof_4 K} {n : ℕ} (hF : F.IsHomogeneous n) : D.hU (mvPolynomialAeval_8 F) ≤ D.hP F := by
  classical
  have hinj : Set.InjOn (fun m : Fin 2 →₀ ℕ => m 1) F.support := fun m hm m' hm' h => by
    have h1 := D.NumberFieldDenMvPolynomialCofData.addEqQ hF hm
    have h2 := D.NumberFieldDenMvPolynomialCofData.addEqQ hF hm'
    have h3 : m 1 = m' 1 := h
    ext j
    fin_cases j
    · show m 0 = m' 0
      omega
    · exact h3
  have hcoImpl : ∀ j, (mvPolynomialAeval_8 F).coeff j = ∑ m ∈ F.support, if j = m 1 then F.coeff m else 0 := fun j => by
    rw [D.supportIdentity_20, finset_sum_coeff]
    simp only [coeff_C_mul_X_pow]
  have hsub : (mvPolynomialAeval_8 F).support ⊆ F.support.image fun m => m 1 := fun j hj => by
    rw [Polynomial.mem_support_iff, hcoImpl] at hj
    obtain ⟨m, hm, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
    exact Finset.mem_image.2 ⟨m, hm, (ite_ne_right_iff.1 h).1.symm⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => D.PairFilterLogUpdateCommData.abcStatementNonneg_3 _).trans ?_
  rw [Finset.sum_image hinj]
  refine le_of_eq (Finset.sum_congr rfl fun m hm => ?_)
  rw [hcoImpl, Finset.sum_eq_single_of_mem m hm fun m' hm' hNeInProof => if_neg fun h => hNeInProof (hinj hm' hm h.symm), if_pos rfl]

theorem natDegreeLtDerivative (i : K →+* AlgebraicNumbers) [Algebra.IsAlgebraic K (AlgebraicClosure K)] (C : MvPolynomialPolynomialConstBallData Ω) (s : Ω) (l : ℕ) {G : K[X][X]}
    (hm : G.Monic) (hdegImpl : G.natDegree = C.transcendentalEqFinrank) (h2 : 2 ≤ C.transcendentalEqFinrank) (htsImpl : AlgebraicNumbers⟮C.t, s⟯ = ⊤)
    (hs : G.eval₂ (eval₂RingHom ((algebraMap AlgebraicNumbers Ω).comp i) C.t) s = 0)
    (hR : ∀ A B : AlgebraicNumbers[X], B ≠ 0 → (Algebra.norm AlgebraicNumbers⟮C.t⟯ ((l : Ω) + C.d s) : Ω) * aeval C.t B = aeval C.t A →
      C.transcendentalEqFinrank < B.natDegree) :
    idealEqLog G (derivative G) ≠ 0 ∧ (∀ h : K[X], h ∣ idealEqLog G (derivative G) →
      h ∣ idealEqLog G ((l : K[X][X]) * derivative G - vandermondeGtDet G) → h.natDegree + C.transcendentalEqFinrank < (idealEqLog G (derivative G)).natDegree) ∧
      Irreducible (G.map (mapRingHom (algebraMap K (AlgebraicClosure K)))) := by
  have : FiniteDimensional AlgebraicNumbers⟮C.t⟯ Ω := C.finite
  let algebraicNumbersEval : K[X] →+* AlgebraicNumbers⟮C.t⟯ := eval₂RingHom ((algebraMap AlgebraicNumbers AlgebraicNumbers⟮C.t⟯).comp i) (AdjoinSimple.gen AlgebraicNumbers C.t)
  set ψ : K[X] →+* Ω := eval₂RingHom ((algebraMap AlgebraicNumbers Ω).comp i) C.t with hDerivativeEqPow
  have hψ : (algebraMap AlgebraicNumbers⟮C.t⟯ Ω).comp algebraicNumbersEval = ψ := Polynomial.ringHom_ext (fun r => by simp [algebraicNumbersEval, ψ]) (by simp [algebraicNumbersEval, ψ])
  have logHeightLeFinrank : ∀ P : K[X][X], aeval s (P.map algebraicNumbersEval) = P.eval₂ ψ s := fun P => by rw [aeval_def, eval₂_map, hψ]
  have htop : AlgebraicNumbers⟮C.t⟯⟮s⟯ = ⊤ :=
    restrictScalars_eq_top_iff.1 (by rw [adjoin_adjoin_left, Set.singleton_union]; exact htsImpl)
  have hsi : IsIntegral AlgebraicNumbers⟮C.t⟯ s := .of_finite _ s
  have hminImpl : G.map algebraicNumbersEval = minpoly AlgebraicNumbers⟮C.t⟯ s := by
    refine eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hsi) (hm.map algebraicNumbersEval)
      (minpoly.dvd _ s (by rw [logHeightLeFinrank]; exact hs)) ?_
    have := IntermediateField.adjoin.finrank hsi
    rw [htop, IntermediateField.finrank_top'] at this
    rw [hm.natDegree_map, hdegImpl, ← this]
    rfl
  have hnorm : ∀ p : AlgebraicNumbers⟮C.t⟯[X], Algebra.norm AlgebraicNumbers⟮C.t⟯ (AdjoinRoot.mk (minpoly AlgebraicNumbers⟮C.t⟯ s) p) =
      Algebra.norm AlgebraicNumbers⟮C.t⟯ (aeval s p) := by
    intro p
    let e : AdjoinRoot (minpoly AlgebraicNumbers⟮C.t⟯ s) ≃ₐ[AlgebraicNumbers⟮C.t⟯] Ω :=
      (adjoinRootEquivAdjoin _ hsi).trans ((equivOfEq htop).trans topEquiv)
    have he : e (AdjoinRoot.mk _ p) = aeval s p := by
      rw [← AdjoinRoot.aeval_eq, ← aeval_algHom_apply]
      congr 1
      simp [e, adjoinRootEquivAdjoin_apply_root]
    rw [← he, Algebra.norm_eq_of_algEquiv]
  have hres : ∀ H : K[X][X], algebraicNumbersEval (idealEqLog G H) = Algebra.norm AlgebraicNumbers⟮C.t⟯ (H.eval₂ ψ s) := fun H => by
    rw [idealEqLog, D.normIdentity_4 algebraicNumbersEval hm, hminImpl, hnorm, logHeightLeFinrank]
  have hd := evalIdentity_134 C i s G
  rw [← hDerivativeEqPow, hs, map_zero] at hd
  have hf : ((l : K[X][X]) * derivative G - vandermondeGtDet G).eval₂ ψ s = (derivative G).eval₂ ψ s * ((l : Ω) + C.d s) := by
    rw [eval₂_sub, eval₂_mul, eval₂_natCast]
    linear_combination hd
  have hG' : (derivative G).eval₂ ψ s ≠ 0 := by
    rw [← logHeightLeFinrank, ← derivative_map, hminImpl]
    exact (Algebra.IsSeparable.isSeparable _ s).aeval_derivative_ne_zero (minpoly.aeval _ s)
  have hΔ : algebraicNumbersEval (idealEqLog G (derivative G)) ≠ 0 := by
    rw [hres]
    exact Algebra.norm_ne_zero_iff.2 hG'
  have hρ : ∀ P, ((algebraicNumbersEval P : AlgebraicNumbers⟮C.t⟯) : Ω) = aeval C.t (P.map i) := fun P => by
    rw [aeval_def, eval₂_map]
    exact congrArg (fun f => f P) hψ
  refine ⟨fun h => hΔ (by rw [h, map_zero]), ?_, ?_⟩
  · rintro h ⟨k, hk⟩ ⟨m, hm'⟩
    have hΦ := hres ((l : K[X][X]) * derivative G - vandermondeGtDet G)
    rw [hf, map_mul, ← hres, hk, hm', map_mul, map_mul, mul_assoc] at hΦ
    rw [hk, map_mul] at hΔ
    have hmkImpl := mul_left_cancel₀ (left_ne_zero_of_mul hΔ) hΦ
    have listHeightLog : h ≠ 0 := fun h0 => left_ne_zero_of_mul hΔ (by rw [h0, map_zero])
    have hk0Impl : k ≠ 0 := fun h0 => right_ne_zero_of_mul hΔ (by rw [h0, map_zero])
    have hN := hR (m.map i) (k.map i) (Polynomial.map_ne_zero hk0Impl) (by rw [← hρ, ← hρ, hmkImpl]; push_cast; ring)
    rw [natDegree_map] at hN
    rw [hk, natDegree_mul listHeightLog hk0Impl]
    omega
  · let _ : Algebra K AlgebraicNumbers := i.toAlgebra
    let j : AlgebraicClosure K →ₐ[K] AlgebraicNumbers := IsAlgClosed.lift
    let subringAlgebraicClosure : (AlgebraicClosure K)[X] →+* AlgebraicNumbers⟮C.t⟯ :=
      eval₂RingHom ((algebraMap AlgebraicNumbers AlgebraicNumbers⟮C.t⟯).comp j.toRingHom) (AdjoinSimple.gen AlgebraicNumbers C.t)
    have hcomp : subringAlgebraicClosure.comp (mapRingHom (algebraMap K (AlgebraicClosure K))) = algebraicNumbersEval := by
      refine Polynomial.ringHom_ext (fun r => ?_) (by simp [subringAlgebraicClosure, algebraicNumbersEval])
      simp only [subringAlgebraicClosure, algebraicNumbersEval, RingHom.comp_apply, coe_mapRingHom, map_C, coe_eval₂RingHom, eval₂_C,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes]
      rfl
    refine Monic.irreducible_of_irreducible_map subringAlgebraicClosure _ (hm.map _) ?_
    rw [Polynomial.map_map, hcomp, hminImpl]
    exact minpoly.irreducible hsi

end NumberFieldAlgebraicNumbersCondition_5

theorem hsEval : NumberFieldAlgebraicNumbersCondition_5 := by
  intro K _ _ i Ω _ _ C s a l G ha h2 hF htsImpl hs hR
  have hs' : (aevalNeZero G).eval₂ (eval₂RingHom ((algebraMap AlgebraicNumbers Ω).comp i) C.t) s = 0 := by
    rw [aevalNeZero, eval₂_map, ← hs]
    congr 1
    refine MvPolynomial.ringHom_ext (fun r => by simp) fun n => ?_
    fin_cases n <;> simp
  obtain ⟨h0, h1, hirr⟩ := NumberFieldAlgebraicNumbersCondition_5.natDegreeLtDerivative i C s l (D.monicInProof_9 hF) (D.natDegreeEqN hF) h2 htsImpl hs' hR
  have hhom : ∀ j, (G.coeff j).IsHomogeneous (a * (C.transcendentalEqFinrank - j)) := fun j => by
    rcases le_or_gt j C.transcendentalEqFinrank with h | h
    · exact hF.hom j h
    · rw [coeff_eq_zero_of_natDegree_lt (hF.deg ▸ h)]
      exact MvPolynomial.isHomogeneous_zero _ _ _
  refine ⟨⟨ha, h2, ⟨D.monicInProof_9 hF, D.natDegreeEqN hF, fun j => ?_⟩, h0, h1⟩, hirr, ?_, fun t₀ s₀ => ?_⟩
  · rw [D.coeffIdentity_33]
    exact D.natDegreeLeD_6 (hhom j)
  · refine (Finset.sum_le_sum fun j _ => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg (support_map_subset _ _)
      fun j _ _ => Finset.sum_nonneg fun _ _ => D.PairFilterLogUpdateCommData.abcStatementNonneg_3 _)
    rw [D.coeffIdentity_33]
    exact NumberFieldAlgebraicNumbersCondition_5.injOnSupportLe (hhom j)
  · rw [D.aevalIdentity_25, aevalNeZero, eval_map, ← coe_evalRingHom, hom_eval₂, coe_evalRingHom, eval_C]
    congr 1
    refine MvPolynomial.ringHom_ext (fun r => by simp) fun n => ?_
    fin_cases n <;> simp

end Arithmetic.IntegralPoints
