module
public import P.DiophantineApplications.CurveDerivativeSizes.CorollariesCurvesCondition7

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open Polynomial

private lemma degreeLe {k : Type} [Field k] {W : k[X][X]} {m n : ℕ} (h : DegreeLe W m)
    (hmn : m ≤ n) : DegreeLe W n :=
  ⟨h.1.trans hmn, fun i => (h.2 i).trans hmn⟩

private lemma evalLeNatDegree_3 {F E σ : Type} [Field F] [Field E] [Algebra F E] (p : F[X])
    (x : MvPolynomial σ E) (hx : x.totalDegree ≤ 1) :
    (p.eval₂ (MvPolynomial.C.comp (algebraMap F E)) x).totalDegree ≤ p.natDegree := by
  rw [Polynomial.eval₂_eq_sum_range]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [RingHom.comp_apply, MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_pow _ _).trans ?_
  have hi' := Finset.mem_range.1 hi
  calc i * x.totalDegree ≤ i * 1 := Nat.mul_le_mul_left _ hx
    _ ≤ p.natDegree := by omega

private lemma evalLeAdd_9 {F E σ : Type} [Field F] [Field E] [Algebra F E]
    (A : F[X][X]) (n : ℕ) (hA : DegreeLe A n) (x z : MvPolynomial σ E) (hx : x.totalDegree ≤ 1)
    (hz : z.totalDegree ≤ 1) :
    (A.eval₂ (Polynomial.eval₂RingHom (MvPolynomial.C.comp (algebraMap F E)) x) z).totalDegree ≤
      n + n := by
  rw [Polynomial.eval₂_eq_sum_range]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [Polynomial.coe_eval₂RingHom]
  have h1 := (evalLeNatDegree_3 (A.coeff i) x hx).trans (hA.2 i)
  have h2 : (z ^ i).totalDegree ≤ n := by
    refine (MvPolynomial.totalDegree_pow _ _).trans ?_
    have hi' := Finset.mem_range.1 hi
    have := hA.1
    calc i * z.totalDegree ≤ i * 1 := Nat.mul_le_mul_left _ hz
      _ ≤ n := by omega
  omega

theorem leSelfPow_4 : ValuationConditionCondition_46 := by
  intro G hG hS F K _ _ _ _ P₀ t y O E _ _ _ ψ g m H f ht hf hy hP hdegImpl hrep finsuppSingle_55 hψ hWt
  obtain ⟨W, hPolynomialGtAlgebraMap, hWEqPolynomial, hWt⟩ := hWt
  have hG2Impl : ∀ b, b + 2 ≤ G b := fun b =>
    (Nat.le_self_pow (by omega) (b + 2)).trans (hG.2 b)
  have hG1Impl : ∀ b, b ≤ G b := fun b => by have := hG2Impl b; omega
  have hPowEqLeSelfPow_24 : ∀ b, 2 * b ≤ G b := fun b => by
    have h1 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 := hG.2 b
    nlinarith
  have hg : 1 ≤ g := hP.natDegree_pos.trans_le hdegImpl.1
  let φ : F →+* O.1 := (algebraMap F K).codRestrict O.1 O.2.1
  let evalAtomInProof : O.1 := ⟨t, ht⟩
  let derivationGtGt : O.1 := ⟨y, hy⟩
  let mvPolynomialInProof_117 : O.1 := ⟨f, hf⟩
  let Φ : F[X] →+* O.1 := Polynomial.eval₂RingHom φ evalAtomInProof
  have hsub : (SubringClass.subtype O.1).comp Φ = (aeval t : F[X] →ₐ[F] K).toRingHom := by
    refine Polynomial.ringHom_ext (fun c => ?_) ?_
    · simp [Φ, φ]
    · simp [Φ, evalAtomInProof]
  have hΦ : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    have h0 : aeval t p = 0 := by
      have := congrArg (SubringClass.subtype O.1) hp
      rw [map_zero, ← RingHom.comp_apply, hsub] at this
      exact this
    by_contra hp0
    exact hP.transcendental ⟨p, hp0, h0⟩
  have hInjectiveIdentity_47 : Function.Injective (ψ.comp Φ) := hψ.comp hΦ
  have hcomp : ∀ (n : ℕ) (a : Fin n → PowerSeries E) (i : Fin n), a i = ψ evalAtomInProof →
      (MvPolynomial.aeval a : MvPolynomial (Fin n) E →ₐ[E] PowerSeries E).toRingHom.comp
        (Polynomial.eval₂RingHom (MvPolynomial.C.comp (algebraMap F E)) (MvPolynomial.X i)) =
        ψ.comp Φ := by
    intro n a i hi
    refine Polynomial.ringHom_ext (fun c => ?_) ?_
    · simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C, Φ]
      rw [show ψ (φ c) = _ from finsuppSingle_55 c (O.2.1 c)]
      rfl
    · simp [Φ, hi]
  have oneLeExpExp : ∀ (P : F[X][X]) (x : O.1),
      P.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom (x : K) = 0 →
        P.eval₂ (ψ.comp Φ) (ψ x) = 0 := by
    intro P x hx
    have hx' : P.eval₂ Φ x = 0 := by
      apply Subtype.ext
      have := Polynomial.hom_eval₂ P Φ (SubringClass.subtype O.1) x
      rw [hsub] at this
      exact this.trans hx
    rw [← Polynomial.hom_eval₂, hx', map_zero]
  obtain ⟨-, -, frameInProof_2⟩ := hS E (g + m)
  have hy' := by
    let a : Fin 1 → PowerSeries E := fun _ => ψ evalAtomInProof
    let Φ₁ : F[X] →+* MvPolynomial (Fin 1) E :=
      Polynomial.eval₂RingHom (MvPolynomial.C.comp (algebraMap F E)) (MvPolynomial.X 0)
    have hc := hcomp 1 a 0 rfl
    refine frameInProof_2 1 a (P₀.map Φ₁) (ψ derivationGtGt) (by omega)
      (fun _ => ⟨W, hPolynomialGtAlgebraMap, degreeLe hWEqPolynomial (by omega), hWt⟩)
      ((natDegree_map_le).trans (hdegImpl.1.trans (by omega))) (fun j => ?_) ?_ ?_
    · rw [Polynomial.coeff_map]
      exact (evalLeNatDegree_3 _ _ (by rw [MvPolynomial.totalDegree_X])).trans
        ((hdegImpl.2 j).trans (by omega))
    · rw [Polynomial.map_map, hc, Ne, Polynomial.map_eq_zero_iff hInjectiveIdentity_47]
      exact Polynomial.ne_zero_of_natDegree_gt hP.natDegree_pos
    · rw [Polynomial.eval₂_map, hc]
      exact oneLeExpExp P₀ derivationGtGt hP.root
  obtain ⟨A, B, hB0, gam_3, hBd, -, -, hAB⟩ := hrep
  obtain ⟨-, -, coefficientNormMvPolynomial⟩ := hS E (G (g + m))
  let a : Fin 2 → PowerSeries E := ![ψ evalAtomInProof, ψ derivationGtGt]
  let Φ₂ : F[X] →+* MvPolynomial (Fin 2) E :=
    Polynomial.eval₂RingHom (MvPolynomial.C.comp (algebraMap F E)) (MvPolynomial.X 0)
  let hom := (MvPolynomial.aeval a : MvPolynomial (Fin 2) E →ₐ[E] PowerSeries E).toRingHom
  have hc : hom.comp Φ₂ = ψ.comp Φ := hcomp 2 a 0 rfl
  let W₂ : Polynomial (MvPolynomial (Fin 2) E) :=
    Polynomial.C (Φ₂ B) * Polynomial.X + Polynomial.C (-(A.eval₂ Φ₂ (MvPolynomial.X 1)))
  have hX : ∀ i : Fin 2, (MvPolynomial.X i : MvPolynomial (Fin 2) E).totalDegree ≤ 1 := fun i => by
    rw [MvPolynomial.totalDegree_X]
  have hf' := coefficientNormMvPolynomial 2 a W₂ (ψ mvPolynomialInProof_117) (by have := hG2Impl (g + m); omega) ?_ ?_ ?_ ?_ ?_
  · obtain ⟨V, hV0, hDerivBound, hVfImpl⟩ := hf'
    refine ⟨V, hV0, degreeLe hDerivBound ?_, hVfImpl⟩
    change G (G (g + m)) ≤ G (G (G (g + m)))
    exact hG1Impl _
  · intro i
    fin_cases i
    · exact ⟨W, hPolynomialGtAlgebraMap, degreeLe hWEqPolynomial (by have := hG1Impl (g + m); omega), hWt⟩
    · exact hy'
  · refine (natDegree_linear_le).trans ?_
    have := hG2Impl (g + m)
    omega
  · intro j
    rcases j with _ | _ | j
    · have h0 : W₂.coeff 0 = -(A.eval₂ Φ₂ (MvPolynomial.X 1)) := by simp [W₂]
      rw [h0, MvPolynomial.totalDegree_neg]
      exact (evalLeAdd_9 A g gam_3 _ _ (hX 0) (hX 1)).trans
        ((hPowEqLeSelfPow_24 (g + m)).trans' (by omega))
    · have h0 : W₂.coeff (0 + 1) = Φ₂ B := by simp [W₂]
      rw [h0]
      exact (evalLeNatDegree_3 B _ (hX 0)).trans         (hBd.trans
        ((hG1Impl (g + m)).trans' (by omega)))
    · simp only [W₂, Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
      simp
  · intro h0
    have h1 := congrArg (fun p => Polynomial.coeff p 1) h0
    have h3 : W₂.coeff 1 = Φ₂ B := by simp [W₂]
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero, h3] at h1
    have h2 : (ψ.comp Φ) B = 0 := by rw [← hc]; exact h1
    exact hB0 (hInjectiveIdentity_47 (h2.trans (map_zero _).symm))
  · have hA' : A.eval₂ (ψ.comp Φ) (ψ derivationGtGt) = ψ (A.eval₂ Φ derivationGtGt) := (Polynomial.hom_eval₂ _ _ _ _).symm
    have hAB' : Φ B * mvPolynomialInProof_117 - A.eval₂ Φ derivationGtGt = 0 := by
      apply Subtype.ext
      have h1 := Polynomial.hom_eval₂ A Φ (SubringClass.subtype O.1) derivationGtGt
      have h2 := congrArg (fun p => p B) hsub
      rw [hsub] at h1
      simp only [RingHom.comp_apply] at h2
      simp only [SubringClass.coe_subtype] at h1 h2
      rw [show ((Φ B * mvPolynomialInProof_117 - A.eval₂ Φ derivationGtGt : O.1) : K) =
          ((Φ B : O.1) : K) * f - ((A.eval₂ Φ derivationGtGt : O.1) : K) from rfl, h1, h2, ZeroMemClass.coe_zero, sub_eq_zero]
      exact hAB
    have key : hom (Φ₂ B) * ψ mvPolynomialInProof_117 - hom (A.eval₂ Φ₂ (MvPolynomial.X 1)) = 0 := by
      rw [Polynomial.hom_eval₂, hc]
      have : hom (MvPolynomial.X 1) = ψ derivationGtGt := by simp [hom, a]
      rw [this, hA', ← RingHom.comp_apply hom Φ₂, hc, RingHom.comp_apply, ← map_mul, ← map_sub,
        hAB', map_zero]
    simp only [W₂, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_X]
    rw [map_neg, ← sub_eq_add_neg]
    exact key

end Corollaries.Curves
