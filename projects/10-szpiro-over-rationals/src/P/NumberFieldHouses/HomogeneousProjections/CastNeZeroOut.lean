import P.NumberFieldHouses.HomogeneousProjections.PrimeCharPCondition

noncomputable section
namespace Arithmetic.D
open Polynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

theorem finsuppIdentity_6 {σ τ M : Type} [AddCommMonoid M] (f : σ → τ) (w : τ → M) (u : σ →₀ ℕ) :
    Finsupp.weight w (u.mapDomain f) = Finsupp.weight (w ∘ f) u := by
  simp only [Finsupp.weight_apply]
  exact Finsupp.sum_mapDomain_index (fun i => zero_smul ℕ (w i)) (fun i c₁ c₂ => add_smul c₁ c₂ (w i))

theorem mvPolynomialRename_6 {R : Type} [CommRing R] (a n : ℕ) {q : MvPolynomial (Fin 2) R}
    (hq : q.IsHomogeneous n) :
    (MvPolynomial.rename ![(0 : Fin 3), 2] q).IsWeightedHomogeneous (submoduleExpSym a) n := by
  intro d hd
  obtain ⟨u, rfl, hu⟩ := MvPolynomial.coeff_rename_ne_zero _ _ _ hd
  have hw : submoduleExpSym a ∘ ![(0 : Fin 3), 2] = 1 := by
    funext i
    fin_cases i <;> rfl
  rw [finsuppIdentity_6, ← hq hu, hw]

theorem isWeightedHomogeneous_32 {R : Type} [CommRing R] {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]}
    (hG : MvPolynomialMonicMonicWittVectorData a N G) : (mvPolynomialInProof_175 G).IsWeightedHomogeneous (submoduleExpSym a) (a * N) := by
  rw [mvPolynomialInProof_175, Polynomial.eval₂_eq_sum_range, hG.deg]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun i hi => ?_
  have hi : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h := (mvPolynomialRename_6 a _ (hG.hom i hi)).mul
    ((MvPolynomial.isWeightedHomogeneous_X R (submoduleExpSym a) (1 : Fin 3)).pow i)
  have e : a * (N - i) + i • submoduleExpSym a 1 = a * N := by
    change a * (N - i) + i • a = a * N
    rw [smul_eq_mul, mul_comm i a, ← mul_add, Nat.sub_add_cancel hi]
  rw [e] at h
  exact h

theorem mvPolynomialIdentity_171 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (G : (MvPolynomial (Fin 2) R)[X]) :
    MvPolynomial.map f (mvPolynomialInProof_175 G) = mvPolynomialInProof_175 (G.map (MvPolynomial.map f)) := by
  simp only [mvPolynomialInProof_175]
  rw [Polynomial.hom_eval₂, Polynomial.eval₂_map, MvPolynomial.map_X]
  congr 1
  refine RingHom.ext fun q => ?_
  simp [MvPolynomial.map_rename]

theorem mvPolynomialIdentity_371 {R : Type} [CommRing R] (G : (MvPolynomial (Fin 2) R)[X]) :
    MvPolynomial.rename arithmeticInProof_107 (mvPolynomialInProof_175 G) = mvPolynomialInProof_143 G := by
  simp only [mvPolynomialInProof_175, mvPolynomialInProof_143]
  change (MvPolynomial.rename arithmeticInProof_107).toRingHom (G.eval₂ _ _) = _
  rw [Polynomial.hom_eval₂]
  congr 1
  · refine RingHom.ext fun q => ?_
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_rename]
    have hx : arithmeticInProof_107 ∘ ![(0 : Fin 3), 2] = ![(0 : Fin 5), 2] := by
      funext i
      fin_cases i <;> rfl
    rw [hx]
  · simp [arithmeticInProof_107]

section surjectiveEqCoeff
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem wittVectorEqAevalIdentity_6 (j : Fin 3) :
    WittVector.map (mvPolynomialRename_2 K).toRingHom (wittVector p K j) = aevalIdentity p notAlgebraicIndependent K (arithmeticInProof_107 j) := by
  refine WittVector.ext fun n => ?_
  rw [WittVector.map_coeff]
  match n with
  | 0 => simp [wittVector, aevalIdentity, mvPolynomialRename_2, isTranscendenceBasisEqTrdeg]; exact MvPolynomial.rename_X _ _
  | 1 => simp [wittVector, aevalIdentity, mvPolynomialRename_2, isTranscendenceBasisEqTrdeg]; exact MvPolynomial.rename_X _ _
  | n + 2 => simp [wittVector, aevalIdentity]

theorem wittVectorIdentity_89 :
    (WittVector.map (mvPolynomialRename_2 K).toRingHom).comp (WittVector.map (MvPolynomial.C : K →+* MatrixDetCondition K)) =
      WittVector.map (p := p) (MvPolynomial.C : K →+* idealMvPowerSeries K notAlgebraicIndependent) := by
  refine RingHom.ext fun x => WittVector.ext fun n => ?_
  simp [WittVector.map_coeff, mvPolynomialRename_2]

theorem coeffIdentity_355 (G : (MvPolynomial (Fin 2) (WittVector p K))[X]) (m0 : WittVector p K) (i : ℕ) :
    mvPolynomialRename_2 K (mvPolynomialEval_5 p K G i) = (wittVector_46 p K G m0 0).coeff i := by
  have h : mvPolynomialRename_2 K (mvPolynomialEval_5 p K G i) = (WittVector.map (mvPolynomialRename_2 K).toRingHom
      (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (wittVector p K) (mvPolynomialInProof_175 G))).coeff i := by
    rw [WittVector.map_coeff]
    rfl
  have hu : WittVector.map (mvPolynomialRename_2 K).toRingHom ∘ wittVector p K = aevalIdentity p notAlgebraicIndependent K ∘ arithmeticInProof_107 :=
    funext fun j => wittVectorEqAevalIdentity_6 j
  rw [h, MvPolynomial.eval₂_comp_left, wittVectorIdentity_89, hu, wittVector_46, ← MvPolynomial.eval₂_rename,
    mvPolynomialIdentity_371]
  rfl

theorem coeffEqMvPolynomial_8 (G : (MvPolynomial (Fin 2) (WittVector p K))[X]) (m0 : WittVector p K) :
    (wittVector_46 p K G m0 1).coeff 0 = MvPolynomial.C (isReducedIdeal m0) -
      (MvPolynomial.X (isTranscendenceBasisEqTrdeg 3 0) * MvPolynomial.X (isTranscendenceBasisEqTrdeg 0 0) + MvPolynomial.X (isTranscendenceBasisEqTrdeg 4 0) * MvPolynomial.X (isTranscendenceBasisEqTrdeg 2 0)) := by
  have hc : ∀ x : WittVector p (idealMvPowerSeries K notAlgebraicIndependent), x.coeff 0 = WittVector.constantCoeff x := fun _ => rfl
  have hr : matrixZMod G m0 1 = MvPolynomial.C m0 - MvPolynomial.X 3 * MvPolynomial.X 0 -
      MvPolynomial.X 4 * MvPolynomial.X 2 := rfl
  rw [wittVector_46, hr]
  simp only [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X]
  rw [hc]
  simp only [map_sub, map_mul]
  simp only [← hc, WittVector.map_coeff]
  rw [sub_sub]
  rfl

omit [Fact p.Prime] in
theorem mvPolynomialIdentity_302 (ζ : Fin 5 → WittVector p K) (P : MatrixDetCondition K) :
    ev K notAlgebraicIndependent ζ (mvPolynomialRename_2 K P) = MvPolynomial.eval (coeffInProof_7 ζ) P := by
  rw [ev, mvPolynomialRename_2, MvPolynomial.aeval_rename]
  rfl

theorem wittVectorIdentity_74 {R ι : Type} [CommRing R] (n : ℕ) (F : MvPolynomial ι (WittVector p R))
    (s t : ι → WittVector p R) (h : ∀ j, WittVector.truncate n (s j) = WittVector.truncate n (t j)) :
    WittVector.truncate n (MvPolynomial.eval s F) = WittVector.truncate n (MvPolynomial.eval t F) := by
  change WittVector.truncate n (MvPolynomial.eval₂ (RingHom.id _) s F) =
    WittVector.truncate n (MvPolynomial.eval₂ (RingHom.id _) t F)
  rw [MvPolynomial.eval₂_comp_left, MvPolynomial.eval₂_comp_left]
  congr 1
  funext j
  exact h j

theorem mvPolynomialEqZero_114 (G : (MvPolynomial (Fin 2) (WittVector p K))[X]) (m0 : WittVector p K)
    (ζ : Fin 5 → WittVector p K) (hζ : MvPolynomial.eval ζ (matrixZMod G m0 0) = 0) (i : ℕ) (hi : i < 2) :
    MvPolynomial.eval (coeffInProof_7 ζ) (mvPolynomialEval_5 p K G i) = 0 := by
  have h1 : (WittVector.map (MvPolynomial.eval (coeffInProof_7 ζ))).comp (WittVector.map (MvPolynomial.C : K →+* MatrixDetCondition K)) =
      RingHom.id (WittVector p K) := by
    refine RingHom.ext fun x => WittVector.ext fun n => ?_
    simp [WittVector.map_coeff]
  have e1 : MvPolynomial.eval (coeffInProof_7 ζ) (mvPolynomialEval_5 p K G i) = (MvPolynomial.eval
      (fun j => WittVector.map (MvPolynomial.eval (coeffInProof_7 ζ)) (wittVector p K j)) (mvPolynomialInProof_175 G)).coeff i := by
    rw [mvPolynomialEval_5, ← WittVector.map_coeff, MvPolynomial.eval₂_comp_left, h1]
    rfl
  have e2 : MvPolynomial.eval (ζ ∘ arithmeticInProof_107) (mvPolynomialInProof_175 G) = 0 := by
    rw [← MvPolynomial.eval_rename, mvPolynomialIdentity_371]
    exact hζ
  have e3Impl := wittVectorIdentity_74 2 (mvPolynomialInProof_175 G)
    (fun j => WittVector.map (MvPolynomial.eval (coeffInProof_7 ζ)) (wittVector p K j)) (ζ ∘ arithmeticInProof_107) fun j => by
      refine TruncatedWittVector.ext fun k => ?_
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff]
      fin_cases k <;> simp [wittVector, coeffInProof_7]
  rw [e1, ← WittVector.coeff_truncate _ ⟨i, hi⟩, e3Impl, e2, WittVector.coeff_truncate]
  exact WittVector.zero_coeff _ _ _
end surjectiveEqCoeff

theorem mulIdentity_812 (a p : ℕ) (hp : (p : ℝ) ≠ 0) (v : Fin 3 × Fin 2) :
    wt a (arithmeticInProof_107 v.1) * ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.natDegreeBound p (isTranscendenceBasisEqTrdeg (arithmeticInProof_107 v.1) v.2) = (mvPolynomialEval a p v : ℝ) / p := by
  obtain ⟨j, l⟩ := v
  fin_cases j <;> fin_cases l <;> simp [wt, submoduleExpSym, mvPolynomialEval, arithmeticInProof_107, isTranscendenceBasisEqTrdeg, ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.natDegreeBound] <;>
    field_simp

theorem mulBoundInProof_191 (a p : ℕ) (hp : (p : ℝ) ≠ 0) (ha : 1 ≤ a) (v : Fin 3 × Fin 2) :
    (1 : Fin 5 → ℝ) (arithmeticInProof_107 v.1) * ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.natDegreeBound p (isTranscendenceBasisEqTrdeg (arithmeticInProof_107 v.1) v.2) ≤
      (mvPolynomialEval a p v : ℝ) / p := by
  rw [← mulIdentity_812 a p hp v, Pi.one_apply]
  refine mul_le_mul_of_nonneg_right ?_ (by unfold ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.natDegreeBound; positivity)
  obtain ⟨j, l⟩ := v
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  fin_cases j <;> simp [wt, arithmeticInProof_107, ha']

theorem mvPolynomialMemRestrictSupportIffMem {a p : ℕ} [Fact p.Prime] {K : Type} [Field K] (ω : Fin 5 → ℝ)
    (hω : ∀ v : Fin 3 × Fin 2,
      ω (arithmeticInProof_107 v.1) * ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.natDegreeBound p (isTranscendenceBasisEqTrdeg (arithmeticInProof_107 v.1) v.2) ≤ (mvPolynomialEval a p v : ℝ) / p)
    {e : ℕ} {P : MatrixDetCondition K} (hP : P.IsWeightedHomogeneous (mvPolynomialEval a p) e) :
    mvPolynomialRename_2 K P ∈ submoduleDep p notAlgebraicIndependent K ω ((e : ℝ) / p) := by
  rw [submoduleDep, MvPolynomial.mem_restrictSupport_iff]
  intro m hm
  have hm' : (MvPolynomial.rename (fun v : Fin 3 × Fin 2 => isTranscendenceBasisEqTrdeg (arithmeticInProof_107 v.1) v.2) P).coeff m ≠ 0 :=
    MvPolynomial.mem_support_iff.mp hm
  obtain ⟨u, rfl, hu⟩ := MvPolynomial.coeff_rename_ne_zero _ _ _ hm'
  rw [Set.mem_ofPred_eq, ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.asIdealEqP, finsuppIdentity_6, ← hP hu]
  simp only [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, smul_eq_mul, Nat.cast_mul, nsmul_eq_mul,
    Finset.sum_div, Function.comp_apply]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hω v) (Nat.cast_nonneg _)

theorem grpOverEqMvPolynomial {p : ℕ} [Fact p.Prime] {K : Type} [Field K] :
    grpOver p notAlgebraicIndependent K (MvPolynomial.X 0) = mvPolynomialRename_2 K (MvPolynomial.X (0, 0)) ^ p := by
  rw [grpOver, MvPolynomial.aeval_X, mvPolynomialRename_2, MvPolynomial.rename_X]
  simp [aevalIdentity]
  rfl

theorem castNeZeroOut_3 : PrimeMvPolynomialCondition_42 := by
  intro p _ K _ a N G m0 ζ hG
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  exact ⟨isWeightedHomogeneous_32 hG, mvPolynomialIdentity_171 isReducedIdeal G, fun i _ => coeffIdentity_355 G m0 i,
    coeffEqMvPolynomial_8 G m0, mvPolynomialIdentity_302 ζ, fun h i hi => mvPolynomialEqZero_114 G m0 ζ h i hi,
    fun ha _ _ hP => ⟨mvPolynomialMemRestrictSupportIffMem _ (fun v => (mulIdentity_812 a p hp v).le) hP,
      mvPolynomialMemRestrictSupportIffMem _ (mulBoundInProof_191 a p hp ha) hP⟩, grpOverEqMvPolynomial⟩

end Arithmetic.D
