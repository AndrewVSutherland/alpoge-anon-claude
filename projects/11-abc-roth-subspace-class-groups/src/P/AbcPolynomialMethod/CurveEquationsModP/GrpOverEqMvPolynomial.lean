import P.AbcPolynomialMethod.CurveEquationsModP.MvPolynomialEval

noncomputable section
namespace ExplicitBounds.CurvesImpl
open Polynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

theorem finsuppIdentity_6 {σ τ M : Type} [AddCommMonoid M] (f : σ → τ) (w : τ → M) (u : σ →₀ ℕ) :
    Finsupp.weight w (u.mapDomain f) = Finsupp.weight (w ∘ f) u := by
  simp only [Finsupp.weight_apply]
  exact Finsupp.sum_mapDomain_index (fun i => zero_smul ℕ (w i)) fun i c₁ c₂ => add_smul c₁ c₂ (w i)

theorem mvPolynomialRename_16 {R : Type} [CommRing R] (a n : ℕ)
    {q : MvPolynomial (Fin 2) R}
    (hq : q.IsHomogeneous n) :
    (MvPolynomial.rename ![(0 : Fin 3), 2] q).IsWeightedHomogeneous (explicitBoundsCurves_5 a) n := by
  intro d hd
  obtain ⟨u, rfl, hu⟩ := MvPolynomial.coeff_rename_ne_zero _ _ _ hd
  have hw : explicitBoundsCurves_5 a ∘ ![(0 : Fin 3), 2] = 1 := by
    funext i
    fin_cases i <;> rfl
  rw [finsuppIdentity_6, ← hq hu, hw]

theorem isWeightedHomogeneous_12 {R : Type} [CommRing R] {a N : ℕ} {G : (MvPolynomial
    (Fin 2) R)[X]}
    (hG : MvPolynomialMonicMonicWittVectorData_2 a N G) : (mvPolynomialInProof_161 G).IsWeightedHomogeneous (explicitBoundsCurves_5 a)
      (a * N) := by
  rw [mvPolynomialInProof_161, Polynomial.eval₂_eq_sum_range, hG.natDegree_eq]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun i hi => ?_
  have hi : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h := (mvPolynomialRename_16 a _ (hG.coeffIsHomogeneous i hi)).mul
    ((MvPolynomial.isWeightedHomogeneous_X R (explicitBoundsCurves_5 a) (1 : Fin 3)).pow i)
  convert h using 1
  change a * N = a * (N - i) + i * a
  rw [mul_comm i a, ← mul_add, Nat.sub_add_cancel hi]

theorem mvPolynomialIdentity_95 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (G :
    (MvPolynomial (Fin 2) R)[X]) :
    MvPolynomial.map f (mvPolynomialInProof_161 G) = mvPolynomialInProof_161 (G.map (MvPolynomial.map f)) := by
  rw [mvPolynomialInProof_161, mvPolynomialInProof_161, Polynomial.hom_eval₂, Polynomial.eval₂_map,
    MvPolynomial.map_X]
  congr 1
  exact RingHom.ext fun q => by simp [MvPolynomial.map_rename]

private theorem mvPolynomialIdentity_549 {R : Type} [CommRing R] (G : (MvPolynomial (Fin 2) R)[X]) :
    MvPolynomial.rename explicitBoundsCurves_12 (mvPolynomialInProof_161 G) = mvPolynomialInProof_184 G := by
  change (MvPolynomial.rename explicitBoundsCurves_12).toRingHom (G.eval₂ _ _) = G.eval₂ _ _
  rw [Polynomial.hom_eval₂]
  congr 1
  · refine RingHom.ext fun q => ?_
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      MvPolynomial.rename_rename]
    have hx : explicitBoundsCurves_12 ∘ ![(0 : Fin 3), 2] = ![(0 : Fin 5), 2] := by
      funext i
      fin_cases i <;> rfl
    rw [hx]
  · simp [explicitBoundsCurves_12]

section surjectiveEqCoeff
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private theorem wittVectorIdentity_157 :
    (WittVector.map (mvPolynomialRename_5 K).toRingHom).comp
        (WittVector.map (MvPolynomial.C : K →+* mvPolynomialInProof_148 K)) =
      WittVector.map (p := p) (MvPolynomial.C : K →+* idealMvPowerSeries K explicitBoundsCurves_7) :=
  RingHom.ext fun x => WittVector.ext fun n => by simp [WittVector.map_coeff, mvPolynomialRename_5]

private theorem wittVectorIdentity_74 {R ι : Type} [CommRing R] (n : ℕ)
    (F : MvPolynomial ι (WittVector p R)) (s t : ι → WittVector p R)
    (h : ∀ j, WittVector.truncate n (s j) = WittVector.truncate n (t j)) :
    WittVector.truncate n (MvPolynomial.eval s F) =
      WittVector.truncate n (MvPolynomial.eval t F) := by
  change WittVector.truncate n (MvPolynomial.eval₂ (RingHom.id _) s F) =
    WittVector.truncate n (MvPolynomial.eval₂ (RingHom.id _) t F)
  rw [MvPolynomial.eval₂_comp_left, MvPolynomial.eval₂_comp_left]
  congr 1
  exact funext h

theorem wittVectorEqAevalIdentity_13 (j : Fin 3) :
    WittVector.map (mvPolynomialRename_5 K).toRingHom (wittVectorMvPolynomial_3 p K j) = aevalIdentity p explicitBoundsCurves_7 K
      (explicitBoundsCurves_12 j) := by
  refine WittVector.ext fun n => ?_
  rw [WittVector.map_coeff]
  match n with
  | 0 =>
    simp only [wittVectorMvPolynomial_3, aevalIdentity, mvPolynomialRename_5, WittVector.coeff_mk]
    exact MvPolynomial.rename_X _ _
  | 1 =>
    simp only [wittVectorMvPolynomial_3, aevalIdentity, mvPolynomialRename_5, WittVector.coeff_mk]
    exact MvPolynomial.rename_X _ _
  | n + 2 => simp [wittVectorMvPolynomial_3, aevalIdentity]

theorem wittVectorIdentity_116 (G : (MvPolynomial (Fin 2) (WittVector p K))[X])
    (m0 : WittVector p K) (i : ℕ) :
    mvPolynomialRename_5 K (mvPolynomialEval_16 p K G i) = (wittVector_78 p K G m0 0).coeff i := by
  have hu : WittVector.map (mvPolynomialRename_5 K).toRingHom ∘ wittVectorMvPolynomial_3 p K =
      aevalIdentity p explicitBoundsCurves_7 K ∘ explicitBoundsCurves_12 :=
    funext wittVectorEqAevalIdentity_13
  have h : mvPolynomialRename_5 K (mvPolynomialEval_16 p K G i) = (WittVector.map (mvPolynomialRename_5 K).toRingHom
      (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (wittVectorMvPolynomial_3 p K)
        (mvPolynomialInProof_161 G))).coeff i := by
    rw [WittVector.map_coeff]
    rfl
  rw [h, MvPolynomial.eval₂_comp_left, wittVectorIdentity_157, hu, wittVector_78,
    ← MvPolynomial.eval₂_rename, mvPolynomialIdentity_549]
  rfl

theorem wittVectorEqMvPolynomial_4 (G : (MvPolynomial (Fin 2) (WittVector p K))[X])
    (m0 : WittVector p K) :
    (wittVector_78 p K G m0 1).coeff 0 = MvPolynomial.C (wittVector_23 m0) -
      (MvPolynomial.X (elimInr_32 3 0) * MvPolynomial.X (elimInr_32 0 0) + MvPolynomial.X
        (elimInr_32 4 0) * MvPolynomial.X (elimInr_32 2 0)) := by
  have hc : ∀ x : WittVector p (idealMvPowerSeries K explicitBoundsCurves_7), x.coeff 0 = WittVector.constantCoeff x :=
    fun _ => rfl
  have hr : mvPolynomialInProof_122 G m0 1 = MvPolynomial.C m0 - MvPolynomial.X 3 * MvPolynomial.X 0 -
      MvPolynomial.X 4 * MvPolynomial.X 2 := rfl
  rw [wittVector_78, hr]
  simp only [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C,
    MvPolynomial.eval₂_X]
  rw [hc]
  simp only [map_sub, map_mul]
  simp only [← hc, WittVector.map_coeff]
  rw [sub_sub]
  rfl

omit [Fact p.Prime] in
theorem mvPolynomialIdentity_198 (ζ : Fin 5 → WittVector p K) (P : mvPolynomialInProof_148 K) :
    ev K explicitBoundsCurves_7 ζ (mvPolynomialRename_5 K P) = MvPolynomial.eval (coeffInProof_23 ζ) P := by
  rw [ev, mvPolynomialRename_5, MvPolynomial.aeval_rename]
  rfl

theorem mvPolynomialEqZero_48 (G : (MvPolynomial (Fin 2) (WittVector p K))[X])
    (m0 : WittVector p K)
    (ζ : Fin 5 → WittVector p K) (hζ : MvPolynomial.eval ζ (mvPolynomialInProof_122 G m0 0) = 0) (i : ℕ)
      (hi : i < 2) :
    MvPolynomial.eval (coeffInProof_23 ζ) (mvPolynomialEval_16 p K G i) = 0 := by
  have h1 : (WittVector.map (MvPolynomial.eval (coeffInProof_23 ζ))).comp
      (WittVector.map (MvPolynomial.C : K →+* mvPolynomialInProof_148 K)) = RingHom.id (WittVector p K) :=
    RingHom.ext fun x => WittVector.ext fun n => by simp [WittVector.map_coeff]
  have e1 : MvPolynomial.eval (coeffInProof_23 ζ) (mvPolynomialEval_16 p K G i) = (MvPolynomial.eval
      (fun j => WittVector.map (MvPolynomial.eval (coeffInProof_23 ζ)) (wittVectorMvPolynomial_3 p K j))
      (mvPolynomialInProof_161 G)).coeff i := by
    rw [mvPolynomialEval_16, ← WittVector.map_coeff, MvPolynomial.eval₂_comp_left, h1]
    rfl
  have e2 : MvPolynomial.eval (ζ ∘ explicitBoundsCurves_12) (mvPolynomialInProof_161 G) = 0 := by
    rw [← MvPolynomial.eval_rename, mvPolynomialIdentity_549]
    exact hζ
  have e3Impl := wittVectorIdentity_74 2 (mvPolynomialInProof_161 G)
    (fun j => WittVector.map (MvPolynomial.eval (coeffInProof_23 ζ)) (wittVectorMvPolynomial_3 p K j))
    (ζ ∘ explicitBoundsCurves_12) fun j => TruncatedWittVector.ext fun k => by
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff]
      fin_cases k <;> simp [wittVectorMvPolynomial_3, coeffInProof_23]
  rw [e1, ← WittVector.coeff_truncate _ ⟨i, hi⟩, e3Impl, e2, WittVector.coeff_truncate]
  exact WittVector.zero_coeff _ _ _

end surjectiveEqCoeff

private theorem elimInrIdentity_18 (a p : ℕ) (hp : (p : ℝ) ≠ 0) (v : Fin 3 × Fin 2) :
    explicitBoundsCurves_3 a (explicitBoundsCurves_12 v.1) * natDegreeBound p (elimInr_32 (explicitBoundsCurves_12 v.1) v.2) =
      (explicitBoundsCurves_6 a p v : ℝ) / p := by
  obtain ⟨j, l⟩ := v
  fin_cases j <;> fin_cases l <;>
    simp [explicitBoundsCurves_3, explicitBoundsCurves_5, explicitBoundsCurves_6, explicitBoundsCurves_12, elimInr_32, natDegreeBound] <;>
    field_simp

private theorem elimInrBound_3 (a p : ℕ) (hp : (p : ℝ) ≠ 0) (ha : 1 ≤ a) (v : Fin 3 × Fin 2) :
    (1 : Fin 5 → ℝ) (explicitBoundsCurves_12 v.1) * natDegreeBound p (elimInr_32 (explicitBoundsCurves_12 v.1) v.2) ≤
      (explicitBoundsCurves_6 a p v : ℝ) / p := by
  rw [← elimInrIdentity_18 a p hp v, Pi.one_apply]
  refine mul_le_mul_of_nonneg_right ?_ (by unfold natDegreeBound; positivity)
  obtain ⟨j, l⟩ := v
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  fin_cases j <;> simp [explicitBoundsCurves_3, explicitBoundsCurves_12, ha']

theorem submoduleDepMembership_20 {a p : ℕ} [Fact p.Prime] {K : Type} [Field K] (ω : Fin 5 → ℝ)
    (hω : ∀ v : Fin 3 × Fin 2,
      ω (explicitBoundsCurves_12 v.1) * ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.natDegreeBound p (elimInr_32
        (explicitBoundsCurves_12 v.1) v.2) ≤ (explicitBoundsCurves_6 a p v : ℝ) / p)
    {e : ℕ} {P : mvPolynomialInProof_148 K} (hP : P.IsWeightedHomogeneous (explicitBoundsCurves_6 a p) e) :
    mvPolynomialRename_5 K P ∈ submoduleDep p explicitBoundsCurves_7 K ω ((e : ℝ) / p) := by
  rw [submoduleDep, MvPolynomial.mem_restrictSupport_iff]
  intro m hm
  obtain ⟨u, rfl, hu⟩ :=
    MvPolynomial.coeff_rename_ne_zero _ _ _ (MvPolynomial.mem_support_iff.mp hm)
  rw [Set.mem_ofPred_eq, asIdealEqP, finsuppIdentity_6, ← hP hu]
  simp only [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, smul_eq_mul, Nat.cast_mul,
    nsmul_eq_mul, Finset.sum_div, Function.comp_apply]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hω v) (Nat.cast_nonneg _)

theorem submoduleDepMembership_18 {a p : ℕ} [Fact p.Prime] {K : Type} [Field K] (ha : 1 ≤ a)
    {e : ℕ} {P : mvPolynomialInProof_148 K} (hP : P.IsWeightedHomogeneous (explicitBoundsCurves_6 a p) e) :
    mvPolynomialRename_5 K P ∈ submoduleDep p explicitBoundsCurves_7 K (explicitBoundsCurves_3 a) ((e : ℝ) / p) ∧
      mvPolynomialRename_5 K P ∈ submoduleDep p explicitBoundsCurves_7 K 1 ((e : ℝ) / p) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  exact ⟨submoduleDepMembership_20 _ (fun v => (elimInrIdentity_18 a p hp v).le) hP,
    submoduleDepMembership_20 _ (elimInrBound_3 a p hp ha) hP⟩

theorem grpOverEqMvPolynomial {p : ℕ} [Fact p.Prime] {K : Type} [Field K] :
    grpOver p explicitBoundsCurves_7 K (MvPolynomial.X 0) = mvPolynomialRename_5 K (MvPolynomial.X (0, 0)) ^ p := by
  rw [grpOver, MvPolynomial.aeval_X, mvPolynomialRename_5, MvPolynomial.rename_X]
  simp [aevalIdentity]
  rfl

end ExplicitBounds.CurvesImpl

