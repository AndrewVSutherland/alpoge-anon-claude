import P.PointedCurveHeights.CurvesDiscsAndForms.Field

noncomputable section
namespace Arithmetic.SmoothCurve.FamilyHeightBounds
open CategoryTheory AlgebraicGeometry Module NumberField CommRingCat Height MvPolynomial

namespace ArithmeticConditionCondition_12
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {P : Pair F} {n : ℕ}

theorem existsPresheafStalk {Y : Scheme.{0}} {c : Y} {E : Type} [Field E] (ev : Y.presheaf.stalk c →+* E) [IsLocalHom ev] :
    ∃ (κ : Type) (_ : Field κ) (r : Y.presheaf.stalk c →+* κ) (τ : κ →+* E) (q : Spec (.of κ) ⟶ Y), Mono q ∧ q default = c ∧
      τ.comp r = ev ∧ q = Spec.map (ofHom r) ≫ Y.fromSpecStalk c ∧ ∀ (R : Type) [Field R] (i : R →+* κ) Q,
        Spec.map (ofHom i) ≫ Q = q → Function.Surjective i :=
  ⟨Y.residueField c, inferInstance, (Y.residue c).hom, IsLocalRing.ResidueField.lift ev, Y.fromSpecResidueField c,
    inferInstanceAs (Mono (Y.fromSpecResidueField c)), Y.fromSpecResidueField_apply c _,
    IsLocalRing.ResidueField.lift_comp_residue ev, rfl, fun _ _ => gEqInl⟩

omit [NumberField F] in
theorem existsFieldFunctionField (ext : MilnorWood.CoversAndRothBounds.NumberFieldLogHeightCondition_7) {κ L : Type} [Field κ] [NumberField κ] [Field L] [NumberField L]
    [Algebra F κ] [FiniteDimensional F κ] (τ : κ →ₐ[F] E) (χ : κ →+* L) (a : κ) :
    logHeight₁ (τ a) ≤ finrank F E * logHeight₁ (χ a) := by
  let := τ.toRingHom.toAlgebra
  let := χ.toAlgebra
  have : IsScalarTower F κ E := .of_algebraMap_eq' τ.comp_algebraMap.symm
  exact (logHeightEqFinrank_9 ext E a).trans_le (mul_le_mul (Nat.cast_le.2 ((Nat.le_mul_of_pos_left _ finrank_pos).trans_eq
    (finrank_mul_finrank F κ E))) (.trans_eq (le_mul_of_one_le_left (zero_le_logHeight₁ _) (Nat.one_le_cast.2 finrank_pos))
      (logHeightEqFinrank_9 ext L a).symm) (zero_le_logHeight₁ _) (Nat.cast_nonneg _))

omit [NumberField F] in
theorem evalEqZero_6 {R K L : Type} [CommRing R] [CommRing K] [CommRing L] [Algebra F R] [Algebra F K] [Algebra F L]
    (u : R →ₐ[F] K) (inj : Function.Injective u) (v : R →ₐ[F] L) {G : MvPolynomial (Fin 2) F} {s : Fin 2 → R}
    (h : aeval (fun i => u (s i)) G = 0) : aeval (fun i => v (s i)) G = 0 := by
  rw [← comp_aeval_apply, inj ((comp_aeval_apply s u G).trans (h.trans (map_zero u).symm)), map_zero]

theorem detLogIff (Γ : NodalFamilyLemmas.PowersChainRestrictData) (σ : P.Split E n) {w : σ.C.X} (m : σ.p w ∈ insert P.x.valuationLtOne_4 (P.Δ : Set P.C.X)) :
    ∃ j, ((Fin.cons σ.x σ.y : Fin (n + 1) → σ.C.Point) j).valuationLtOne_4 = w := by
  rcases m with m | m
  · obtain ⟨-, e, f, -⟩ := (Γ.arithmeticSmoothCurve F E P.C).2 _ _ σ.change
    have k (t) (h : σ.p t = P.x.valuationLtOne_4) : t = (e P.x).valuationLtOne_4 := (f P.x).le h
    exact ⟨0, (k _ σ.point).trans (k _ m).symm⟩
  · obtain ⟨i, k⟩ := (Set.ext_iff.1 σ.divisor w).1 m
    exact ⟨i.succ, k⟩

theorem finrankEqLogHeight (Γ : NodalFamilyLemmas.PowersChainRestrictData) (idealSpan : NodalFamilyLemmas.SmoothCurveSpecCondition) (σ : P.Split E n) {S} (good : P.PrimeIsDedekindDomainCondition S) {c : P.C.X}
    (m : c ∈ insert P.x.valuationLtOne_4 (P.Δ : Set P.C.X)) (ev : P.C.X.presheaf.stalk c →+* E) [IsLocalHom ev]
    (const : ∀ a s, algebraMap _ P.C.field s = algebraMap F _ a → ev s = algebraMap F E a)
    {G : MvPolynomial (Fin 2) F} {s : Fin 2 → P.C.X.presheaf.stalk c}
    (h : aeval (fun i => algebraMap _ P.C.field (s i)) G = 0) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L) (a : Fin 2 → L), finrank F L ≤ (n + 1).factorial ∧
      Real.log |(discr L : ℝ)| ≤ finrank F L * (Real.log |(discr F : ℝ)| + ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) +
        finrank ℚ F * Real.log (finrank F L)) ∧ aeval a G = 0 ∧ logHeight₁ (ev (s 0)) ≤ finrank F E * logHeight₁ (a 0) := by
  obtain ⟨j, hj, base⟩ := aevalEqZero_7 idealSpan c
  obtain ⟨κ, _, r, τ, q, _, qc, rfl, fac, min⟩ := existsPresheafStalk ev
  let := j.toAlgebra
  let := (r.comp j).toAlgebra
  let r' : P.C.X.presheaf.stalk c →ₐ[F] κ := ⟨r, fun _ => rfl⟩
  let τ' : κ →ₐ[F] E := ⟨τ, fun a => const a (j a) (hj a)⟩
  have : FiniteDimensional F κ := .of_injective τ'.toLinearMap τ.injective
  replace base : q ≫ P.C.hom = Spec.map (ofHom (algebraMap F κ)) := by
    rw [fac, Category.assoc, base]
    exact (Spec.map_comp (ofHom j) (ofHom r)).symm
  obtain ⟨L, i₁, i₂, i₃, χ, deg, small⟩ := field (κ := κ) Γ.dimensionInProof_96 S fun l o => order base (fun R Q e => eq_top_iff.2
    fun x _ => (min R (algebraMap R κ) Q e x).elim fun y k => Set.mem_of_eq_of_mem k.symm y.2) (Set.mem_of_eq_of_mem qc m) (good l o)
  have d := transcendentalEqFinrank base σ.change _ fun w e => detLogIff Γ σ (Set.mem_of_eq_of_mem (e.trans qc) m)
  have : NumberField κ := .of_module_finite F κ
  refine ⟨L, i₁, i₂, i₃, fun i => χ.comp r' (s i), deg.trans (Nat.factorial_le d), small, ?_,
    existsFieldFunctionField Γ.restrictInProof_7 τ' χ.toRingHom (r (s 0))⟩
  let u : P.C.X.presheaf.stalk c →ₐ[F] P.C.field := ⟨algebraMap _ _, hj⟩
  exact evalEqZero_6 u (IsFractionRing.injective (P.C.X.presheaf.stalk c) P.C.field) (χ.comp r') h

end ArithmeticConditionCondition_12
open ArithmeticConditionCondition_12

theorem pointsFactorial (Γ : NodalFamilyLemmas.PowersChainRestrictData) (St : NodalFamilyLemmas.BirationalData) : ArithmeticConditionCondition_12 := by
  intro g n hg ackGt_2 points d
  have hStalk := St.restrictInProof_8 Γ
  have hStalk_2 := St.restrictInProof_11 Γ hStalk
  obtain ⟨N, A, ackGt_2⟩ := ackGt_2 d
  obtain ⟨M, hM⟩ : ∃ M, (n + 1).factorial = M := ⟨_, rfl⟩
  obtain ⟨B, points⟩ := points (d * M) N
  refine ⟨N, 2 * |A| + d * N + |B| * (M * |A| + M * (1 + d * M) + 1), fun F E _ _ _ _ _ P σ S hd gen good => ?_⟩
  obtain ⟨z, G, pl, vanishingIdealEqIdeal, ht⟩ := ackGt_2 F P.C S hd gen fun l o =>
    let ⟨Y, _, t, i, _, a, b, c, _⟩ := good l o
    ⟨Y, t, i, a, b, c⟩
  have rangeIdentity_3 := (Γ.words' F P.C).1
  obtain ⟨z, G, pl, vanishingIdealEqIdeal, tr, e⟩ := swap pl vanishingIdealEqIdeal ((St.restrictInProof_27 Γ _ _ N z G).1 pl ⟨rangeIdentity_3.1.imp fun _ h => h.1⟩)
  rw [← e] at ht
  have s0 : 0 ≤ ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) := Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _
  have d0 (K : Type) [Field K] [NumberField K] : 0 ≤ Real.log |(discr K : ℝ)| := by
    rw [Real.log_abs]; exact Real.log_intCast_nonneg _
  obtain ⟨x, hx⟩ : ∃ x, x = ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) + Real.log |(discr F : ℝ)| + 1 := ⟨_, rfl⟩
  have valuationLePow (a : ℝ) : bound S a a a = a * x := by rw [bound, hx]; ring
  have x1 : 1 ≤ x := by linarith [d0 F]
  rw [valuationLePow] at ht ⊢
  replace ht := ht.trans (mul_le_mul_of_nonneg_right (le_abs_self A) (by positivity))
  have h0 : 0 ≤ supportLogHeight G := Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _
  have p1 : 0 ≤ |B| * (M * |A| + M * (1 + d * M) + 1) * x := by positivity
  have p2 : (d : ℝ) * N ≤ d * N * x := le_mul_of_one_le_right (by positivity) x1
  have p3Impl : (0 : ℝ) ≤ d * N := by positivity
  obtain ⟨i, isIntegrallyClosedMvPolynomial, top, loc⟩ := Γ.fieldInProof_2 F E P.C σ.C σ.p σ.change
  obtain ⟨inrAevalIff, lamGt_3⟩ := algebraMapTranscendental isIntegrallyClosedMvPolynomial top pl tr
  obtain ⟨w, hw⟩ := (Γ.words' E σ.C).2.2.2
  refine ⟨E, σ.C.field, _, ‹_›, _, _, _, .id _, _, _, fun _ => rfl, by simp, inrAevalIff, lamGt_3, ?_, fun y hy => ?_⟩ <;>
    rw [finrank_self, Nat.cast_one, one_mul]
  · rw [algebraMapEqFinrank Γ.restrictInProof_7]
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have mem (f) : f ∈ (w y).1 ↔ f ∈ localRing y.valuationLtOne_4 := SetLike.ext_iff.1 (hw y) f
  obtain ⟨ρ, _, rc, val⟩ := valueImpl (w y)
  refine ⟨(w y).1, mem, or_iff_not_imp_left.2 fun a => ⟨ρ ⟨_, not_not.1 a⟩, val ⟨_, _⟩, ?_⟩⟩
  by_cases b : i (z 1) ∈ (w y).1
  swap
  · refine (valuationEqOne_2 (St.restrictInProof_28 Γ) inrAevalIff (w y) rc _ b).trans ?_
    rw [algebraMapEqFinrank Γ.restrictInProof_7, ← finrank_mul_finrank ℚ F E, Nat.cast_mul, mul_left_comm, mul_comm (finrank ℚ F : ℝ),
      mul_assoc, ← mul_add]
    have := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 hd) N.cast_nonneg
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  choose s hs using fun k => (loc _ _).1.1 ((mem (i (z k))).1 (Fin.forall_fin_two (p := fun k => i (z k) ∈ (w y).1).2
    ⟨not_not.1 a, b⟩ k))
  obtain rfl := funext hs
  let u : P.C.X.presheaf.stalk (σ.p y.valuationLtOne_4) →+* (w y).1 := (i.comp (algebraMap _ _)).codRestrict _ fun t =>
    (mem _).2 ((loc _ _).1.2 ⟨t, rfl⟩)
  have : IsLocalHom u := ⟨fun t k => by
    obtain ⟨t', k⟩ := k.exists_right_inv
    replace k : i (algebraMap _ _ t) * t' = 1 := congrArg Subtype.val k
    obtain ⟨v, hvImpl⟩ := (loc y.valuationLtOne_4 (algebraMap _ P.C.field t)⁻¹).1.1 ((mem _).1 (by
      rw [map_inv₀, ← eq_inv_of_mul_eq_one_right k]; exact t'.2))
    exact .of_mul_eq_one v (IsFractionRing.injective _ P.C.field (by
      rw [map_mul, hvImpl, map_one, mul_inv_cancel₀ fun o => left_ne_zero_of_mul_eq_one k (by rw [o, map_zero])]))⟩
  obtain ⟨L, _, _, _, α, deg, small, on, le⟩ := finrankEqLogHeight Γ (St.restrictInProof_10 Γ hStalk hStalk_2) σ good
    (hy.imp (fun k => k ▸ σ.point) fun ⟨j, k⟩ =>
    σ.divisor.ge ⟨j, congrArg _ k⟩) (ρ.comp u) (fun a t k => (congrArg ρ (Subtype.ext ((congrArg i k).trans (isIntegrallyClosedMvPolynomial a)))).trans
      (rc _)) pl.2.2.1
  refine le.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  let τ : L →+* AlgebraicClosure ℚ := (IsAlgClosed.lift : L →ₐ[ℚ] _).toRingHom
  let := (τ.comp (algebraMap F L)).toAlgebra
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.isAlgebraic ℚ
  have : Algebra.IsAlgebraic F (AlgebraicClosure ℚ) := .tower_top (K := ℚ) F
  obtain ⟨⟨D, p, ch⟩, k⟩ := Γ.arithmeticSmoothCurve F (AlgebraicClosure ℚ) P.C
  obtain ⟨i', hTopField, top', -⟩ := Γ.fieldInProof_2 F _ P.C D p ch
  obtain ⟨hTopInProof_56, hTopInProof_54⟩ := algebraMapTranscendental hTopField top' pl tr
  have := Γ.dimensionInProof_24 F _ rangeIdentity_3.1 rangeIdentity_3 (AlgebraicClosure ℚ)
  rw [hM] at deg
  have key := points L τ (G.map (algebraMap F L)) D _ α ((finrank_mul_finrank ℚ F L).ge.trans (Nat.mul_le_mul hd deg))
    (by rw [(k D p ch).1, gen]; exact hg) (by rw [map_map]; exact hTopInProof_56)
    (by rw [map_map]; exact irreducibleAlgebraMap_2 _ vanishingIdealEqIdeal pl.2.2.1 tr) hTopInProof_54 (by rw [MvPolynomial.eval_map]; exact on) 0
  rw [algebraMapEqFinrank Γ.restrictInProof_7] at key
  have m1 : (finrank F L : ℝ) ≤ M := Nat.cast_le.2 deg
  have l1 : finrank ℚ F * Real.log (finrank F L) ≤ d * M * x := (mul_le_mul (Nat.cast_le.2 hd)
    ((Real.log_le_self (Nat.cast_nonneg _)).trans m1) (Real.log_natCast_nonneg _) d.cast_nonneg).trans
      (le_mul_of_one_le_right (by positivity) x1)
  have l2Impl := small.trans ((mul_le_mul_of_nonneg_left (show _ ≤ (1 + d * M) * x by linarith) (Nat.cast_nonneg _)).trans
    (mul_le_mul_of_nonneg_right m1 (by positivity)))
  have expLeNorm := mul_le_mul m1 ht h0 M.cast_nonneg
  have := d0 L
  have := key.trans (mul_le_mul (le_abs_self B) (show _ ≤ (M * |A| + M * (1 + d * M) + 1) * x by linarith)
    (by positivity) (abs_nonneg B))
  linarith

end Arithmetic.SmoothCurve.FamilyHeightBounds
