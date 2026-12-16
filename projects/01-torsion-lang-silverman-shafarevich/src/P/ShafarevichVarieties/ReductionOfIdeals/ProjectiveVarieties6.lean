import P.ShafarevichVarieties.ReductionOfIdeals.ComponentsSummandData

set_option autoImplicit false
noncomputable section
open MvPolynomial SmoothHypersurfaces

namespace ProjectiveVarieties.D.LieSubmoduleCondition
variable {s N n d a b : ℕ} {K Ω : Type} [Field K] [CharZero K] [Field Ω] [CharZero Ω]
theorem memSupportIffCoeffSum {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (x : elimInr_3 s N d → A) : map f (elimInrMonomial x) = elimInrMonomial fun α => f (x α) := by
  simp only [elimInrMonomial, map_sum, map_monomial]
theorem aevalEqSupport {ι : Type} (f : K →+* Ω) (y : ι → K) (P : MvPolynomial ι ℚ) : aeval (fun i => f (y i)) P = f (aeval y P) := (comp_aeval_apply y f.toRatAlgHom P).symm
attribute [local irreducible] elimInr_3 aevalInProof elimInrMonomial

theorem existsMvPolynomialAeval (constantCoeffEqAdd : AevalCondition_4) (gg : IsDomainCharZeroCondition) (x : elimInr_3 s N d → K) (top : IntermediateField.adjoin ℚ (Set.range x) = ⊤) (valuationIdentity_7 : ¬ ArithmeticActionMvPolynomial n d a b (elimInrMonomial x)) :
    ∃ u : MvPolynomial (elimInr_3 s N d) ℚ, aeval x u ≠ 0 ∧ ∀ y : elimInr_3 s N d → Ω, InjInjectivePadicValNatData x y → aeval y u ≠ 0 → ¬ ArithmeticActionMvPolynomial n d a b (elimInrMonomial y) := by
  let f : MvPolynomial (elimInr_3 s N d) ℚ →+* K := (aeval x : MvPolynomial (elimInr_3 s N d) ℚ →ₐ[ℚ] K).toRingHom
  letI : Algebra (MvPolynomial (elimInr_3 s N d) ℚ ⧸ RingHom.ker f) K := (RingHom.kerLift f).toAlgebra
  have am : ∀ P, algebraMap (MvPolynomial (elimInr_3 s N d) ℚ ⧸ RingHom.ker f) K (Ideal.Quotient.mk _ P) = aeval x P := fun P => RingHom.kerLift_mk f P
  haveI := RingHom.ker_isPrime f
  haveI : CharZero (MvPolynomial (elimInr_3 s N d) ℚ ⧸ RingHom.ker f) := RingHom.charZero (RingHom.kerLift f)
  haveI : FaithfulSMul (MvPolynomial (elimInr_3 s N d) ℚ ⧸ RingHom.ker f) K :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.kerLift_injective f)
  haveI : IsFractionRing (MvPolynomial (elimInr_3 s N d) ℚ ⧸ RingHom.ker f) K := IsFractionRing.of_field _ _ fun z => by
    obtain ⟨p, q, e⟩ := (IntermediateField.mem_adjoin_range_iff ℚ x z).1 (top.ge trivial)
    exact ⟨Ideal.Quotient.mk _ p, Ideal.Quotient.mk _ q, by rw [am, am, e]⟩
  obtain ⟨u, u0, hu⟩ := gg s N n d a b (MvPolynomial (elimInr_3 s N d) ℚ ⧸ RingHom.ker f) K (elimInrMonomial fun α => Ideal.Quotient.mk _ (X α))
    ((constantCoeffEqAdd s N _ 0).2.2.2.2.1 d _).1
  obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective u
  refine ⟨u, fun z => u0 (Ideal.Quotient.eq_zero_iff_mem.2 z), fun y h ne p => valuationIdentity_7 ?_⟩
  have r := hu Ω (Ideal.Quotient.lift _ (aeval y : MvPolynomial (elimInr_3 s N d) ℚ →ₐ[ℚ] Ω).toRingHom fun P m => h P m) ne (by
    rw [memSupportIffCoeffSum]
    exact (congrArg (fun t => ArithmeticActionMvPolynomial n d a b (elimInrMonomial t)) (funext fun α => aeval_X (R := ℚ) y α)).mpr p)
  rw [memSupportIffCoeffSum] at r
  exact (congrArg (fun t => ArithmeticActionMvPolynomial n d a b (elimInrMonomial t)) (funext fun α => (am _).trans (aeval_X x α))).mp r

theorem sMemEval [IsAlgClosed Ω] (o : SmoothHypersurfacesBGtSummandData) (loc : CharZeroMvPolynomialCondition_22) (fixedFieldMemIcc : CharZeroAdjoinCondition_3) (act : MvPolynomialCharZeroCondition_3) (fib : CharZeroAlgebraicClosureCondition_6) (a0 : 0 < a) (finsuppAntidiagIffDegree : CharZeroMvPolynomialCondition_13 a b) (f : K →+* Ω) (T : Finset K)
    (fg : (⊤ : IntermediateField ℚ K).FG) : ∃ c : Finset (LieSubmoduleSubmoduleCondition_2 s N Ω), ∀ F : LieSubmoduleSubmoduleCondition_2 s N K, ValuationSubringAevalCondition_4 n d a b T F → ∃ h : GL (Fin N) Ω, aevalInProof h.val (map f F) ∈ c := by
  classical
  obtain ⟨t, ψ, A, ia, hA⟩ := act s N (N - (n + 1)) d
  obtain ⟨q, q0, full⟩ := o.stabInProof_7 s N d
  obtain ⟨c, hc⟩ := fixedFieldMemIcc _ _ K t A ψ _ (insert (q : K)⁻¹ T) ia fg (LieSubmoduleSubmoduleCondition_2 s N Ω) (fun y => ArithmeticActionMvPolynomial n d a b (elimInrMonomial y))
    (fun y z => ∃ h : GL (Fin N) Ω, aevalInProof h.val (elimInrMonomial fun α => f (y α)) = z) fun E _ _ x top => (em (ArithmeticActionMvPolynomial n d a b (elimInrMonomial x))).symm.imp (existsMvPolynomialAeval o.aevalInProof o.globalInProof_9 x top) fun aMemIntermediateField => by
      obtain ⟨p, τ, g, primrecGtUnpair_2, low⟩ := finsuppAntidiagIffDegree s N n d t E x ψ top aMemIntermediateField fun O => ((hA E x).1 O).1
      refine ⟨p, τ, loc E _ t p x ψ τ top primrecGtUnpair_2, fun u₀ w hw => (fib s N d p E x τ g u₀ w top hw low).imp fun u hu => ⟨hu.1, fun v => ?_⟩⟩
      refine (hu.2 Ω fun i => f (v i)).imp fun c hc y sp ne _ hvImpl => ?_
      obtain ⟨h, m⟩ := hc (fun α => f (y α)) (fun P z => by rw [aevalEqSupport, sp P z, map_zero]) (by rw [aevalEqSupport]; exact (map_ne_zero f).2 ne) fun i => by rw [aevalEqSupport, aevalEqSupport, hvImpl, map_div₀]
      exact ⟨_, m, h, rfl⟩
  refine ⟨c, fun F ⟨aMemIntermediateField, primeInProof⟩ => ?_⟩
  have ge : ∀ (u : Kˣ) (g : GL (Fin N) K), ArithmeticActionMvPolynomial n d a b (C (u : K) * aevalInProof g.val F) := fun u g =>
    (((o.globalInProof s N n d a b K _).1 (((o.globalInProof s N n d a b K F).1 aMemIntermediateField).1 g).1).2.1 u).1
  have mv : ∀ (u v : K) g h, C v * aevalInProof h (C u * aevalInProof g F) = C (v * u) * aevalInProof (g * h) F := fun u v g h => by
    rw [(o.aevalInProof s N K _).2.2.1, (o.aevalInProof s N K F).2.1, map_mul, mul_assoc]
  obtain ⟨y, ⟨u, g, e⟩, z, m, h, rfl⟩ := hc {y | ∃ (u : Kˣ) (g : GL (Fin N) K), elimInrMonomial y = C (u : K) * aevalInProof g.val F} ⟨fun y ⟨u, g, e⟩ => ⟨fun γ ⟨⟨G, g1, _⟩, V, v1, _⟩ => by
      have v0 : γ (.inr (0, 0)) ≠ 0 := left_ne_zero_of_mul_eq_one (((Matrix.mul_apply.trans (Fin.sum_univ_one _)).symm.trans (congrFun (congrFun v1 0) 0)).trans (Matrix.one_apply_eq 0))
      obtain ⟨w, hw⟩ := (IsUnit.of_mul_eq_one _ g1).map (Rat.castHom K).mapMatrix
      refine ⟨Units.mk0 _ (Rat.cast_ne_zero.2 v0) * u, g * w, ((hA K y).2 _).trans ?_⟩
      rw [e, mv, Units.val_mul g, hw]
      rfl, fun y' ⟨u', g', e'⟩ => ⟨Sum.elim (fun i => (g⁻¹ * g').val i.1 i.2) fun _ => (u' * u⁻¹ : Kˣ), funext fun α => by
      have w : elimInrMonomial (matrixEqExp A (Sum.elim (fun i => (g⁻¹ * g').val i.1 i.2) fun _ => ((u' * u⁻¹ : Kˣ) : K)) y) = C ((u' * u⁻¹ : Kˣ) : K) * aevalInProof (g⁻¹ * g').val (elimInrMonomial y) := (hA K y).2 _
      rw [e, mv, ← Units.val_mul, ← Units.val_mul, inv_mul_cancel_right, mul_inv_cancel_left, ← e'] at w
      exact (((o.aevalInProof s N K F).2.2.2.2.1 d _).2 α).symm.trans ((congrArg (fun G : LieSubmoduleSubmoduleCondition_2 s N K => G.coeff α.1) w.symm).trans (((o.aevalInProof s N K F).2.2.2.2.1 d _).2 α))⟩⟩, fun O hO => by
      obtain ⟨u, g, w⟩ := primeInProof O fun t m => hO t (Finset.mem_insert_of_mem m)
      have e := ((o.aevalInProof s N K _).2.2.2.1 d (ge u g).valueEqZero_17).2.2.2
      have v := (O.valuation_le_one_iff _).2 (hO _ (Finset.mem_insert_self _ _))
      rw [map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 (Nat.cast_ne_zero.2 q0.ne'))] at v
      refine ⟨_, ⟨u, g, e⟩, ((hA K _).1 O).2 ?_⟩
      rw [e]
      exact full n a b K O _ a0 (le_antisymm ((O.valuation_le_one_iff _).2 (natCast_mem O q)) v) (ge u g) w⟩ fun y ⟨u, g, e⟩ => (congrArg (ArithmeticActionMvPolynomial n d a b) e).mpr (ge u g)
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (f u) (mul_pos s.succ_pos aMemIntermediateField.pos)
  have tendstoGtAtTop : r ≠ 0 := fun z => (map_ne_zero f).2 u.ne_zero (by rw [← hr, z, zero_pow (mul_pos s.succ_pos aMemIntermediateField.pos).ne'])
  obtain ⟨w, hw⟩ : IsUnit (r • g.val.map f) := by
    rw [Algebra.smul_def]
    exact (tendstoGtAtTop.isUnit.map _).mul (g.isUnit.map f.mapMatrix)
  have k := (o.aevalInProof s N K F).2.2.2.2.2.1 Ω f
  refine ⟨w * h, ?_⟩
  rwa [Units.val_mul, ← (o.aevalInProof s N Ω _).2.1, hw, ((o.aevalInProof s N Ω _).2.2.2.1 d (k.2.2.2.2 d aMemIntermediateField.valueEqZero_17)).2.1, hr, ← k.1, ← map_C f, ← map_mul, ← e, memSupportIffCoeffSum]
end ProjectiveVarieties.D.LieSubmoduleCondition

theorem ProjectiveVarieties.D.projectiveVarieties_43 : ProjectiveVarieties.D.SmoothHypersurfacesBGtSummandData → ProjectiveVarieties.D.CharZeroMvPolynomialCondition_22 → ProjectiveVarieties.D.CharZeroAdjoinCondition_3 → ProjectiveVarieties.D.MvPolynomialCharZeroCondition_3 → ProjectiveVarieties.D.CharZeroAlgebraicClosureCondition_6 → ProjectiveVarieties.D.CharZeroIntermediateFieldCondition_27 :=
  fun o loc fixedFieldMemIcc act fib _ _ a0 finsuppAntidiagIffDegree _ _ _ _ K _ _ T fg => ProjectiveVarieties.D.LieSubmoduleCondition.sMemEval o loc fixedFieldMemIcc act fib a0 finsuppAntidiagIffDegree (algebraMap K (AlgebraicClosure K)) T fg
