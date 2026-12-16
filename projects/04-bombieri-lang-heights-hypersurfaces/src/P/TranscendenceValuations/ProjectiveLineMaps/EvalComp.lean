import Mathlib
import P.TranscendenceValuations.ProjectiveLineMaps.HcoordEach
import P.TranscendenceValuations.ProjectiveLineMaps.UnfoldMatrix

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ProjectiveLineDynamics.M
open NumberField Height Module Filter Topology

section Lift
variable {K L : Type} [Field K] [Field L]

theorem eval₂_comp (s : K →+* L) (F : MvPolynomial (Fin 2) K) (w : Fin 2 → K) :
    MvPolynomial.eval₂ s (fun i => s (w i)) F = s (MvPolynomial.eval w F) := by
  rw [MvPolynomial.eval, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_comp_left, RingHom.comp_id]
  rfl

theorem mvPolynomialIdentity_147 (s : K →+* L) (F : MvPolynomial (Fin 2) K) (w : Fin 2 → K) :
    MvPolynomial.eval (fun i => s (w i)) (F.map s) = s (MvPolynomial.eval w F) := by
  rw [MvPolynomial.eval_map, eval₂_comp]

theorem arithmeticActionIdentity_157 {de : ℕ} (s : K →+* L) (f : ProjectiveLineEndomorphism K de) (g : ProjectiveLineEndomorphism L de) (c : L)
    (hF : g.F = MvPolynomial.C c * f.F.map s) (hG : g.G = MvPolynomial.C c * f.G.map s)
    (w : Fin 2 → K) : g.arithmeticActionImpl (fun i => s (w i)) = c • fun i => s (f.arithmeticActionImpl w i) := by
  funext i
  fin_cases i <;> simp [ProjectiveLineEndomorphism.arithmeticActionImpl, hF, hG, eval₂_comp]

theorem arithmeticActionDistinct_5 (hM0Impl : ProjectiveLineDynamics.mvPolynomialInProof_2.modelInProof_2) {de : ℕ} (s : K →+* L) (f : ProjectiveLineEndomorphism K de)
    (g : ProjectiveLineEndomorphism L de) (hl : ProjectiveLineDynamics.mvPolynomialInProof_2.RedAlgebraMapMapAlgebraMapOnFunData s f g) (v : Fin 2 → K) :
    ∀ n : ℕ, ∃ c : L, c ≠ 0 ∧ g.arithmeticActionImpl^[n] (fun i => s (v i)) = c • fun i => s (f.arithmeticActionImpl^[n] v i)
  | 0 => ⟨1, one_ne_zero, by simp⟩
  | n + 1 => by
    obtain ⟨c, hc, h⟩ := arithmeticActionDistinct_5 hM0Impl s f g hl v n
    obtain ⟨a, ha, hF, hG⟩ := hl
    have hom := (hM0Impl L de g).2.2.2.2.2.2.2.2
    refine ⟨c ^ de * a, mul_ne_zero (pow_ne_zero _ hc) ha, ?_⟩
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', h, hom,
      arithmeticActionIdentity_157 s f g a hF hG, smul_smul]

theorem mvPolynomialIdentity_685 (s : K →+* L) (M : Matrix (Fin 2) (Fin 2) K) (j : Fin 2) :
    linearForm (M.map s) j = (linearForm M j).map s := by
  simp [linearForm, Matrix.map_apply]

theorem mvPolynomialIdentity_499 (s : K →+* L) (M : Matrix (Fin 2) (Fin 2) K) (a : L)
    (F : MvPolynomial (Fin 2) K) :
    MvPolynomial.bind₁ (linearForm (M.map s)) (MvPolynomial.C a * F.map s) =
      MvPolynomial.C a * (MvPolynomial.bind₁ (linearForm M) F).map s := by
  have hA : linearForm (M.map s) = fun j => (linearForm M j).map s := funext (mvPolynomialIdentity_685 s M)
  rw [map_mul, MvPolynomial.bind₁_C_right, MvPolynomial.map_bind₁, hA]

theorem mvPolynomialIdentity_660 (s : K →+* L) (u : GL (Fin 2) K) (a : L) (F G : MvPolynomial (Fin 2) K)
    (i : Fin 2) :
    conjugateForms (Matrix.GeneralLinearGroup.map s u) (MvPolynomial.C a * F.map s)
        (MvPolynomial.C a * G.map s) i =
      MvPolynomial.C a * (conjugateForms u F G i).map s := by
  have hinv : (((Matrix.GeneralLinearGroup.map s u)⁻¹ : GL (Fin 2) L) :
      Matrix (Fin 2) (Fin 2) L) = ((u⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K).map s := by
    rw [← map_inv]
    rfl
  simp only [conjugateForms, hinv]
  rw [mvPolynomialIdentity_499, mvPolynomialIdentity_499]
  simp only [map_add, map_mul, MvPolynomial.map_C, Matrix.GeneralLinearGroup.map_apply]
  ring

section NF
variable [NumberField K] [NumberField L]

theorem finrankIdentity_144 (s : K →+* L) (de : ℕ) (a : L) (ha : a ≠ 0)
    (P : Fin 2 → MvPolynomial (Fin 2) K) (Q : Fin 2 → MvPolynomial (Fin 2) L)
    (hQ : ∀ i, Q i = MvPolynomial.C a * (P i).map s) :
    (finrank ℚ K : ℝ) * formsHeight de Q = finrank ℚ L * formsHeight de P := by
  have hc : formCoeffs de Q = a • fun p => s (formCoeffs de P p) := by
    funext p
    simp [formCoeffs, hQ, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map]
  simp only [formsHeight]
  rw [hc, logHeight_smul_eq_logHeight _ ha]
  exact unfoldMatrix K L _ s _

theorem finrankIdentity_91 {de : ℕ} (s : K →+* L) (f : ProjectiveLineEndomorphism K de) (g : ProjectiveLineEndomorphism L de) (a : L) (ha : a ≠ 0)
    (hF : g.F = MvPolynomial.C a * f.F.map s) (hG : g.G = MvPolynomial.C a * f.G.map s) :
    (finrank ℚ K : ℝ) * ProjectiveLineDynamics.mvPolynomialInProof_2.logHeightLeFinrank_2 g = finrank ℚ L * ProjectiveLineDynamics.mvPolynomialInProof_2.logHeightLeFinrank_2 f := by
  have h := finrankIdentity_144 s de a ha ![f.F, f.G] ![g.F, g.G] (by
    intro i
    fin_cases i <;> simp [hF, hG])
  simp only [ProjectiveLineDynamics.mvPolynomialInProof_2.logHeightLeFinrank_2]
  rw [mul_add, mul_add, h]
  ring

theorem finrankBound_143 {de : ℕ} (s : K →+* L) (f : ProjectiveLineEndomorphism K de) (g : ProjectiveLineEndomorphism L de) (a : L) (ha : a ≠ 0)
    (hF : g.F = MvPolynomial.C a * f.F.map s) (hG : g.G = MvPolynomial.C a * f.G.map s) :
    (finrank ℚ K : ℝ) * size g ≤ finrank ℚ L * size f := by
  have addSubmonoidInProof_2 : (0 : ℝ) < finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have matrixIdentityToLieHom : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have hu : ∀ u : GL (Fin 2) K, (finrank ℚ K : ℝ) *
      formsHeight de (conjugateForms (Matrix.GeneralLinearGroup.map s u) g.F g.G) =
        finrank ℚ L * formsHeight de (conjugateForms u f.F f.G) := by
    intro u
    refine finrankIdentity_144 s de a ha _ _ fun i => ?_
    rw [hF, hG, mvPolynomialIdentity_660]
  have hbdd : BddBelow (Set.range fun u : GL (Fin 2) L => formsHeight de (conjugateForms u g.F g.G)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨u, rfl⟩
    exact logHeight_nonneg _
  have hinf : (finrank ℚ K : ℝ) * (⨅ u : GL (Fin 2) L, formsHeight de (conjugateForms u g.F g.G)) /
      finrank ℚ L ≤ ⨅ u : GL (Fin 2) K, formsHeight de (conjugateForms u f.F f.G) := by
    refine le_ciInf fun u => ?_
    rw [div_le_iff₀ matrixIdentityToLieHom]
    calc (finrank ℚ K : ℝ) * (⨅ u : GL (Fin 2) L, formsHeight de (conjugateForms u g.F g.G))
        ≤ finrank ℚ K * formsHeight de (conjugateForms (Matrix.GeneralLinearGroup.map s u) g.F g.G) :=
          mul_le_mul_of_nonneg_left (ciInf_le hbdd _) addSubmonoidInProof_2.le
      _ = finrank ℚ L * formsHeight de (conjugateForms u f.F f.G) := hu u
      _ = formsHeight de (conjugateForms u f.F f.G) * finrank ℚ L := mul_comm _ _
  rw [div_le_iff₀ matrixIdentityToLieHom] at hinf
  simp only [size]
  rw [mul_add, mul_add]
  nlinarith [hinf]

theorem finrankIdentity_80 (hM0Impl : ProjectiveLineDynamics.mvPolynomialInProof_2.modelInProof_2) (hM3 : ProjectiveLineDynamics.mvPolynomialInProof_2.M3Impl) {de : ℕ} (hde : 2 ≤ de) (s : K →+* L)
    (f : ProjectiveLineEndomorphism K de) (g : ProjectiveLineEndomorphism L de) (hl : ProjectiveLineDynamics.mvPolynomialInProof_2.RedAlgebraMapMapAlgebraMapOnFunData s f g) (v : Fin 2 → K)
    (hv0Impl : v ≠ 0) :
    (finrank ℚ K : ℝ) * ProjectiveLineDynamics.mvPolynomialInProof_2.hvImpl g (fun i => s (v i)) = finrank ℚ L * ProjectiveLineDynamics.mvPolynomialInProof_2.hvImpl f v := by
  obtain ⟨C, -, hC⟩ := hM3 de hde
  have hsvImpl : (fun i => s (v i)) ≠ 0 := by
    intro h
    apply hv0Impl
    funext i
    have hi := congrFun h i
    simp only [Pi.zero_apply] at hi
    exact s.injective (by rw [hi]; simp)
  have hEvalEqBy := ((hC L g _ hsvImpl).1).const_mul (finrank ℚ K : ℝ)
  have arithmeticSchemeSetting := ((hC K f v hv0Impl).1).const_mul (finrank ℚ L : ℝ)
  have hseq : (fun n : ℕ => (finrank ℚ K : ℝ) *
      (logHeight (g.arithmeticActionImpl^[n] (fun i => s (v i))) / (de : ℝ) ^ n)) =
      fun n : ℕ => (finrank ℚ L : ℝ) * (logHeight (f.arithmeticActionImpl^[n] v) / (de : ℝ) ^ n) := by
    funext n
    obtain ⟨c, hc, h⟩ := arithmeticActionDistinct_5 hM0Impl s f g hl v n
    rw [h, logHeight_smul_eq_logHeight _ hc, mul_div_assoc', mul_div_assoc',
      unfoldMatrix K L (Fin 2) s _]
  rw [hseq] at hEvalEqBy
  exact tendsto_nhds_unique hEvalEqBy arithmeticSchemeSetting

end NF

end Lift

theorem mvPolynomialInProof_627 (hM0Impl : ProjectiveLineDynamics.mvPolynomialInProof_2.modelInProof_2) (mvPolynomialInProof_1044 : ProjectiveLineDynamics.mvPolynomialInProof_2.M1Impl) (hM3 : ProjectiveLineDynamics.mvPolynomialInProof_2.M3Impl) : ProjectiveLineDynamics.mvPolynomialInProof_2.NumberFieldFinrankCondition_161 := by
  intro de hde K L _ _ _ _ s f g hl
  obtain ⟨a, ha, hF, hG⟩ := hl
  exact ⟨finrankIdentity_91 s f g a ha hF hG, finrankBound_143 s f g a ha hF hG, fun v hv0Impl =>
    ⟨finrankIdentity_80 hM0Impl hM3 hde s f g ⟨a, ha, hF, hG⟩ v hv0Impl, arithmeticActionDistinct_5 hM0Impl s f g ⟨a, ha, hF, hG⟩ v⟩⟩

end ProjectiveLineDynamics.M
