import P.PureShimuraBounds.EffectiveWitnesses.SubmoduleIsHomogeneousCondition
import P.SpecialClosureComplexity.HilbertFunctionBounds.FullEqSingle

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.NumberFieldFullCondition.B
open PureShimura ValInvImpTheory ReplaceNormAddLeOfLeTheory Matrix MvPolynomial
variable {D : Dt} {R : ℕ}
theorem natAbsLeS (B : ContainsSpecialLinearImpl R) (h : ValInvImpTheory.TotalDegreeCondition D R) : ∃ s ≤ A 3 R, ∀ p : Fin D.n × Fin D.n, (isKillingDistinct D.L ℤ p.1 p.2).natAbs ≤ s := by
  have c : ∀ i j k, |D.L.c i j k| ≤ R := fun i j k => (Int.natCast_natAbs _).symm.trans_le (by exact_mod_cast h.2 i j k)
  have s : ∀ (f : Fin D.n → ℤ) (x : ℕ), (∀ i, |f i| ≤ x) → |∑ i, f i| ≤ (D.n * x : ℕ) := fun f x p =>
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => p i).trans_eq (by simp))
  exact ⟨_, evalGtIdentity B (powIdentity_2 h.1) (evalGtIdentity B (powIdentity_2 h.1) (evalGtIdentity B (powIdentity_2 le_rfl) (powIdentity_2 le_rfl))), fun p => Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le
    (s _ _ fun a => s _ (R * R) fun b => (abs_mul _ _).trans_le
      ((mul_le_mul (c ..) (c ..) (abs_nonneg _) (by positivity)).trans_eq (by simp))))⟩
theorem natAbsBound_14 (B : ContainsSpecialLinearImpl R) (h : ValInvImpTheory.TotalDegreeCondition D R) : ∑ i, ∑ j, (isKillingDistinct D.L ℤ i j).natAbs ≤ A 5 R := by
  obtain ⟨s, a, b⟩ := natAbsLeS B h
  refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => Finset.sum_le_card_nsmul _ _ s fun j _ => b (i, j)).trans ?_
  simp only [Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  exact evalGtIdentity B (powIdentity_2 h.1) (evalGtIdentity B (powIdentity_2 h.1) a)
def subgroupZModPowBound (D : Dt) (P : memPts D.n) (c : ℝ) := valuationLePow fun h : PureShimura.LieDerivationCondition ∧ 0 < c => AdelicGaloisAction.LeAddOneMapMonoTheory.powBoundInProof_36 (D := D) h.1 P h.2
def subgroupZModPolynomialIdentity (D : Dt) (P P' : memPts D.n) (c : ℝ) := valuationLePow fun h : AdelicGaloisAction.BSImpl ∧ 0 < c => h.1 D P P' c h.2
theorem polynomialIdentity (h : MemPtsEvalGtCondition D R) : ∃ (c : ℝ) (PP : Finset (memPts D.n)), (∀ y ∈ D.X, ∃ γ ∈ D.subMembership 3, ∃ P ∈ PP, D.KillingFormToSubmoduleCondition P c (arithmeticAction γ y)) ∧
    PP.card ≤ R ∧ (∀ P ∈ PP, subgroupZModPowBound D P c R) ∧ ∃ C : ℝ, ⌈C⌉₊ ≤ R ∧ ∀ P ∈ PP, ∀ P' ∈ PP, subgroupZModPolynomialIdentity D P P' c C := by
  obtain ⟨c, PP, ⟨-, a⟩, b, h⟩ := h
  refine ⟨c, PP, a, b, fun P m U y N r o d => ?_, R, (Nat.ceil_natCast R).le, fun P m => (h P m).2⟩
  obtain ⟨v, b, h⟩ := (h P m).1 U y N r o d
  have b' : ∀ i j, |(v i j : ℝ)| ≤ (R * N ^ 2 : ℕ) := fun i j => (b i j).trans_eq (by norm_cast)
  refine ⟨AdelicGaloisAction.LeAddOneMapMonoTheory.idealBound ⟨d.1, h⟩ o fun i => Submodule.subset_span ⟨(h _).1, _, rfl, fun j => ?_⟩, v, ⟨d.1, h⟩, b'⟩
  rw [show (v *ᵥ Pi.single i 1) j = v j i by simp]
  exact_mod_cast b' j i
theorem evalLePow_3 {f : ℕ → ℕ} (a : SpecialClosureComplexity.MaxStepsIsLeTheory.HFCondition f) : ∃ c ≤ f 2, ∀ T, f T ≤ (T + 2) ^ c :=
  (powBoundInProof_273 a).imp fun _ h => ⟨h.1, fun T => by exact_mod_cast h.2 T T T.cast_nonneg (by linarith)⟩
theorem submoduleEqTop {c : ℕ → ℕ} {n b : ℕ} (h : ∀ e ≤ n, c e ≤ b) : ∃ C ≤ b, ∀ e ≤ n, ∀ x, (x + 2) ^ c e ≤ (x + 2) ^ C :=
  ⟨b, le_rfl, fun e l x => Nat.pow_le_pow_right (by omega) (h e l)⟩
theorem finrankDivLeSelfLe (D : Dt) : W.existsFderivContDiff D ≤ D.n := show Module.finrank ℝ (D.pp D.y₀) / 2 ≤ _ from
  (Nat.div_le_self _ _).trans ((Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun ℝ))
theorem zilberPinkHeightsIdentity (D : Dt) : SpecialClosureComplexity.rangeTotalDegree D ≤ (D.n + 1) * D.n := by
  refine (Finset.sum_le_card_nsmul _ _ D.n fun j m => ?_).trans_eq (by simp)
  have l := Finset.mem_range.1 m
  have h := (charpoly.univ_coeff_isHomogeneous ℚ (Fin D.n) j (D.n - j) (by rw [Fintype.card_fin]; omega)).eval₂ (n := 1) C
    (fun p => PureShimura.ad D.L (MvPolynomial (Fin D.n) ℚ) (fun i => X i) p.1 p.2) (isHomogeneous_C _) fun p => by
      rw [PureShimura.ad, Matrix.sum_apply]
      exact .sum _ _ _ fun i _ => (isHomogeneous_X ℚ i).mul (n := 0) (by
        rw [Matrix.map_apply, ← map_intCast (C : ℚ →+* MvPolynomial (Fin D.n) ℚ)]; exact isHomogeneous_C _ _)
  rw [← coe_eval₂Hom, charpoly.univ_coeff_eval₂Hom] at h
  exact h.totalDegree_le.trans (by omega)
end PureShimuraBounds.NumberFieldFullCondition.B
