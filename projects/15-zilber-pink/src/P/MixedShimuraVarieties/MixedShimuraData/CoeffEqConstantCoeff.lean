import P.MixedShimuraVarieties.MixedShimuraData.ArithmeticAction
import P.MixedShimuraVarieties.MixedShimuraData.ToRowsPosSemidef

set_option autoImplicit false
noncomputable section
namespace MixedShimura.SiegelModel
open Matrix Complex PureShimura
open SiegelModularVarieties (matrixSymplecticGroup Pt submoduleAddSubmonoid derivationInProof matrixInProof_36 matrixInProof_37 SubringIsHomogeneousOneData arithmeticActionImpl den)
open OptimalSubvarieties (detEqUniv ssImpl rankLeMinpoly low analyticAtIdentity distBound_6 LieIntegralBoundCondition)
open OptimalSubvarieties.JacobiForms
variable {g r M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (SiegelModularVarieties.toLexInProof g M))}

theorem denIdentity_16 (H : LstSubgroupCondition) {γ : submoduleAddSubmonoid (g + r)} (a : OptimalSubvarieties.baseVarInProof γ) {T : Pt (g + r)} (t : T ∈ detEqUniv g r) :
    atTopElim T = ‖(den γ.1 T).det‖ ^ 2 * atTopElim (arithmeticActionImpl γ.1 T) := by
  refine detIdentity_46 t.1 (H.aevalMemO a t).1 (by ext; simp) ?_ (fun j => funext fun k => ?_) (fromRowsEqOne (H.matrixNeZero_3 a t))
  · have := congrArg (Int.castRingHom ℂ).mapMatrix (SymplecticGroup.mem_iff'.1 γ.2)
    rw [map_mul, map_mul] at this
    simp only [RingHom.mapMatrix_apply, Matrix.map_J] at this
    exact this
  · have := congrArg (Int.cast : ℤ → ℂ) (congrFun (a j) k)
    simpa [low, Pi.single_apply, apply_ite (Int.cast : ℤ → ℂ)] using this
theorem spanBoundNonneg (H : LstSubgroupCondition) (G : OptimalSubvarieties.ValuationCondition g M c 𝒯) {f : Pt (g + r) → ℂ} {m : OptimalSubvarieties.subalgebraInProof_3 r ℚ} {e : ℕ} {K : ℝ} (K0 : 0 ≤ K)
    (h : ∀ T ∈ detEqUniv g r, ‖f T‖ ^ 2 * atTopElim T ^ e ≤ K * ‖charPIsLocalRing m (ssImpl T)‖ ^ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T ∈ detEqUniv g r, ‖f T‖ ≤ C * ‖SiegelModularVarieties.spanBound M (rankLeMinpoly T)‖ ^ (2 * e) * ‖charPIsLocalRing m (ssImpl T)‖ := by
  have c0 := G.red.1
  refine cBound_13 H G (C := √(K / ((c ^ 2) ^ g) ^ e)) (Real.sqrt_nonneg _) fun γ a T t => ?_
  have x := h _ (H.aevalMemO a t.1)
  rw [normEqExp_5, H.addIdentity_165 a t.1, ← normEqExp_5] at x
  have y : ((c ^ 2) ^ g) ^ e ≤ atTopElim T ^ e := pow_le_pow_left₀ (by positivity) (detBound_5 c0 t.2.1) e
  rw [denIdentity_16 H a t.1, mul_pow, ← pow_mul ‖_‖] at y
  rw [mul_pow, Real.sq_sqrt (by positivity), div_mul_eq_mul_div, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  calc _ ≤ ‖f (arithmeticActionImpl γ.1 T)‖ ^ 2 * (‖(den γ.1 T).det‖ ^ (2 * e) * atTopElim (arithmeticActionImpl γ.1 T) ^ e) := mul_le_mul_of_nonneg_left y (by positivity)
    _ = ‖(den γ.1 T).det‖ ^ (2 * e) * (‖f (arithmeticActionImpl γ.1 T)‖ ^ 2 * atTopElim (arithmeticActionImpl γ.1 T) ^ e) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left x (by positivity)

theorem coeffEqConstantCoeff (H : LstSubgroupCondition) (sizeInProof : LieIntegralBoundCondition) (st : SiegelModularVarieties.SubgroupOverCondition) (b1Impl : OptimalSubvarieties.B1Impl) (hb : OptimalSubvarieties.MBImpl) (subringInProof_18 : OptimalSubvarieties.ValuationConditionDifferentiableOn) (toAffinePoint : PrimeMatrixCondition) (tr : ValuationSubringMvPolynomial_6) (fr : MatrixIsHomogeneousCondition) : MvPolynomialAlgebraicNumbers := by
  rintro n g r 𝔲 D ρ T₀ μ₀ P h₀ M c 𝒯 Γ G im F ⟨k, s, f, hf, hF⟩
  have submoduleInProof_8 := hb g r M c 𝒯 G
  obtain ⟨-, B, t, dBImpl, -, hB⟩ := fr n g r 𝔲 D ρ T₀ μ₀ P h₀
  obtain ⟨t1, t2, -⟩ := tr n g r 𝔲 D ρ T₀ μ₀ P h₀
  have law : ∀ T μ p (a : FlipCondition n ℂ) T', ComplexStructureMatchesParam ρ T μ → AdImpl ρ ℂ p a → ComplexStructureMatchesParam ρ T' (a *ᵥ μ) → ∃ (d : Pt (g + r)) (z : ℂ),
      p * matrixInProof_37 T = matrixInProof_37 T' * d ∧ (d = 1 → z = 1) ∧ z ^ 2 = d.det ^ (2 * (g + r + 1)) ∧
        ∀ χ ∈ s, f χ (aᵀ * Matrix.of (B T')) = z ^ k * f χ (B T) := fun T μ p a T' h A h' => by
    obtain ⟨d, y, d1, d2, d3, mulLePow, valuationIdentity_8⟩ := (hB T μ h).2.2 p a T' A h'
    have y0Impl : y.det ≠ 0 := fun o => pow_ne_zero _ d2 (by rw [← mulLePow, o, zero_pow two_ne_zero])
    refine ⟨d, y.det, d1, fun o => by rw [d3 o, det_one], mulLePow, fun χ m => ?_⟩
    have := (hf χ m).1.wt μ _ (hB T μ h).1 y⁻¹ (by rw [det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero y0Impl)
    rw [← valuationIdentity_8, mul_nonsing_inv_cancel_right _ _ (Ne.isUnit y0Impl), det_nonsing_inv, Ring.inverse_eq_inv'] at this
    rw [← this, mul_left_comm, ← mul_pow, mul_inv_cancel₀ y0Impl, one_pow, mul_one]
  have valuationSubringInProof_3 : ∀ χ ∈ s, ∃ m, valuationSubringInProof_5 M (2 * ((g + r + 1) * k)) m fun T => f χ (B T) := fun χ x => by
    obtain ⟨m, e⟩ := P.comapDistinct toAffinePoint H.m1 χ
    have ixImpl : ∀ T ∈ detEqUniv g r, ∀ S : Pt r, S.IsSymm → f χ (B (T + distBound_6 g S)) = charPIsLocalRing m S * f χ (B T) := fun T u S y => by
      obtain ⟨μ, h⟩ := P.existsRelativeInequalityAt_3 sizeInProof u
      obtain ⟨v, v2, q⟩ := P.expBound_7 toAffinePoint y
      obtain ⟨A, w⟩ := P.arithmeticActionIdentity_3 toAffinePoint H.m1 H.maxLeMaxRightMap H.modelInProof y q
      obtain ⟨d, z, d1, d2, -, d3⟩ := law T μ _ _ _ h A (w T μ h)
      have := ((hf χ x).1.index v v2 _ _ (hB _ _ (w T μ h)).1).symm.trans (d3 χ x)
      rw [d2 (by rw [dEqToBlocks d1, subringEqFromBlocks, ← fromBlocks_one, fromBlocks_add]; simp), one_pow, one_mul] at this
      rw [← this, ← mul_assoc, charPIsLocalRing, e S v y q, one_mul]
    obtain ⟨C, hC⟩ := (hf χ x).1.bdd μ₀ _ (hB _ _ h₀).1
    have q0 : 0 ≤ atTopElim T₀ := h₀.1.2.2.det_pos.le
    refine ⟨m, (hf χ x).1.holo.differentiableOn.comp dBImpl.differentiableOn fun T u => (P.existsRelativeInequalityAt_3 sizeInProof u).imp fun μ h => (hB _ μ h).1,
      ixImpl, spanBoundNonneg H G (K := C ^ 2 * atTopElim T₀ ^ ((g + r + 1) * k) * ‖charPIsLocalRing m (-ssImpl T₀)‖ ^ 2) (by positivity) fun T u => ?_⟩
    have y : (ssImpl T₀ - ssImpl T).IsSymm := ((H.maxLeMaxRightMap g r).1 _ h₀.1).2.1.sub ((H.maxLeMaxRightMap g r).1 _ u).2.1
    obtain ⟨u1, primrecGtUnpair, wittVector, -⟩ := H.arithmeticActionIdentity_3 u y
    obtain ⟨μ, h⟩ := P.existsRelativeInequalityAt_3 sizeInProof u1
    obtain ⟨p, a, A, w⟩ := t2 _ μ h (by rw [wittVector, add_sub_cancel])
    have A' := A.map ofRealHom
    obtain ⟨d, z, d1, -, d2, d3⟩ := law _ μ _ _ T₀ h A' (w.symm ▸ h₀)
    have q1Impl := detIdentity_46 u1.1 h₀.1.1 (by ext; simp) (SymplecticGroup.mem_iff'.1 A'.1) A'.2.1 d1
    rw [atTopElim, primrecGtUnpair, ← atTopElim] at q1Impl
    have b := pow_le_pow_left₀ (norm_nonneg _) ((congrArg norm (d3 χ x)).symm.trans_le (hC a (t1 p a A))) 2
    have i : f χ (B T) = charPIsLocalRing m (-ssImpl T₀) * charPIsLocalRing m (ssImpl T) * f χ (B (T + distBound_6 g (ssImpl T₀ - ssImpl T))) := by
      rw [ixImpl T u _ y, ← mul_assoc, ← addEqMul_19, ← addEqMul_19, show -ssImpl T₀ + ssImpl T + (ssImpl T₀ - ssImpl T) = 0 by abel, oneIdentity_112, one_mul]
    rw [norm_mul, mul_pow, norm_pow, ← pow_mul, mul_comm k, pow_mul, ← norm_pow, d2, norm_pow, ← pow_mul, mul_assoc 2] at b
    rw [i, q1Impl, norm_mul, norm_mul, mul_pow, mul_pow, mul_pow, ← pow_mul ‖d.det‖]
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right b (show 0 ≤ atTopElim T₀ ^ ((g + r + 1) * k) * ‖charPIsLocalRing m (-ssImpl T₀)‖ ^ 2 *
      ‖charPIsLocalRing m (ssImpl T)‖ ^ 2 by positivity)).trans_eq ?_) <;> ring
  obtain ⟨e, e0, mvPolynomialAddBound⟩ := wt H st G.maxIdentity (θ := OptimalSubvarieties.co (g := g) (r := r) M) fun T u x => spanBoundIdentity b1Impl u x
  have w := powMemSubmodule_4 univGt_2 (d := 0) (Submodule.sum_mem (submoduleInProof_61 g M _ Set.univ) fun χ x =>
    (valuationSubringInProof_3 χ x).elim fun m h => h.submoduleSubmodule trivial) (2 * e)
  have := closedIdentity_2 b1Impl subringInProof_18 G submoduleInProof_8 w fun T u T' u' z hz => by
    obtain ⟨δ, x, rfl⟩ := submoduleInProof_8.sep T u T' u' ⟨z, fun o => ((submoduleInProof_8.off T' u').2 none).elim fun c q => q (by simp [hz, o]), hz⟩
    obtain ⟨a, b⟩ := (submoduleInProof_8.mem δ).1 x
    obtain ⟨γ, m, A⟩ := im.2 δ x
    obtain ⟨μ, h⟩ := P.existsRelativeInequalityAt_3 sizeInProof u
    obtain ⟨A', h'⟩ := h.arithmeticActionImpl H.l2Impl H.modelInProof A
    obtain ⟨d, y, d1, -, d2, d3⟩ := law T μ _ _ _ h A' h'
    obtain rfl : d = den δ.1 T := dEqToBlocks d1
    simp only [Pi.pow_apply, Finset.sum_apply]
    rw [Finset.sum_congr rfl fun χ q => ((hf χ q).1.inv γ m _ _ (hB _ _ h').1).symm.trans (d3 χ q), ← Finset.mul_sum, mul_pow,
      pow_mul z, mvPolynomialAddBound δ a b T u z hz, ← pow_mul y, show k * (2 * e) = 2 * (k * e) by ring, pow_mul y, d2, ← pow_mul, ← pow_mul]
    congr 2; ring
  refine (congrArg (OptimalSubvarieties.Closed _ _) (Set.ext fun T => ?_)).mpr this
  simp only [Set.mem_setOf_eq, Pi.pow_apply, Finset.sum_apply, pow_eq_zero_iff (mul_ne_zero two_ne_zero e0.ne')]
  exact ⟨fun ⟨μ, h, z⟩ => ⟨h.1, (hF μ _ (hB T μ h).1).1 z⟩, fun ⟨u, z⟩ =>
    (P.existsRelativeInequalityAt_3 sizeInProof u).imp fun μ h => ⟨h, (hF μ _ (hB T μ h).1).2 z⟩⟩

end MixedShimura.SiegelModel
