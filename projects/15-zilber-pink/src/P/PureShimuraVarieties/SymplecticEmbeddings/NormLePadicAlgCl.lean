import P.MixedShimuraVarieties.LieAlgebraLifts.VecMulVecToR

set_option autoImplicit false
noncomputable section
namespace PureShimura.AdelicGaloisAction.arithmeticActionSubring
open Matrix SymplecticEmbeddingZilberPink.B Module
open SiegelModularVarieties (matrixSymplecticGroup Pt idealMvPowerSeries_2 submoduleAddSubmonoid SubringIsHomogeneousOneData pNeEval ofRealIdentity derivationInProof toR CoreCondition)
variable {n n' : ℕ}
theorem injOnIffFinrank (f : MatrixMvPolynomialCondition n ℚ →ₗ[ℚ] MatrixMvPolynomialCondition n' ℚ) (U : CoeffConstantZeroCondition n) : Set.InjOn f U ↔ finrank ℚ U ≤ finrank ℚ (U.map f) := by
  have := (f.domRestrict U).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict] at this
  rw [Set.injOn_iff_injective]
  change Function.Injective (f.domRestrict U) ↔ _
  rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
  omega
theorem matrixIdentity_113 (α : Matrix (Fin n') (Fin n) ℚ) (x : MatrixMvPolynomialCondition n ℚ) : isAdicCompleteIdeal (α *ᵥ x) = matrixInProof_4 α *ᵥ isAdicCompleteIdeal x :=
  funext ((Rat.castHom ℝ).map_mulVec α x)
theorem castRingHomMapMulVecEq {A : Matrix (Fin n') (Fin n) ℤ} {α : Matrix (Fin n') (Fin n) ℚ} {d : ℚ} (e : A.map (Int.cast : ℤ → ℚ) = d • α)
    (a : MatrixMvPolynomialCondition n ℤ) : zeroLocusGt (A *ᵥ a) = d • α *ᵥ zeroLocusGt a :=
  (funext ((Int.castRingHom ℚ).map_mulVec A a)).trans ((congrArg (· *ᵥ zeroLocusGt a) e).trans (smul_mulVec _ _ _))
theorem submoduleEqIsLocalRing {V : Type} [AddCommGroup V] [Module ℝ V] {U : CoeffConstantZeroCondition n} {f f' : MatrixMvPolynomialCondition n ℝ →ₗ[ℝ] V} (h : ∀ x ∈ U, f (isAdicCompleteIdeal x) = f' (isAdicCompleteIdeal x))
    {z} (m : z ∈ submoduleInProof_2 U) : f z = f' z := LinearMap.eqOn_span' (Set.forall_mem_image.2 h) m

theorem normLePadicAlgCl : ModelDerivationConditionCondition := by
  rintro m0 k prodEqZero grImpl sp smImpl psImpl S D g U ρ σ y y' u τ τ' v ⟨r1, r2, addBound, zMod_4, r, hboundaryEq, hideal⟩ m m' c
  obtain ⟨E, _, π, s⟩ := sp g
  obtain ⟨b, rfl, h⟩ := rangeInclusionIdentity s
  obtain ⟨T, t, ex⟩ := smImpl g E _ π s
  obtain ⟨w, toSubmoduleInProof_3, a⟩ := ex σ τ τ' v m' c
  obtain ⟨l, hl⟩ := (rangeInclusion ℚ b).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 h.injectiveRangeInclusion)
  obtain ⟨α, e⟩ : ∃ α : Matrix (Fin E.n) (Fin D.n) ℚ, ∀ x ∈ U, rangeInclusion ℚ b (α *ᵥ x) = ρ x := ⟨LinearMap.toMatrix' (l ∘ₗ ρ), fun x p => by
    obtain ⟨z, q⟩ := h.rangeInclusionEqA (zMod_4 x p).1
    rw [← toLin'_apply, toLin'_toMatrix', LinearMap.comp_apply, ← q]
    exact congrArg _ (LinearMap.congr_fun hl z)⟩
  have e' : ∀ z ∈ submoduleInProof_2 U, rangeInclusion ℝ b (matrixInProof_4 α *ᵥ z) = r z := fun z => submoduleEqIsLocalRing (f := rangeInclusion ℝ b ∘ₗ (matrixInProof_4 α).mulVecLin) fun x p => by
    rw [hboundaryEq, ← e x p, toREqRangeInclusion, matrixIdentity_113]; rfl
  obtain ⟨U', β, ⟨q1Impl, -, q2Impl⟩, q3Impl, q4Impl, q5, -⟩ := grImpl D E (linExpSym (S.C D)) T σ U α y y' u _ _ w (psImpl g E _ π s T t D _)
    ⟨r1, h.bij.1 r2, fun x p => ⟨fun x' p' => h.injectiveRangeInclusion (by rw [h.colIdentity, e x p, e x' p', e _ (r1.1.2.1 x p x' p'), (zMod_4 x p).2 x' p']),
      h.injectiveRangeInclusion (smul_right_injective _ (two_ne_zero (α := ℝ)) (by
        have o : isAdicCompleteIdeal x ∈ submoduleInProof_2 U := Submodule.subset_span ⟨x, p, rfl⟩
        change (2 : ℝ) • _ = (2 : ℝ) • _
        rw [e' _ (r1.1.2.2 x p), ← hideal _ o, h.colIdentity, matrixIdentity_113, e' _ o, h.ofRealIdentity τ r2, smul_sub, smul_mul_assoc, mul_smul_comm]))⟩⟩ m toSubmoduleInProof_3
  obtain ⟨u', wf, -⟩ := (m0 D (linExpSym (S.C D)) σ y y' u m).1
  obtain ⟨w', wf', -⟩ := (m0 E T σ _ _ w toSubmoduleInProof_3).1
  have i : Set.InjOn β.mulVecLin U' := (injOnIffFinrank _ _).2 (q4Impl.trans_le (((injOnIffFinrank α.mulVecLin U).1 fun x p x' p' z =>
    addBound p p' ((e x p).symm.trans ((congrArg _ z).trans (e x' p')))).trans
      (k E w w' wf' _ _ (((prodEqZero D E u u' w w' α wf wf').2 U U' β q5 q3Impl).1 ((k D u u' wf U U' q3Impl).2.2.2.2 q4Impl.le).1).1).1))
  obtain ⟨d, A₀, B₀, d0, eA, eB, q⟩ := q5
  refine ⟨U', rangeInclusion ℚ b ∘ₗ β.mulVecLin, ⟨q1Impl, m'.tgt, fun x p x' p' z => i p p' (h.injectiveRangeInclusion z), fun x p => ⟨h.castMatrix _, fun x' p' =>
    (congrArg (rangeInclusion ℚ b) ((q2Impl x p).1 x' p')).trans (h.colIdentity _ _)⟩, rangeInclusion ℝ b ∘ₗ (matrixInProof_4 β).mulVecLin,
    fun x => (congrArg (rangeInclusion ℝ b) (matrixIdentity_113 β x).symm).trans (toREqRangeInclusion _).symm, fun x p => ?_⟩, q3Impl, d, d0, fun N o x x' A B p p' z hA hB => ?_⟩
  · change _ * rangeInclusion ℝ b (matrixInProof_4 β *ᵥ x) - rangeInclusion ℝ b (matrixInProof_4 β *ᵥ x) * _ = (2 : ℝ) • rangeInclusion ℝ b (matrixInProof_4 β *ᵥ _)
    rw [h.ofRealIdentity τ' m'.tgt, smul_mul_assoc, mul_smul_comm, ← smul_sub, ← h.colIdentity]
    exact congrArg (fun y => (2 : ℝ) • rangeInclusion ℝ b y) (submoduleEqIsLocalRing (f := (ad E.L ℝ (π τ')).mulVecLin ∘ₗ (matrixInProof_4 β).mulVecLin)
      (f' := (matrixInProof_4 β).mulVecLin ∘ₗ (ad D.L ℝ y').mulVecLin)
      (fun x p => (congrArg (ad E.L ℝ (π τ') *ᵥ ·) (matrixIdentity_113 β x).symm).trans (q2Impl x p).2) p)
  · refine SiegelModularVarieties.colIdentityMemValuationSubring.coreCondition_3 (a N o (A₀ *ᵥ x) A _ (by rw [hA, castRingHomMapMulVecEq eA, map_smul, e _ p]) (derivationEqRangeInclusion _))
      (SiegelModularVarieties.colIdentityMemValuationSubring.matrixIffMulAssoc ?_ (SiegelModularVarieties.colIdentityMemValuationSubring.coreCondition_2 _ _))
    obtain rfl : B = rangeInclusion ℤ b (B₀ *ᵥ x') := injectiveInProof_6 (by rw [hB, derivationEqRangeInclusion, castRingHomMapMulVecEq eB, map_smul]; rfl)
    have j : ∀ i, (N : ℤ) ∣ (w N *ᵥ A₀ *ᵥ x - B₀ *ᵥ x') i := fun i => by
      rw [show w N *ᵥ A₀ *ᵥ x - B₀ *ᵥ x' = (w N * A₀ - B₀ * u N) *ᵥ x + B₀ *ᵥ ((u N - u (d * N)) *ᵥ x + (u (d * N) *ᵥ x - x')) by
        simp only [sub_mulVec, ← mulVec_mulVec, mulVec_add, mulVec_sub]; abel]
      refine dvd_add (q N o x p i) (Finset.dvd_sum (s := Finset.univ) (f := fun j => B₀ i j * _) fun j _ => Dvd.dvd.mul_left ?_ _)
      exact dvd_add (Finset.dvd_sum (s := Finset.univ) (f := fun l => (u N - u (d * N)) j l * x l) fun l _ =>
        ((wf.zModIdentity N _ (Nat.mul_pos d0 o) (Dvd.intro_left _ rfl)).1 j l).mul_right _)
        ((Int.natCast_dvd_natCast.2 (Dvd.intro_left _ rfl)).trans (z j))
    intro i i'
    rw [← map_sub, rangeInclusionCast, Matrix.sum_apply]
    exact Finset.dvd_sum fun l _ => (j l).mul_right _

end PureShimura.AdelicGaloisAction.arithmeticActionSubring
