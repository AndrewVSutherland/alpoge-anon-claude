import P.PadicFrobeniusMethod.WeightSupportedMatrices.MvPowerSeriesIdentity
import P.PadicFrobeniusMethod.WeightSupportedMatrices.MvPowerSeriesDiagonal

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius.hInlGt
open Matrix FrobeniusMatrices MvPowerSeries

theorem finsuppLeN (s : submoduleInProof_7) (i) : |s.H.wt i ⬝ᵥ s.μ| ≤ 1 := by
  have := s.hH.2.2 i
  have := (s.s.w i).2
  rw [abs_le]; omega
theorem succMatrixEq {A B : Type} [CommRing A] [CommRing B] {φ : A →+* A} {ψ : B →+* B} {τ : A →+* B} (e : ψ.comp τ = τ.comp φ) {n : ℕ}
    (G Γ : FlipCondition n A) (N : ℕ) : constInProof ψ (G.map τ) (Γ.map τ) N = (constInProof φ G Γ N).map τ := by
  have : submonoidCharZero ψ (G.map τ) N = (submonoidCharZero φ G N).map τ := by
    induction N with
    | zero => exact (Matrix.map_one _ (map_zero τ) (map_one τ)).symm
    | succ N ih => rw [submonoidCharZero, submonoidCharZero, ih, Matrix.map_mul, ofRealIdentity_4 e]
  rw [constInProof, constInProof, this, Matrix.map_mul, ofRealIdentity_4 (powIdentity_358 e N)]
theorem matrixIdentity_640 {n l : ℕ} (H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData n l) (μ) {A B : Type} [CommRing A] [CommRing B] (τ : A →+* B) : (matrixInProof_40 H μ A).map τ = matrixInProof_40 H μ B :=
  (diagonal_map (map_zero τ)).trans (by simp [matrixInProof_40, apply_ite τ])
theorem valuationEqOne_2 {n l p N : ℕ} {H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData n l} {μ Λ} {S O : Type} [CommRing S] [CommRing O] (ι : S →+* O) (E : TwoFamGenSymData H μ S) (r : IsRegular (p : O))
    {M : FlipCondition n S} {Z : MatrixMvPolynomialCondition n O} (z : SubmoduleCondition H μ Λ Z) (F : AddSubgroupMonoEqZeroOfNegEqZeroOf H μ (ex H Z * M.map ι)) (u : mvPolynomialInProof_6 p H Λ N (M.map ι)) :
    (∃ k, ι (renameEqCoeff H μ M.adjugate).det ∣ p ^ k) ∧ ∀ i, ι (renameEqCoeff H μ M.adjugate).det * Z i ∈ ι.range := by
  have E' := E.map ι
  have z' : SubmoduleCondition H μ Λ (-Z) := fun i e => z i (neg_ne_zero.1 e)
  have kf : M.adjugate.map ι * ex H (-Z) * (ex H Z * M.map ι) = ι M.det • 1 := by
    rw [mul_assoc, ← mul_assoc (ex H (-Z)), E'.unfoldExpNegEq z, one_mul, ← Matrix.map_mul, adjugate_mul, sumIdentity_106, Matrix.map_one _ (map_zero ι) (map_one ι)]
  have k : AddSubgroupMonoEqZeroOfNegEqZeroOf H μ (M.adjugate.map ι * ex H (-Z)) := aIdentityAddMem F (by rw [det_mul]; exact (analyticAtGtDet (E'.submoduleIsUnitIffIsUnitDet z)).isRegular.mul (isRegularDet r u))
    fun i j h => by rw [kf, Matrix.smul_apply, one_apply_ne fun q => h.ne (by rw [q]), smul_zero]
  obtain ⟨a, b⟩ := detEqUpdate ι (h := E.h) (matrixIdentity_640 H μ ι) weightProjectionIdempotent (E'.coeffMembershipIdentity_5 z') (by rw [E.injDiagonalMapEq ι E']; exact E'.addIdentity_65 z') (matrixEqZ z)
    (by rw [E.injDiagonalMapEq ι E']; exact E'.matrixEqZero_42) (E'.matrixIff_14.1 k).1 kf
  obtain ⟨M', e⟩ := u.2.1
  rw [ι.map_det M] at a
  exact ⟨⟨_, a.trans (matrixDvdDelta e)⟩, b⟩

theorem algebIdentity_5 (hP : PairCondition_5) (hO : LiftPairCondition_3) (hH : MatrixConditionIsAlgebraicCondition) : MatrixConditionCondition_6 := fun c₀ s => by
  obtain ⟨c1, -, h1⟩ := hP _ _ s.H s.hH.1
  obtain ⟨c2, -, h2⟩ := hO _ _ s.H s.hH.1
  obtain ⟨c3Impl, -, h3⟩ := hH s
  obtain ⟨ofNatCond, c0, h4⟩ := algebIdentity s.hH.1
  refine ⟨c1 + c2 + c3Impl + ofNatCond + s.s.N * (s.s.N * (3 * c₀)), by omega, ?_⟩
  rintro p e rfl hc r Λ N b h h' G G' Γ ⟨G₀, G₀', γ, -, -, -, pr, ar, u, u'⟩
  have hp := e.v.hp.1
  have w := finsuppLeN e.tosubmoduleInProof_7
  have W := r.finrankEqSubmodule.1.1
  obtain ⟨O, natDegreeEqQ, valuationBound, sat⟩ := r.ringHomDFunLike
  replace h1 := h1 Λ p e.μ hp (by omega) w
  have a := ((h1 _ _ N G₀ G₀' γ W pr).2.2 1 r.φ₁ G G' Γ r.finrankEqSubmodule.1 ar).1
  have a' : Pair p e.H e.μ Λ r.φ N (G.map r.ι) (G'.map r.ι) (Γ.map r.ι) := ⟨⟨comapIdentity_4 a.wn.1 _, comapIdentity_4 a.wn.2 _⟩, mvPolynomialInProof_73 a.up _, mvPolynomialInProof_41 a.mvPolynomialNeAeval _ r.finrankEqSubmodule.2.1⟩
  have un : ∀ G : FlipCondition _ (SubmoduleSystemMatrixCondition 1 e.W), ¬ (p : SubmoduleSystemMatrixCondition 1 e.W) ∣ coeffEqSum e.H e.μ G → IsUnit (coeffEqSum e.H e.μ (G.map r.ι)) := fun G u =>
    isUnitInProof_30 valuationBound ((Ideal.span_singleton_le_iff_mem _).2 (arithmeticEqMvPolynomial O)) fun t => u (sat _ ((Ideal.mem_span_singleton.1 t).trans (r.ι.map_det _).symm.dvd))
  obtain ⟨Z, z, F⟩ := h2 Λ p e.μ hp (by omega) w r.O r.φ N _ _ _ O natDegreeEqQ
    (fun a h => Ideal.mem_span_singleton.1 (valuationBound.isPrime.mem_of_pow_mem p (Ideal.mem_span_singleton.2 h))) a' (un G u) (un G' u')
  have up := (h1 _ _ N _ _ _ O a').1.up
  rw [succMatrixEq r.finrankEqSubmodule.2.1] at F up
  obtain ⟨⟨k, q1Impl⟩, q2Impl⟩ := valuationEqOne_2 r.ι (((h4 p e.μ hp (by omega) w).2 _ _ W.2 (Ideal.mem_span_singleton_self _)).map C) O.1
    (fun i e => z i (right_ne_zero_of_mul e)) F up
  obtain ⟨a, s, e1, e2, e3Impl⟩ := val r.ι sat O.1 (fun t => valuationBound.ne_top (Ideal.span_singleton_eq_top.2 t)) q1Impl
  obtain ⟨j, hj⟩ := not_forall.1 fun t => e2 ((map_natCast C p).symm.dvd.trans (mvPowerSeriesIff.2 t))
  refine ⟨j, ⟨Z, z, F, fun i => (h3 p e rfl (by omega) r).2 s j (Z i) hj (e3Impl _ (q2Impl i)) j le_rfl⟩, fun d1 d2 => ?_⟩
  have := detIdentity_25 (matrixInProof_40 e.H e.μ e.W) (matrixIdentity_640 e.H e.μ (C : e.W →+* SubmoduleSystemMatrixCondition 1 e.W)) (matrixAdjugate (matrixInProof_497 (polynomialRingHomExtEq r.finrankEqSubmodule.1.2.2.1 r.finrankEqSubmodule.1.2.2.2) hp.two_le (submonoidCharZero r.φ₁ G) rfl (fun _ => rfl)
    (fun i j => botIffIntermediateField.2 (d1 i j)) (fun i j => botIffIntermediateField.2 (d2 i j)) N))
  refine (curBound W.1 (Eq.mp (congrArg (matrixInProof_16 _) e1) this) hj).trans ?_
  rw [← mul_assoc, ← mul_assoc, mul_assoc e.s.N]
  exact Nat.mul_le_mul_right _ le_add_self

end PureShimura.PadicFrobenius.hInlGt
