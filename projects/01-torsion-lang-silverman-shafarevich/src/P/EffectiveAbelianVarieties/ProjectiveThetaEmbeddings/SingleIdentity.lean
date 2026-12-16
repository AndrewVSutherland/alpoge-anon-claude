import P.EffectiveAbelianVarieties.LatticePeriodicFunctions.Base
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights.P.ContainsSpecialLinearSubring_3
open AlgebraicNumberSetting ComplexTori.T ThetaCharacteristics.K ChartsAndUniformization subgroupInProof_3 ThetaConstants ThetaConstants.repEqZero Matrix Module
variable {g h : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {W : Matrix (Fin h) (Fin h) ℂ}
theorem fIdentity_33 {Z : Type} [AddCommGroup Z] [Module ℝ Z] {f f' : V (Fin g) →ₗ[ℝ] Z} (e : ∀ a, f (existsEncArr a) = f' (existsEncArr a)) : f = f' :=
  LinearMap.ext (sumReprSumInduction (p := fun x => f x = f' x) (by rw [map_zero, map_zero]) (fun x y a b => by rw [map_add, map_add, a, b]) fun t a => by rw [map_smul, map_smul, e])
theorem fIdentity_56 {Z : Type} [AddCommGroup Z] [Module ℚ Z] {f f' : ZmultiplesCarrier (Fin g) →ₗ[ℚ] Z} {m : ℕ} (m0 : m ≠ 0) (e : ∀ a ∈ submoduleInProof_19 (Fin g), f (m • a) = f' (m • a)) : f = f' := by
  have e' : ∀ a ∈ submoduleInProof_19 (Fin g), f a = f' a := fun a q => smul_right_injective Z (Nat.cast_ne_zero (R := ℚ).2 m0) (by
    simpa only [map_nsmul, Nat.cast_smul_eq_nsmul] using e a q)
  have u : ∀ i : Fin g, Pi.single i (1 : ℚ) ∈ AddSubgroup.pi Set.univ fun _ : Fin g => AddSubgroup.zmultiples (1 : ℚ) := fun i k _ => by
    rw [Pi.single_apply]
    split_ifs
    exacts [AddSubgroup.mem_zmultiples 1, (AddSubgroup.zmultiples (1 : ℚ)).zero_mem]
  exact LinearMap.prod_ext (LinearMap.pi_ext' fun i => LinearMap.ext_ring (e' (Pi.single i 1, 0) (AddSubgroup.mem_prod.2 ⟨u i, AddSubgroup.zero_mem _⟩)))
    (LinearMap.pi_ext' fun i => LinearMap.ext_ring (e' (0, Pi.single i 1) (AddSubgroup.mem_prod.2 ⟨AddSubgroup.zero_mem _, u i⟩)))
def singleIdentity_8 (g : ℕ) : V (Fin g) →ₗ[ℝ] V (Fin g) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ sym (fun _ _ _ => by simp [sym]; ring) (fun _ _ _ => by simp [sym]; ring) (fun _ _ _ => by simp [sym]; ring) fun _ _ _ => by simp [sym]; ring
theorem ackMembership (hW : subringMvPolynomial W) : MatrixSymCondition W W 1 .id := by
  obtain ⟨P, J, j, t⟩ := existsSymDistinctInjective hW
  refine ⟨1, fun a => (one_mulVec _).symm, fun a a' b b' _ p q => ?_⟩
  rw [one_mulVec, ← t.p, ← t.p] at p q
  rw [P.injective p, P.injective q, Nat.cast_one, one_mul]
theorem cardDistinct (mvPowerSeriesPderiv : subringMvPolynomial Ω) (hW : subringMvPolynomial W) {ψ : ZmultiplesCarrier (Fin g) →ₗ[ℚ] ZmultiplesCarrier (Fin h)} (l : MatrixCondition_7 Ω W ψ) (i : ∀ a b, subIsSymm (ψ a) (ψ b) = subIsSymm a b) {C : ℕ} {y : ZmultiplesCarrier (Fin h) →ₗ[ℚ] ZmultiplesCarrier (Fin h)}
    (s : MatrixSymCondition W W C y) : MatrixSymCondition Ω W C (y ∘ₗ ψ) := by
  obtain ⟨P, J, j, t⟩ := existsSymDistinctInjective mvPowerSeriesPderiv
  obtain ⟨P', J', j', t'⟩ := existsSymDistinctInjective hW
  obtain ⟨N, hN⟩ := l
  obtain ⟨M, hM, s⟩ := s
  obtain ⟨ψ', e, -⟩ := existsConstrLinearMap ψ
  have e1 : ∀ x, mapsToIdentity W (ψ' x) = N *ᵥ mapsToIdentity Ω x := fun x => by
    rw [← t.p, ← t'.p]
    exact LinearMap.congr_fun (fIdentity_33 (f := P'.toLinearMap ∘ₗ ψ') (f' := N.mulVecLin.restrictScalars ℝ ∘ₗ P.toLinearMap) fun a =>
      show P' (ψ' (existsEncArr a)) = N *ᵥ P (existsEncArr a) by rw [e, t.p, t'.p, hN]) x
  have e2 : ∀ x z, sym (ψ' x) (ψ' z) = sym x z := fun x z => LinearMap.congr_fun₂ (fIdentity_33 (f := (singleIdentity_8 h).compl₁₂ ψ' ψ') (f' := singleIdentity_8 g) fun a => fIdentity_33 fun b =>
    show sym (ψ' (existsEncArr a)) (ψ' (existsEncArr b)) = sym (existsEncArr a) (existsEncArr b) by rw [e, e, symIdentity_11, symIdentity_11, i]) x z
  refine ⟨M * N, fun a => by rw [LinearMap.comp_apply, hM, hN, mulVec_mulVec], fun a a' b b' o p q => ?_⟩
  rw [← e2 a' a]
  exact s _ _ b b' (by rw [e1, e1, o, mulVec_smul]) (by rw [e1, p, mulVec_mulVec]) (by rw [e1, q, mulVec_mulVec])
theorem fderivIdentity {ι : Type} [Fintype ι] [DecidableEq ι] (mvPowerSeriesPderiv : subringMvPolynomial Ω) (hW : subringMvPolynomial W) {φ : ι → ZmultiplesCarrier (Fin h) →ₗ[ℚ] ZmultiplesCarrier (Fin g)} {l : ℕ} (iso : subsemiringDep W Ω φ l) (on : ∀ x : ι → ZmultiplesCarrier (Fin g), ∃ a, ∀ i, φ i a = x i) :
    ∃ ψ : ι → ZmultiplesCarrier (Fin g) →ₗ[ℚ] ZmultiplesCarrier (Fin h), (∀ i k a, φ k (ψ i a) = (Pi.single i a : ι → ZmultiplesCarrier (Fin g)) k) ∧ (∀ b, b = ∑ i, ψ i (φ i b)) ∧
      ∀ i, MatrixCondition_7 Ω W (ψ i) ∧ ∀ a b, subIsSymm (ψ i a) (ψ i b) = subIsSymm a b := by
  obtain ⟨P, J, j, t⟩ := existsSymDistinctInjective mvPowerSeriesPderiv
  obtain ⟨P', J', j', t'⟩ := existsSymDistinctInjective hW
  have inj : Function.Injective (LinearMap.pi φ) := (injective_iff_map_eq_zero _).2 fun a z => by
    have u : ∀ b, subIsSymm a b = 0 := fun b => (iso.sum a b).symm.trans (Finset.sum_eq_zero fun i _ => by rw [show φ i a = 0 from congrFun z i]; simp [subIsSymm])
    exact Prod.ext (dotProduct_self_eq_zero.1 (by simpa [subIsSymm] using u (0, a.1))) (dotProduct_self_eq_zero.1 (by simpa [subIsSymm] using u (a.2, 0)))
  obtain ⟨E, hE⟩ : ∃ E : ZmultiplesCarrier (Fin h) ≃ₗ[ℚ] (ι → ZmultiplesCarrier (Fin g)), ∀ a i, E a i = φ i a :=
    ⟨.ofBijective (LinearMap.pi φ) ⟨inj, fun x => (on x).imp fun _ => funext⟩, fun _ _ => rfl⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ι → ZmultiplesCarrier (Fin g) →ₗ[ℚ] ZmultiplesCarrier (Fin h), ∀ i a, E (ψ i a) = Pi.single i a :=
    ⟨fun i => E.symm.toLinearMap ∘ₗ LinearMap.single ℚ (fun _ => ZmultiplesCarrier (Fin g)) i, fun i a => E.apply_symm_apply _⟩
  have k : ∀ i k a, φ k (ψ i a) = (Pi.single i a : ι → ZmultiplesCarrier (Fin g)) k := fun i k a => by rw [← hE, hψ]
  refine ⟨ψ, k, fun b => E.injective ?_, fun i => ⟨(t.natDegreeNeEval t').2 fun r a => E.injective (funext fun q => ?_), fun a b => ?_⟩⟩
  · simp only [map_sum, hψ, ← hE, Finset.univ_sum_single]
  · rw [hE, hE, (t'.natDegreeNeEval t).1 (iso.lin q), k, k]
    exact (Pi.apply_single (fun _ => j r) (fun _ => map_zero _) i a q).symm
  · rw [← iso.sum, Finset.sum_eq_single i (fun q _ n => by rw [k, k, Pi.single_eq_of_ne n, Pi.single_eq_of_ne n]; simp [subIsSymm]) (by simp), k, k, Pi.single_eq_same, Pi.single_eq_same]
theorem matrixCondition_52 {ψ : ZmultiplesCarrier (Fin g) →ₗ[ℚ] ZmultiplesCarrier (Fin h)} {a : ZmultiplesCarrier (Fin g) →ₗ[ℚ] ZmultiplesCarrier (Fin g)} {φ : ZmultiplesCarrier (Fin h) →ₗ[ℚ] ZmultiplesCarrier (Fin g)} (mvPowerSeriesPderiv : subringMvPolynomial Ω) (hW : subringMvPolynomial W) (l : ℕ)
    (p : MatrixCondition_7 Ω W ψ) (q : MatrixCondition_7 Ω Ω a) (r : MatrixCondition_7 W Ω φ) : MatrixCondition_7 W W (ψ ∘ₗ a ∘ₗ (l • φ)) := by
  obtain ⟨P, J, j, t⟩ := existsSymDistinctInjective mvPowerSeriesPderiv
  obtain ⟨P', J', j', t'⟩ := existsSymDistinctInjective hW
  refine (t'.natDegreeNeEval t').2 fun s b => ?_
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_nsmul, (t'.natDegreeNeEval t).1 r, (t.natDegreeNeEval t).1 q, (t.natDegreeNeEval t').1 p]
theorem totalDegreeEqAeval (mvPowerSeriesPderiv : subringMvPolynomial Ω) (N : Matrix (Fin g) (Fin g) ℂ) {m : ℕ} (m0 : m ≠ 0) (e : ∀ b ∈ submoduleInProof_19 (Fin g), ∀ x, mapsToIdentity Ω x = N *ᵥ mapsToIdentity Ω (existsEncArr (m • b)) → ∃ c, x = existsEncArr c) :
    ∃ a : ZmultiplesCarrier (Fin g) →ₗ[ℚ] ZmultiplesCarrier (Fin g), ∀ b, mapsToIdentity Ω (existsEncArr (a b)) = N *ᵥ mapsToIdentity Ω (existsEncArr b) := by
  obtain ⟨P, J, j, t⟩ := existsSymDistinctInjective mvPowerSeriesPderiv
  obtain ⟨r, hr⟩ := (Algebra.linearMap ℚ ℝ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap ℚ ℝ).injective)
  have r1 : r 1 = 1 := by simpa using LinearMap.congr_fun hr 1
  obtain ⟨T, hT⟩ : ∃ T : ZmultiplesCarrier (Fin g) →ₗ[ℚ] V (Fin g), ∀ b, mapsToIdentity Ω (T b) = N *ᵥ mapsToIdentity Ω (existsEncArr b) :=
    ⟨(P.symm.toLinearMap ∘ₗ N.mulVecLin.restrictScalars ℝ ∘ₗ P.toLinearMap).restrictScalars ℚ ∘ₗ addMonoidHomMk_4, fun b => by
      rw [← t.p, ← t.p]
      exact P.apply_symm_apply _⟩
  have q : addMonoidHomMk_4 ∘ₗ compLeftProdMap r ∘ₗ T = T := fIdentity_56 m0 fun b o => by
    obtain ⟨c, u⟩ := e b o _ (hT _)
    have := mulCommSmulDefEq r 1 c
    rw [one_smul, r1, one_smul] at this
    rw [LinearMap.comp_apply, LinearMap.comp_apply, u, this]
    rfl
  exact ⟨compLeftProdMap r ∘ₗ T, fun b => (congrArg (mapsToIdentity Ω) (LinearMap.congr_fun q b)).trans (hT b)⟩
theorem isHomogeneousMemAlgebraMap {x : V (Fin g)} (m : x ∈ addSubgroupInProof g) : ∃ c, x = existsEncArr c := by
  have : addSubgroupInProof g ≤ (addMonoidHomMk_4 (n := Fin g)).toAddMonoidHom.range := (AddSubgroup.closure_le _).2 (Set.range_subset_iff.2 fun z =>
    ⟨(fun i => z.1 i, fun i => z.2 i), Prod.ext (funext fun i => Rat.cast_intCast (z.1 i)) (funext fun i => Rat.cast_intCast (z.2 i))⟩)
  exact (this m).imp fun _ => Eq.symm
end CanonicalHeights.P.ContainsSpecialLinearSubring_3
