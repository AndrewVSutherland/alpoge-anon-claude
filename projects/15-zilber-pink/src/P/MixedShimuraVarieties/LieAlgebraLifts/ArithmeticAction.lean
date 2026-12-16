import P.MixedShimuraVarieties.LieAlgebraLifts.KillToR

set_option autoImplicit false
noncomputable section
namespace PureShimura.AdelicGaloisAction.arithmeticActionSubring
open Matrix SymplecticEmbeddingZilberPink.B
open SiegelModularVarieties (matrixSymplecticGroup Pt idealMvPowerSeries_2 submoduleAddSubmonoid SubringIsHomogeneousOneData pNeEval ofRealIdentity derivationInProof toR CoreCondition coefficientNormImpl TendstoFilterCondition ModelSequenceOfBlowupsCondition addSubgroupToAffine CoreConditionRingEquivCondition InlInrCondition_3)
open SiegelModularVarieties.colIdentityMemValuationSubring (fractionRingAlgebraMap matrixIff coreCondition_2 coreCondition_4 coreCondition_3 coreCondition matrixIffMulAssoc mulEqOne_16 mulEqOne_26)
variable {g n N : ℕ} {L : LieLattice n}
def subgroupInProof {R : Type} [CommRing R] (b : Fin n → matrixSymplecticGroup g ℤ) (w : matrixSymplecticGroup g R) (u : FlipCondition n R) : Prop :=
  ∀ x, w * rangeInclusion R b x = rangeInclusion R b (u *ᵥ x) * w
def cardIdentity_2 (N : ℕ) : FlipCondition n ℤ →+* FlipCondition n (ZMod N) := (Int.castRingHom (ZMod N)).mapMatrix
theorem expSymIffCardIdentity {A B : FlipCondition n ℤ} : expSym N A B ↔ cardIdentity_2 N A = cardIdentity_2 N B :=
  (forall₂_congr fun i j => by
    rw [Matrix.sub_apply, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]; rfl).trans Matrix.ext_iff
section
variable {b : Fin n → matrixSymplecticGroup g ℤ}
section
variable {R : Type} [CommRing R] {w w' : matrixSymplecticGroup g R} {u u' : FlipCondition n R}
theorem subgroupInProof.ackMembership : subgroupInProof b (1 : matrixSymplecticGroup g R) 1 := fun x => by rw [one_mulVec, one_mul, mul_one]
theorem subgroupInProof.mul (a' : subgroupInProof b w' u') (a : subgroupInProof b w u) : subgroupInProof b (w' * w) (u' * u) := fun x => by
  rw [mul_assoc, a, ← mul_assoc, a', mulVec_mulVec, mul_assoc]
theorem overEqLift (i : w * w' = 1) {A B : matrixSymplecticGroup g R} (e : A * w = B * w) : A = B := by
  rw [← mul_one A, ← i, ← mul_assoc, e, mul_assoc, i, mul_one]
theorem subgroupInProof.toPIdentity (j : Function.Injective (rangeInclusion R b)) (i : w * w' = 1) (a : subgroupInProof b w u) (a' : subgroupInProof b w u') : u = u' :=
  normIdentity_5 fun x => j (overEqLift i ((a x).symm.trans (a' x)))
theorem subgroupInProof.colIdentity (h : LtImpl L b) (j : Function.Injective (rangeInclusion R b)) (i : w * w' = 1) (a : subgroupInProof b w u) (x : MatrixMvPolynomialCondition n R) :
    u * ad L R x = ad L R (u *ᵥ x) * u := normIdentity_5 fun z => j (overEqLift i (by
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← a, h.colIdentity, h.colIdentity, mul_sub, sub_mul, mul_assoc, mul_assoc, ← a, ← a, ← mul_assoc, ← mul_assoc,
    ← mul_assoc, ← mul_assoc, ← a, ← a]))
theorem subgroupInProof.map {S : Type} [CommRing S] (f : R →+* S) (a : subgroupInProof b w u) : subgroupInProof b (w.map f) (u.map f) := fun x => by
  refine LinearMap.congr_fun (f := LinearMap.mulLeft S (w.map f) ∘ₗ rangeInclusion S b)
    (g := LinearMap.mulRight S (w.map f) ∘ₗ rangeInclusion S b ∘ₗ (u.map f).mulVecLin) ((Pi.basisFun S _).ext fun i => ?_) x
  have := congrArg (·.map f) (a (Pi.single i 1))
  have e : f ∘ Pi.single i 1 = Pi.basisFun S _ i := funext fun j => by by_cases q : j = i <;> simp [q]
  simp only [Matrix.map_mul, rangeInclusionIdentity_2] at this
  rw [show f ∘ (u *ᵥ Pi.single i 1) = _ from funext (f.map_mulVec u _), e] at this
  exact this
end
theorem subgroupInProof.polynomialIdentity {w : matrixSymplecticGroup g ℤ} {u : FlipCondition n ℤ} (a : subgroupInProof b w u) (N : ℕ) : subgroupInProof b (fractionRingAlgebraMap N w) (cardIdentity_2 N u) := a.map (Int.castRingHom (ZMod N))
theorem subgroupIffCoreCondition_2 {w : matrixSymplecticGroup g ℤ} {u : FlipCondition n ℤ} :
    subgroupInProof b (fractionRingAlgebraMap N w) (cardIdentity_2 N u) ↔ ∀ a, CoreCondition N (w * rangeInclusion ℤ b a) (rangeInclusion ℤ b (u *ᵥ a) * w) := by
  have e : ∀ a, fractionRingAlgebraMap N (rangeInclusion ℤ b a) = rangeInclusion (ZMod N) b (Int.castRingHom _ ∘ a) := rangeInclusionIdentity_2 _
  have e' : ∀ a, Int.castRingHom (ZMod N) ∘ (u *ᵥ a) = cardIdentity_2 N u *ᵥ (Int.castRingHom _ ∘ a) := fun a =>
    funext ((Int.castRingHom _).map_mulVec u a)
  simp only [matrixIff, map_mul, e, e']
  refine ⟨fun h a => h _, fun h x => ?_⟩
  choose a ha using fun i => ZMod.intCast_surjective (x i)
  exact (show Int.castRingHom _ ∘ a = x from funext ha) ▸ h a
theorem iffSubgroupCardIdentity {w : matrixSymplecticGroup g ℤ} {u : FlipCondition n ℤ} : subgroupInProof b (fractionRingAlgebraMap N w) (cardIdentity_2 N u) ↔
    ∀ a A B, derivationInProof A = rangeInclusion ℚ b (zeroLocusGt a) → derivationInProof B = rangeInclusion ℚ b (zeroLocusGt (u *ᵥ a)) → CoreCondition N (w * A) (B * w) :=
  subgroupIffCoreCondition_2.trans ⟨fun h a A B p q => by rw [injectiveInProof_6 (p.trans (derivationEqRangeInclusion a).symm), injectiveInProof_6 (q.trans (derivationEqRangeInclusion _).symm)]; exact h a,
    fun h a => h a _ _ (derivationEqRangeInclusion a) (derivationEqRangeInclusion _)⟩
theorem LtImpl.expIdentityLieSub (h : LtImpl L b) (w : matrixSymplecticGroup g ℤ) (k : ℤ) :
    ∃ u : FlipCondition n ℤ, ∀ a, rangeInclusion ℤ b (u *ᵥ a) * w = w * rangeInclusion ℤ b a * (k • -(J (Fin g) ℤ * (wᵀ * J (Fin g) ℤ * w))) := by
  have s : ∀ A, SubringIsHomogeneousOneData A → SubringIsHomogeneousOneData (w * A * -(J (Fin g) ℤ * wᵀ * J (Fin g) ℤ)) := fun A a => by
    have j := J_squared (Fin g) ℤ
    unfold SubringIsHomogeneousOneData at *
    simp only [transpose_mul, transpose_neg, transpose_transpose, J_transpose]
    generalize J (Fin g) ℤ = Q at *
    linear_combination (norm := noncomm_ring) Q * w * Q * a * Q * wᵀ * Q - Q * w * Q * Aᵀ * j * wᵀ * Q - Q * w * j * A * Q * wᵀ * Q
  choose c hc using fun j => h.surjectiveMulVec _ ((submoduleInProof_150 g ℤ).smul_mem k (s _ (h.sp j)))
  refine ⟨of fun i j => c j i, fun x => ?_⟩
  rw [show (of fun i j => c j i) *ᵥ x = ∑ j, x j • c j from funext fun k => by
    simp [mulVec, dotProduct, Finset.sum_apply, mul_comm], map_sum, show rangeInclusion ℤ b x = ∑ i, x i • b i from rfl, Finset.mul_sum,
    Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, hc]
  simp only [smul_mul_assoc, mul_smul_comm, mul_assoc, neg_mul]
  exact smul_comm _ _ _
theorem LtImpl.exceptionalInProof_3 (h : LtImpl L b) (β : submoduleAddSubmonoid g) : ∃ u, subgroupInProof b β.1 u := (h.expIdentityLieSub β.1 1).imp fun u a x => by
  rw [a, SymplecticGroup.mem_iff'.1 β.2, J_squared, neg_neg, one_smul, mul_one]
end

def matrixInProof_97 (σ : ℂ ≃+* ℂ) (τ τ' : Pt g) (w : ℕ → matrixSymplecticGroup g ℤ) : Prop := ∃ τ₁ v, ∃ β : submoduleAddSubmonoid g, SiegelModularVarieties.SrcTgtCoreConditionToRData σ τ τ₁ v ∧ τ' = SiegelModularVarieties.arithmeticActionImpl β.1 τ₁ ∧
  ∀ N, 0 < N → fractionRingAlgebraMap N (w N) = fractionRingAlgebraMap N (β.1 * v N)
section
variable (l2Impl : TendstoFilterCondition) (c0 : addSubgroupToAffine) (subgroupInProof_2 : CoreConditionRingEquivCondition) (decayLog : InlInrCondition_3) {σ σ' : ℂ ≃+* ℂ} {τ τ' τ'' : Pt g} {w w' : ℕ → matrixSymplecticGroup g ℤ}
theorem matrixInProof_97.zModIdentity (h : matrixInProof_97 σ τ τ' w) {N' : ℕ} (p : 0 < N') (d : N ∣ N') : fractionRingAlgebraMap N (w N) = fractionRingAlgebraMap N (w N') := by
  obtain ⟨_, v, β, m, -, e⟩ := h
  rw [e N (Nat.pos_of_dvd_of_pos d p), matrixIff.1 (coreCondition d (matrixIff.2 (e N' p))), map_mul, map_mul, matrixIff.1 (m.zModIdentity N N' p d)]
theorem matrixInProof_97.finInf (h : matrixInProof_97 σ τ τ' w) (p : 0 < N) : ∃ k : ℤ, fractionRingAlgebraMap N ((w N)ᵀ * J (Fin g) ℤ * w N) = k • fractionRingAlgebraMap N (J (Fin g) ℤ) := by
  obtain ⟨_, v, β, m, -, e⟩ := h
  obtain ⟨k, -, q⟩ := m.mul N p
  have t : fractionRingAlgebraMap N (w N)ᵀ = fractionRingAlgebraMap N (β.1 * v N)ᵀ := congrArg transpose (e N p)
  refine ⟨k, ?_⟩
  rw [← map_zsmul, ← matrixIff.1 q, map_mul, map_mul, t, e N p, ← map_mul, ← map_mul, transpose_mul]
  congr 1
  linear_combination (norm := noncomm_ring) (v N)ᵀ * SymplecticGroup.mem_iff'.1 β.2 * v N
include decayLog in
theorem matrixInProof_97.supportLeUniv (h : matrixInProof_97 σ τ τ' w) (p : 0 < N) {x : Pt g} (t : x ∈ pNeEval g) : ∃ x' v, matrixInProof_97 σ x x' v ∧ fractionRingAlgebraMap N (v N) = fractionRingAlgebraMap N (w N) := by
  obtain ⟨_, v, β, m, -, e⟩ := h
  obtain ⟨x', v', m', q⟩ := decayLog g σ _ _ v m N p x t
  exact ⟨_, fun N => β.1 * v' N, ⟨x', v', β, m', rfl, fun _ _ => rfl⟩, by rw [e N p, map_mul, map_mul, matrixIff.1 q]⟩
include l2Impl
theorem matrixInProof_97.zModIff (h : matrixInProof_97 σ τ τ' w) : τ ∈ pNeEval g ∧ τ' ∈ pNeEval g :=
  let ⟨_, _, β, m, e, _⟩ := h; ⟨m.src, e ▸ SiegelModularVarieties.colIdentityMemValuationSubring.arithmeticActionMembership l2Impl β m.tgt⟩
theorem matrixInProof_97.subringLinearMap (m : SiegelModularVarieties.SrcTgtCoreConditionToRData σ τ τ' w) : matrixInProof_97 σ τ τ' w :=
  ⟨τ', w, 1, m, (SiegelModularVarieties.colIdentityMemValuationSubring.arithmeticActionEqEval l2Impl τ').symm, fun _ _ => congrArg _ (one_mul _).symm⟩
include c0
include subgroupInProof_2 in
theorem iffMatrixRingEquiv (t : τ ∈ pNeEval g) : matrixInProof_97 (RingEquiv.refl ℂ) τ τ' w ↔
    ∃ β : submoduleAddSubmonoid g, τ' = SiegelModularVarieties.arithmeticActionImpl β.1 τ ∧ ∀ N, 0 < N → fractionRingAlgebraMap N (w N) = fractionRingAlgebraMap N β.1 := by
  have m := (subgroupInProof_2 g).2 1 τ t (.inl (coreCondition_2 _ _))
  rw [SiegelModularVarieties.colIdentityMemValuationSubring.arithmeticActionEqEval l2Impl] at m
  refine ⟨fun ⟨x, v, β, m', e, q⟩ => ?_, fun ⟨β, e, q⟩ => ⟨τ, _, β, m, e, fun N p => (q N p).trans (congrArg _ (mul_one _).symm)⟩⟩
  obtain ⟨δ, rfl, r⟩ := (c0 g _ _ _ _ m).2 1 x v ((SiegelModularVarieties.colIdentityMemValuationSubring.arithmeticActionEqEval l2Impl τ).symm ▸ m')
  refine ⟨β * δ, e.trans (SiegelModularVarieties.colIdentityMemValuationSubring.arithmeticActionIdentity l2Impl _ _ t).symm, fun N p => ?_⟩
  have := matrixIff.1 (r N p)
  rw [OneMemClass.coe_one, mul_one, mul_one] at this
  rw [q N p, map_mul, this, ← map_mul]; rfl
include decayLog
theorem matrixInProof_97.fderivIdentity (h : matrixInProof_97 σ τ τ' w) : ∃ w', matrixInProof_97 σ.symm τ' τ w' ∧ ∀ N, 0 < N → fractionRingAlgebraMap N (w' N) * fractionRingAlgebraMap N (w N) = 1 := by
  obtain ⟨x, v, β, m, rfl, e⟩ := h
  obtain ⟨v', m', q⟩ := (c0 g _ _ _ _ m).1
  obtain ⟨y, v'', m'', -⟩ := decayLog g _ _ _ _ m' 1 one_pos _ (SiegelModularVarieties.colIdentityMemValuationSubring.arithmeticActionMembership l2Impl β m.tgt)
  obtain ⟨δ, rfl, r⟩ := (c0 g _ _ _ _ m').2 β y v'' m''
  refine ⟨fun N => δ⁻¹.1 * v'' N, ⟨_, v'', δ⁻¹, m'', (SiegelModularVarieties.colIdentityMemValuationSubring.inlEqOne_2 l2Impl δ m.src).symm, fun _ _ => rfl⟩, fun N p => ?_⟩
  rw [e N p, ← map_mul, mul_assoc, ← mul_assoc (v'' N), map_mul, map_mul, matrixIff.1 (r N p), ← map_mul, ← map_mul, mul_assoc,
    ← mul_assoc, mulEqOne_26, one_mul, matrixIff.1 (q N p).1, map_one]
theorem matrixInProof_97.mvPolynomialIdentity (h : matrixInProof_97 σ τ τ' w) (p : 0 < N) : ∃ z, fractionRingAlgebraMap N (w N) * z = 1 :=
  let ⟨_, _, q⟩ := h.fderivIdentity l2Impl c0 decayLog; ⟨_, mul_eq_one_comm.1 (q N p)⟩
theorem matrixInProof_97.expIdentityLieSub {b : Fin n → matrixSymplecticGroup g ℤ} (l : LtImpl L b) (h : matrixInProof_97 σ τ τ' w) :
    ∃ u : ℕ → FlipCondition n ℤ, ∀ N, 0 < N → subgroupInProof b (fractionRingAlgebraMap N (w N)) (cardIdentity_2 N (u N)) := by
  obtain ⟨w', h', q⟩ := h.fderivIdentity l2Impl c0 decayLog
  have : ∀ N, 0 < N → ∃ u, subgroupInProof b (fractionRingAlgebraMap N (w N)) (cardIdentity_2 N u) := fun N p => by
    obtain ⟨k, e⟩ := h'.finInf p
    refine (l.expIdentityLieSub (w N) k).imp fun u a => subgroupIffCoreCondition_2.2 fun x => matrixIff.2 ?_
    have t : fractionRingAlgebraMap N (w N)ᵀ * fractionRingAlgebraMap N (w' N)ᵀ = 1 := (transpose_mul _ _).symm.trans ((congrArg transpose (q N p)).trans transpose_one)
    rw [a, map_mul _ (_ * _), map_zsmul, map_neg, map_mul _ (J _ _), smul_neg, ← mul_smul_comm, map_mul _ (_ * J _ _),
      map_mul _ _ (J _ _), ← smul_mul_assoc, ← mul_smul_comm, ← e, map_mul _ (_ * J _ _), map_mul _ _ (J _ _), ← mul_assoc (fractionRingAlgebraMap N (w N)ᵀ),
      ← mul_assoc (fractionRingAlgebraMap N (w N)ᵀ), t, one_mul, mul_assoc _ _ (fractionRingAlgebraMap N (w N)), q N p, mul_one, ← map_mul _ (J _ _), J_squared, map_neg,
      neg_neg, map_one, mul_one]
  choose! u hu using this
  exact ⟨u, hu⟩
include subgroupInProof_2
theorem matrixInProof_97.mul (h : matrixInProof_97 σ τ τ' w) (h' : matrixInProof_97 σ' τ' τ'' w') : matrixInProof_97 (σ.trans σ') τ τ'' fun N => w' N * w N := by
  obtain ⟨x, v, β, m, rfl, e⟩ := h
  obtain ⟨y, v', β', m', rfl, e'⟩ := h'
  obtain ⟨z, v₃, m₃, -⟩ := decayLog g _ _ _ _ m' 1 one_pos _ m.tgt
  obtain ⟨δ, rfl, r⟩ := (c0 g _ _ _ _ m₃).2 β y v' m'
  refine ⟨z, _, β' * δ, (subgroupInProof_2 g).1 _ _ _ _ _ _ _ m m₃, (SiegelModularVarieties.colIdentityMemValuationSubring.arithmeticActionIdentity l2Impl _ _ m₃.tgt).symm, fun N p => ?_⟩
  rw [map_mul, e N p, e' N p, ← map_mul, mul_assoc, ← mul_assoc (v' N), map_mul, map_mul, matrixIff.1 (r N p), ← map_mul, ← map_mul,
    mul_assoc, ← mul_assoc]
  rfl
end

section
variable {D : Dt} {b : Fin D.n → matrixSymplecticGroup g ℤ} {π : Pt g → MatrixMvPolynomialCondition D.n ℝ} (l2Impl : TendstoFilterCondition) (h : AlgebraicNumbersMatrixIntermediate D b π)
include l2Impl h
theorem AlgebraicNumbersMatrixIntermediate.arithmeticActionImpl {β : submoduleAddSubmonoid g} {γ : memPts D.n} (a : subgroupInProof b β.1 γ.1) {τ : Pt g} (t : τ ∈ pNeEval g) : π (SiegelModularVarieties.arithmeticActionImpl β.1 τ) = arithmeticAction γ (π τ) := by
  have i : toR (derivationInProof β.1) * toR (derivationInProof β⁻¹.1) = 1 := by
    rw [← toRIdentity_2, ← SiegelModularVarieties.colIdentityMemValuationSubring.mulIdentity_12, mulEqOne_16, SiegelModularVarieties.colIdentityMemValuationSubring.oneIdentity_5]; exact map_one (Rat.castHom ℝ).mapMatrix
  have := (((l2Impl g).2.2.2 _ ((l2Impl g).2.1 β).1).2 τ t).2.1
  have a' : toR (derivationInProof β.1) * rangeInclusion ℝ b (π τ) = rangeInclusion ℝ b (PureShimura.arithmeticAction γ (π τ)) * toR (derivationInProof β.1) := by
    rw [toR, derivationCast]; exact a.map (Int.castRingHom ℝ) _
  rw [← (l2Impl g).1, h.ofRealIdentity _ t, h.ofRealIdentity _ (SiegelModularVarieties.colIdentityMemValuationSubring.arithmeticActionMembership l2Impl β t), inv_eq_right_inv i, mul_smul_comm, a', smul_mul_assoc, mul_assoc, i,
    mul_one] at this
  exact h.injectiveRangeInclusion (smul_right_injective _ two_ne_zero this)
theorem AlgebraicNumbersMatrixIntermediate.existsIsAlgebraic (β : submoduleAddSubmonoid g) : ∃ γ : memPts D.n, ArithmeticActionCondition_2 D.L D.y₀ γ ∧ subgroupInProof b β.1 γ.1 := by
  obtain ⟨u, a⟩ := h.exceptionalInProof_3 β
  obtain ⟨u', a'⟩ := h.exceptionalInProof_3 β⁻¹
  let γ : memPts D.n := ⟨u, u', subgroupInProof.toPIdentity h.inj (mul_one 1) (mulEqOne_16 β ▸ a.mul a') .ackMembership,
    subgroupInProof.toPIdentity h.inj (mul_one 1) (mulEqOne_26 β ▸ a'.mul a) .ackMembership⟩
  refine ⟨γ, ⟨a.colIdentity h.toLtImpl h.inj (mulEqOne_16 β), Set.Subset.antisymm ?_ fun x m => ?_⟩, a⟩
  · rintro _ ⟨x, m, rfl⟩
    obtain ⟨τ, t, rfl⟩ := h.bij.2.2 m
    exact h.arithmeticActionImpl l2Impl (γ := γ) a t ▸ h.bij.1 (SiegelModularVarieties.colIdentityMemValuationSubring.arithmeticActionMembership l2Impl β t)
  · obtain ⟨τ, t, rfl⟩ := h.bij.2.2 m
    have t' := SiegelModularVarieties.colIdentityMemValuationSubring.arithmeticActionMembership l2Impl β⁻¹ t
    exact ⟨_, h.bij.1 t', by rw [← h.arithmeticActionImpl l2Impl (γ := γ) a t', SiegelModularVarieties.colIdentityMemValuationSubring.arithmeticActionIdentity_2 l2Impl β t]⟩
theorem AlgebraicNumbersMatrixIntermediate.xIdentity_6 (l1 : coefficientNormImpl) {γ : memPts D.n} (a : ArithmeticActionCondition_2 D.L D.y₀ γ) : ∃ β : submoduleAddSubmonoid g, subgroupInProof b β.1 γ.1 :=
  (h.subgroupEquiv_2 l1 l2Impl a).imp fun β q x => injectiveInProof_6 (by
    rw [SiegelModularVarieties.colIdentityMemValuationSubring.mulIdentity_12, SiegelModularVarieties.colIdentityMemValuationSubring.mulIdentity_12, derivationEqRangeInclusion, derivationEqRangeInclusion, ← q]
    exact congrArg (fun y => rangeInclusion ℚ b y * _) (funext fun i => ((Int.castRingHom ℚ).map_mulVec γ.1 x i).symm))
theorem AlgebraicNumbersMatrixIntermediate.existsValuationSubringAlgebraMap {a : MatrixMvPolynomialCondition D.n ℚ} (z : ∀ x ∈ D.X, ad D.L ℝ x *ᵥ isAdicCompleteIdeal a = 0) : a = 0 := by
  have k : ∀ Y, ToRToRIdentityCondition Y → Y * rangeInclusion ℚ b a = rangeInclusion ℚ b a * Y := fun Y ⟨_, τ, t, e⟩ => injectiveToR (by
    rw [toRIdentity_2, toRIdentity_2, ← e, h.ofRealIdentity τ t, toREqRangeInclusion, smul_mul_assoc, mul_smul_comm, ← sub_eq_zero, ← smul_sub, ← h.colIdentity,
      z _ (h.bij.1 t), map_zero, smul_zero])
  refine h.injectiveRangeInclusion ((xEqZero_4 (h.castMatrix a) fun e e0 => ?_).trans (map_zero _).symm)
  have k' := fun t => k _ (evalEqFderivGt l2Impl e t)
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm] at k'
  refine smul_right_injective _ (r := e ⬝ᵥ e) (mt dotProduct_self_eq_zero.1 e0) ?_
  beta_reduce
  linear_combination (norm := module) (4 : ℚ)⁻¹ • ((2 : ℚ) • k' 0 - k' 1 - k' (-1))
end

def subringInProof_5 {D : Dt} (b : Fin D.n → matrixSymplecticGroup g ℤ) (π : Pt g → MatrixMvPolynomialCondition D.n ℝ) : D.intermediateFieldMatrix := fun σ x x' u => expSym 3 (u 3) 1 ∧
  ∃ τ τ' w, matrixInProof_97 σ τ τ' w ∧ x = π τ ∧ x' = π τ' ∧ ∀ N, 0 < N → subgroupInProof b (fractionRingAlgebraMap N (w N)) (cardIdentity_2 N (u N))
theorem rangeInclusionIffSubring {D : Dt} {b : Fin D.n → matrixSymplecticGroup g ℤ} {π : Pt g → MatrixMvPolynomialCondition D.n ℝ} {T : ExpSymYData D} :
    ExpSymArithmeticActionCondition (rangeInclusion ℚ b) π T ↔ ∀ σ x x' u, T.SrcTgtCoreConditionToRData σ x x' u ↔ subringInProof_5 b π σ x x' u :=
  forall₄_congr fun _ _ _ _ => iff_congr .rfl (and_congr_right fun _ =>
    ⟨fun ⟨τ, τ', v, β, m, p, q, r⟩ => ⟨τ, _, fun N => β.1 * v N, ⟨τ', v, β, m, rfl, fun _ _ => rfl⟩, p, q,
      fun N a => iffSubgroupCardIdentity.2 (r N a)⟩,
    fun ⟨τ, _, _, ⟨τ', v, β, m, e, s⟩, p, q, r⟩ => ⟨τ, τ', v, β, m, p, e ▸ q, fun N a => iffSubgroupCardIdentity.1 (s N a ▸ r N a)⟩⟩)

theorem uniformPoints_3 (l1 : coefficientNormImpl) (l2Impl : TendstoFilterCondition) (c0 : addSubgroupToAffine) (subgroupInProof_2 : CoreConditionRingEquivCondition) (decayLog : InlInrCondition_3) (lv : F.CanonicalHeightsImpl) : SubringSpanBoundCondition := fun g D _ π s => by
  obtain ⟨b, rfl, h⟩ := rangeInclusionIdentity s
  have un : ∀ {σ} {τ τ' : Pt g} {w N u u'}, matrixInProof_97 σ τ τ' w → 0 < N → subgroupInProof b (fractionRingAlgebraMap N (w N)) u → subgroupInProof b (fractionRingAlgebraMap N (w N)) u' → u = u' :=
    fun e p a a' => let ⟨_, i⟩ := e.mvPolynomialIdentity l2Impl c0 decayLog p; a.toPIdentity (h.injectiveRangeInclusion_2 p) i a'
  have co : ∀ {σ} {τ τ' : Pt g} {w} {u : ℕ → FlipCondition D.n ℤ}, matrixInProof_97 σ τ τ' w → (∀ N, 0 < N → subgroupInProof b (fractionRingAlgebraMap N (w N)) (cardIdentity_2 N (u N))) →
      ∀ N N', 0 < N' → N ∣ N' → cardIdentity_2 N (u N) = cardIdentity_2 N (u N') := fun e a N N' p d =>
    have q := Nat.pos_of_dvd_of_pos d p
    un e q (a N q) ((e.zModIdentity p d).symm ▸ subgroupIffCoreCondition_2.2 fun x => coreCondition d (subgroupIffCoreCondition_2.1 (a N' p) x))
  refine ⟨⟨subringInProof_5 b π, ?_, fun y m₀ y' u => ⟨?_, ?_⟩, ?_, ?_, ?_⟩, rangeInclusionIffSubring.2 fun _ _ _ _ => .rfl, fun σ τ τ' v m c => ?_⟩
  · rintro σ _ _ u ⟨c, τ, τ', w, e, rfl, rfl, a⟩
    refine ⟨h.bij.1 (e.zModIff l2Impl).1, h.bij.1 (e.zModIff l2Impl).2, c, fun N N' p d => expSymIffCardIdentity.2 (co e a N N' p d), fun N p x => ⟨?_, fun z i => ?_⟩⟩
    · obtain ⟨_, i⟩ := e.mvPolynomialIdentity l2Impl c0 decayLog p
      have z : ∀ x, cardIdentity_2 N (ad D.L ℤ x) = ad D.L (ZMod N) (Int.castRingHom _ ∘ x) := fun x => by
        ext p q; simp [cardIdentity_2, ad, Matrix.sum_apply, -zsmul_eq_mul]
      rw [expSymIffCardIdentity, map_mul, map_mul, z, z, (a N p).colIdentity h.toLtImpl (h.injectiveRangeInclusion_2 p) i]
      exact congrArg (fun y => ad D.L _ y * _) (funext fun i => ((Int.castRingHom _).map_mulVec (u N) x i).symm)
    · obtain rfl : x = 0 := funext fun i => Int.cast_eq_zero.1 (congrFun (h.existsValuationSubringAlgebraMap l2Impl z) i)
      simp
  · rintro ⟨c, τ, τ', w, e, rfl, rfl, a⟩
    obtain ⟨β, rfl, q⟩ := (iffMatrixRingEquiv l2Impl c0 subgroupInProof_2 (e.zModIff l2Impl).1).1 e
    obtain ⟨γ, p, t⟩ := h.existsIsAlgebraic l2Impl β
    have k : ∀ N, 0 < N → cardIdentity_2 N (u N) = cardIdentity_2 N γ.1 := fun N o => un e o (a N o) ((q N o).symm ▸ t.polynomialIdentity N)
    exact ⟨γ, ((lv D 3).1 γ).2 ⟨p, expSymIffCardIdentity.2 ((k 3 three_pos).symm.trans (expSymIffCardIdentity.1 c))⟩, h.arithmeticActionImpl l2Impl t (e.zModIff l2Impl).1,
      fun N o => expSymIffCardIdentity.2 (k N o)⟩
  · rintro ⟨γ, p, rfl, q⟩
    obtain ⟨p, c⟩ := ((lv D 3).1 γ).1 p
    obtain ⟨β, t⟩ := h.xIdentity_6 l2Impl l1 p
    obtain ⟨τ, m, rfl⟩ := h.bij.2.2 m₀
    exact ⟨expSymIffCardIdentity.2 ((expSymIffCardIdentity.1 (q 3 three_pos)).trans (expSymIffCardIdentity.1 c)), τ, _, fun _ => β.1, (iffMatrixRingEquiv l2Impl c0 subgroupInProof_2 m).2 ⟨β, rfl, fun _ _ => rfl⟩,
      rfl, (h.arithmeticActionImpl l2Impl t m).symm, fun N o => (expSymIffCardIdentity.1 (q N o)).symm ▸ t.polynomialIdentity N⟩
  · rintro σ _ _ u ⟨c, τ, τ', w, e, rfl, rfl, a⟩
    obtain ⟨w', e', q⟩ := e.fderivIdentity l2Impl c0 decayLog
    obtain ⟨u', a'⟩ := e'.expIdentityLieSub l2Impl c0 decayLog h.toLtImpl
    have k : ∀ N, 0 < N → cardIdentity_2 N (u' N) * cardIdentity_2 N (u N) = 1 := fun N o =>
      subgroupInProof.toPIdentity (h.injectiveRangeInclusion_2 o) (mul_one 1) (q N o ▸ (a' N o).mul (a N o)) .ackMembership
    refine ⟨u', ⟨expSymIffCardIdentity.2 ?_, _, _, w', e', rfl, rfl, a'⟩, fun N o => expSymIffCardIdentity.2 (by rw [map_mul, k N o, map_one])⟩
    rw [map_one, ← k 3 three_pos, expSymIffCardIdentity.1 c, map_one, mul_one]
  · rintro σ σ' _ _ _ u u' ⟨c, τ, τ', w, e, rfl, rfl, a⟩ ⟨c', x, τ'', w', e', q, rfl, a'⟩
    obtain rfl := h.bij.2.1 (e.zModIff l2Impl).2 (e'.zModIff l2Impl).1 q
    exact ⟨expSymIffCardIdentity.2 (by rw [map_mul, expSymIffCardIdentity.1 c, expSymIffCardIdentity.1 c', map_one, mul_one]), _, _, _, e.mul l2Impl c0 subgroupInProof_2 decayLog e', rfl, rfl,
      fun N o => by rw [map_mul, map_mul]; exact (a' N o).mul (a N o)⟩
  · rintro M σ _ _ u o d ⟨c, τ, τ', w, e, rfl, rfl, a⟩ _ m₀
    obtain ⟨x, m, rfl⟩ := h.bij.2.2 m₀
    obtain ⟨x', w', e', q⟩ := e.supportLeUniv decayLog o m
    obtain ⟨u', a'⟩ := e'.expIdentityLieSub l2Impl c0 decayLog h.toLtImpl
    have k := expSymIffCardIdentity.2 (un e o (q ▸ a' M o) (a M o))
    refine ⟨_, u', ⟨expSymIffCardIdentity.2 ?_, _, _, w', e', rfl, rfl, a'⟩, k⟩
    rw [co e' a' 3 M o d, ← expSymIffCardIdentity.1 c, co e a 3 M o d]
    exact expSymIffCardIdentity.1 fun i j => (Int.natCast_dvd_natCast.2 d).trans (k i j)
  · have e := matrixInProof_97.subringLinearMap l2Impl m
    obtain ⟨u, a⟩ := e.expIdentityLieSub l2Impl c0 decayLog h.toLtImpl
    exact ⟨u, ⟨expSymIffCardIdentity.2 (un e three_pos (a 3 three_pos) (by rw [matrixIff.1 c, map_one, map_one]; exact .ackMembership)), _, _, v, e, rfl, rfl, a⟩,
      fun N o => iffSubgroupCardIdentity.1 (a N o)⟩

end PureShimura.AdelicGaloisAction.arithmeticActionSubring
