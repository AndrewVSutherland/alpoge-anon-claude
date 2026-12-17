import P.PadicFrobeniusMethod.FrobeniusDeformations.TransitionMap
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.FrobeniusDeformations.ExsCoprimeOneLeft
import P.PadicFrobeniusMethod.FrobeniusDeformations.MvPolynomialSubalgebra
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius.X
open Matrix Dt K FrobeniusMatrices IsLocalRing MvPowerSeries
open matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero idealEqFinrank EtaleCoordinates Over)
open ChevalleyGroups.TwoValMulTheory (supLeMaxBoundMem)
variable {D : Dt} {𝒞 : D.BaseBaseIsAlgebraicYData} {p : ℕ} [Fact p.Prime] {e : padicAlgCl D 𝒞 p} {L M N d : ℕ} {r : subringPadicAlgCl e.toLoc} {𝔞 : AdImpl r N} {P P' Q Q' : Pt e}
namespace RedFrameMvPolynomialTopExsData
open PureShimura.PadicFrobenius.X.SubringDenExsData
variable (κ : RedFrameMvPolynomialTopExsData e)
include κ
theorem frameInProof_63 (natIdealIdentity : redFrame (rfl : MvPolynomialTopCondition_11 = ExponentiationCondition (naturalInProof_36 := _) (Sₜ := _) _) e) (leRflUnit : IsLocalRingSubalgebraCondition e) (morSubalgebraEndGt : LieSubtypeCondition e) (subringInProof_24 : Ni e) (f : frameInProof P 𝔞.h 𝔞.b)
    {a a' : EtaleCoordinates e.w 𝒞 e.s 3} {x x'} (s : 𝔞.MatrixTranslateIsSymmPhaseCases a a' x x' P Q) : frameInProof Q (e.matrixMvPolynomial_3 𝔞.b N 𝔞.h') 𝔞.b := by
  have b := κ.bMemSubalgebra_3 natIdealIdentity f
  obtain ⟨ha, ha', m, m', z, k, z', k', rfl, rfl, ⟨F, E₀, finiteIndexInProof_14, w₀⟩, ⟨F', W'⟩, l⟩ := s
  obtain ⟨d, i, I, π, R⟩ := κ.fractionRingAlgebraMap r N 𝔞
  obtain ⟨t, ev, v⟩ := R.ex
  obtain ⟨y, Y, n, ty, -, h⟩ := R.ofRealEqZero 1 (Nat.coprime_one_left p) a ha a' ha' _ _ _ _ _ _ _ l F F'
  obtain ⟨α, _, hk, c, E, E', o, o', q⟩ := h t ev v
  let j := e.w.V.subtype.comp e.ι
  have A := (topIff.1 F).1
  have A' := (topIff.1 F').1
  have wf := κ.mulEqSum r N 𝔞
  obtain ⟨g₁, m₁, q₁⟩ := subringInProof_24 _ α _ _ hk (matrixMemExistsSingle_3 (L := 1) hk c (mulMemExistsSingle m' (existsSingleMembership κ.submoduleSubgroup m))) (a'.fr _ _ _ o').2.1
  obtain ⟨g₂, m₂, q₂⟩ := e.matrixInProof_50.withLpEqStar _ _ a ha a' ha' _ _ _ _ _ _ o o'
  obtain ⟨g₃, m₃, q₃⟩ := submonoidInProof_12 (submonoidInProof_16 (κ.submonoidInProof_13 leRflUnit b).1 (r.φ₁ ^ N)) (submonoidInProof_23 (φ := r.φ₁) (κ.submonoidInProof_13 leRflUnit b).2 N) ℂ
    (e.w.V.subtype.comp (ev.comp i))
  have m₄ : (k.map (ev.comp i)).map e.w.V.subtype ∈ ChevalleyGroups.G e.H ⊤ ⊤ := κ.subtypeMemSubalgebra leRflUnit (aevalIdentity_7 A _) (aevalIdentity_7 A (e.ι.comp constantCoeff))
    (fun _ _ => (R.ev t ev v).2.2 _) (by
      obtain ⟨k₃, -, -, u, c₃, x₃, t₃, -⟩ := f
      obtain ⟨E₃, curInProof, w₃⟩ := subringEqMul κ.submoduleSubgroup t₃ m
      obtain ⟨g, lamBinEntropy, rfl⟩ := e.matrixInProof_50.withLpEqStar _ _ a ha c₃ t₃.1 _ _ _ _ _ _ finiteIndexInProof_14 curInProof
      exact κ.hMemSubalgebra j (supLeMaxBoundMem e.K.subtype starIdentity (fun _ _ => trivial) wf.2.1.1) ((overEqLift finiteIndexInProof_14 ((Matrix.mul_assoc _ _ _).trans
        (w₃.symm.trans w₀))).trans (polynomialNatAbs _ _ _) ▸ mul_mem (supLeMaxBoundMem e.K.subtype starIdentity (fun _ _ => trivial) u) lamBinEntropy))
  obtain ⟨rangeInclusionDep, ratFunc_6⟩ := κ.subalgebraIdeal ha' R.pd n ty
  have hMaxEqLeTrans : (Y.map ev).map e.w.V.subtype ∈ ChevalleyGroups.G e.H ⊤ ⊤ := κ.subtypeMemSubalgebra leRflUnit (aevalIdentity_7 rangeInclusionDep _) (aevalIdentity_7 isUnitOneDiagonal ev)
    (fun s s' => map_sub ev _ _ ▸ idealLeComap ev (R.ev t ev v).1 (ratFunc_6 s s') : ∀ s s', ev (Y s s') - ev ((1 : FlipCondition _ _) s s') ∈ _)
    (by rw [Matrix.map_map, Matrix.map_one _ (by simp) (by simp)]; exact one_mem _)
  rw [q₁, show E' = g₂ * E from q₂, ← Matrix.mul_assoc, ← Matrix.smul_mul] at q
  have q := overEqLift o q
  simp only [Matrix.map_mul] at q
  rw [show (((constInProof r.φ₁ 𝔞.G 𝔞.Γ N).map i).map ev).map e.w.V.subtype = _ from q₃, mul_smul_comm, smul_mul_assoc, mul_smul_comm, two_mul] at q
  have hAevalIdentityIdentity := κ.subtypeMemSubalgebra leRflUnit (aevalIdentity_7 (isAlgebraicValuation A') (e.ι.comp constantCoeff)) (aevalIdentity_7 (isAlgebraicValuation A') (ev.comp i)) (fun _ _ => negSubNegMem (R.ev t ev v).2.2 _)
    (κ.hMemSubalgebra_2 j m₃ (κ.hMemSubalgebra_2 j m₄ (κ.hMemSubalgebra j hMaxEqLeTrans (smul_right_injective _ (pow_ne_zero _ (Nat.cast_ne_zero.2 mvPolynomialIsHomogeneous.ne_zero)) q ▸ mul_mem m₁ m₂))))
  obtain ⟨φ, natDegreeEqQ, A₀, B₀, G₁, fb, cm⟩ := famLoc F' constantCoeff (constantCoeffIdentity r)
  have hSubtypeIdentity_4 := supLeMaxBoundMem e.W.subtype (κ.mapDomainEqDegree (.id _)) (A' := e.W.toSubring) (fun w _ => w.2) (κ.hMemSubalgebra (.id _) (h := k'.map constantCoeff)
    (morSubalgebraEndGt _ (aevalIdentity_7 (isAlgebraicValuation A') constantCoeff).1 hAevalIdentityIdentity) (by rw [evalIff_3 (analyticAtGtDet A'), nonsing_inv_mul _ (analyticAtGtDet A₀)]; exact one_mem _))
  have wf := succMulMemMap b wf.2.2 N
  exact ⟨_, hSubtypeIdentity_4, kerRange B₀ _, mul_mem wf.1 (dualNumberModel hSubtypeIdentity_4), a', _, ⟨ha', ⟨W'.elim fun _ h => evalEqZero_7 h.1, m'.1⟩, Q, eq_refl, m', W'⟩, φ, G₁, natDegreeEqQ, fb,
    subtypeIdentity_4 wf.2.2 (constantCoeffIdentity_8 r _ N ▸ cm)⟩
theorem relativeInequalityAt_18 (h : 𝔞.FrobeniusLinkedAtLevel M P Q) {k} (m : k ∈ existsSingle D p (3 * M ^ 2)) : 𝔞.FrobeniusLinkedAtLevel M P (Q.existsDetNatAbs k) :=
  let ⟨_, _, a, a', x, x', s, t, w⟩ := h; ⟨_, _, a, a', x, x', s, mulAssocFinrankIdentity t k, κ.haDvdMulRight_2 w m⟩
variable (exs : redFrame (rfl : MvPolynomialTopCondition_34 = ExponentiationCondition (naturalInProof_36 := _) (Sₜ := _) _) e) (f : frameInProof P 𝔞.h 𝔞.b) (m : P.a ∈ existsSingle D p 3) (c : M.Coprime p)
include exs f m c
theorem existsRelativeInequalityAt_3 : ∃ Q : Pt e, Q.a ∈ existsSingle D p 3 ∧ 𝔞.FrobeniusLinkedAtLevel M P Q := by
  obtain ⟨a, ha, x, E, o⟩ := e.matrixInProof_50.cover _ _ (c.pow_left 2) (isLocalRingSubalgebra f).1
  obtain ⟨x, -, rfl, -⟩ := κ.xIdentity_25 f (κ.mulEqSum r N 𝔞).2.1 m c ha o
  obtain ⟨a', x', Q, s⟩ := exs r κ.psImpl N 𝔞 P f m M c a ha x _ o
  exact ⟨Q, s.2.2.2.1, P, Q, a, a', x, x', eq_refl, eq_refl, s⟩
variable (m' : Q.a ∈ existsSingle D p 3)
include m'
theorem transitionMapImpl (c' : d.Coprime p) (h : 𝔞.FrobeniusLinkedAtLevel (M * d) P Q) {α α' θ} (k : DenEqvCondition D D d α) (k' : DenEqvCondition D D d α') (n : P'.a ∈ existsSingle D p 3)
    (n' : Q'.a ∈ existsSingle D p 3) (u : P'.y = algebraicIndependentEqZero α P.y ∧ P'.a = matrixInProof_10 p α * P.a * θ ∧ P'.E * idealEqFinrank α = P.E)
    (v : Q'.y = algebraicIndependentEqZero α' Q.y ∧ Q'.a = matrixInProof_10 p α' * Q.a * θ ∧ Q'.E * idealEqFinrank α' = Q.E) : 𝔞.FrobeniusLinkedAtLevel M P' Q' := by
  have cp := c.pow_left 2
  obtain ⟨b, hb, z, E, o⟩ := e.matrixInProof_50.cover _ _ cp (e.valuationLePow _ _ _ k (isLocalRingSubalgebra f).1)
  obtain ⟨b', hb', z', E', o'⟩ := e.matrixInProof_50.cover _ _ cp (e.valuationLePow _ _ _ k' (subringElim h).1)
  obtain ⟨a, ha, x, η, g, _, w, -, s⟩ := subringEqOver (L := 3 * (M * d) ^ 2) hb (by ring) cp c' k ((isLocalRingSubalgebra f).1.elim fun _ h => h.1) o
  obtain ⟨a', ha', x', η', g', _, w', -, s'⟩ := subringEqOver (L := 3 * (M * d) ^ 2) hb' (by ring) cp c' k' ((subringElim h).1.elim fun _ h => h.1) o'
  obtain ⟨x, x', -, -, t⟩ := κ.xIdentity_22 exs (c.mul_left c') f h m m' ha ha' w w'
  exact ⟨_, _, b, b', _, _, eq_refl, eq_refl, κ.haDvdMulRight t hb hb' c' (mul_pow M d 2).symm.dvd k k' s s' n n' u v⟩
theorem relativeInequalityAt_26 {M₀} (l : M₀ ∣ M) (h : 𝔞.FrobeniusLinkedAtLevel M P Q) : 𝔞.FrobeniusLinkedAtLevel M₀ P Q := by
  obtain ⟨d, rfl⟩ := l
  have k : DenEqvCondition D D d 1 := mulOneMatrix (powIdentity_29 c.coprime_mul_left)
  exact κ.transitionMapImpl (θ := 1) exs f m c.coprime_mul_right m' c.coprime_mul_left h k k m m' matrixIdentity_378 matrixIdentity_378
theorem existsCoverPowLeft (h : 𝔞.FrobeniusLinkedAtLevel M P Q) : ∃ a a' x x', 𝔞.MatrixTranslateIsSymmPhaseCases (L := 3 * M ^ 2) a a' x x' P Q := by
  obtain ⟨a, ha, x, E, o⟩ := e.matrixInProof_50.cover _ _ (c.pow_left 2) (isLocalRingSubalgebra f).1
  obtain ⟨a', ha', x', E', o'⟩ := e.matrixInProof_50.cover _ _ (c.pow_left 2) (subringElim h).1
  obtain ⟨x, x', -, -, t⟩ := κ.xIdentity_22 exs c f h m m' ha ha' o o'
  exact ⟨a, a', x, x', t⟩
theorem matrixInProof_612 (h : 𝔞.FrobeniusLinkedAtLevel M P Q) (n : Q'.a ∈ existsSingle D p 3) (h' : 𝔞.FrobeniusLinkedAtLevel M P Q') {γ} (u : γ ∈ D.subMembership 3) (y : Q'.y = algebraicIndependentEqZero (algebraMapIffMul γ) Q.y) :
    SubfieldCoprimeCondition M (matrixInProof_10 p (algebraMapIffMul γ) * Q.a) Q'.a := by
  obtain ⟨a, a', x, x', s⟩ := κ.existsCoverPowLeft exs f m c m' h
  obtain ⟨_, o⟩ := (subringInProof_134 s).1
  obtain ⟨b, hb, z, E', o'⟩ := e.matrixInProof_50.cover _ _ (c.pow_left 2) (subringElim h').1
  obtain ⟨_, z, q, -, t⟩ := κ.xIdentity_22 exs c f h' m n s.1 hb o o'
  obtain ⟨k, mk, t⟩ := κ.existsExistsSingle (c.pow_left 2) s (xIdentity_15 q ▸ t)
  obtain ⟨δ, v, y', w, -⟩ := coprimeOneLeftCoprimeMatrix κ.submoduleSubgroup t m' (mulMemExistsSingle n (kMemExistsSingle_2 mk (dvd_mul_right _ _)))
  have := vEqAlgebraicIndependent κ.submoduleSubgroup (subringElim h).1 (mul_mem (inv_mem u) v) (by
    rw [mulIdentity_35, mulIdentity_6, ← y', ← invEqRightInvMemPtsEq]; exact (yIdentity_18 (subMembershipAddIff u)).symm.trans (congrArg _ y.symm))
  rw [mulIdentity_35, ← invEqRightInvMemPtsEq] at this
  rw [existsSingleIff κ.submoduleSubgroup (mulMemExistsSingle (matrixMemExistsSingle_2 u) m') n, right_inv_eq_right_inv (mulEqOne_2 (subMembershipAddIff u)) this, ← w, Pt.existsDetNatAbs, ← mul_assoc, mulEqOne_5 κ.submoduleSubgroup n.1, one_mul]
  exact kMemExistsSingle_2 mk ((dvd_pow_self M two_ne_zero).mul_left 3)
omit c
theorem relativeInequalityAt_7 (h : 𝔞.FrobeniusLinkedAtLevel 1 P Q) (n : Q'.a ∈ existsSingle D p 3) (h' : 𝔞.FrobeniusLinkedAtLevel 1 P Q') : ∃ k ∈ existsSingle D p 3, Eq Q (Q'.existsDetNatAbs k) := by
  have c := Nat.coprime_one_left p
  obtain ⟨a, a', x, x', s⟩ := κ.existsCoverPowLeft exs f m c m' h
  obtain ⟨_, o⟩ := (subringInProof_134 s).1
  obtain ⟨b, hb, z, E', o'⟩ := e.matrixInProof_50.cover _ _ (c.pow_left 2) (subringElim h').1
  obtain ⟨_, z, q, -, t⟩ := κ.xIdentity_22 exs c f h' m n s.1 hb o o'
  obtain rfl := xIdentity_15 q
  obtain ⟨k, mk, t⟩ := κ.existsExistsSingle (c.pow_left 2) s t
  exact ⟨k, kMemExistsSingle_2 mk (dvd_mul_right _ _), t⟩
omit m'
theorem existsExistsSingleCoprime : ∃ Q : Pt e, Q.a ∈ existsSingle D p 3 ∧ ∀ M : ℕ, M.Coprime p → 𝔞.FrobeniusLinkedAtLevel M P Q := by
  obtain ⟨Q, m', h⟩ := κ.existsRelativeInequalityAt_3 exs f m (Nat.coprime_one_left p)
  have : ∀ M : ℕ, M.Coprime p → ∃ u ∈ existsSingle D p 3, 𝔞.FrobeniusLinkedAtLevel M P ⟨Q.y, u, Q.E⟩ := fun M c => by
    obtain ⟨Q', n, h'⟩ := κ.existsRelativeInequalityAt_3 exs f m c
    obtain ⟨k, mk, t⟩ := κ.relativeInequalityAt_7 exs f m n (κ.relativeInequalityAt_26 exs f m c n (one_dvd M) h') m' h
    exact ⟨_, mulMemExistsSingle m' mk, relativeInequalityAt_12 h' eq_refl t⟩
  choose! u mu hu using this
  have g1 : algebraMapIffMul (1 : memPts D.n) = 1 := matrixEqOne_5
  obtain ⟨a, ha⟩ := K.mvPolynomialIffHyperfilter mvPolynomialIsHomogeneous u fun M M' _ c l => by
    have c₀ := c.coprime_dvd_left l
    simpa only [g1, matrixIdentity_22, one_mul] using κ.matrixInProof_612 exs f m c₀ (mu M c₀) (hu M c₀) (mu M' c)
      (κ.relativeInequalityAt_26 exs f m c (mu M' c) l (hu M' c)) (one_mem _) (by rw [g1, adjoinIff])
  have i := existsSingleMembership κ.submoduleSubgroup m
  have n := mulMemExistsSingle (existsSingleMembership_2 κ.submoduleSubgroup (κ := a * P.a⁻¹) fun M c => by
    obtain ⟨_, _, _, _, -, -, -, -, _, _, _, _, -, -, -, -, _, _, -, ψ⟩ := κ.existsCoverPowLeft exs f m c (mu M c) (hu M c)
    obtain ⟨α, k, t⟩ := valueNeZero_46 (fun z => r.ringHomDFunLike.2.2.1.ne_top ((Ideal.eq_top_iff_one _).2 (Ideal.mem_span_singleton.2 z))) ψ
    exact ⟨α, k, normIff_2.2 fun q => ((normIff_2.1 t q).mono (oneDivisibility q ((dvd_pow_self M two_ne_zero).mul_left 3))).trans
      ((normIff_2.1 (ha M (powIdentity_29 c) c) q).coeffMemW (haPowZero (norm_nonneg _)) (norm_nonneg _) (existsSingleNormNonneg (mu M c)) (existsSingleNormNonneg i)),
      matrixMemExistsSingle_3 k t (mulMemExistsSingle (mu M c) i)⟩) m
  rw [mul_assoc, mulEqOne_5 κ.submoduleSubgroup m.1, mul_one] at n
  refine ⟨⟨Q.y, a, Q.E⟩, n, fun M c => ?_⟩
  have c' := (c3Impl κ.submoduleSubgroup).mul_left (c.pow_left 2)
  have := κ.relativeInequalityAt_18 (κ.relativeInequalityAt_26 exs f m c' (mu _ c') ((dvd_pow_self M two_ne_zero).mul_left 3) (hu _ c'))
    ((existsSingleIff κ.submoduleSubgroup n (mu _ c')).1 (normIff_2.2 fun q => (normIff_2.1 (ha _ (powIdentity_29 c') c') q).symm))
  rwa [Pt.existsDetNatAbs, ← mul_assoc, mulEqOne_4 κ.submoduleSubgroup (mu _ c').1, one_mul] at this
omit m
theorem tow (natIdealIdentity : redFrame (rfl : MvPolynomialTopCondition_11 = ExponentiationCondition (naturalInProof_36 := _) (Sₜ := _) _) e) (leRflUnit : IsLocalRingSubalgebraCondition e) (morSubalgebraEndGt : LieSubtypeCondition e) (subringInProof_24 : Ni e) :
    (∃ Q, 𝔞.mvPolynomialInProof_2 P Q) ∧ ∀ Q Q', 𝔞.mvPolynomialInProof_2 P Q → 𝔞.mvPolynomialInProof_2 P Q' → Eq Q Q' := by
  obtain ⟨P', t, m⟩ := existsSingleMembership_3 f
  have f' := depIdentity_6 t f
  have c := Nat.coprime_one_left p
  refine ⟨?_, fun Q Q' s s' => ?_⟩
  · obtain ⟨Q, n, h⟩ := κ.existsExistsSingleCoprime exs f' m
    obtain ⟨a, a', x, x', s⟩ := κ.existsCoverPowLeft exs f' m c n (h 1 c)
    exact ⟨Q, f, κ.frameInProof_63 natIdealIdentity leRflUnit morSubalgebraEndGt subringInProof_24 f' (a := a) (a' := a') s, fun M c => relativeInequalityAt_12 (h M c) (mulIdentityAdjoinIff t) eq_refl⟩
  obtain ⟨T, u, n⟩ := existsSingleMembership_3 s.2.1
  obtain ⟨T', u', n'⟩ := existsSingleMembership_3 s'.2.1
  obtain ⟨k, mk, v⟩ := κ.relativeInequalityAt_7 exs f' m n (relativeInequalityAt_12 (s.2.2 1 c) t u) n' (relativeInequalityAt_12 (s'.2.2 1 c) t u')
  obtain ⟨γ, g, y, -, w⟩ := coprimeOneLeftCoprimeMatrix κ.submoduleSubgroup v n (mulMemExistsSingle n' mk)
  exact mulLeftMulIdentity u (mulLeftMulIdentity (coprimeOneLeftEqRefl (Q := T') g ⟨y, (aEqB_6 mvPolynomialIsHomogeneous κ.submoduleSubgroup fun M l => κ.matrixInProof_612 exs f' m l.2.2 n (relativeInequalityAt_12 (s.2.2 M l.2.2) t u) n'
    (relativeInequalityAt_12 (s'.2.2 M l.2.2) t u') g y).symm, w⟩) (mulIdentityAdjoinIff u'))
omit f
theorem mvPolynomialInProof_545 (red : redFrame (rfl : MvPolynomialTopCondition_5 = ExponentiationCondition (naturalInProof_36 := _) (Sₜ := _) _) e) (natIdealIdentity : redFrame (rfl : MvPolynomialTopCondition_11 = ExponentiationCondition (naturalInProof_36 := _) (Sₜ := _) _) e) (gi : e.subfieldOneMem ⊆ subgroupZMod D p)
    (existsNumberFieldFinrank : ∀ a ∈ subgroupZMod D p, ∃ d α, Nat.Coprime d p ∧ DenEqvCondition D D d α ∧ (matrixInProof_10 p α)⁻¹ * a ∈ existsSingle D p 3) (s : 𝔞.mvPolynomialInProof_2 P Q) {θ} (u : θ ∈ e.subfieldOneMem) :
    𝔞.mvPolynomialInProof_2 (P.existsDetNatAbs θ) (Q.existsDetNatAbs θ) := ⟨κ.frameInProof_76 red natIdealIdentity s.1 u, κ.frameInProof_76 red natIdealIdentity s.2.1 u, fun M c => by
  obtain ⟨P', t, m⟩ := existsSingleMembership_3 s.1
  obtain ⟨Q', t', m'⟩ := existsSingleMembership_3 s.2.1
  obtain ⟨d, α, c₁, k, n⟩ := existsNumberFieldFinrank _ (mulMemSubgroupZMod m.1 (gi u))
  obtain ⟨d', α', c₂, k', n'⟩ := existsNumberFieldFinrank _ (mulMemSubgroupZMod m'.1 (gi u))
  rw [matrixIdentity_45 k] at n
  rw [matrixIdentity_45 k'] at n'
  have c₃ := c₁.mul_left c₂
  have l := mulOneInProof_3 (addIff k) k'.1
  have l' := mul_comm d' d ▸ mulOneInProof_3 (addIff k') k.1
  exact relativeInequalityAt_12 (κ.transitionMapImpl (P' := valuationStrictBound _ (P'.existsDetNatAbs θ)) (Q' := valuationStrictBound _ (Q'.existsDetNatAbs θ)) exs (depIdentity_6 t s.1) m c m' c₃ (relativeInequalityAt_12 (s.2.2 _ (c.mul_left c₃)) t t')
    l l' n n' ⟨rfl, (mul_assoc _ _ _).symm, mulIdentity_403 l⟩ ⟨rfl, (mul_assoc _ _ _).symm, mulIdentity_403 l'⟩)
    (mulIdentityAdjoinIff (mulLeftMulIdentity (mulAssocFinrankIdentity t θ) (valueEqZero_74 l c₃))) (mulIdentityAdjoinIff (mulLeftMulIdentity (mulAssocFinrankIdentity t' θ) (valueEqZero_74 l' c₃)))⟩
end RedFrameMvPolynomialTopExsData
theorem mvPolynomialTop_24 (k : ExponentiationCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 10)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun e => InjectiveInlCondition e → RedFrameMvPolynomialTopExsData e) (exs : MvPolynomialTopCondition_34) (natIdealIdentity : MvPolynomialTopCondition_11) (leRflUnit : ExponentiationCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 3)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) IsLocalRingSubalgebraCondition) (morSubalgebraEndGt : ExponentiationCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 5)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) LieSubtypeCondition) (subringInProof_24 : ExponentiationCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 7)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) Ni) : MvPolynomialTopCondition_50 := PureShimura.PadicFrobenius.ToLocCondition_2.up (
  (k.depGt (ExponentiationCondition.depGt exs (ExponentiationCondition.depGt natIdealIdentity (leRflUnit.depGt (morSubalgebraEndGt.depGt subringInProof_24))))).mono fun _ ⟨κ, a, b, c, d, g⟩ _ psImpl _ _ _ f => (κ psImpl).tow a f b c d g)
theorem mvPolynomialTop_26 (k : ExponentiationCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 10)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun e => InjectiveInlCondition e → RedFrameMvPolynomialTopExsData e) (exs : MvPolynomialTopCondition_34) (red : MvPolynomialTopCondition_5) (natIdealIdentity : MvPolynomialTopCondition_11) (grp : MvPolynomialTopCondition_7) : MvPolynomialTopCondition_51 := PureShimura.PadicFrobenius.ToLocCondition_2.up (
  (k.depGt (ExponentiationCondition.depGt exs (ExponentiationCondition.depGt red (ExponentiationCondition.depGt natIdealIdentity (mvPolynomialNat grp))))).mono fun _ ⟨κ, a, b, c, _, g⟩ _ psImpl _ _ _ _ s =>
    ⟨fun _ => (κ psImpl).mvPolynomialInProof_545 a b c g.2.1 (fun a h => (g.2.2.1 a h).2) s, fun _ => mvPolynomialSubalgebra (κ psImpl).tosubmoduleSubmonoidEnd c s⟩)
end PureShimura.PadicFrobenius.X
