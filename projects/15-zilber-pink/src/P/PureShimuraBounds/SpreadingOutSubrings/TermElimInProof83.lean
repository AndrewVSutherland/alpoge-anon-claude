import P.PureShimuraBounds.SpreadingOutSubrings.CanSec

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.C.KposIsUnitDetOfLeftInverseTheory
open Matrix Finset Filter Topology PureShimura PureShimura.IntegralLieConnections PureShimura.IntegralLieConnections.P
open GaloisActionOnPoints (HasDerivAtCondition)
open matrixInProof_3 (idealEqFinrank)
open GradedRingModels (AlgebraicNumbersImpl subgroupInProof SubgroupMatRangeMatData Is)
variable {D : Dt} {K : HasDerivAtCondition D} {μ : IdealMembershipIsOpenIsCompactData K} {T : subgroupInProof} {o : SubgroupMatRangeMatData T D} {C : D.BaseBaseIsAlgebraicYData} {m : T.AlgebraicNumbersMatrixIntermediate} {ψ : T.F →+* μ.M}
  (hm : Is o 1 C 3 m) (prodEqZero : FrameCastCondition μ o m ψ)
local notation "elimInProof_8" => algebraMap ℂ (IdealMembershipIsOpenIsCompactData.M μ)
include hm prodEqZero

theorem pMemIdeal (cn : AutomorphicForms.BasisAevalIdentityCondition) {u : T.R} (isUnitMemMaximalIdeal : u ∈ T.aevalEqU m.Γ) {j : ℕ} (du : T.matrixInProof_16 j u) {U : μ.M} (hu : KInProof μ (secMapMul o u) U) {f : T.F}
    (fx : ∀ g ∈ m.Γ, ∀ π, μ.SubalgebraAbsoluteValueCondition (o.mat g) π → π (ψ f) = ψ f) (h : U * ψ f ∈ subringInProof_17 μ) :
    ∃ Φ ∈ T.aevalEqU m.Γ, T.matrixInProof_16 j Φ ∧ T.φ f * T.ι u = T.ι Φ := by
  obtain ⟨G, hG, hPowLeG⟩ := h
  have isHomogeneousIdentity : D.subringInProof_4 3 (T.k * j) G := ⟨hG, fun γ k y hy => by
    obtain ⟨g, hg⟩ := (o.inj.2 _).2 (MBImpl.existsRatLogSubsemiringDep k)
    have idealIdentity : g ∈ m.Γ := (hm.subMembership g).2 ⟨γ, k, by rw [Matrix.one_mul, Matrix.mul_one]; exact hg⟩
    obtain ⟨π₀, p₀, -⟩ := (fullCondition_2 T).2.1 g
    obtain ⟨π, p, -⟩ := prodEqZero.pull g π₀ p₀
    obtain ⟨J, hj⟩ := KInProof.ex μ (AutomorphicForms.P.castGtMembership cn (idealEqFinrank (o.mat g)))
    have pl : ∀ {f a}, KInProof μ f a → KInProof μ (fun y => f (matrixInProof_4 (o.mat g) *ᵥ y)) (π a) := fun h y hy =>
      have y' := (subsemiringDepMat o g).2.2.2 y hy
      have mm := ((p _).2 y hy).1.2 (h _ y').1
      ⟨mm, (((p _).2 y hy).2 mm).trans (h _ y').2⟩
    have e : π U = U * J ^ (T.k * j) := (pl hu).eq (hu.mul (hj.pow _)) fun y hy =>
      (castGtEqMatrix g du hy).symm.trans (by rw [isUnitMemMaximalIdeal g⁻¹ (inv_mem idealIdentity)])
    have v := (pl hPowLeG y hy).2
    rw [map_mul, e, fx g idealIdentity π p, mul_right_comm, (hPowLeG.mul (hj.pow _) y hy).2] at v
    have a1 : arithmeticAction γ y = matrixInProof_4 (o.mat g) *ᵥ y := by rw [hg]; exact (MBImpl.arithmeticActionMulIdentity γ y).symm
    have a2 : γ.1.map (Int.cast : ℤ → ℂ) = idealEqFinrank (o.mat g) := by rw [hg]; exact Matrix.ext fun _ _ => (Rat.cast_intCast _).symm
    rw [a1, a2]
    exact v.symm.trans (mul_comm _ _)⟩
  obtain ⟨l, c, g, hg, e⟩ := (o.isHomogeneousIdentity 3 j G three_pos).1 isHomogeneousIdentity
  obtain ⟨j', A, B, dA, dBImpl, q⟩ := (T.rangeIff _).1 ⟨f, rfl⟩
  by_cases constantZeroImpl : B = 0
  · exact ⟨0, fun _ _ => map_zero _, matrixInProof_537 j, by rw [q, constantZeroImpl, map_zero, div_zero, zero_mul]⟩
  have b0Impl : T.ι B ≠ 0 := (map_ne_zero_iff _ injectiveInProof_4).2 constantZeroImpl
  have q' : T.φ f * T.ι B = T.ι A := by rw [q]; exact div_mul_cancel₀ _ b0Impl
  obtain ⟨A', hA⟩ := KInProof.ex μ (idealMembershipHMMem o (j := j') dA)
  obtain ⟨B', hB⟩ := KInProof.ex μ (idealMembershipHMMem o (j := j') dBImpl)
  have fr := mvPolynomialEqEval prodEqZero (j := j') dA dBImpl q' hA hB
  obtain ⟨r, hr⟩ := algebraMapIdentity_4 T.ev T.ind (u * A) (fun i => g i * B) c fun x => by
    have hy := memRangeSelfSecMem o x
    obtain ⟨s, hs⟩ := matrixEqPow_21 o x
    have v := (hPowLeG.mul hB _ hy).2
    rw [mul_assoc, fr, (hu.mulEqSubmodule hA _ hy).2, hs (matrixInProof_483 du (j' := j') dA)] at v
    refine mul_left_cancel₀ (pow_ne_zero (j + j') s.ne_zero) (v.trans ?_)
    show G (o.pr x) * secMapMul o B (o.pr x) = _
    rw [e _ hy, sum_mul, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_left_comm, ← hs (matrixInProof_483 (hg i).1 (j' := j') dBImpl), mulIdentity_373, mul_assoc]
    rfl
  refine ⟨∑ i, r i • g i, fun γ k => ?_, fun s x => ?_, mul_right_cancel₀ b0Impl ?_⟩
  · obtain ⟨β, b, e⟩ := prodEqZero.subMembership γ k
    simp only [map_sum, map_smul, fun i => (hg i).2 γ β b e]
  · have := fun i => (hg i).1 s x
    simp only at this ⊢
    simp only [map_sum, map_smul, this, mul_sum, mul_smul_comm]
  · rw [mul_right_comm, q', ← map_mul, ← map_mul, mul_comm A, ← hr, sum_mul]
    simp only [smul_mul_assoc]

theorem mvPolynomialIffEval (minpolyIdentity : MonodromyFramework.CharZeroCardCondition) (cjImpl : SecSubgroupZModCondition) {n : ℕ} (a : subalgebraInProof_5 m n) (c : IntegralLieConnections.LstSubgroupCondition μ n) {x : T.X} (axImpl : a.subalgebraInProof x) (hc : ∀ b, ψ (a.t b) = c.t b) :
    ∃ U ∈ subringInProof_17 μ, KInProof μ (secMapMul o (m.z (a.I 0) * m.J a.I)) U ∧ ∀ w b k, w.length ≤ 3 → submoduleInProof_12 (subringInProof_17 μ) U (6 * n + 8) (c.row w b k) := by
  obtain rfl : n = K.N := a.hn.trans (o.can.2.trans (CharZeroSubmoduleCondition.traceMulCommTraceOneEq K).symm)
  obtain ⟨t, -, ht⟩ := cjImpl T D o C m hm K a.hn
  choose Z hZImpl using fun i : Fin (K.N + 1) => KInProof.ex μ (idealMembershipHMMem o (m.z1Impl (a.I (i.cast (congrArg (· + 1) a.hn)))))
  have submoduleExpIdentity_5 := IntegralExpansions.P.matrixInProof_181 (m := m) a.I
  obtain ⟨J, hJImpl⟩ := KInProof.ex μ (idealMembershipHMMem o submoduleExpIdentity_5)
  have idealEqTop : ∀ i, Z i ∈ subringInProof_17 μ := fun i => ⟨_, idealMembershipHMMem o (m.z1Impl _), hZImpl i⟩
  have matrixMvPolynomial : J ∈ subringInProof_17 μ := ⟨_, idealMembershipHMMem o submoduleExpIdentity_5, hJImpl⟩
  have e : J = elimInProof_8 t * submoduleInProof_53 Z ^ T.k := hJImpl.eq ((KInProof.const t).mul ((KInProof.pderivDivisibility hZImpl).pow _)) (ht a.I)
  have z0 : m.z (a.I 0) ≠ 0 := fun z => axImpl (by rw [z, zero_mul, map_zero])
  have logDetEqMax : ∀ b : Fin K.N, Z b.succ = c.t b * Z 0 := fun b => hc b ▸ (mvPolynomialEqEval prodEqZero (m.z1Impl (a.I (b.cast a.hn).succ)) (m.z1Impl (a.I 0))
    (by rw [(a.ht b).1, div_mul_cancel₀ _ ((map_ne_zero_iff _ injectiveInProof_4).2 z0)]) (hZImpl b.succ) (hZImpl 0)).symm
  have mulNotMemNonunits := mul_mem (idealEqTop 0) matrixMvPolynomial
  have t1 : ∀ b, submoduleInProof_12 (subringInProof_17 μ) (Z 0 * J) 1 (c.t b) := fun b => by
    rw [submoduleInProof_12, pow_one, mul_comm, ← mul_assoc, ← logDetEqMax]; exact mul_mem (idealEqTop _) matrixMvPolynomial
  have t2 := fun x b => (t1 b).aevalEqPolynomial (μ.ξ x) mulNotMemNonunits (subringMembership_51 minpolyIdentity x)
  have finsuppStrictBound := (isUnit_det_of_left_inverse (mulEqOne_69 c)).ne_zero
  have d1 : submoduleInProof_12 (subringInProof_17 μ) (Z 0 * J) 1 (of fun p j => μ.ξ (K.Bᵀ p) (c.t j)).det⁻¹ := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_one_of_ne_zero T.kpos.ne'
    have w : submoduleInProof_53 Z * (of fun p j => μ.ξ (K.Bᵀ p) (c.t j)).det⁻¹ = Z 0 ^ (K.N + 1) := by
      rw [submoduleInProof_53, elimEqCard (fun p => μ.ξ (K.Bᵀ p)) Z _ logDetEqMax, mul_inv_cancel_right₀ finsuppStrictBound]
    rw [hk, pow_succ] at e
    rw [submoduleInProof_12, pow_one, e, ← mul_assoc (elimInProof_8 t), ← mul_assoc (Z 0), mul_assoc _ (submoduleInProof_53 Z), w]
    exact mul_mem (mul_mem (idealEqTop 0) (mul_mem (subringMembership_40 t) (pow_mem (submoduleMemSubring_2 minpolyIdentity idealEqTop) k))) (pow_mem (idealEqTop 0) _)
  have natDegreeBound : ∀ b p, submoduleInProof_12 (subringInProof_17 μ) (Z 0 * J) (1 + K.N * (1 + 1)) (c.δ b (μ.v p)) := fun b p => by
    have := congrFun₂ (inv_eq_left_inv (mulEqOne_69 c)) b p
    rw [Matrix.inv_def, Ring.inverse_eq_inv'] at this
    exact (this.subst (motive := submoduleInProof_12 (subringInProof_17 μ) (Z 0 * J) (1 + K.N * (1 + 1)))
      (d1.mul (submoduleInProof_12.countableLeIntermediateField mulNotMemNonunits (A := of fun p j => μ.ξ (K.Bᵀ p) (c.t j)) (fun p j => t2 _ j) b p)) :)
  have castHomEqIffEq : ∀ (w : List (Fin K.N)) b k, submoduleInProof_12 (subringInProof_17 μ) (Z 0 * J) (2 + w.length * (2 * K.N + 2)) (c.row w b k) := fun w b k => by
    induction w with
    | nil => exact (t2 _ b).mono mulNotMemNonunits (by simp)
    | cons i w ih =>
      show submoduleInProof_12 _ _ _ (c.δ i (c.row w b k))
      rw [c.sp]
      exact submoduleInProof_12.mprInProof fun p _ => ((natDegreeBound i p).mul (ih.aevalEqPolynomial (μ.ξ _) mulNotMemNonunits (subringMembership_51 minpolyIdentity _))).mono mulNotMemNonunits (by rw [List.length_cons]; ring_nf; omega)
  exact ⟨_, mulNotMemNonunits, KInProof.mulEqSubmodule (F := m.z (a.I 0)) (hZImpl 0) hJImpl, fun w b k l => (castHomEqIffEq w b k).mono mulNotMemNonunits
    ((Nat.add_le_add_left (Nat.mul_le_mul_right _ l) 2).trans (by omega))⟩
omit hm prodEqZero

theorem detLeVecCons (cn : AutomorphicForms.BasisAevalIdentityCondition) (minpolyIdentity : MonodromyFramework.CharZeroCardCondition) (ge : PureShimura.IntegralLieConnections.SubfieldSubringCondition) (ta : ContinuousUncurryCondition) (cjImpl : SecSubgroupZModCondition) (condInrFilterGt : TraceCondition) (F : ℕ → ℕ) (grImpl : submoduleCompletion F) : OneCoreCondition F := by
  have mvPolynomialNeAeval : UniformBoundsCondition_2 fun {T D} o m R s E₀ _ μ ψ a c => ∃ (S : Subfield μ.M) (U : μ.M) (n : ℕ) (L : Subring T.F) (P : RangeIsAlgClosedCondition L s.N s.m)
      (𝓔 : Matrix (Fin s.N) (Fin D.n) μ.M), U ∈ subringInProof_17 μ ∧ (n * R ≤ F R ∧ n + n ≤ F R) ∧ Real c P (ψ.comp L.subtype) 𝓔 ∧
      (∀ f, ψ.comp L.subtype f ∈ S) ∧ (∀ i j, (𝓔 * (isKillingDistinct D.L μ.M)⁻¹ * 𝓔ᵀ) i j ∈ S) ∧ (∀ i j, (isKillingDistinct D.L μ.M)⁻¹ i j ∈ subringInProof_17 μ) ∧
      (∀ w b k, w.length ≤ 3 → submoduleInProof_12 (subringInProof_17 μ) U n (c.row w b k)) ∧
      (∀ l (H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData s.N l) ν 𝒬, submoduleInProof_7 s H ν 𝒬 → ∃ τ, EvalIdentityCastNeZeroCondition τ (ψ.comp L.subtype) 𝓔 𝒬 E₀) ∧
      ∀ z ∈ S, ∀ e ≤ F R, submoduleInProof_12 (subringInProof_17 μ) U e z → ∃ f, ψ f = z ∧ subringMvPolynomial_3 (F R) m a (fun _ => True) f := by
    intro T D o C m hm R s E₀ K μ ψ a c smImpl coeffEqSign prodEqZero ⟨x, axImpl⟩ hc coeffIffRange
    obtain ⟨L, ε, h1, -⟩ := (fullCondition_2 T).1 m.Γ x
    have hL : ∀ f, f ∈ L ↔ ∃ z, Val m.Γ x f z := fun f => ⟨fun h => ⟨_, (h1 _ _).2 ⟨h, rfl⟩⟩, fun ⟨_, v⟩ => ((h1 _ _).1 v).fst⟩
    obtain ⟨P, 𝓔, ok, -, re⟩ := ge T D o m K μ ψ _ a c x L prodEqZero hc coeffIffRange axImpl hL s E₀ coeffEqSign
    obtain ⟨U, mulNotMemNonunits, hU, toPArithmeticAction⟩ := mvPolynomialIffEval hm prodEqZero minpolyIdentity cjImpl a c axImpl fun b => (hc b).1
    have valuationLePow := logHeightBound smImpl.2.1.1.1 (a.hn.trans_le smImpl.2.1.1.2.2.2.1)
    have hφ : ∀ f, ψ.comp L.subtype f ∈ Subfield.closure (Set.range (ψ.comp L.subtype)) := fun f => Subfield.subset_closure ⟨f, rfl⟩
    refine ⟨_, U, _, L, P, 𝓔, mulNotMemNonunits, ⟨valuationLePow.1.trans (grImpl.le R), valuationLePow.2.trans (grImpl.le R)⟩, re, hφ, fun i j => ?_, fun i j => ?_, toPArithmeticAction,
      fun l H ν 𝒬 sh => ta D s l H ν 𝒬 E₀ sh coeffEqSign T o m K μ ψ a c x L P 𝓔 prodEqZero coeffIffRange axImpl hL ok re, fun z hz e le p => ?_⟩
    · rw [← inv_eq_left_inv (condInrFilterGt D K μ _ c _ L P _ 𝓔 re).1]
      exact inv_mem' _ (fun i j => hφ (P.c i * P.c j).trace) i j
    · obtain ⟨z, hz⟩ := inv_mem' (algebraMap ℂ μ.M).fieldRange (A := isKillingDistinct D.L μ.M) (fun i j => intCast_mem _ (D.L.c i * D.L.c j).trace) i j
      rw [← hz]; exact subringMembership_40 z
    obtain ⟨f, rfl⟩ : z ∈ ψ.fieldRange := Subfield.closure_le.2 (by rintro _ ⟨f, rfl⟩; exact ⟨f.1, rfl⟩) hz
    have d := matrixInProof_483 (IntegralExpansions.P.matrixInProof_181 (m := m) a.I) (m.z1Impl (a.I 0))
    rw [mul_comm (m.J _)] at d
    obtain ⟨Φ, f1, f2, f3Impl⟩ := pMemIdeal hm prodEqZero cn (u := (m.z (a.I 0) * m.J a.I) ^ e)
      (fun γ k => by rw [map_pow, map_mul, fMembership_2 _ γ k, m.matrixMorGt _ γ k]) (diagonalIdentity d e) (hU.spanEqPow e)
      (fun g k π q => (Subfield.closure_le (t := RingHom.eqLocusField (π : μ.M →+* μ.M) (.id _))).2 (by
        rintro _ ⟨f, rfl⟩
        obtain ⟨_, v⟩ := (hL _).1 f.2
        exact pullSubringEq prodEqZero fullCondition_2 k q v) hz) p
    exact ⟨f, rfl, e, le, Φ, f1, trivial, f2, by rw [← map_pow]; exact f3Impl⟩
  refine ⟨fun T D o C m hm R s E₀ K μ ψ a c smImpl coeffEqSign prodEqZero axImpl hc coeffIffRange w b w' b' l l' => ?_,
    fun T D o C m hm R s E₀ K μ ψ a c smImpl coeffEqSign prodEqZero axImpl hc coeffIffRange l H ν 𝒬 sh w b hw Q hQ e => ?_⟩ <;>
  obtain ⟨S, U, n, L, P, 𝓔, mulNotMemNonunits, valuationLePow, re, hφ, hG, hκ, toPArithmeticAction, hτ, fin⟩ := mvPolynomialNeAeval T D o C m hm R s E₀ K μ ψ a c smImpl coeffEqSign prodEqZero axImpl hc coeffIffRange
  · refine fin _ ?_ _ valuationLePow.2 (submoduleInProof_12.natDegreeIdentity (fun k => toPArithmeticAction w b k l) hκ fun k => toPArithmeticAction w' b' k l')
    have := (submoduleInProof_12.natDegreeIdentity (S := S.toSubring) (u := 1) (x := ψ.comp L.subtype ∘ P.supportMemIdeal w b) (y := ψ.comp L.subtype ∘ P.supportMemIdeal w' b')
      (fun i => .subringLinearMap (hφ (P.supportMemIdeal w b i))) hG fun i => .subringLinearMap (hφ (P.supportMemIdeal w' b' i))).matrixAckMembership
    rwa [← mulVec_mulVec, ← mulVec_mulVec, mulVec_transpose, dotProduct_mulVec _ 𝓔, rowIdentity_3 re, rowIdentity_3 re,
      Subfield.mem_toSubring] at this
  obtain ⟨τ, hτ⟩ := hτ l H ν 𝒬 sh.tosubmoduleInProof_7
  have hR : (of fun i => c.row (w i) (b i)) = (of fun i => ψ.comp L.subtype ∘ P.supportMemIdeal (w i) (b i)) * 𝓔 :=
    Matrix.ext fun i => congrFun (rowIdentity_3 re _ _).symm
  refine (fin _ ?_ _ (by simpa using valuationLePow.1) (submoduleInProof_12.constantCoeffEqAdd mulNotMemNonunits (Int.castRingHom μ.M) (fun z => intCast_mem _ z)
    (submoduleInProof_12.ofRealIdentity_4 (B := (of fun i => c.row (w i) (b i))ᵀ) (submoduleInProof_12.ofRealIdentity_4 (A := E₀.map (algebraMap ℂ μ.M)) (fun i j => .subringLinearMap (subringMembership_40 (E₀ i j))) fun i j => .subringLinearMap (hκ i j))
      fun k i => toPArithmeticAction (w i) (b i) k ((hw i).trans (by norm_num))) Q (sh.sz.2.2.2.2 Q hQ).1 e)).imp fun _ h => h.symm
  have := (submoduleInProof_12.constantCoeffEqAdd (S := S.toSubring) (one_mem _) (ψ.comp L.subtype) hφ (submoduleInProof_12.ofRealIdentity_4 (B := (of fun i => ψ.comp L.subtype ∘ P.supportMemIdeal (w i) (b i))ᵀ)
    (fun i j => .subringLinearMap (hG i j)) fun k i => .subringLinearMap (hφ (P.supportMemIdeal (w i) (b i) k))) (τ Q) le_rfl e).matrixAckMembership
  show (constantCoeffEqAdd _ _ Q).coeff e ∈ S
  rw [Matrix.mul_assoc (E₀.map _), mulIdentity_71 (Int.castRingHom μ.M), ← hτ Q hQ, ← mulIdentity_71, hR, transpose_mul, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc]
  exact this
end PureShimuraBounds.C.KposIsUnitDetOfLeftInverseTheory
